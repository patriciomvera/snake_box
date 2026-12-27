import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446959) (lf 7852499029) (lf 1007735)) (node (lf 113811198713999) (lf 35737953558553) (lf 8255152203) (lf 100065222246416)) (node (lf 396347555212083220) (lf 1745091) (lf 128108608413863) (lf 13087653934)) (node (lf 811043) (lf 13758980237) (lf 1085497268139327664) (lf 123159127523406))) (node (node (lf 10134560903) (lf 1466419) (lf 65426915254295) (lf 3350935)) (node (lf 1812127763) (lf 136352328261814) (lf 53332555767837) (lf 95667712540696)) (node (lf 3959660571) (lf 118210990497927) (lf 131957033582792) (lf 123157516910646)) (node (lf 100067236438150) (lf 14027448519) (lf 133605831098546) (lf 128657893703776))) (node (node (lf 109961364447366) (lf 7852204085) (lf 972895731106496662) (lf 3195205)) (node (lf 86321931657363) (lf 12550750362) (lf 576514084792107088) (lf 95667980976156)) (node (lf 414364153013288980) (lf 15638012103) (lf 62129722712141) (lf 131953878499386)) (node (lf 129205167055019) (lf 62128917192721) (lf 7986798679) (lf 133057014022256))) (node (node (lf 10537279629) (lf 531455546046595094) (lf 123709622509769) (lf 3309923)) (node (lf 100615582834835) (lf 12953452704) (lf 106994141352965631956762658) (lf 12214255651)) (node (lf 88521223381137) (lf 99740291179273090748661770) (lf 7449960551) (lf 14362001475)) (node (lf 495422350444281894) (lf 1728595) (lf 136904768684216) (lf 495422350444281894)))) (node (node (node (lf 1204363) (lf 62126769446929) (lf 16443416787) (lf 8658034801)) (node (lf 927820697673220230) (lf 66524279136281) (lf 8255004699) (lf 13087408144)) (node (lf 119307817394327) (lf 116561924391106) (lf 127558852591782) (lf 11677769774)) (node (lf 1315106070263562274) (lf 14832738445) (lf 4501537042520553046098) (lf 131955220676686))) (node (node (lf 11208351879) (lf 63225878470707) (lf 531473140380483654) (lf 3195173)) (node (lf 10134659219) (lf 33539064487979) (lf 123709890863261) (lf 10201096216)) (node (lf 221203) (lf 7896134315035445444742) (lf 4501501009324950700106) (lf 131953610063926)) (node (lf 7046832169) (lf 13893197967) (lf 16712114419) (lf 15435874405))) (node (node (lf 5033287691) (lf 31339772796967) (lf 53332287348809) (lf 3342661)) (node (lf 1237015) (lf 35738222026781) (lf 70375254458448) (lf 10469531676)) (node (lf 121506572230805) (lf 14027399305) (lf 16175177963) (lf 13087801408)) (node (lf 1400973) (lf 132505178595529) (lf 66528440164409) (lf 1400973))) (node (node (lf 5301739535) (lf 101717107859607) (lf 136903762043033) (lf 3285391)) (node (lf 118209782161559) (lf 680003) (lf 133056343859394) (lf 13825064995)) (node (lf 123705863938193) (lf 129206509461643) (lf 7449927727) (lf 1597541)) (node (lf 97318524510375) (lf 5839151123) (lf 1007723) (lf 97318524510375)))) (node (node (node (lf 1105927) (lf 106114751783057) (lf 16443482325) (lf 8657969217)) (node (lf 6493974569610265067656) (lf 66524816023593) (lf 67076383916058) (lf 9664503824)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 62129454243913) (lf 133052584837166)) (node (lf 30239724199943) (lf 44535523139599) (lf 134706483716307) (lf 14362124374))) (node (node (lf 13356032135) (lf 133603213598867) (lf 531472590289027094) (lf 3162407)) (node (lf 10403111059) (lf 549472143847866410) (lf 1008927826794610844) (lf 123155503644696)) (node (lf 3959644171) (lf 1646665) (lf 130307900334283) (lf 12482797626)) (node (lf 10994520702000933650442) (lf 53331750412365) (lf 136355885498580) (lf 16643981413))) (node (node (lf 10403045515) (lf 65424767508503) (lf 66526426882073) (lf 3293515)) (node (lf 5838675991) (lf 576496490458316848) (lf 15101272273) (lf 123155772080156)) (node (lf 990879889489084556) (lf 8560262142083443769480) (lf 16175177933) (lf 12885729344)) (node (lf 1941645) (lf 132506252353741) (lf 4722911483302723125304) (lf 1941645))) (node (node (lf 3154239495) (lf 828762948696850582) (lf 136904298930377) (lf 3342709)) (node (lf 963853893275631750) (lf 1728707) (lf 958565) (lf 15704342563)) (node (lf 123708011454617) (lf 5436448843) (lf 62129856716849) (lf 15705071722)) (node (lf 96768768688294) (lf 133605092909203) (lf 16376496348) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 16174817457) (lf 1761367) (lf 3195139)) (node (lf 7674638256168252850312) (lf 136902151184567) (lf 6510321741) (lf 133050571571216)) (node (lf 7969822190145161576584) (lf 98531217821732469624815622) (lf 132506789404873) (lf 12214362166)) (node (lf 100617059360903) (lf 495439944778072078) (lf 134156727894226) (lf 133055269191766))) (node (node (lf 110511187370119) (lf 133053390676114) (lf 14564384919) (lf 3277117)) (node (lf 14161240211) (lf 102816351084699) (lf 15034138830) (lf 131951596797976)) (node (lf 102264984453258) (lf 7047094345) (lf 129758144315562) (lf 123157785346106)) (node (lf 12550758539) (lf 53331750412305) (lf 8121147447) (lf 136354877866086))) (node (node (lf 13624369291) (lf 65424633159703) (lf 53332287234073) (lf 3277139)) (node (lf 3691175943) (lf 106115288670369) (lf 1013430876934635680) (lf 131951865233436)) (node (lf 213014) (lf 7181279307) (lf 7584211051) (lf 133053792796736)) (node (lf 26941189316623) (lf 123709085524113) (lf 136904835801273) (lf 26941189316623))) (node (node (lf 96216999387275) (lf 35737953558581) (lf 9150593986187843240136) (lf 83572547584016)) (node (lf 1253401) (lf 827477) (lf 4353927054535982366758) (lf 100067235512366)) (node (lf 1008911880453062800) (lf 5436448781) (lf 132506990739664) (lf 16241942642)) (node (lf 1450033) (lf 5973385299) (lf 16376496348) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 6241820693) (lf 1007727)) (node (lf 113811198697611) (lf 66524816023607) (lf 6241738779) (lf 102264245534736)) (node (lf 396347555212083208) (lf 1679561) (lf 127008828350631) (lf 113261375242286)) (node (lf 434211) (lf 14832771277) (lf 1990771) (lf 13825253454))) (node (node (lf 11208302727) (lf 32439284441139) (lf 47834326425623) (lf 3178773)) (node (lf 5570224147) (lf 136351858475160) (lf 53332555702301) (lf 100065759117336)) (node (lf 237595) (lf 127008023109831) (lf 136355080093896) (lf 12214640694)) (node (lf 126455515504774) (lf 114912858267791) (lf 2007157) (lf 131956428636256))) (node (node (lf 1138699) (lf 4094074901) (lf 1777753) (lf 3227973)) (node (lf 117108525703317) (lf 102816283967642) (lf 53332488683600) (lf 100066027552796)) (node (lf 414364153013288972) (lf 13490512009) (lf 1639371844329701452) (lf 133053390143546)) (node (lf 129204361715851) (lf 101553901283135817486237712) (lf 7986798647) (lf 136355548954736))) (node (node (lf 1171471) (lf 531454995955236886) (lf 136904298930391) (lf 3342691)) (node (lf 118207768879251) (lf 106115221553312) (lf 106994141370980030466244642) (lf 12482723875)) (node (lf 106113677893785) (lf 129206509478091) (lf 7449960527) (lf 14362894422)) (node (lf 495422350444281870) (lf 5839167571) (lf 8255332459) (lf 495422350444281870)))) (node (node (node (lf 1597579) (lf 12953460911) (lf 14295916693) (lf 8658034785)) (node (lf 927837190347636870) (lf 35737953542169) (lf 67076383981642) (lf 113259361976336)) (node (lf 119307280490633) (lf 1630279) (lf 127008761233574) (lf 126455514972206)) (node (lf 1368103) (lf 8707854109071898132620) (lf 4501537042520553046066) (lf 133054732320846))) (node (node (lf 13355835527) (lf 102816619585683) (lf 396364601467912214) (lf 3260709)) (node (lf 10403094675) (lf 33539064487963) (lf 15101304989) (lf 13087473688)) (node (lf 3959644171) (lf 8486430125394151096454) (lf 4501501009324950700074) (lf 133053121708086)) (node (lf 1400875) (lf 13893165199) (lf 136905641320661) (lf 15704342629))) (node (node (lf 2885902347) (lf 31339772796951) (lf 66526963769431) (lf 3162439)) (node (lf 1677910035) (lf 1423171021246464028) (lf 15101305049) (lf 13087506460)) (node (lf 121506572230797) (lf 15638143177) (lf 15906726093) (lf 113262583201856)) (node (lf 1941675) (lf 114912858284177) (lf 4722911483303528562776) (lf 1941675))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 136904298930389) (lf 3178869)) (node (lf 118209782145171) (lf 811075) (lf 133056612294850) (lf 14362001443)) (node (lf 123708011454621) (lf 927853687049044106) (lf 7449731119) (lf 15435874371)) (node (lf 97318524510351) (lf 7718199315) (lf 8255266875) (lf 97318524510351)))) (node (node (node (lf 1006706695) (lf 132504104607919) (lf 14832803989) (lf 8657838145)) (node (lf 7674566190327676371080) (lf 66524816023577) (lf 67075712827418) (lf 126453501706256)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 62129454243881) (lf 136351119769646)) (node (lf 56628540203047) (lf 43435743043599) (lf 134706483716275) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 102266796662930) (lf 14564384979) (lf 3211559)) (node (lf 12013723795) (lf 549472143847866394) (lf 1843415) (lf 10201374744)) (node (lf 102814874558611) (lf 5436416071) (lf 129207851638955) (lf 13087752250)) (node (lf 12550791339) (lf 53331750412361) (lf 8121147507) (lf 128658296356966))) (node (node (lf 11476787339) (lf 30239992635415) (lf 66526963769429) (lf 3211601)) (node (lf 47832447000599) (lf 70373106745400) (lf 15101272225) (lf 10469810204)) (node (lf 990878240020267148) (lf 1663051) (lf 1974509) (lf 126456722931776)) (node (lf 129754184630412) (lf 123709085556881) (lf 136905641238745) (lf 129754184630412))) (node (node (lf 5301723143) (lf 101167352037526) (lf 123709622395033) (lf 3252619)) (node (lf 963870386017198226) (lf 1859779) (lf 1892455) (lf 16107044899)) (node (lf 123708011454609) (lf 6241755211) (lf 132507057856721) (lf 16107044931)) (node (lf 96768768688270) (lf 963886882651390098) (lf 1999084) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 16174686353) (lf 65426915254355) (lf 3260675)) (node (lf 7674638256168252833928) (lf 136901614297241) (lf 6510321693) (lf 136349106503696)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 136904835915977) (lf 13087719478)) (node (lf 127005875364007) (lf 495439944778039310) (lf 134156727894194) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 4094074931) (lf 14430134471) (lf 3326269)) (node (lf 14161436819) (lf 102816283967642) (lf 1843297) (lf 133051108442136)) (node (lf 1286173) (lf 5436416009) (lf 1062978719843958954) (lf 12483076154)) (node (lf 15772115115) (lf 62127843434513) (lf 7986896999) (lf 131957099724906))) (node (node (lf 13624500363) (lf 252231819058266134) (lf 66526963769369) (lf 3318163)) (node (lf 5838659591) (lf 106115221553312) (lf 1859683) (lf 133051376877596)) (node (lf 213006) (lf 7181295691) (lf 7584211047) (lf 136352327729216)) (node (lf 61026184060943) (lf 132505178546321) (lf 136905574121688) (lf 61026184060943))) (node (node (lf 113809185431691) (lf 31339772813337) (lf 8265118743802991411352) (lf 85771570872336)) (node (lf 48929945346057) (lf 11953940565911115726914) (lf 4353927053985891008550) (lf 102266258800686)) (node (lf 1008911880453030032) (lf 14027432139) (lf 132506990739632) (lf 16643981379)) (node (lf 35737416622121) (lf 6241820755) (lf 1056891) (lf 35737416622121))))) (node (node (node (node (lf 1204359) (lf 35737416572945) (lf 14564368595) (lf 974959)) (node (lf 113811198697607) (lf 31339772715033) (lf 8255152155) (lf 105562780467216)) (node (lf 101715094462613) (lf 1745097) (lf 127558852821190) (lf 117659421818926)) (node (lf 827433) (lf 15906513101) (lf 64329148555347) (lf 126457662455886))) (node (node (lf 13355786375) (lf 63225878454323) (lf 65426781003799) (lf 3211543)) (node (lf 3422773267) (lf 136352328261784) (lf 15101305045) (lf 102264782405656)) (node (lf 3959660571) (lf 127007486173319) (lf 136355549880520) (lf 126456051843126)) (node (lf 126456052375686) (lf 14027448463) (lf 13724904574675183108148) (lf 133055940280416))) (node (node (lf 1812062219) (lf 7852236853) (lf 53332287348821) (lf 3260741)) (node (lf 116558434312338) (lf 102816283967642) (lf 70375254491224) (lf 102265050841116)) (node (lf 121506840682651) (lf 14564335817) (lf 16175177963) (lf 136351925076026)) (node (lf 129205167022219) (lf 132505178595533) (lf 7986667575) (lf 136355683172466))) (node (node (lf 1140973579) (lf 101717107957927) (lf 136903762043081) (lf 3342701)) (node (lf 100615582834823) (lf 581699) (lf 133606435250403) (lf 12885426211)) (node (lf 123705863938201) (lf 113813212455051) (lf 7449960495) (lf 15033172035)) (node (lf 495422350444249102) (lf 7718215763) (lf 1007731) (lf 495422350444249102)))) (node (node (node (lf 1597587) (lf 11879702673) (lf 14832836821) (lf 8658034753)) (node (lf 1187857) (lf 66524816023605) (lf 50583038410778) (lf 117657408552976)) (node (lf 101715631349897) (lf 47834058006599) (lf 1908841) (lf 128654538260526)) (node (lf 30239724216359) (lf 1695823) (lf 4501537042520552914994) (lf 136353267253326))) (node (node (lf 11208417415) (lf 133603213631667) (lf 531473140380483606) (lf 3309861)) (node (lf 12013707411) (lf 33539064422427) (lf 14832803997) (lf 113259898847256)) (node (lf 221195) (lf 8486466154191170060422) (lf 4501501009324950503466) (lf 136351656640566)) (node (lf 32438747488267) (lf 936862535504150670) (lf 16443662549) (lf 16107044965))) (node (node (lf 9597722763) (lf 31339772698647) (lf 53332287348761) (lf 3211591)) (node (lf 1677910023) (lf 1581121) (lf 15101305041) (lf 113260167282716)) (node (lf 720662262378037388) (lf 14564270217) (lf 1941739) (lf 117660629778496)) (node (lf 1450125) (lf 132506252353743) (lf 4722911483303528562744) (lf 1450125))) (node (node (lf 3154239499) (lf 101167352135846) (lf 123709622493337) (lf 3277173)) (node (lf 118209782145159) (lf 1630403) (lf 827491) (lf 15033172003)) (node (lf 106113677861009) (lf 1053954476615417994) (lf 110620845065368920025317422) (lf 15436636262)) (node (lf 97318524477583) (lf 102158438002440724053245970) (lf 1007675) (lf 97318524477583)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 16443416725) (lf 3162371)) (node (lf 7674638247921714299016) (lf 94300641405253634983526424) (lf 1810525) (lf 128652524994576)) (node (lf 7969822190145161576596) (lf 56630151012359) (lf 66527500754985) (lf 102266795671606)) (node (lf 88858040197222780681601030) (lf 61028197556239) (lf 134706483585203) (lf 128657222615126))) (node (node (lf 84122371432583) (lf 133053390700723) (lf 119311441748167) (lf 3309867)) (node (lf 14161207443) (lf 549472143847800858) (lf 1843407) (lf 126454038577176)) (node (lf 102814874558603) (lf 5973286983) (lf 129758144512202) (lf 113262180548666)) (node (lf 11745452171) (lf 62127843434569) (lf 8121147495) (lf 131956831289446))) (node (node (lf 13624270987) (lf 65424633258023) (lf 53332287332377) (lf 3244369)) (node (lf 3691175955) (lf 70373106745392) (lf 15101206689) (lf 126454307012636)) (node (lf 990879889489035404) (lf 5302231115) (lf 16175177933) (lf 128655746220096)) (node (lf 1433647) (lf 132505178579089) (lf 136905641238713) (lf 1433647))) (node (node (lf 43433863536647) (lf 100617260679318) (lf 136904298930329) (lf 3187075)) (node (lf 963870386017198214) (lf 827465) (lf 4353927054535982596166) (lf 16241279011)) (node (lf 1008894837687255184) (lf 6241787981) (lf 132507057856689) (lf 16107724912)) (node (lf 96768768655502) (lf 1089987672217763986) (lf 1999068) (lf 96768768655502)))) (node (node (node (lf 4764917767) (lf 132504104607889) (lf 48934106587159) (lf 3293443)) (node (lf 1543675923) (lf 136902151184537) (lf 6241820701) (lf 85772107743256)) (node (lf 1269787) (lf 113812943986823) (lf 136905372803273) (lf 113261912113206)) (node (lf 127005338427527) (lf 495439394686681102) (lf 134156727763122) (lf 15033213024))) (node (node (lf 83572548509830) (lf 7852171315) (lf 14430134423) (lf 3350935)) (node (lf 7748434236364146507923) (lf 12550815914) (lf 53332555800657) (lf 136349643374616)) (node (lf 51131384569883) (lf 14027399367) (lf 129207784521898) (lf 126456320278586)) (node (lf 15771984011) (lf 62128917192781) (lf 7986896983) (lf 133056611369066))) (node (node (lf 42333143965709) (lf 531455546046693414) (lf 136903762043093) (lf 3162467)) (node (lf 5838921751) (lf 12953518256) (lf 63229100089443) (lf 136349911810076)) (node (lf 180238) (lf 5302214667) (lf 7584211023) (lf 13825065027)) (node (lf 61026049810447) (lf 132506252353681) (lf 136905574121656) (lf 61026049810447))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 9150593986187708924056) (lf 9663963152)) (node (lf 48932092846103) (lf 1646787) (lf 128108608643271) (lf 105564793733166)) (node (lf 319523) (lf 14832738507) (lf 132506990543024) (lf 16644595832)) (node (lf 62125695688745) (lf 7852433491) (lf 1056887) (lf 62125695688745))))) (node (node (node (node (lf 1597575) (lf 62126769446953) (lf 14832804051) (lf 70376932425838)) (node (lf 783705509597364358) (lf 66524279136297) (lf 8255070235) (lf 9664225296)) (node (lf 101715631349911) (lf 1745101) (lf 127558852821158) (lf 123156980039726)) (node (lf 827445) (lf 15906611405) (lf 65428660183123) (lf 128656685744206))) (node (node (lf 10134610055) (lf 32439284424723) (lf 65426780905495) (lf 3178789)) (node (lf 5570256915) (lf 1531963) (lf 15101305037) (lf 105563317338136)) (node (lf 3959644179) (lf 127008023044231) (lf 1925227) (lf 128655075131446)) (node (lf 3825541159) (lf 13893198023) (lf 13724918087123332661300) (lf 136354475212896))) (node (node (lf 2885804043) (lf 1499191) (lf 66526426882133) (lf 3293509)) (node (lf 116558702747794) (lf 35738222026805) (lf 70375254491216) (lf 105563585773596)) (node (lf 86322065875085) (lf 15638077641) (lf 132507057873101) (lf 12885450816)) (node (lf 1450155) (lf 114912858316945) (lf 2039929) (lf 1450155))) (node (node (lf 3154255887) (lf 101717107957911) (lf 119311441666201) (lf 3211631)) (node (lf 118207768879239) (lf 614467) (lf 128658297348290) (lf 1597475)) (node (lf 106113677893777) (lf 129206375243915) (lf 7449927759) (lf 15033983072)) (node (lf 495421800352890894) (lf 7718232147) (lf 8255332411) (lf 495421800352890894)))) (node (node (node (lf 106662426919046) (lf 16174686383) (lf 16443449557) (lf 8657969249)) (node (lf 360314359609671688) (lf 35737953443865) (lf 67076383981594) (lf 123154966773776)) (node (lf 119309428072601) (lf 56630687899719) (lf 66528037642343) (lf 131953073193006)) (node (lf 56628540153895) (lf 61028331806795) (lf 4501537041969656250418) (lf 123159664394326))) (node (node (lf 13355901063) (lf 133602945163411) (lf 531473140380385302) (lf 3326245)) (node (lf 14161191059) (lf 32439015923739) (lf 14832738461) (lf 117657945423896)) (node (lf 483355) (lf 8486466157489704943750) (lf 4501501008774590709802) (lf 105565599039546)) (node (lf 58827831894059) (lf 1712209) (lf 16712114389) (lf 16241279077))) (node (node (lf 10403029131) (lf 65424767508519) (lf 66526426882121) (lf 3342663)) (node (lf 3691192343) (lf 35738222010417) (lf 15101304993) (lf 117658213859356)) (node (lf 990879889489084564) (lf 15638012041) (lf 15906726093) (lf 123158187999296)) (node (lf 1941681) (lf 132505178595473) (lf 4722911483303528431672) (lf 1941681))) (node (node (lf 5301723147) (lf 101167352135830) (lf 136903762026649) (lf 3309941)) (node (lf 819738705199775878) (lf 1663171) (lf 893029) (lf 15435874339)) (node (lf 123705863905425) (lf 1679437) (lf 1974385) (lf 15704342595)) (node (lf 792729753094504590) (lf 133605092925651) (lf 16443613405) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 12953460881) (lf 9003002018649834406036) (lf 3187075)) (node (lf 7674638256168252850316) (lf 106115288719513) (lf 6510321749) (lf 131951059927056)) (node (lf 7969822186296669536392) (lf 98531217785703672605851654) (lf 136905372803303) (lf 105565330604086)) (node (lf 88859811120682653817520134) (lf 495439944778072134) (lf 133605898215603) (lf 131955757547606))) (node (node (lf 110510650499207) (lf 133053122240658) (lf 14564384967) (lf 3211577)) (node (lf 12013756563) (lf 549471593488007194) (lf 1761487) (lf 128653061865496)) (node (lf 85772310036618) (lf 5973352521) (lf 129758144512170) (lf 117660227125306)) (node (lf 15772016811) (lf 62128917192783) (lf 8121147479) (lf 133056342933606))) (node (node (lf 11476885643) (lf 65424633258007) (lf 66526963769417) (lf 3162451)) (node (lf 5838659603) (lf 70373106712624) (lf 123709890896033) (lf 128653330300956)) (node (lf 1812127759) (lf 58829174317131) (lf 1941709) (lf 131954281152576)) (node (lf 26941189349415) (lf 132506252353737) (lf 136905641107641) (lf 26941189349415))) (node (node (lf 5301985295) (lf 1515577) (lf 136903761928345) (lf 3219847)) (node (lf 963870385950048390) (lf 827469) (lf 4353927054535982596134) (lf 16643981347)) (node (lf 1008911880453062808) (lf 7315529805) (lf 132506789224625) (lf 16241279043)) (node (lf 96218677297294) (lf 1744981) (lf 1933532) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 1080969475564880016) (lf 48934106488855) (lf 3326211)) (node (lf 1812111379) (lf 105565532897432) (lf 6241755165) (lf 10200834072)) (node (lf 1946378251) (lf 127008023060679) (lf 136355549880550) (lf 117659958689846)) (node (lf 127005875298439) (lf 14027448523) (lf 1099011914909499570) (lf 126458870415456))) (node (node (lf 109960827576454) (lf 4094107701) (lf 14430036119) (lf 3178821)) (node (lf 10182981059645284720658) (lf 12550815898) (lf 70925010313305) (lf 10469269532)) (node (lf 414347110381682700) (lf 14564270279) (lf 1941613) (lf 128655343566906)) (node (lf 102816082649227) (lf 62128917192777) (lf 7986896951) (lf 136355146301546))) (node (node (lf 9731940491) (lf 531455546046693398) (lf 119311441764505) (lf 3195235)) (node (lf 84023517546404981246148614) (lf 12953518240) (lf 106993846205060452603936802) (lf 11677319203)) (node (lf 1745010702) (lf 7181262859) (lf 7584210991) (lf 13826023502)) (node (lf 216198623455920142) (lf 8265082710607389065360) (lf 136905573990584) (lf 216198623455920142))) (node (node (lf 113809185431687) (lf 35737953558569) (lf 6241804315) (lf 95667175669776)) (node (lf 48932092846089) (lf 1679555) (lf 128108608643239) (lf 11677491246)) (node (lf 352291) (lf 15906480331) (lf 132506722107568) (lf 117661569302606)) (node (lf 35737416622097) (lf 5973385237) (lf 1056879) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1e34782030e0d 0x1f2610182090df9 0x1f2433f82010d09 0x1f2e2ae83968f93) (w 0x15743c247cd876e 0xd1418447cf8ab6 0x1f4e2da84f48fa3 0x1f563da855f0e15)) (q (w 0x1f542ad85690e1d 0x1f5e03381e28fab 0x5623ecc1ff05ad 0x1f763a287db825e) (w 0x1f0c3d1845b0d71 0x1f8608e82be8fbf 0xc223f1c4e50a09 0x17b4303446788ce))) (q (q (w 0x1f9e117800e8fcb 0x16d43f4c55b0c0d 0x1fb6141825c8fd7 0x9d43f7c18b09ed) (w 0x1fce17985348fe3 0xf2c18447f585de 0x7040fb47f7878e 0x1fee0c981e08ff3)) (q (w 0x9ca3fec1ab0581 0x13223ffc0e50332 0x80416b4801875e 0x201624d86d89007) (w 0x173a403c0dd0fb5 0x32413748098896 0x20361e084c89017 0x203e2da85b70f25)))) (q (q (q (w 0x20462ac85610f69 0x203c3dc85c10f35 0x2056097815a9027 0x205e38985b70e09) (w 0x20662db85c50e59 0x20643cd85b90e3d 0x16d42dc87249037 0x1cb42e187b8903b)) (q (w 0x6bc0f1481f903a 0x208e118800e9043 0x102412c20103c1 0xc7c0d148278046) (w 0x143c2e848298062 0x20b602a85389057 0x17ca417c0cf02b9 0x15142bc48318396))) (q (q (w 0x20d60cd85069067 0x1bf438b87530a2e 0x178241bc75b0eae 0x16a42ce483988d2) (w 0x20f62a285349077 0x3a41fc51d0bb5 0x184c39c48418ec6 0x1d2400748438e5e)) (q (w 0x211e3b3800e908b 0x1922424c733001d 0x212e31782fb0c42 0x129c426c4a50611) (w 0x17dc0e782e0909f 0x119e22f846690a3 0x1c72429c19b03e1 0x3da42ac78d0b72))))) (q (q (q (q (w 0x171438b48578162 0x1c6c00748598e9a 0x217610582e090b7 0x1d3438f82830f35) (w 0x21860cd827490bf 0x1c8438f844b0e59 0x1d3c14187a690c7 0x19dc31448658e42)) (q (w 0x1e9a433c1890c6e 0x9ba434c78f0b6e 0x18fc17d486b8536 0x1cdc2db874490db) (w 0x624310862e90df 0x18be02881f68c43 0xaf405b8265001e 0x177a438c1b30582))) (q (q (w 0x71c15e48738b52 0xaf243bc2dd10eb 0x15e243cc2bf00ae 0x70429c487b8aa2) (w 0x1d6c2d9875890fb 0x1c5c2dc875a90ff 0x1d342de87589103 0x22162d4859a9107)) (q (w 0x123a443c4e50a6d 0x16a42ed488987ce 0x1824308875a9117 0x1e5c28b8792911b) (w 0x182430787a6911f 0x224e2a8857c9123 0x22563a7860b0eb5 0x2254309860d0f4d)))) (q (q (q (w 0x1c84305872c912b 0x1c2c28b870e912f 0x226e10c82e09133 0x22762f485ed0e7d) (w 0x7da44fc19b0a11 0xb2436a48a18336 0xb243a148a38e7a 0x15ac3a548a58db6)) (q (w 0xbcc28548a78dfa 0x72c0f848a985da 0x83c456c57d1157 0x1ec44338294915f) (w 0x6fc31782c090cf 0x22c6380800e8c5f 0x2ac2098149018d 0x1dfc2b387929167))) (q (q (w 0x22de3af800e916b 0x1b4245cc4dd0f41 0x182c3dc48bb8246 0x6fc0f948bd8f3e) (w 0x15ec1a38522917f 0x156c3dd48c18afa 0x16ec3cc48c38ac2 0x48436a48c58b82)) (q (w 0x1e8c30587c2918f 0x8ac13748919122 0xd2c2bf48c981c2 0x159438748cb868a) (w 0x156438648cd8f76 0x13aa466c8cd0abe 0x233e00580590a72 0x2346382844b0e25)))))) (q (q (q (q (q (w 0x234e38385650f41 0xaca46ac4510b9d 0x8a42c548d78452 0x236e110858a91b3) (w 0x189c46ec6750c29 0x173246fc1890002 0xd3401f48e18a1a 0x185c30a800091c7)) (q (w 0x185e42f82d28c2b 0x982472c1f905a9 0x7e416b48e78316 0xa0414186bc91d3) (w 0x1d140d7871291d7 0x1be414186fc91db 0x23c61e4830891df 0x23ce02b80590a79))) (q (q (w 0x15ec2be834707bd 0x23de0c981e491eb 0x14da47cc28305ad 0x64c12e48fb8a8a) (w 0x23fe2d1858a91fb 0x24060c581ab03ed 0x12c2481c2c905a5 0x8a412e49058822)) (q (w 0x24262d185f4920f 0x1df2485c5450be1 0x97a486c7490506 0x2446144890f819e) (w 0x14a2489c22904bd 0x168c2f949158a7e 0x246628c8578922f 0x195a48dc4110bed)))) (q (q (q (w 0x174232bc63f0cea 0x7fc34b491d8a1a 0x754100891f8e1e 0x247e3e4891e9243) (w 0x1d6a491c5a30b99 0x143c2e649258512 0x24a62068308924f 0xc22291c5230af1)) (q (w 0x101c184492b88e2 0x24be0c984f6925b 0x1632498c4dd0ea9 0x9dc12f49338452) (w 0x24de29085da926b 0x141a49cc4db0a51 0x68c13a493b8342 0x24fe355800e927b))) (q (q (w 0x18fa4a0c5a30b9d 0x237617d800111ba 0x250e111822711bd 0xc224a2c2a305bd) (w 0x8b413a494787ae 0x252e10181e49293 0x6224a6c22d0589 0x103c2f8484b9096)) (q (w 0x25462088598929f 0x1a024a9c2c905a9 0x2524aac6f900ce 0x5621c4c3830712) (w 0x3440ac4957823a 0x256e11685a092b3 0x22224aec5b30c0d 0xd7446e48898bda))))) (q (q (q (q (w 0xcf4284495f86aa 0x13942cc4961868e 0x25962ca85b092c7 0x172a4b3c6110c0d) (w 0x166428689698b46 0xedc1cc496b8a0a 0x145c2bf496d8aba 0x17f421084c492df)) (q (w 0x25ce0b182de92e3 0x23724bac12f0921 0xc224bbc3e907c6 0x15fa236c47308da) (w 0xb5c2e881f90a1a 0x11ac49549798526 0x251e1e889469257 0x17a41ad81230921))) (q (q (w 0x25f60da800e92f7 0x56a4bfc5550611 0x4840ac498180d2 0x143c22d85d09307) (w 0x261e2b58606930b 0x166a4c4c5b50c0d 0x153429b498b845a 0x124a4c7c4e5131b)) (q (w 0x8842ce4991825e 0x48c0ac49938b46 0x265e15f86fa932b 0x266603483b90731) (w 0x1bf24cdc06902b9 0x126c262499d843a 0x268606e8158933f 0x25324d1c4bb0971)))) (q (q (q (w 0xecc264494d838a 0x269e22d84c4934b 0x181a4d4c4950989 0x192417d49ab8ace) (w 0x26b601885068c93 0x1c3c3ea850f0fa5 0x26c626d87d2935f 0x131a4d7c9af0e15)) (q (w 0x15cc2ed49b3875e 0x26de28784f4936b 0x136c4d749b98ace 0x26f62e086069377) (w 0x1bf24dfc311072d 0xc4438149c192f2 0xa6c2ef49c3935e 0x271e0b882de938b))) (q (q (w 0xcb625b832d0759 0x9b4137802d0345 0x1a84068842e9393 0x27361db84c09397) (w 0x1a824e7c12f091d 0xc4421449d18536 0x197433a863e93a7 0xd4c245463f85f6)) (q (w 0x275e46884c493ab 0x1be24ecc0b504dd 0x27462e2844d13a2 0xca2321c64305f5) (w 0x276e28285070062 0x14124eec3250a15 0x4bc15a49df8a4a 0x278e28b85da93c3))))))) (q (q (q (q (q (q (w 0x13024f2c11d091d 0x4bc37d49e7892a 0x27ae2d485f093d3 0x5624f6c12f056d) (w 0x213c4f549ef819e 0x27c6380860f0e0e 0x17ca4f9c7d50c0d 0x27de2a689f58b52)) (q (w 0x1f4a4fcc64705f5 0x18242e549fb8622 0x17da4fec50f0b6a 0x1c3c30483b713ce) (w 0xd9c0e2853893cf 0x110407380e3001e 0x198427187d30616 0x1a8417d86470cb6))) (q (q (w 0x110c22d845708a6 0x181c2f686fb13ce 0x1c0438486df0dfe 0x143c2da86090b06) (w 0x1c2c1b7870f0faa 0x12dc38387030a4e 0x17ca4f3c7130966 0x143c2da860912d2)) (q (w 0x1c4c387870b11a2 0x138c3e9496993ce 0xbec323865b0cc2 0x168c4fe844f088e) (w 0x1c0c188884f0be2 0x1bfc4b48707096a 0x149c2c187090dbe 0x1c4c28787d506de)))) (q (q (q (w 0x279c382870b0e1e 0x1534380830913ee 0x1f4e1e885228c8f 0xb7a4b4c0690731) (w 0x182c26049e789a6 0x148c1c185f693ff 0x1c04184854d13ee 0x110c26246478c8e)) (q (w 0x195e32b82fa9403 0x25d2501c0dd04bd 0x26cc2be49758bda 0x281e18884f4940b) (w 0x17b4504c1250921 0x28362a685f29417 0x26e2507c6470b56 0x30c20b49b98b6a))) (q (q (w 0x14d402d836a882f 0x12942f84a118a6e 0x1c1c50ac5ad1427 0x26ec2cc4a178c16) (w 0x17c24ddc70b0622 0xebc4ff8a19892a 0x23444dd89ff8a46 0x1c4c3818a130e0e)) (q (w 0x26a42f849bb8e0a 0x12d438388d1142e 0x191c50787131376 0x26ee32385ad0a9a) (w 0x17c450dc495098d 0x285c38783b7143b 0x148c1d78a1c943f 0x16b43898a17143e))))) (q (q (q (q (w 0x12cc25b87070e06 0x15343238a0f1376 0x26ee286857a8c8f 0x24ea507c84f0be1) (w 0xc94007822f0a4a 0x16c380836a9277 0x287618384b5142f 0xc2450fc37d0bed)) (q (w 0x28763808a1d1443 0x191c44384e50a6a 0x1f343814a238a9a 0x277c185870f06a6) (w 0x16c38089df1276 0x285e1838a169277 0x173c19287e711dd 0x1c0440b88d112d6))) (q (q (w 0x1c4c2cc85a30b42 0xe7c25b857d0432 0x16c2d5893b142e 0x14d42cc85a1110e) (w 0x1c1c323854d09ca 0x14d43808a211446 0x1f9e323854d09ca 0x1c4a49dc5170af1)) (q (w 0x1c1c305896b8b52 0x166429a87e7143a 0x153432384e5110e 0x1f9e08e82c48c8f) (w 0x260250bc123091d 0xc2c1cd4a1d8246 0x288e14082d69443 0x2896137802d04d9)))) (q (q (q (w 0x27c64f886090e25 0x13a2513c2990bbd 0x2b406344e985e6 0xfce17883f29453) (w 0xca2197c2ed065d 0xbc41fa432985da 0xdae177836a87eb 0xdb2195c2ed0655)) (q (w 0xb3448f436d85de 0x169627885a4923f 0xc62515c6130991 0xb9c1b0431985ca) (w 0x13c627885a686c3 0x150a0cac17d0329 0xba41f6454389de 0x6c60bf81b087db))) (q (q (w 0xc5a0cbc17d032d 0x604270431785ca 0x137e0c084de89c3 0x20320c0c18109c5) (w 0x1bdc43344e38c1e 0x219e173895e8b4f 0x25da4afc6130989 0x183c260497785d2)) (q (w 0x28be3058984945b 0x2518c5c50c0d 0x187c000461d8c3a 0x186630c80008c3f) (w 0x622000c61b0001 0x18a40c4461b8c4e 0x18a631581888c4f 0xbea0c4c62d0311)))))) (q (q (q (q (q (w 0x191417d462b8c82 0x15b6333856c85f7 0x192a316c6750cb9 0x19d431846418cea) (w 0x191633b865e8c63 0x189a30cc6770c31 0x19dc31546278cee 0x190e33986428c57)) (q (w 0x18a2000c6690001 0x19a417d46298cd2 0x192e32d865085f7 0x27e230ec65b0c39) (w 0x18f431d46518cb6 0x187e31e861e8c77 0x137a270c2eb09c1 0xbac0c044df85d6))) (q (q (w 0x138627684e08303 0x60226fc4ed09bd 0xbcc273418189da 0x18f6204896489db) (w 0x3a32dc2f3001d 0x1de4007465d8eda 0x199e3ba800e8cbf 0x3a334c6cb001d)) (q (w 0x1a2400746738ee2 0x19de2dc87ec8ceb 0x28ba344c057119d 0x102450747ed8b6a) (w 0x1c042a686470612 0x1c4c3e989ae919f 0x13d4221850d0bb6 0x15342cd84db0852)))) (q (q (q (w 0x170432388cf07c2 0x111c32847d38e16 0x9c437c4447889e 0x1c1425a89c292cb) (w 0x6024e1c70b0966 0x27f422389c30cc2 0x1c1437f87090e1e 0x148c389870b0966)) (q (w 0x164429a837b0b52 0x149c2c187d30b46 0xfcc05d836f0a9a 0x159c32388cf060e) (w 0x1c1425a87030622 0x10c2223c70b0966 0xdaa3e9c6f901ba 0x14d402d84b5143e))) (q (q (w 0x153422384e5110e 0x15841ad89be888f 0x26fe2b08606919f 0x68a4e1c2670465) (w 0x17a430349f98046 0x28ce1ad848a945f 0x148a51ac3870af9 0x2d449e4a378aa2)) (q (w 0x15c09b4a39800a 0x28f605c82be9477 0x124a51fc12f0565 0x27c43874a4186b6) (w 0x26824f8c38507a2 0x28dc3874a438246 0x25462038950948b 0x291e2cd84090b41))))) (q (q (q (q (w 0x12cc38285c1137d 0x111c38685e90e16 0x292e2d685f49493 0x1c04273830912a2) (w 0x18245224a4d888e 0x139c2cc896b0b8e 0x29344f884470e02 0x28e43e9496b9492)) (q (w 0x25ac1f083f30176 0x17041888a4d060e 0x12cc25a87050e06 0x158c51747d38e16) (w 0x27c6466860692d7 0x181a522c5630c0d 0x16dc3034a49902e 0x293e1858396949b))) (q (q (w 0x29464668a2f0e19 0x278a529c0db12ed 0x11444bc4a558b56 0xc244278a4a94af) (w 0x2ec1f94a598e02 0x29761dd896894b7 0x15f252fc19f04e5 0x14fc49c4a6191d2)) (q (w 0x29960c5850894c7 0x9ba533c5570bed 0x16e43034a69854a 0x29b61dd839894d7) (w 0x124a537c06302b5 0x48c4ac4a71823a 0x5ac35086c114e7 0x12cc5244a7582e2)))) (q (q (q (w 0x1c342b185e91493 0x111e25a8703088e 0x111c53bc5a90be9 0x9b2223ca59094e) (w 0x57253cc5dd09fe 0x3b44584a7b81ba 0xc9c4584a7d81d6 0x2a062358a5494ff)) (q (w 0x17da541c701109d 0x18243878a858aa2 0x111e541844714b2 0x111c3898a8314ed) (w 0x296626e8588888f 0x1622541c3eb10cd 0x3242184a8789b6 0x16fc3034a898616))) (q (q (w 0x2a3625987049517 0x123a426c7011099 0x15845034a8f824a 0x2a462f28606940f) (w 0x10b2549c2210b19 0x2a5e2288a9581a2 0x17d43608415029d 0x10a20a7c11d0246)) (q (w 0x36c1c98867089e 0x124c0ac815b01ae 0x2a662f2895c889f 0x2a5c3504a9b8aba) (w 0x2a760648158952f 0x1c2a54fc55d0c0d 0xa40074aa193be 0x202e110880a9547)))))))) (q (q (q (q (q (q (q (w 0x20ae38582931055 0x113a552c5a30b11 0xfdc36f8709029e 0x17942d987010612) (w 0x12cc381870507ce 0x1c44389884d096a 0x28743604aa7888e 0x2aa60b781650cfe)) (q (w 0x2ab62288aab8d42 0x2aa4557ca950d41 0x1c0c2d983e7155a 0x111c3888a8d096a) (w 0x274e1f389d2955b 0x2a9e3898aad154d 0x181a556c4dd0a51 0xc445504ab18bc6))) (q (q (w 0x9dc16b4aa18616 0x1c4c2d98a9e9567 0x2ade2f38606956b 0x2ae62b1835b072d) (w 0x1c4a55dc4db1541 0x2a7c387495d92ba 0x2afe1f38588957b 0x2b062d7854d0be1)) (q (w 0x2b02561c0d102b9 0x1c041848aa7109a 0x2a9e2de8606909b 0x1c342b184b30e0a) (w 0x111c38885e5109a 0x193c18b484d8e06 0x2acc2ef4ac18c3e 0x2b1e2dd8606958b)))) (q (q (q (w 0x17d2426c4b51099 0x4744d04ac98b5e 0x2b362a4857a9597 0x1b02567ca450e19) (w 0x213424a84a9142e 0x111c38883e70bca 0x2b462d185f08953 0x2b442c48abb0735)) (q (w 0x19fc38780690aba 0xebc1e9838507a2 0x1c141f384a909b2 0x1794381884d0966) (w 0x111c38887130b66 0x28e605d8a388953 0x123a54bc165152d 0x1b04091844f093a))) (q (q (w 0x12cc38283e7152e 0x179438186df0e12 0x111c38887130b66 0x88415f444f8952) (w 0x12a62f2848a893b 0x10a254bc29712e5 0x152c2a884eb1542 0x1c4438985b30e02)) (q (w 0x17c2550c84d088e 0xf9c5504abb8b62 0x111c38884b30e0a 0x129c22383071576) (w 0x113c2218703109a 0x2a8624a85f4889f 0x1c3c568c3b70991 0x14d256ac70315a7))))) (q (q (q (q (w 0x2b3c3814ad786fa 0x2b6e24a85f695b3 0x1c4c272859113fd 0x27524ffc6470a9a) (w 0xf844ff853515b6 0x1c4456c854d0c8e 0x298c2cc49ff902e 0xc242d683ef1432)) (q (w 0x2b7624a8a8495b3 0x130a56cc70115b2 0x15f410d867f0772 0x1544261c5f70706) (w 0x195e32b83ec95bf 0x166426d89150be5 0x2b7c18485ad07de 0x1c042b1835b15b2))) (q (q (w 0xe0c48549158e22 0x2b7e27285910a46 0x2b7c570c9d50a69 0xf841f7830915b6) (w 0x2454386854d0c8e 0x2b544ff87110e02 0x29fc4ef49158e06 0x153444384e5038a)) (q (w 0x1c3a4ffc64707e2 0x6ec29b49cd939a 0x242a56ac54d14ff 0x2b542c88adf125a) (w 0x15343238adb139a 0x17b42f486fb0e1a 0x1c443818701122a 0x12c050861e922b)))) (q (q (q (w 0x24b61ad852d0926 0x1f34571c0190631 0x2b961db855d0732 0x2372573ca9b0e25) (w 0xe741d9804700e6 0x1434282830b072e 0x124c1f585850b96 0xc2426e870b029e)) (q (w 0x14fc2a885290a5a 0x16cc36f86ff0e12 0x149c275835b0bca 0x25720a7c7010b06) (w 0x15142fb45858bca 0x2ba62b1870d12bb 0x1254573870f0b0a 0x179452245858e06))) (q (q (w 0x1c1c2c284c495cf 0x1c341ad8aac8b0b 0x2452575c53f0a8a 0x2b8a2c2c7070b0a) (w 0x14a41cc839709ba 0x1c3c2a2870d06b6 0x1c4c56d853f1536 0x151456d49158bca)) (q (w 0x15742b1870f0e1a 0x12f4315864d122a 0x115c37f87090932 0x245638984530896) (w 0x11400c861f0c9d 0x1f341cc8ae507d6 0xedc2f2848b0922 0x12b425783089537)))))) (q (q (q (q (q (w 0x19fa577c5f715db 0xebc1dc857d0436 0x2baa579c4c715e3 0x2bbc3604aeb8bca) (w 0x124457ac7010246 0x1c342a28af295ef 0x15742b18af98e1e 0x1c4c38189151532)) (q (w 0x2bee1f0848a922b 0x191c27283e115c1 0x1c341ad8af695c3 0xedc2634af795c2) (w 0x24e649c859895fb 0xc241ad85ad07de 0x14fc2a685510e1a 0x1c3c3818af30e02))) (q (q (w 0x123257fc70315fa 0x56c4d783938726 0x1c0c38989ff15ea 0x1c3432383e10a9a) (w 0x123456f8ad4891b 0xdbc32886610302 0x153432383ef0612 0x17b42f486fb0e1a)) (q (w 0x1bfc384870115fe 0x1c4c229845711a2 0x14d2246c9150e22 0x153450889af943e) (w 0x1c2c38684e5143f 0x1c0c38085670ac6 0x181c2da8ae495ff 0x153438685e906b6)))) (q (q (q (w 0x2b6c572c44b08ae 0x1264315864d0e1e 0x115c22986ff0e12 0x16b41f784169603) (w 0x2b7656e8308882f 0x126c3608b01082e 0x1c4457f848d092a 0x234422d86a1122a)) (q (w 0x1c4c38387010b0a 0x1884332448d8e06 0x1c0c56987068b0b 0x151456749158886) (w 0x179438985b31603 0x2c1610d857c9607 0x253a578caf10981 0x4944cb494f881a))) (q (q (w 0x2c0c5784997823a 0x24e2578c4430e0e 0x17a41ad85ad080a 0x15342a8870d0612) (w 0x130a49cc7010a7e 0x24e44a783090886 0x2bc43888aff0e02 0x123448a87030e0e)) (q (w 0x1c342b1814e8987 0x253c55d414f8a8a 0x1c4c2c1814f15e3 0x24e4381414f8886) (w 0x2b7249cc71115fe 0x125c0a78939129e 0x245426184950932 0x1c0c3838701091a))))) (q (q (q (q (w 0xe5c3268ae2829f 0x115c25e862b0732 0xc7c28c8504891b 0x16cc5228af88987) (w 0x123248ac713156a 0x2bac49cc70d06b6 0x126437f87090a8a 0x2052522c44b092e)) (q (w 0x291456d4add80d2 0x2ad438789150e26 0x1c3c48a849515d2 0x27043504a45956a) (w 0xee433f816102ce 0x130c0a784c9075e 0x151457584eb0e16 0x160c25d838d0e02))) (q (q (w 0x2aea4e0c7130b66 0x5840a78aeb860a 0xe3426483b90cfe 0x25e44ce4af98976) (w 0xee433f899d8afa 0x2be435084c9075e 0x1c4c2d985831382 0x1514496870c9383)) (q (w 0x24b636f86ff0a7e 0x19fc0b0899d0d41 0x53c26483af0772 0xc34324892d15d6) (w 0xf9c21684290626 0x1bfc38489c10e0a 0x16cc2c184bb071a 0x125c24c84950e26)))) (q (q (q (w 0x1c3c48a849b0d82 0x12545748a45156a 0x53e55a870f122a 0x1c42186c31f0a09) (w 0x1c3a48ac14f15ee 0xc0c508492d95fa 0x270627284c2933b 0x29161a0833d0af1)) (q (w 0x2ad64968b0115e5 0x2ba62be83470af5 0x22c4193819f0a15 0x2844323836707e2) (w 0x1c0427289c10a6a 0x154c48a870a86cf 0x1c4c4968ab50b6a 0xe645718396922b))) (q (q (w 0x2b8e2c885f29383 0x245452284c30882 0x1c2c37c80e90aa6 0x110c55a85b50b72) (w 0x1a840a7871111a2 0x2456496871308b6 0x1c04272899d15c1 0xd9e2a68366933b)) (q (w 0x56248ac9150989 0x124a55ac47f0146 0x11c30f8ab50252 0x12341cb8399062a) (w 0x1c342b1835b0a5a 0x14fc54f870f0a8a 0x192425e844b0dbe 0x126437f870908ae))))))) (q (q (q (q (q (q (w 0x139429a4315892e 0xd4c1ad870d097b 0x1bfc384870b091a 0x123622584970932) (w 0x1c4c24a83150bed 0x19345724315922a 0x1bfc38484570c56 0x1c3c24684970932)) (q (w 0xd9c49c448d8e22 0x16e438586f9091a 0x112c18a86050b6a 0xe3437f870911a2) (w 0x12640a787110e26 0x169218ac915092e 0x1662120c5d10482 0x130c56c436787de))) (q (q (w 0x1c341ad852909b6 0x181a246c53f0a9a 0x53c388838d15fe 0xd9e2d683669273) (w 0x1232120c2410b95 0x16d438589150c0a 0x1c443898939102e 0x245424a85f7029e)) (q (w 0xedc18a84c8829f 0x9020a7c14f0e1e 0x18b4282866b0a1a 0xc5626d870b09c2) (w 0x27f2246c3810125 0xd04283466b8b46 0x67c4a449158a16 0x2a7e24084c09273)))) (q (q (q (w 0x139425e837d1421 0x2b662c985f2956b 0x12ec572c38d0971 0xd141a5883295d7) (w 0x6041aa863e95e7 0x18fe1db89b90f96 0x1c344dcc54d0bed 0xc2257bc14f0bd2)) (q (w 0x191c56a83ef15be 0xb0256fc5450e02 0x7160e28af9826a 0x273422b84530c7d) (w 0x1bfc38489ff0e16 0x1c342f686fb0e26 0x1c3c2f287110bd2 0xf841c9815a8c7f))) (q (q (w 0x153456f863f15ea 0x1c442f686fb0c8e 0x53c2f4870d0bca 0xe4e5758af7092a) (w 0x18fe0648957057d 0x28442f984410b26 0x1c042a28a4515e6 0x38c45849cd8606)) (q (w 0x30405e40e381ce 0xc8445888230266 0x116c35080e30882 0x1c3c1db84c10886) (w 0x12543898701139a 0xe3457585e50e22 0x12ec18184b1038a 0x1c3457b8393060a))))) (q (q (q (q (w 0x53c2f686fb0bd2 0x15345718a10817b 0x1c341c98303017a 0x53c2f285e90e22) (w 0x2aba05ec38d0e02 0x272a071c44308e6 0x28f2073c44308e6 0x1f8c385414f8176)) (q (w 0xe6c1ad83110e1a 0xcf433f80690732 0xc861d783d9068e 0x266a1c9c1bb0581) (w 0x1a8433f847381a2 0x284428c84e88983 0x2b3c33fc5451066 0x1c4c2d9870107ae))) (q (q (w 0x17941c6844f0606 0x2af438880bd0e0e 0x1c442f287130b66 0x272e116826c889f) (w 0x13e413b88ef0316 0x143c37e87c905ae 0x153449185f291df 0x1c3a491c2df04ee)) (q (w 0x1464419482b9056 0x159c2b1870b0e1a 0x1c2c18989b0939b 0x267443385350a1a) (w 0xfa41a985451066 0x123c248870d07c6 0x12ac360812312f6 0xe3436f8709092a)))) (q (q (q (w 0x273425987050662 0x14a2189c44707ae 0xc4429f835b062a 0x39c2bc870d07c6) (w 0xcfc1a58af301c6 0x1c4c18984d90886 0x12cc40b87050b06 0x113c22383d7139a)) (q (w 0x1c2a071c0bd0e0e 0x2ad428684db13f6 0x151441984d91422 0x38c2f4870d15e6) (w 0xe3438083d7139a 0x113c22383030e26 0x2f438384b30e0a 0xc4e190844681c7))) (q (q (w 0x157405e8a490e0d 0xc4a18ac0e30e1e 0xc4407343138aba 0xcfc1a587e30e16) (w 0xc4c26c40e7888e 0x166c11883f28627 0x2ad427285ef0b32 0x46c05480c68643)) (q (w 0x114441540a98232 0x1574477482b8d42 0x44c51482be91df 0xc002802f026e) (w 0xc1401d8351065e 0x1bf4477882b133b 0x1c2c188851f099a 0x1c041c683050642)))))) (q (q (q (q (q (w 0x1c3407383130956 0x17a438985ed0df6 0x205c071870f062a 0x113c22384b30e0a) (w 0x143c49180bd0e0e 0x39c18983210e16 0x17b42f486fb0e1a 0x205c071870f062a)) (q (w 0xe3438084b30e0a 0x113c22383050e26 0x2aaa071c0bd0e0e 0x1c4c53a86fd14ae) (w 0x113c22383d701c6 0x1c1c25988170e0a 0xe62073cabd017a 0x12cc40b431386b6))) (q (q (w 0x39e05e870701ce 0x38c05e8aa90e0d 0x10b4243895881c7 0x34438984510c02) (w 0x2a3407380e30d42 0x26aa05ec0bd0e0e 0x39e38580e38b76 0x68218ac29905b9)) (q (w 0xc8628385050062 0x1322227c23904e9 0x4740ad44878886 0x23be2a385349057) (w 0xc22491c51d0611 0x14124d5c46508ba 0x146c18649b18a36 0x141419f89da861b)))) (q (q (q (w 0x11dc2378308939b 0x27fe14e82e293f7 0x1f4620683830fa1 0x151428b88010af1) (w 0x3ec0ae4a3d8886 0x158c56340fb811e 0x295e1fd86489493 0x29d616080b7046d)) (q (w 0x17945534aa9857a 0x2abe54887109557 0x110255ec22b04e9 0x177c13984090a02) (w 0x2b3e14d80e90bc2 0x38a56fc3e10881 0x137c55240e38bca 0x15e424a89b295c7))) (q (q (w 0x1c1c2a2895d0a2e 0x12544dc495d817a 0x1c3c1db84c715d7 0x15f24aec70712ba) (w 0x1c0450f4af5838e 0x17944ae80e6943f 0xc1c42640e78e22 0x12544f2495d860a)) (q (w 0x159c2ae889893cb 0x2bde2a585f69133 0x2bfe380884d109e 0x16242a684db1421) (w 0xc0c28d85db0b46 0x17941c6870115fe 0xf9c2de80bd01ce 0x94c4b24a118e22))))) (q (q (q (q (w 0x168c2ea858d0442 0x14ea129c18b0192 0x1254245883106a6 0x17942a682530be2) (w 0x143427c83e70b7a 0x265c36042538b7a 0x26e424a84ab091e 0x176c2d1858d0442)) (q (w 0x94c1f385bd0bca 0x13a42b383110862 0x16f41f38a110e16 0x94e05e80e70e22) (w 0x2a3229dc55d155d 0x1c42073c0e704a6 0x94e073870d15ce 0x124c08e82c113d1))) (q (q (w 0x14a429685870356 0xd6c2b185e50a7e 0x12542fb87110e1a 0x28b419a8a9a8b0f) (w 0xedc1ad85630f9a 0x1c2c28b870f0b0e 0x1bfc12985bd0b76 0x39c38687110dbe)) (q (w 0x293a19ac0bd0e0e 0x161e2bc8505075e 0xc3436fca670611 0x176c382870b0b5e) (w 0x125412985bd0b76 0x1c0407384eb0e22 0x161a4b2c335017a 0x176c2d783090aae)))) (q (q (q (w 0x1c14186892d0e02 0x13ac38882530b7a 0x1c341ad85630e02 0xcd405e870701ce) (w 0x2924385433592ca 0x1c3438885e5066a 0x16f454640e781ce 0x39e073871104a6)) (q (w 0x9ca129c3e51505 0x110c4af433589fe 0x110c28b8ad28b0f 0x259657584c4925b) (w 0x10dc496850509d6 0x1c1438087070886 0x39c05e87110b7a 0xcd62ec8334925b))) (q (q (w 0x1c442f288990c0d 0x28f43874997817a 0x14ee07380bd0a76 0x13ac4e684370a09) (w 0x1c0449689970a76 0x10de38380e7071a 0x1c2a29dc5bb13a5 0x38e388843701c6)) (q (w 0x11d435084431529 0x118c38283e70b7a 0x1c4407380bd01c6 0x39e2a68ae081c7) (w 0x1c2c2e084330e09 0x10d432340e781ce 0x1f8c272833f139a 0x6f453e44358e02))))))))) (q (q (q (q (q (q (q (q (w 0x191c1a08440837b 0x4bc0dd86fa886f 0x6f421b83e1091e 0x1bec4a68a7c837b) (w 0xf8408e812f086e 0x10de300848b0922 0x10dc1a981bd0a71 0x286407341bd8c02)) (q (w 0x18041a586470a9a 0x26ac2a585f281cf 0x10d438585c10e0a 0x16a41c6870101ce) (w 0x153457581bc81cf 0x39e2d480e70bb6 0x1c042a68ab513d5 0x1c1407386f8837b))) (q (q (w 0x6f438585c10b86 0x39e05e80e3071a 0x16020decafb0b31 0x280438344358436) (w 0x2f407185a91542 0x145c27381bc886f 0x18043808afd0e1e 0x16a42ed870d06b6)) (q (w 0x16a455080bd01c6 0x1c1c05e80e3086e 0x39452f40e781ce 0x191e11682be837b) (w 0x181c2f489f70e19 0x16a42ed889901ce 0x39e05e80e3086e 0x166a21bc5530be5)))) (q (q (q (w 0x136c496c59914b6 0x18b430d494d89ea 0x17044a649978302 0x257425987050622) (w 0x146c38588990a1a 0x111c23885a90bb6 0x2f605e80e301ce 0x10a2071c5a30bb9)) (q (w 0x1f442f840e787ce 0x253626e84f49133 0x68a4e6c4e90a69 0x8f427849d38a2e) (w 0xc2211ec5890b1e 0x191457149e98b5e 0x13cc387856d13c6 0x198426f823c8adb))) (q (q (w 0xbee17d86510cda 0xc82322c5491609 0xc22330c5e10536 0x178c4df466d9592) (w 0x10a400e8316937f 0x4bc0af4a11885a 0xc242a58aba9433 0x2bcc4a78478945b)) (q (w 0xd8c4774a3d8a8a 0x292618284b091df 0x13da527c2070c41 0x27320c7c515031e) (w 0xa6416f451586a6 0x296e1be8928939b 0x24b252fc21705c1 0xf144784a7d8ba6))))) (q (q (q (q (w 0x2bcc4a7830891e3 0xc1c23c4a838a8a 0x145c3304a8d8606 0x2a5628d85da8cc3) (w 0x47409783930df5 0x2a6e1f385e5091e 0x2a6c2f285bd13e1 0x15b428a4a9b8e0a)) (q (w 0x179405e86070916 0x15142b785270e22 0x16f4262844311a2 0x1456382871107ce) (w 0x19ba2b6c2210b1d 0x122c11e83590ca2 0x1a84330870b09ba 0x23442248445089a))) (q (q (w 0x13ac26284430896 0xf9c54d85150e1a 0x1c0438885bd0bca 0x12dc38286ff0e12) (w 0x234211ec0bd0e06 0x1c0c25b84c513ee 0xd66383823d017a 0x16a42ef89d10c0d)) (q (w 0x17a4262844311a2 0x1c141ac870d119a 0x8f405e8703096e 0x15144fa45158e0e) (w 0x1be41108a028e13 0x9dc4e8829b0b36 0x278c2ef86a109ce 0x16a42628443089a)))) (q (q (q (w 0x14541ac89d70e02 0x12dc3828707047a 0x277211ec0bd0e06 0xc942844359833e) (w 0x10141fa44e7833e 0x2f425b87028a2b 0xd2c4ef48d18e0a 0x190450849d18a0a)) (q (w 0x16f417d49d790da 0x2a6e2d1858c85f7 0x2aea557caeb0479 0x17da564c3070aa2) (w 0x2b8624a8ad38aa6 0x15fc571c1cf0af1 0x179457089f095cf 0x1c4446885bd047a))) (q (q (w 0xc6c4d848d1955e 0x26c62d48aa08637 0x19430a4817902e 0x15444f585229543) (w 0x2b845284afb8612 0x12dc11e88d1102e 0x8f655780bd0e06 0x10b240bc2450b99)) (q (w 0x204c30348d187ce 0x2abe41182be94a3 0x16f457fc0d111a1 0x28b64278a2c9603) (w 0x1c0a581c5ef0bb5 0x2f611e80bd096a 0x17e211ec5ef1259 0x15444f44b058ba6)))))) (q (q (q (q (q (w 0x1c0428e85f70bea 0x154c10c857c960f 0x1c3c30986fd1613 0x10441844b0b8c1e) (w 0x15cc58383830be6 0x15ea2b9c701068e 0x15cc583c5530432 0x184c37e8b0b0ae7)) (q (w 0x183c387860b0e26 0x1f442ed4b0b8e0e 0x4944444b0d8be2 0x2c3e28b85049113) (w 0x15442f885d30af1 0x1a8457f87109623 0x17f42388475088e 0x2c2c25987050886))) (q (q (w 0x214437e4447817a 0x134c22387130c1a 0x111e05e8b0b0996 0x1bf40b881730981) (w 0x12d438186110983 0x183c38384b30e0a 0x184437e8851017a 0x73c2f94b0b817a)) (q (w 0xb8416f85d51627 0xa644d086f8962b 0x1b040918b150bc2 0x1c1458584cf0956) (w 0x183c37e87070966 0x1b0622380bd0c22 0x1c322b9c5731611 0xc443888a1f129a)))) (q (q (q (w 0x147438587d309d2 0x17fc2fe850d0a2e 0x12cc38284b50e06 0x15cc37e86130e0e) (w 0x1f4e05e86c10e1e 0x176c2d7894715cd 0x1bf430987070fa6 0x1c04360870f0ae6)) (q (w 0x1302223c447017a 0x1c1425a87030c1a 0x1c4c30587070966 0x1bf444d80bd088e) (w 0x1c4c304870f0c1a 0xb7205ec0bd088e 0xd2c292444783f2 0x15ce1e084c68983))) (q (q (w 0x2d601680b5001d 0x1c9a360c99f0d85 0x6fc16047018bd2 0x2536149872c8fa7) (w 0x14f250fc49b098d 0x8440fa4b0989ca 0x2c560d581f29617 0x1a8a58bc44d0991)) (q (w 0x8543404b19934e 0x2c7603b815a9637 0x187a58fc20105a9 0x186a590c1270256) (w 0x4b430e4b2383f6 0xddc2a14b258252 0x2c9e24d895e86ef 0x622449c3d51125))))) (q (q (q (q (w 0x16ec55b4b2983f6 0x157441987289657 0xd2c2b18727068a 0xd2c57188ca965b) (w 0x138c3404ae3868a 0x157c37c871d0102 0x12642e382fa965f 0x1c7c55d83e7092e)) (q (w 0x2cbc1d684b70a62 0x1c7430187230e32 0x1564393855b092a 0x1c9c3f185050e56) (w 0x1ca42ad85590e4a 0xcc4182844315c6 0x2cb41a2833f0696 0xa40f681a085f7))) (q (q (w 0xbec2ff8a0083db 0xbec25a872085f7 0x142217dcb2d0e3a 0x1564394857f03da) (w 0x2aee39385610e4a 0x2aec2bc837f0759 0x15643948a8d0a2e 0x12dc25a85610e4a)) (q (w 0x2b8e39385630e3a 0x16c596c20f03e5 0x22ba597c3a906da 0x2cbc1d68abb09fe) (w 0x1ca42b286f90b32 0x1c742b087250ab2 0x15f2457c7270ac6 0x7b60f68abb8aa6)))) (q (q (q (w 0x16c0f9857515e1 0x145c0f683ad06da 0x22bc27585050a16 0xc24206840f080a) (w 0x1ca4392871d15c6 0x15642b085630df2 0xbec38d87270aca 0x1be44c08b1a83db)) (q (w 0x12dc38e856b0246 0x28b42578a3d0d86 0x1c6c54182fb1592 0x242a2bac545129e) (w 0x145c2e984e915ae 0x1514541857d0aea 0x15d60f6871b1066 0x22be20784050b31))) (q (q (w 0x1c7438d83631505 0x1c524a7c7250ace 0x16744118a2d902a 0x28f638d840f080a) (w 0x151c2be81eb0a71 0x20c0428a3d0612 0x1be44a783ad00c6 0x1c942b385690e3a)) (q (w 0x15d40f682fb0e36 0x7a42b586f8929f 0x23bc2be88870e3a 0x142c45783090a8e) (w 0x1c6c2ba894f09ca 0x1a020f4c1ed05f6 0x12d40408721101a 0x1be42ff8363075a))))))) (q (q (q (q (q (q (w 0x15d62ae871d0abe 0x15d4184840d1371 0x7b438d82fb0886 0x7d20f4c1e90e52) (w 0x2b7438a41ed80fa 0xe141bd868110fa 0x157439481e907aa 0x242a2bac56b0df2)) (q (w 0x157439481e90fa2 0xbec2ba8309081e 0x70416045758e36 0x15d425a871c901b) (w 0x253e274853c8aeb 0x121a51ec4e5115d 0x2b2639083af0bfe 0x2b222bac1e90aea))) (q (q (w 0x7a42ac8729079a 0x15d439385630e3a 0x101620283f283d3 0x21ea2bac1a503ed) (w 0x39c395487b8a2e 0xc2c22180e69593 0x2b8e38f860503d2 0x2c9c36184af15f5)) (q (w 0x84c25a87170e42 0xf142a384e90afa 0x15a439486f911de 0xc1c38d87250ab6) (w 0xc2c25e8ac891df 0x18142a783230e3e 0x110c17d88ef06c6 0x2b8c39548ef83d2)))) (q (q (q (w 0x2a0c3944ac9896e 0x2b2451e87250ab6 0x23bc38d82fb0612 0x7d40e381f691df) (w 0x24ec25a8478947b 0x10343e88309070e 0x156439482fb0e36 0x1c9c2b087250646)) (q (w 0x2a3223cc1e911de 0x15843928323096a 0x2a360f488ef0e4e 0xc2420784790be9) (w 0x11e6546871b05f6 0x15fa546c3a103d1 0x15843928517041e 0x159437c8a8d08f2))) (q (q (w 0x23bc39385590e52 0x23be10a81f488f3 0x1a04546c3b90991 0x103c4854ac9842a) (w 0x1c9c38d8309081a 0x157439482fb0ac6 0x15f217dc4790e3a 0x1c9c2ae87290a8e)) (q (w 0x1be42ff8ac90ac6 0x242e2ae87290ad6 0x2b242bd84fd0a69 0x151c0f4890b06f6) (w 0x1ca42b586f905f6 0x1c9c2b387250aba 0x17fc23c871d0ac6 0x83c2be41e98886))))) (q (q (q (q (w 0x15ac37c84d105f7 0x157439481e90e42 0x1ca42a284790e3a 0x1c742b1855d0e4e) (w 0xdfc1b541e988f2 0xafa23cc53d0a6e 0x2ac0aa46f98462 0x73c2fb490b82a2)) (q (w 0xd5e1ab852c9593 0x2b8e16080b70579 0x2342578c3870a45 0xd6c24848d18b7a) (w 0x2c6e091815a95f7 0x792597c1af0a55 0x2a942ed4b318316 0x2cd628684f69667))) (q (q (w 0x9d259bc20f1181 0x2cc0074b398ada 0x2cf611985a09677 0x142a59fc19b04e5) (w 0x6bc3d04b418342 0x2d1606081149687 0x7fc3d183cf0d1d 0x2d0c39c4b478402)) (q (w 0x2d26193850a9687 0x2d2e29e81cb0a69 0xb5a191c3230a15 0x68c2274b4d90be) (w 0x2d461c384b0969f 0x288a5a9c5f50be6 0x7e40f04b558402 0x2d660c984f896af)))) (q (q (q (w 0x13da5adc21905b9 0x6bc1584b5d89ba 0x2d3c014844e96bf 0xa4015850a96c3) (w 0x2d960c581e696c7 0x1b3a5b3c2771005 0x62c0f04b6992a6 0x2db60c9879e96d7)) (q (w 0x24b25b7c5010345 0x162a509c5a91426 0x16a44c54b7189ba 0x2dce28e85789317) (w 0xdfe29b837f0a79 0x1cd45bac9810d05 0x1dc033868a96ef 0x2b463078ad096f3))) (q (q (w 0x33c5bdc07702b9 0x2db65b6872096fb 0x10b25bfc61105a9 0x4da5c0c0dd0b8a) (w 0x4843664b8382aa 0x1b625c3c735170b 0x1d2a5c4c7410242 0x187431a4b8b80ee)) (q (w 0x8443ac41b18362 0x14455146358d32 0x2b8c551c1f303e2 0x2e3e0d98b8d8582) (w 0xfd25c8c3e70b19 0x10442d84b93880e 0x2e5e2fb8b958be6 0x9d25ccc20f1545)))))) (q (q (q (q (q (w 0x131a5cdc19901ca 0xc940194b9d8772 0x2e8648a8328973f 0x1d325d1c4e50a15) (w 0x141a5d2c7530622 0x16a411b4ba789ca 0x15345ca89b89753 0x246e48d85b0972b)) (q (w 0x26325d5c553166d 0x6cc1604bad836e 0xee41e08788975f 0x1b7422d869c9763) (w 0x2ed64a3857e9767 0x1b125dbc3bb0735 0xe625dcc7390936 0x66413a486790ce))) (q (q (w 0x2ef60e084789777 0x14aa5dfc1c10a79 0x6740fa4bc189b6 0xf641844bc396c6) (w 0xb40fa43d987a6 0x9b45e2cb3b004e 0x213c2584bc784e6 0x2f262088aed0706)) (q (w 0x2f2e0e585f71062 0x23ea5e6c22d0579 0xd2c2904bcf836e 0x2f4e2ee85df17a3) (w 0x7c25e5cbcb03e1 0x44a5eac1cb039e 0x184c16b4bd78076 0x2f6e1c184b097b3)))) (q (q (q (w 0x2f262f98bc90bed 0x7c25eec5170af5 0x17b45474bdf89fe 0x2f863098606951f) (w 0x17ca5f1c61305a5 0xf9c2c74be58a8a 0x2fa63098a2297cf 0x13d25f5c3db0611)) (q (w 0x17642604bed8b76 0xd2c19f87e28983 0x2fbe2af8606867f 0x17da5f8c6090fc9) (w 0x72c25e4bf3956a 0x17825fac4e50a7a 0x2fde28d891504ca 0x17e25fcc0590271))) (q (q (w 0xa641364bfb95da 0x2ffe1a3852497fb 0x300622584510d61 0x300435e844d0f4d) (w 0x1e3c22d86ae9803 0x165405d82389807 0x3004601879a980b 0x300e24d8a8e9803)) (q (w 0x301e356844d0efd 0x30263d0844d0d6d 0x302e35d844d0f49 0xb72606c4ed0b41) (w 0x14c0f84c0f8416 0x304e14c8c0e9823 0x9cc13680b30471 0x305e0cd88c0982b))))) (q (q (q (q (w 0x271a608cc1103e9 0x6fc59d4c19853a 0xb7a60dc2bf0582 0x4840ad4c1d853a) (w 0x30865988508983f 0x187a611c1210565 0x2082612c64900da 0xbcc27548218aca)) (q (w 0x2d617880b489d7 0x296a5c9c0b91725 0x58c60e4a5b85de 0x30a61e48b72984f) (w 0x105a5ddc0ed1775 0x16e40c7441788be 0x39e2de80e6831f 0x2cba22fc60f15f9))) (q (q (w 0xba432b4b2f8bd6 0x5fe0bf81b08caf 0x19fa0d8c45d159d 0x182c264467f85fa) (w 0x30ae3068a60959f 0x2cca4bcc60d12f1 0x1407a4b338b7e 0x16c1b540f381e6)) (q (w 0x105a02dc5350a6e 0x159459740f5895a 0x2cbe3088b54882f 0x19fa52ec55d14b9) (w 0x16ec4df467f8606 0x2d563088802937f 0xb72616c5bd1561 0x1641b64c2f8546)))) (q (q (q (w 0x30ce0cc844e9863 0x1f8c27289ad0651 0x26b61c283de8fc7 0x211200fc01f0329) (w 0x6020cac00b001a 0xdec1b54c358cc6 0x8e400281a2986f 0x30ee01382729873)) (q (w 0x25f261ec0b90b41 0x14920cac195045e 0x24b24bec507122a 0x71c4434c3f92a2) (w 0x310e28b85dc9883 0x311634783bb0f01 0x2222623c3e70925 0x2e842854c49892a))) (q (q (w 0x1e94468878e9743 0x313657681529897 0x7c2627c0b1026d 0xd3c0204c51836e) (w 0x31560a2817498a7 0x9ba62bc0b1057d 0x16b45ed4c5981d2 0x6e409b4c5b8afa)) (q (w 0x167415f82bd029e 0x246c21b4c5d845a 0x72c15e4c5f8aa6 0x318e002813698c3) (w 0x1e2a632c19b12f9 0x163a633c6990776 0x18a431c4c6989ba 0xb0402c81368c53)))))))) (q (q (q (q (q (q (q (w 0x6cc554463995c6 0x31b60e08b8c98d7 0x187a637c5030759 0x13a429b4c71819a) (w 0x31d603e81f698e7 0x9ca63bc16705c1 0xb41374c79805e 0x131263dc22d1396)) (q (w 0x21f42754c7d9802 0x32060d981f098ff 0x320e0dd8bcd1729 0x12e2642c8db0579) (w 0x11444684c878882 0x322e25581369913 0x32362d7840d0bbd 0x30ea647c21702e9))) (q (q (w 0xd142f04c3b8052 0xc741d64345868e 0x324623a80f0863b 0x9ba649c19903ed) (w 0x8ac15d8c958162 0x32660e78b96992f 0x9b264dc0eb04dd 0x112c2624c9d8336)) (q (w 0x9a4583829e993f 0x10e421f85e10a12 0x145c1904b078a2e 0x328e14f85de9943) (w 0x1672213c42702b9 0x6cc571414f829e 0x15a42b287b2994b 0x16ec26e8a06994f)))) (q (q (q (w 0x32a626e8416940f 0x38a5b8c22916e1 0x19c0f240e38a1a 0x32b62d485dc9957) (w 0xad2657c35b0f01 0x179c46b4cb18bd6 0x32ce28e8a0e91af 0x25d265ac5d50be5)) (q (w 0x64c4834cb786b6 0x175421b4cb98b86 0x154c10c8b5b0af6 0x1c7c2df890e9977) (w 0x1cfa65ec7990d5e 0x1eda65fc5e70bc6 0x33c3574cc18b86 0x6bc3934cc381ba))) (q (q (w 0x182c2634cc58e2a 0x269e30589a6998f 0x1aea664c7390d4a 0x211a4d3c7a5134e) (w 0x241a665c6690936 0x48c3624ccd8b7e 0x1a940688736999f 0x1a8c068871e99a3)) (q (w 0x182c3034cc39986 0x33560338b1a99a7 0x11445804cd78d8a 0x1cb40c987b899b3) (w 0x33761e7857e99b7 0x337e005800d0271 0xe7237dc9870df5 0x3741304ce180ee))))) (q (q (q (q (w 0x78402388de99c7 0x4844f74ce583ca 0x33a60dd8bcc99cf 0x98a675c28105a5) (w 0x1e02676c0a1044e 0x1dc0f24cef80ee 0x2c6c3684cf18ad6 0x33d6033815c99e7)) (q (w 0x20ca499c3e71265 0xc6c1844cf791e2 0x16fc2e2879899f3 0xc441ad87b299f7) (w 0x1d5a67ec39b0732 0x1e1a3e4c9210f92 0x1f0a67fc56b0aca 0xb82680c6110c1a))) (q (q (w 0x34160b98d038422 0xaf4683c26503e1 0x342e2af88f69a13 0x1242686c22d0b39) (w 0x330c0ac4d0f8bda 0x1e542ac87969a23 0x17dc4dc85531a27 0x345e0cd8bd49a2b)) (q (w 0x34660e881cf012d 0x56a68dc6131435 0x347e0978d1d80ce 0x1dfa690c0631029) (w 0x179c4cb4d23896a 0xa3416382d2932f 0x169452786709a4b 0x17442e68453048a)))) (q (q (q (w 0x115c4d2424585a6 0x26962c18c148b4b 0x181a4eec19d13b9 0x5c0cb4d278aca) (w 0x188200bc1e103c6 0xaf20cbc28704fa 0x4cc4204d29837e 0x34b61a989749a57)) (q (w 0xc22697c133057d 0x18c400b4d31922a 0x9dc5aa40178c36 0x16cc27287989a67) (w 0x45269ac79b1026 0x7c27b4d3781ca 0x18c400fc50f136e 0x221a318c28d0c36))) (q (q (w 0x70c0f949b7836e 0x18c428782449a73 0x7ca122c2070402 0x2d8c5d046318106) (w 0x2dae0d58b6a9a77 0x181a69ec0851479 0x4ac30a4d3f916a 0x350623a85de8257)) (q (w 0x1c7c6a1cceb0d5d 0x168452383f29a8b 0x95e12b82b29a8f 0x2c52540ca81128d) (w 0x2c560ad82b500c6 0xb826a4c06303e9 0x26043464d4b82c6 0x353e61186ce9a9b)))))) (q (q (q (q (q (w 0xb746a582771979 0x1cdc38f87990452 0x35461058d4a997b 0x18526a9c18b0ced) (w 0x9441694d5581b2 0x27ec52a83089aaf 0x29564b783d507b6 0x181a6acc33711b9)) (q (w 0x330c3ed4d5b9036 0x357e32b848e9abb 0x154c2fb8ae915d9 0x26de2a689b69ac3) (w 0x15642ad87950f26 0x358e3b18d610f2e 0x35960fa83ab0a15 0x27d42fa838713f5))) (q (q (w 0x9dc42f85a90bbe 0x1d8c0fc8d6785ae 0x23826b4c74d0c26 0x1d8c6b048e18b46) (w 0x5943c78d691ad7 0x1e5c1048d669adb 0x1e3c34686131ada 0x1d343b1816502c2)) (q (w 0x3040e6814c9acf 0x13942d08d470172 0x15642ad87950f26 0x358e6b1820f0f2e) (w 0x35a62558d690f1d 0x7e42fa85a91699 0x1e5c6b4874d0c22 0x242c5514b4d841e)))) (q (q (q (w 0x1d8c0e581d102a2 0x27d46ad4d698bee 0x7ca6b6c74d0c22 0x17bc4188d6f9a42) (w 0x1e5c6b485ed1ada 0x359c6b18b4d1ad6 0x2dfc3cb4b4d8e6e 0x1b3c3a682c9041e)) (q (w 0x2dfe0fc8737169a 0x48416485ed1629 0x2dfc39b874d0d9e 0xa40d24b15969a) (w 0x330c3ed87368053 0xec04c41a5962a 0x95e12b8606962b 0xb5a5a6c60d0c0d))) (q (q (w 0xff42784b7f8c22 0x1a3422184e287fb 0x83c4dc8d129ac7 0x179c67d86069a27) (w 0x83c3cb4d678f32 0x344c6b386111ad3 0x1e4a689c74d0e3e 0x179c51f4d6d8ac2)) (q (w 0x359c38f4d718452 0x1c7c6b887989acf 0x35ac3cb4d718e6e 0x1cdc3a68d670c22) (w 0x69439b8d131a2a 0x34560e585f69a27 0x344c36782c91845 0x1e6411485e70e9a))))) (q (q (q (q (w 0x308e39b871f034a 0x35c453b86170e99 0x27ac4da84d88c2f 0x1e5c6b881650b52) (w 0x184c3c784750c22 0x1d3430b860d0f36 0x1cdc30b85fb1a9e 0x54a30bcc230442)) (q (w 0x2cf405b80ad03a2 0x17d42fb8593180a 0xb2436782351a27 0x1d3439b8c230c2e) (w 0x8a40d287988c2f 0x308e38f87370442 0x97a6a7c55313d5 0x330c1408d450bfa))) (q (q (w 0x244a6a2c6af0e3e 0x692489c79919f6 0x351416486cf1a26 0x1cdc61186170e9a) (w 0x1abc66182811226 0x1d3438f87370c2e 0x185e2f68a3e834b 0xada489c51d1769)) (q (w 0x35406c8615008e 0x4bc2f6815902b6 0x1d8413f861b008f 0x1d3438f86eb0f22) (w 0x5841ed8b14947f 0x814103868d0f2e 0x56c02380630c36 0x4bc37587910ec2)))) (q (q (q (w 0x184c51f82d703f2 0x1b3c57684ab0f1e 0x1d8c30b82c9058e 0x6946ae874d0e3e) (w 0xe72023c7371846 0x5c435741a5803a 0x81e13b828905be 0x11c39b8d511ab9)) (q (w 0x56c550886c8c2f 0x114c06a80d90946 0x2b3c0ac8cc708ae 0xa8c0b6868d0782) (w 0x1c7c37587910ec2 0x1e5c090879b0f1e 0x185c36785f70aa6 0x11c16e82e10e6e))) (q (q (w 0x182c24a8c7c8c2f 0x281251fc79b0f1e 0x1e5a502c4950aa6 0x5b43468a050ae6) (w 0x2a8667386ae940b 0x185e023820b0c2d 0x1dfc0978d051a99 0x11c39b8617096a)) (q (w 0x2c562b9868c8c2f 0x125451f8a0505c1 0x182c02386170416 0xb82502c79b0f1e) (w 0x82c5028a3f899e 0x1b3a30bc0470c2e 0xa746888121197a 0x1cdc10582dd14ee))))))) (q (q (q (q (q (q (w 0x3442502c0470c2e 0x84458a4bb59832 0x32ec3cb860f092a 0xa746ae4b158f1e) (w 0x185c39b8b1505ba 0x2a8258aca05008e 0x2c5425586cf1832 0x185c023871f0e6e)) (q (w 0x27dc3cc4047940a 0x17ac2f386178f2a 0x2a862b48606940b 0x15ac6914b158b86) (w 0xaca611c7051833 0x105a63ec22719da 0xe1c1844cbd8a7e 0x105a465c57d1196))) (q (q (w 0x330c1304ce789c2 0x34160c6825c99db 0x3412126c24d02b9 0x223c66e4d05850e) (w 0x49c0954d138f2e 0x4ae06a8d54824f 0x6b40c8818d1285 0x3516095815e9a47)) (q (w 0x250c30f8c35031d 0x8845af418f844e 0x30d64fb88850f2a 0x2c526a6cacd0f2d) (w 0x355638f878f0c26 0x35526aec07703cd 0x11c38287370bda 0xe7c2be4d558e9a)))) (q (q (q (w 0x15142728c410a6a 0x1e5c3ca877f1acf 0x1c142af85650ad6 0x2f8c3c74d6b808e) (w 0xad4098894297c7 0xb440eb82b10263 0x1cdc37587910ec2 0x6340c8878f0c26)) (q (w 0x35c602387050e3e 0x2f8a0ebc1d705a1 0x1e5a5f1c74d10be 0x14fc0fc820117ba) (w 0x1e540d7852b03c2 0x1e4c61a84db09ca 0x1e542a588868a57 0x1abc5af81ab13f6))) (q (q (w 0xa0412482b110e6 0x1c7c3b18d7104ee 0x1c143c98d6b0a56 0x23c261ac737008e) (w 0x24ec5868d718b5e 0x223c3bf8d738a8a 0x1d8c2af856b0f2e 0xff42c74d758f26)) (q (w 0x18b433884df0b16 0x9fc13c861b0c42 0xff40eb825c87fb 0x33ec1148b5f0562) (w 0x1bac3c88c350f32 0x11c382871f0e6e 0x28142e3878f0c26 0x1d3439b8d5517c6))))) (q (q (q (q (w 0x7ec036894283af 0xaa40f381e1002a 0x15a40c9867704c2 0x166c470850687fb) (w 0x146467b450789ca 0x15142fb84ad15da 0x15ac3cb87950efe 0x23863b1855f0aca)) (q (w 0x181a1bbc3770a59 0x1d841fe879311c2 0x1c1438f86eb0f22 0x1b3c3c78613008e) (w 0x1d3439b81d70592 0x17b442f881b0f36 0x2fa435743fd8e6e 0x176c10089fb11c3))) (q (q (w 0x13dc2a2850d0f2e 0x12bc49684db09da 0x16a44fa8a77095a 0x170c279878f0ec6) (w 0x123a502c1930ad2 0x28c2c684f10802 0x6b415680150c3a 0x18840f081e50ce2)) (q (w 0x98c13f82cf0312 0x28143cc8229120e 0x1d842e185690326 0x1b3c16386eb0f22) (w 0x1e52200c5c70592 0x24b426d84e5082e 0x27d453b853f095a 0x1e5220bc7930b52)))) (q (q (q (w 0x181c278c5651aea 0x184c200841719f6 0x17b416486cf0f1e 0x1cdc3a681d707fa) (w 0x75e02387050e3e 0x55c130827705b9 0xff60f081e703f2 0x10060c98569056a)) (q (w 0x7e4286850f1a99 0x5400e81e509f2 0x7e4566401d8ad2 0x143c00c879703ca) (w 0x60427b84fb0a1a 0x7413081970cc6 0x1e5420081ad031e 0x15a437587910ec2))) (q (q (w 0xff4658418f8326 0x7446f4197835e 0x97413181ad04fa 0x1e443b082b11a0a) (w 0x63a00ec1930dd6 0x65c3ca801d0452 0x762b4819318fa 0x4c20c7c9611231)) (q (w 0x1bac3c887611a46 0x250a098c18d0322 0x32f44fa4197802a 0x2544336425d89b6) (w 0x187213ec305060e 0x1e6a158c07100da 0x2ec11943fd99a6 0x13e644285990803)))))) (q (q (q (q (q (w 0x1e5c27dc60f0c0d 0x170c2b483fd1976 0x1e3c02387050e3e 0x15145cb467183ae) (w 0x15946b587970f2a 0x241e02387050abe 0x6a44a180490925 0x16842d183e10b9a)) (q (w 0x1e443b084e50b36 0x540f082210dd6 0x1c140f3871f04c2 0xff20d4c737008e) (w 0x206c3388793120e 0x97427c43fd8f1e 0x1cdc4fb85a90f2a 0x9761fe80470e0a))) (q (q (w 0x1c1433884f109f5 0xff465d8797008e 0x33ea0ebc78f03ae 0x17b438f81d704ba) (w 0x15142be41d78e6e 0x79c022819684bb 0x9743ca81af1962 0x7ec3cb868d07ba)) (q (w 0x9840fc820103fe 0x1e443b082d10cee 0x64c2b4860d0dd6 0x1a341ee825c87fb) (w 0x7e410081ff0f2e 0x1e5427dc2d109f3 0x13e40f046718c1a 0x7ec0cb44f98ad2)))) (q (q (q (w 0x7840f382610092 0x13e43ca81978a5a 0x1d8415485f70a7e 0x64c2b486eb0f22) (w 0xff416486cf0956 0x13ea1fec1930cee 0x14fc0cb44f98c1a 0x1e5c34683dd0afa)) (q (w 0xb440fc820103fe 0x1d8427c8795035e 0x35ac30686eb0f22 0xff43c982290f32) (w 0x1e6c40d874d10be 0x1c7c023870503ae 0x183428344f98e6e 0x138465e857c89f7))) (q (q (w 0x1e5c346862d07ba 0x7e410081ff1646 0x62c27d879505a2 0x8a4111879909f2) (w 0x183437587910442 0x1d3442f83fd0f26 0x1c140eb879b1036 0xb4639b871f008e)) (q (w 0x217c1688b5f0ce1 0x1c140eb879b0e9a 0x6a2168c737008e 0x152c18489150316) (w 0xaac306876309ca 0xff43c98d6b0552 0x1c143cd881b10be 0x17d42d685f7008e))))) (q (q (q (q (w 0x1d3416486cf0956 0x8a43cc82d103ae 0x65a0d4c7370e3e 0x65e37587910ec2) (w 0x63430d862d19cd 0x14fc0d48795032e 0xaa43cc8d6b0bee 0x1e4c37587910452)) (q (w 0x1e6c40d885f07fa 0xb1c38f80470e0a 0xb4416486cf0956 0x65e0eb874d0e6e) (w 0x6a627285ad1a61 0x137c0d4858b0f31 0x62c0c6861b0c5a 0x1d8c37587910cee))) (q (q (w 0x152c2d187950f26 0xff43ca85f70bea 0x1b3c0cb8d270956 0x183416882c9058e) (w 0x1c7c39b874d10be 0x1e6c0eb80470e0a 0x35ac3c941979036 0x6a602387050ad2)) (q (w 0xaae15a815704c1 0x151412e8a15128d 0xaae15581e685a3 0x62c0c985070f25) (w 0x263c3c943fd8f32 0x7638f8799003a 0xb463b1821905a1 0xff415581ab0039)))) (q (q (q (w 0x1c7c11482210f2a 0x4c40d782aa803b 0x278200ec71f003a 0x1e5c1688795035e) (w 0x8a43cc801d0c12 0xac40c4401d8e3e 0x1d840f381e103fa 0x18241fe86eb0f22)) (q (w 0x1e6438f82d10f2e 0x7f6676871e8263 0x7f2155c1711135 0x25d20fec2ab1036) (w 0x1d8424a894306be 0x63456986eb0f22 0x18243cb81fd0322 0xaa409887950c0e))) (q (q (w 0x88440d879b003a 0x1c7c11482270446 0x9dc5ab82e2803b 0x4c614486af02e2) (w 0xabc4a1807502bd 0x1e443b08131035a 0x92c12482870dd6 0x6a400e84b50efe)) (q (w 0x1c7c39b82290f32 0x1e6c0eb80470e0a 0x330c12f401d832e 0x18243cb82ab0e3e) (w 0x1c7c0d482070c0e 0x65c40d879b03ae 0x75803a 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(11,18278953995426495997129024461418594338),(14,74961296860340150956900403),(15,48851583308845705665837686090501570600),(20,126456052375695),(35,963872587053916246),(45,1062978719843991756),(58,74962366897599418727350358),(84,65289816507427531120648328),(90,116009685147786),(94,1425454),(113,136901546647657),(115,63227824889926),(121,117659959230615),(122,1094492921246490777),(125,3283880759480446754830),(147,14351864159359312551942),(149,14351864157160289263626),(167,1099011912291991699),(191,19949416053143155257720838),(192,194621209395299),(196,1819509228529057826),(199,1085497268072161446),(202,601696894284350887331099623488),(210,4058639521270137470983),(216,9187518998433074962585),(222,1040432681274515591),(226,129205166907531),(235,1008923976758902870),(244,119309226336310),(246,792729752825897095),(286,8966185097194175643860),(288,921066079319194145931423055956),(290,95792025226149522850915078417601660564084189651410978),(294,31339772698638),(297,284756435243643170799032221702),(299,316949526353109541197032144919),(302,132506923434160),(318,1121529913046376642),(344,14942159963120948363279),(381,132506990543023),(390,1121523315976626377),(393,495454788252196878),(394,136902151168176),(395,12027736546106405347334),(396,12027736550504451858438),(397,1121523315976560841),(398,7674777890850203615367),(400,1044962122311057582),(401,1040455773166624934),(404,963883583378350214),(405,1035941177416278150),(406,569515289851756770775348134022),(407,1035945575865442438),(410,75264229494205337832972438),(415,1094503917571219657),(418,136903225057464),(427,36876296268389994860224554),(428,1040455772629557383),(432,12175328513094859710474),(435,133605831139541),(437,113263389532298),(438,128656552321162),(443,901257224969821213615649800234),(447,129207784546474),(452,8154384215269987958920),(457,15772115098),(492,1013426478418247825),(502,12470512451469814947858),(505,117661972979858),(506,133055135768722),(512,116010960470195),(514,119311374639250),(523,616567589703574550392177385519),(531,65426780905486),(538,1085497268139327633),(539,1999089),(547,12953518129),(551,8929061901822569136274),(559,62128917282895),(563,977399330331181209),(566,1013429226861772953),(569,47834057613329),(572,1058470171071824010),(579,119305602342992),(582,62871706699349633019265160),(590,12550619187),(596,63228093284426),(606,1094504467595583690),(608,131957033476281),(609,1085494518957662409),(625,62128917250065),(627,1044962121035997319),(628,16242229475),(629,16242262243),(630,15705358563),(632,9187442380057355141167),(650,133055471313042),(657,9150670557827942711496),(661,2776773567237033346903467853348286278245146662),(669,517970587902730319),(673,200118633341004),(694,6604483882421463040082),(697,576522881220706321),(698,8486322025257252274310),(706,1643868843061608482),(707,119303521927233),(722,576527279267110985),(723,74957828291419568188227608),(778,14351864145614343323654),(779,1121513962610704470),(780,14499438098204019736582),(781,1747451634491129890),(782,14942159955973048975366),(783,15089733908562725388294),(784,1842027226665910306),(787,1769969632627982370),(788,1427696060947824674),(789,14499591248083033849922),(791,102816082608267),(792,932341891634380939),(794,8929021365024385925136),(796,111612980969628),(797,3350845),(798,136355885244595),(799,12550815895),(800,3187015),(801,14647165200672710262850),(802,132506923434129),(803,133603213631642),(804,15052993570294320398402),(805,3318091),(808,14942313105852063088706),(811,282280555275775397087943393298),(813,124804368777350),(814,1035908187906162790),(815,1089951383434608754),(816,75264524642109967362801817),(819,1080944184179867760),(820,702641815480746012),(821,1103448436743397464),(822,1121517267186155714),(825,1053922586415644778),(826,657604719695413264),(827,544971292731129894),(831,8929309628392195866825),(836,1090000867430719627),(864,6715317474747401044022),(879,120960507773122),(892,133603213394067),(893,56221470655545737980010554),(896,128655075270710),(900,136905507086571),(995,8264925050529462878257),(996,8855301942176215605295),(997,508950743660183622),(998,508960089509019718),(999,126457662546031),(1000,121510599205058),(1001,102816082509963),(1002,131956831797359),(1003,495422350444281873),(1004,576496490189807633),(1005,483350),(1006,136351925075990),(1007,9150666047626010296409),(1008,12550815771),(1009,73450914556265487358607560),(1010,70376663924795),(1011,102816283967515),(1012,576527830432489575),(1013,576527830633816167),(1014,4464621029226963206169),(1015,6161744005855139651682),(1016,453139857111976738960368787554),(1017,129758144315587),(1018,15839617219),(1019,954878033860771985),(1020,1058448728514674830),(1021,4058747597217511890986),(1022,12550619179),(1023,828762948495417479),(1024,114907555831896),(1025,576522879072927791),(1026,1080949679992873053),(1027,5838954551),(1028,38690090871222505516490808),(1029,101167351095319),(1030,129205167055002),(1031,126458199482487),(1032,131956831281259),(1033,136354878636151),(1034,483342),(1035,38690090871215906030551093),(1036,136351656632407),(1037,136353804632183),(1038,126456051998839),(1039,136354878374007),(1040,481917598943272974),(1041,8965991420966902775942),(1042,4169459592354651783206),(1043,109962371203209),(1044,968384434159337639),(1045,1269774),(1046,1062978716085379211),(1047,3691192334),(1048,1999019),(1049,132506923630800),(1050,1044962122311065775),(1051,559606930624056423382736355374),(1052,1121523864993988761),(1053,136905506832562),(1054,132506923581642),(1055,1121530463808848073),(1056,963850593868234838),(1057,1008911882130563130),(1058,864771402066083904),(1059,1008886590141939808),(1060,837749804301860922),(1061,247613398103517356856889901090),(1062,8301953677456122576942),(1063,123709890822338),(1064,14765531296),(1065,1040432131049119914),(1066,1117005969500332110),(1067,963870386218524806),(1068,963875885588340800),(1069,819735405792378934),(1070,12953444512),(1071,9150548936445525671993),(1072,1040432131183337622),(1073,9150593984536427307062),(1074,9150593972441799458873),(1075,18278913391001066450715762082715910150),(1076,1117015867252465760),(1077,1121496924475826326),(1078,14315123807345938333762),(1079,1117010367815278650),(1080,7158178975446732234886),(1081,136905506881720),(1082,12550815921),(1083,106115422945458),(1084,12550815883),(1085,1121528813870252237),(1086,1062978718233223343),(1087,1117025761380720704),(1088,1116998272918937664),(1089,1089988770453708864),(1090,136905506963634),(1091,1094504467595583658),(1092,517964540521439261),(1093,136905507012824),(1094,136352327802993),(1095,9187528005075795230806),(1096,136355549806721),(1097,132504909906065),(1098,136354475802753),(1099,1117015865105063990),(1100,1099008066014814402),(1101,16174817440),(1102,15704998011),(1103,1044962120432017583),(1104,1040432130981970062),(1105,8486340029205837258813),(1106,8929061886975671803965),(1107,927847088032440384),(1108,15503745190),(1109,130303940485286),(1110,1085481871218172070),(1111,133605831155925),(1112,783706608773414958),(1113,14832328853),(1114,1035945575864721494),(1115,927821796849270862),(1116,8634085096041432768608),(1117,123155772080155),(1118,1117019166458519654),(1119,842269899086741643),(1120,1117025214578606256),(1121,131957099716711),(1122,133055269232743),(1123,1035913683047768091),(1124,842274297670213779),(1125,72845935070059668730036400),(1126,131957100232815),(1127,481941790816600143),(1128,63227824889878),(1129,1053965469784858720),(1130,38690090871222504845148185),(1131,517946946456313882),(1132,36876591452328370553446455),(1133,6604483882421530288226),(1134,2028448957264014187361744988487686),(1135,247607957051741242705001398278),(1136,64683139596477515767930928),(1137,119306676412550),(1138,97315369525308),(1139,752166012715458582),(1140,97315369525304),(1141,1116976274834137143),(1142,9150422825756194070571),(1143,1085463728604979342),(1144,1085484072456282306),(1145,129207784136843),(1146,72846488503903778604712080),(1147,4058747597217511890958),(1148,576527277119430704),(1149,132506923581610),(1150,4353895502947090317359),(1151,9039454100151123853362),(1152,96216797241383),(1153,576496490391207965),(1154,1103505068840812700),(1156,1802357),(1157,990879889489027212),(1158,1116999922856960055),(1159,531455546046693401),(1160,545000429789265945),(1161,75264524615080672010715312),(1162,127008761258150),(1163,1933429),(1164,1085497268072218825),(1165,136355885498604),(1166,8596759265629327523896),(1167,1080959577744744497),(1168,1080943079768596527),(1169,9187564044324886380738),(1170,9150449786876590481433),(1171,38690090871222506590363704),(1172,995414828352340162),(1173,1121520016837673154),(1174,1099011914909532372),(1175,35667370430758769427669039),(1176,8633940980853356912704),(1177,36876591452328369815248951),(1178,833230805940977686),(1179,9187577558973267247304),(1180,8966158054153384018055),(1181,1121528814205984976),(1182,8486326530506415587462),(1183,684627416971264024),(1184,9039481123398356762680),(1186,1116998822675087512),(1187,1085491219483205826),(1188,1094477526070509718),(1189,4169459582458442948622),(1190,9150404751430072582169),(1191,1090000317876617386),(1192,133605831188693),(1193,576496490391142429),(1194,819750799357165583),(1195,1269782),(1196,5838684185),(1197,1094498968359362743),(1198,1013427025824710702),(1199,53332488683585),(1200,127007620407462),(1201,1099011915513651410),(1202,129201206992984),(1203,549504033309442113),(1204,495439944778072081),(1205,70376663900239),(1206,508960089509019662),(1207,1121528813870252208),(1208,535981688145764375),(1209,106115221397657),(1210,6174621755),(1211,247614305056154502556540813318),(1212,72845455022316502953500697),(1213,58830046748701),(1214,1117024664487215270),(1215,1085497816552898754),(1216,5301813265),(1217,3959660566),(1218,316949224417041257691416559641),(1219,576527830432210991),(1220,576527830633791591),(1221,1121529913046163639),(1222,15772434602),(1224,67075712827451),(1225,133604756594739),(1226,237590),(1227,304565289888218038842417283106),(1228,495449290626908177),(1229,5301780497),(1230,2587199538700616384697763089001288994284314769),(1231,70375254458397),(1232,5838921754),(1233,14362984545),(1234,837770698042949747),(1235,8929233021562958790748),(1236,121504625598552),(1237,1121515618656944322),(1238,8744765612167649624208),(1239,129758144512205),(1240,16712097885),(1241,114907555831900),(1242,9187577559523492823249),(1243,133606435250351),(1244,1925340),(1245,132506990280809),(1246,576527829895536727),(1247,70376462573671),(1248,807170154837630486127003123784),(1249,837771247530205330),(1250,1121530462130856089),(1251,123708011643033),(1252,1035929081647349934),(1253,1094477526137757862),(1254,136902151168160),(1255,67076383981627),(1256,9150666051479267909830),(1257,9187564044322335940742),(1258,111608618254418),(1259,160630226872088076541409606531543797923906),(1260,950360688727310483),(1261,70126220951341723301773506),(1262,1040455772629491847),(1263,9150666051479267770566),(1264,67074236309546),(1265,1121530463808970968),(1266,121506437742674),(1267,123709622329528),(1268,1121531011081502914),(1269,136905507045596),(1270,67074169126954),(1271,3691200537),(1272,8855491093359492022390),(1273,8855473078960982540406),(1274,16712098028),(1275,16712098027),(1276,126455515504777),(1277,1121515617918664857),(1278,544999334170386520),(1279,1121502421899804825),(1280,119305602343004),(1281,531472588544073778),(1283,4243233079294843084879),(1284,549489737040617501),(1285,50582501416989),(1286,1999083),(1287,1099008066551611586),(1288,807172572689278726433099333704),(1289,9187573053174348259542),(1291,67076383981597),(1292,3959603214),(1293,121504625598544),(1294,5301837841),(1295,70375254392861),(1296,896276804355612686),(1297,576496490122706969),(1298,101167352135815),(1299,1121530462130938039),(1300,116560246309013),(1301,53332220182593),(1302,102266795638798),(1303,70376663924843),(1304,576527829895405623),(1305,549497984585973839),(1306,1085489020191482032),(1307,9150670554527931408584),(1308,1035943925054292115),(1309,94018714427538),(1310,11745411214),(1311,123709890764976),(1312,549497983914860570),(1313,5838921757),(1314,132506990485703),(1315,133605831123122),(1316,1008927826257715356),(1317,16309256405),(1318,576527830633791575),(1319,123616834470152191827386402),(1320,9150621006130567921774),(1321,247614305056154502556540919818),(1322,616567590700032047328494035089),(1323,123314123368387317909225538),(1324,36876591452328371157786706),(1325,121510599155912),(1326,62127709175825),(1327,12953321617),(1328,8892393607397863071800),(1329,8744779075131332714570),(1330,127558852591655),(1331,1802445),(1332,9150449852305653301398),(1333,576527830633791543),(1334,4169459600053044912142),(1335,1171482),(1336,85220339105866),(1337,5838708761),(1338,1089973926376136874),(1339,16712098012),(1340,75264635322574957228515506),(1341,5838921742),(1342,75264598438093461523185876),(1343,129758144512187),(1344,75264598474125007858049218),(1345,1085496717376848066),(1346,16175038669),(1347,8375371313497647243346),(1348,896299346894184530),(1349,576527830231138359),(1350,576514084523597841),(1351,50583038287901),(1352,70376663965806),(1353,6604483882421530288210),(1354,1121530463137759433),(1355,106115154288793),(1356,70376865292398),(1357,9039454100151123722290),(1358,1237018),(1359,4722920478956031967307),(1360,576527830432407599),(1361,7158129430352400441490),(1362,9039454100151123853394),(1363,576527830231138391),(1364,133053457809578),(1365,70376462598231),(1366,36876480744838482845556810),(1367,8965991420965225054342),(1368,576525631207882859),(1369,101713416036400),(1370,73450951463264434129584322),(1371,576525631207882811),(1372,58829241442374),(1373,16174940336),(1374,842273746773524627),(1375,4501537042520553046103),(1376,2068998919981883390543564107759622),(1377,5838675982),(1378,9187577545772281372720),(1379,576527830231138407),(1380,1802417),(1381,10402586679),(1382,132506923630768),(1383,66526963761232),(1384,62128917250127),(1385,1974492),(1386,15772434619),(1387,1062978719844114637),(1388,133606502326451),(1389,1933405),(1390,5302083601),(1391,972895730300797011),(1392,1974365),(1393,12550750355),(1394,15034138703),(1395,16175136976),(1396,132506990485680),(1397,1925213),(1398,121509458231453),(1399,129755795439773),(1400,74962293182699961126068424),(1401,132506923507913),(1402,132506990543019),(1403,15772385485),(1404,102815746990219),(1405,549497984585949210),(1406,576522881220706383),(1407,531487983854608409),(1408,63227824889881),(1409,1121526614914212056),(1410,1121526065225498841),(1411,9187564043225575653527),(1412,1094503917571096746),(1413,869290946491195534),(1414,9187577556774378152130),(1415,1121528813870399686),(1416,9187564037178396377293),(1417,1999025),(1418,576527829425381423),(1419,576514084456497177),(1420,55011733179191314420039734),(1421,237582),(1422,5301985306),(1423,576522879072960559),(1424,15089733922307694616582),(1425,117269494144196338226946082),(1426,1823994135250690054),(1427,53332220059677),(1428,122105197422654854925770786),(1429,576523981604839483),(1430,132502896590990),(1431,508942495712141337),(1432,752161614132011022),(1433,616564265231199967617458257975),(1434,8596714223584733315110),(1435,1117025214578606255),(1436,453136230334535913870138818642),(1437,873796744135131270),(1438,8966135548799832473746),(1439,1040432681274695830),(1440,8523413684433464967302),(1441,8634085135073625366571),(1442,65288783381671362860073107),(1443,67707557569739948162424879),(1444,1040455773166289031),(1445,15772434634),(1446,549505682912428097),(1447,599232499111764944048062873734),(1448,1067476271821914268),(1449,134155452711068),(1450,62126769504303),(1452,35667370430758767548620847),(1453,16174817464),(1454,35667554925223303713710118),(1456,599232499111764944048062873743),(1457,127008760782983),(1458,752161614064861198),(1459,833236307391553583),(1460,64683287310041693892862000),(1461,770207352883642415),(1462,8486511180284925698087),(1463,1049448126262599814),(1464,302093037177474016524588507191),(1465,1121528814205796553),(1466,837748700830187546),(1467,927843787483856922),(1468,113259361722383),(1469,5301985302),(1470,43434400669721),(1471,62126769504304),(1472,48384350765111),(1473,66496823735047507567280266),(1474,927827290380263451),(1475,927843788289327131),(1476,1080966175620202523),(1477,927847080649941007),(1478,873801143859667114),(1479,106665178693807),(1480,4501537042520552955954),(1481,133055739748507),(1482,16644980971),(1483,16644980972),(1484,8892204438074390962322),(1485,824256600088977543),(1486,576514084792033297),(1487,69823103782471361639809159),(1488,8523413693231168536710),(1489,1094503917571063974),(1490,8486466149785069477952),(1491,1094503917638443174),(1492,1121531009604935826),(1493,136355616964783),(1494,15772434607),(1495,12550791322),(1496,1080977166776803345),(1497,9150287705671201398812),(1498,9187491976284212740122),(1499,4169459600052776476686),(1500,1008908581582118970),(1501,968374537145409671),(1502,8670987641421523443850),(1503,1058470170803527855),(1504,8375371309099063795754),(1505,1040455770549117063),(1506,7158142941701373878410),(1507,58639691477384140665700490),(1508,129756399468738),(1509,7711639849400507162790),(1510,133603213631658),(1511,132506923581615),(1512,131957033582809),(1513,1121530463741853880),(1514,15906234534),(1515,65289410570967669760229521),(1516,53330676482096),(1517,1008927826794651804),(1518,1121528814205984944),(1519,8597223194668955984042),(1520,549504033108009025),(1522,16376537323),(1523,4501537041969656291378),(1524,436884901674221593),(1525,8892285521561663324305),(1526,4243246590093725286470),(1527,576527830432489519),(1528,545000433682071611),(1529,8966180598543021621442),(1530,133606435250378),(1531,75264155684704996470218931),(1532,111612913737874),(1533,1099008064873840797),(1534,1121502422369714342),(1535,136355549880529),(1536,1117015867252736089),(1537,53331817357341),(1538,134704335896755),(1539,7896134288640320413774),(1540,8634085116382599127127),(1541,8929233021562488823895),(1542,1094503367748239538),(1543,12953518255),(1544,96768768655499),(1545,136902151168175),(1546,1089973376754573478),(1547,74962293209700666021634215),(1548,1013427571352322095),(1549,7158178969947227742342),(1550,136902150979737),(1551,3959660558),(1552,70126220825183748526301198),(1553,1013427575580385366),(1554,16617053857906804222925970537476907014),(1555,136902150955161),(1556,1121528814205788361),(1557,8892393607397393309752),(1558,576523981604872279),(1559,1116998822675218584),(1560,128656552321179),(1561,73146875099735434166681735),(1563,114912791191690),(1564,8929260061856313491623),(1565,101167351849095),(1566,1094498966211616915),(1567,1099011914909589718),(1568,1094504467595583665),(1569,1121530463808970936),(1570,8265069165717538734161),(1571,549502382296875034),(1572,995358745406431261),(1573,8929233055646141317142),(1574,7379571414133529280652),(1575,85772310077578),(1576,129204428857510),(1577,128103306305670),(1578,8265136729060617158800),(1579,102816283811987),(1580,968375087236792473),(1581,606664070385771539623132397724),(1582,1099011912292032668),(1583,16644980977),(1584,15906332850),(1585,85772309971079),(1586,9150666051479267631279),(1587,8929151952371149840465),(1588,36876591447820373215297586),(1589,133053457809583),(1590,1058452577610760367),(1591,69823841841416834479612046),(1592,123615100178949695544115210),(1593,1090000867968204970),(1594,788223404419457159),(1595,106114684526737),(1596,896317493198766215),(1597,1094477526137757831),(1599,8929287105995609694383),(1600,102816149790886),(1601,136355213959351),(1602,56523554509473008675872866),(1603,8265114238003938115734),(1604,544998782669103126),(1605,1013431422596300938),(1606,136904030462136),(1607,8265010637067546493080),(1608,75263934283242612441890950),(1609,824254950485901447),(1610,828762948696760467),(1611,842274297670353043),(1612,16644980913),(1613,968375087236792467),(1614,1040432681274720431),(1615,576527279267217495),(1616,9187564043226314096814),(1617,9187577545776577298584),(1618,12550791315),(1619,128658296397871),(1620,4243237584543737667631),(1621,495422350444249105),(1622,136905507012792),(1623,1008919573410086987),(1624,481918149437243418),(1625,75264635367615904593223874),(1626,136905037258937),(1627,58830046748731),(1628,4243215040154167599151),(1629,16712081601),(1631,128655343706227),(1632,1089997561647743031),(1633,117659959230487),(1634,8633913996085943459883),(1635,66526963794000),(1636,8264979098123574673466),(1637,8264843986837359870045),(1638,517946396499173414),(1639,102265050841115),(1640,963872585039691799),(1642,3154354193),(1643,837755296490577937),(1644,66528171712537),(1645,9150620988537844391975),(1646,1085495067438088337),(1647,13087752347),(1648,495439394686681135),(1649,531472588544073766),(1650,149740858133928029486236061870696503066630),(1652,133606434889911),(1653,576496490458308633),(1654,64684246648837509428469798),(1655,1008919572671488015),(1656,43433930907686),(1657,123155772080142),(1658,3154296849),(1660,75264155684702797849788610),(1661,133055269232695),(1662,70730646445173506249973774),(1663,128656685785135),(1664,136355549028417),(1665,106114617442449),(1667,6826119564422446178474),(1668,6899915550115562381482),(1669,4169428061659769200654),(1670,1099011913835569335),(1671,50582501416986),(1672,117659959230490),(1673,616558824733213519332892262486),(1674,1802411),(1675,130307631538351),(1676,1067467471634702478),(1677,121502545084481),(1678,3154329617),(1679,3959808017),(1680,1171515),(1681,2028404386284037923464322595741730),(1682,576527277119463477),(1683,576527830432440367),(1684,102816284008587),(1685,64684431138816591129526358),(1686,13623853115),(1687,102816283861139),(1689,101712409403439),(1690,9150643531281301692502),(1691,65288783485255803557019783),(1692,1058442681200525451),(1693,8523413693231168536719),(1694,113811198886023),(1695,69521130762116625404444758),(1696,1121530462734844057),(1697,64683139736089104216457271),(1698,117570471175457089848983562),(1699,1094498968627724434),(1700,96768768655375),(1701,106114684526745),(1703,136905507086556),(1704,106114617417881),(1705,752167662586880050),(1707,4722902446963457187863),(1708,16617155289764583561958757454873444358),(1709,9150548930944343949422),(1710,495439392874512422),(1711,20273039378030599676356903939780853778),(1712,132504171708573),(1713,8006850777482623983702),(1714,8523413689380864647334),(1715,1094507216374653135),(1716,963867638781313110),(1718,1035945569489346646),(1719,96768768688187),(1720,9187582063121241071810),(1721,75264524660127665414070466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec2f984db11fd 0x6ac0d787950a8a 0x18243cb8131856e 0x1e6c60c812f0c0e) (w 0x1d438287991036 0x75c0238737003a 0x143427b852a803b 0x350c2d484750bb6)) (q (w 0x12ac36740758e3e 0xad20c6c2c914ee 0x1e443b080751a46 0x634097871f0dd6) (w 0x1d6110888509b6 0x1d42e182550a55 0x32ca03ac18d0e3e 0x1d8c23a85db0aa6))) (q (q (w 0x18443cb8d110b52 0x634159812f00ea 0x4c203ac74d025e 0x181c3088797025e) (w 0x1e6467d871f0452 0x1c7c39b8c2300ea 0x740eb80470e0a 0x4bc5da40478e9a)) (q (w 0x75c39b801d008e 0x1e3a00ec7370bda 0xd6c687404797c2 0x4c60db853880eb) (w 0x71c0c8c1cf0a71 0x15fc2aa8922832f 0xf545f541a98afa 0xb520fec1a9035b)))) (q (q (q (w 0x3243ed42078c26 0x156c3c98b3f0447 0x2282113c01d0e6e 0x25a124c0630356) (w 0x30445e2424b80c2 0x9560cd8b3f04da 0x83c2be83a503e9 0x25d2143c19b0aa6)) (q (w 0x305c5e542ab892a 0x154c107857d15d2 0x2ada157c01d0ec6 0x2f1a168c7990b66) (w 0xabc3cb42e39822 0xff630988e8855f 0x2f2226fc2770f1e 0x13e62be84e195d2))) (q (q (w 0x17545fd89030d9d 0x83c2a9857b15d2 0x184c39b876304ee 0x141e54e826e89f7) (w 0x83c295c4e104b9 0x181a316c7630a8a 0x8bc1f94671918a 0x21cc457c599115e)) (q (w 0x26ea47fc5a90b36 0x13740c584f70aa6 0x23fc3cc88c5182a 0x9543c9856109da) (w 0x35a43ca8763003a 0xabc3cb84fb0c5a 0x3142157c74d0f1e 0x156c3c984fb8336))))) (q (q (q (q (w 0x1f9439b462d803a 0x23fe3c786131026 0x1e62316c4df0c5a 0x13ec31649078b66) (w 0x2102316c01d09be 0x164c13a8b9b01c2 0x25f427582a50be6 0x740cd8c111156)) (q (w 0x250e3098a509247 0x263e2ac87370bd6 0x1e544c784df1245 0x15bc3c7874d0c5a) (w 0x7a26fc705055e 0xa3431389970c66 0x1e445f082d70522 0x7412387370dd6))) (q (q (w 0x293a00fc5270c26 0x9140c086631a4a 0x204c00f89430bce 0x1cdc37587910f26) (w 0x1e6c00e8613048e 0x179c023401f8a4e 0x31942728d350f32 0x1e3c39b8227003e)) (q (w 0x7e2b7801d0e0a 0x181a023c98f0f1d 0x138a0c0c7950bd6 0x83434682d70b92) (w 0x1d8c12a81f90302 0x15643cd86130e6e 0x1e54023801d0f2a 0x1e3c3a684df003e)))) (q (q (q (w 0x7c200fc705055e 0x27dc274819b11d2 0x9dc2a681b70a6e 0x2f82023c01d0c26) (w 0x2f446564181844e 0x179c0c0422790e6 0x1cdc1138799118a 0x2bb20c0c7930ade)) (q (w 0x21cc6568a770696 0x6060238180848b 0x305226fcaed0961 0x11c0c0819b13ee) (w 0x341a023c01d0f1e 0x6062d488851062 0x604316cb2b0f31 0x156413b801d11d2))) (q (q (w 0x1e4c27687370c26 0xf0468d41818f2a 0x2e842fc80810d1a 0x13ac41a8b630baa) (w 0xff40fa88ab13ea 0x7413b81810336 0x13141de8a568303 0x89422186210992)) (q (w 0x144c2c585890bc2 0x13dc2d1850d0a22 0x1d8460a818b17a6 0x742b786eb0f22) (w 0x1cdc3c988c50f32 0x1e4c113879909ba 0x1cdc2f5856f0f1e 0x8346b142258ab2)))))) (q (q (q (q (q (w 0x66c12a8c1510e6 0x11c3ca8181044a 0x1d8c38282af003e 0x1d343c78613003a) (w 0x230413b83fc803f 0x310462f40478a8a 0x1514023852b0a8a 0x200c3cb40478ec6)) (q (w 0x184c13b80470303 0x164c4e440478f1e 0x7540e388fb086e 0x11c460801d003e) (w 0x317c00f85450e9a 0x1d8c5768b68808f 0xabe1ed8918844b 0x15143b18c410a55))) (q (q (w 0x15ac3bf43fd98be 0xff402344f78c0e 0x1e5c2af88fe808f 0xff600f874d008e) (w 0x15344be8b6b110d 0x1e5c100855f09ca 0x1e5c2af83fd05a2 0x1e3c3098737008e)) (q (w 0x11e3cd801f0e9a 0x1e3a168c5850a85 0x159439b85eb1286 0x1f5c34643fd8f2a) (w 0xb243678d610436 0x1e3c309876305aa 0x144639b81af0aca 0x144e28c83db0afd)))) (q (q (q (w 0x154c2a1cbc90af9 0x7fc34685130ec6 0xff43ca851103f2 0x6bc2b280168a23) (w 0x17e61a983ac8b0b 0x8042c2829105ad 0x184c2798b1f058e 0x74123879b0f2e)) (q (w 0x14443c886eb0e6e 0x1d34023879507fa 0x18b2023c01f0f1e 0x1e4c30987370e12) (w 0x10da1fec7930ad2 0x15a433885118b52 0xff43ca87370bd6 0x17da1fec6130f26))) (q (q (w 0x20cc1d785859436 0xff428b86130a8a 0x198e2a98bdc8c67 0x2fea338c2d503f2) (w 0x24ec52289db1ae2 0x105c27585050aa6 0x18cc33882c90d9e 0x1d8c1fe84f30a2e)) (q (w 0xff63c786130e6e 0x1e4c2a689f50c59 0x157c3c786130e6e 0x2aca319c3fd0f2e) (w 0x1782338c2010c26 0x89428d86711402 0x18cc2a685f7092a 0x8043c786130e6e))))) (q (q (q (q (w 0x1d3402383fd0f2e 0x9f44964225803e 0x18b4319c5a904fb 0x157c3b1879309da) (w 0x804103462d8f2e 0x62c5598c148ce3 0xb24367841703c2 0x6bc31684f30ce2)) (q (w 0x157c10082250f2a 0x7c02383fd0f2e 0x1e3c309801d0e6e 0xabc577401f8e9a) (w 0x146c23b85e0808f 0x125422f42258536 0xff603b8814855f 0x56c65882490f25))) (q (q (w 0x1e6400e8737137e 0x105e1588b288493 0x18b640a80631479 0x1e4a278c56909e1) (w 0x1e64316819b137e 0x19c639b801d0f2a 0x7d2384c8131a7d 0x1c14384819b041a)) (q (w 0x260403180770d1a 0x17b43bf801d102a 0x1d343cd860d0e6e 0x7c25a8737025e) (w 0x23fe58e87048e13 0x13a429b81ab13c1 0x228402a836a9247 0x17dc25381b70a72)))) (q (q (q (w 0x12d400e89f71246 0x2a52491c7370bda 0x27ac50784ed0996 0x9243b185a91426) (w 0x7c09789230f2a 0x1534124c7090e6e 0x16a43b1827c9247 0x66c47288aa84fb)) (q (w 0x2ab43cc48e5803a 0x23943c984ed04fa 0x1574491879506b6 0x92429f85530f2e) (w 0x17b425a877f0e9a 0x9263848737003e 0x12ac2fb854d0ce1 0x924164818d0d9e))) (q (q (w 0x1c2400f874d0e6e 0x213c265883e831b 0x251c17d42498be2 0x1e5c2a982490b5e) (w 0x1d343b1818d0c22 0x30520c6c709003e 0x23fa124c1e50316 0x12d4097877f031a)) (q (w 0x9ca00fc01f0e6e 0x42c0aa418d8192 0x230c3d9410b8126 0xa0c169427d9022) (w 0x1ef42b1878a85f7 0x16dc2de87c48ce3 0x204623f8b808e13 0x23e241fc023022d))))))) (q (q (q (q (q (q (w 0x1ff40f148c383fe 0x23960338a7a8ffb 0x6ac0efc18b03bd 0x47406482c104e6) (w 0x7fc47fc15b02ba 0x1c0cc82e29247 0x248e033892285c7 0x1caa4a1c1bf15f1)) (q (w 0x2684396498f9342 0x26fe13b88e8932f 0x1cb24f0c1c902a5 0xb02502c6dd1486) (w 0x8b42834a138396 0x285604281f48a0f 0x295e17282e90861 0x62c0ec81f50179))) (q (q (w 0x329a0ecc1f900c6 0xb5a556c8cd1942 0x1c9a102c27f040a 0x6cc0dd80bd0aca) (w 0x27864f082c095df 0x2be6262842102b1 0x197a314c6290595 0x17042de87b7037a)) (q (w 0x153e2a785389657 0x1caa5abc45f0e51 0x1b0a5afc5c50b7a 0x117c3dd4b699342) (w 0x2f160e08c74976b 0x1a02501c5c51405 0x2a6c2ef4bc7973a 0x48c57c4bcb8886)))) (q (q (q (w 0x62c02581e697a3 0x2fae04281f697c7 0x1c7260cca430da1 0x290c36c4c2394f6) (w 0x29ec033867a986b 0x218c2624c419486 0x1314225869a98eb 0x158c2ac878898fb)) (q (w 0x1c9428b87289963 0x1a2c1db86969967 0x71c1604bb19762 0xe6a669c2dd197b) (w 0x107e264815d083e 0x339e2b585690f09 0x1c8267bc9950db9 0x164c6214d059832))) (q (q (w 0x13ac55688cd194e 0x112c4684aad955a 0x34463ad87591a0f 0x346e06e828304bd) (w 0x1c92691c145057d 0x11ea692c5c50b82 0x177c2ee840d0696 0x34d610681f29a63)) (q (w 0x2b443944d3f8366 0x106425c4d438e3a 0x23ac4a686a29a9b 0x23ac49286a6929b) (w 0x24960dd88fa91d7 0x4cc0a28a77046d 0x19c5c886989aab 0x20c42d185a902ba))))) (q (q (q (q (w 0x1ef26b1c221017a 0x17a441881bb0b52 0x358e6b18d698bca 0x73c6b5c9b30129) (w 0x1ec0278495021a 0x4dc53b887313ea 0x2dc6aa823702f2 0x6ac57781e29aeb)) (q (w 0x1a044aa81ff1aef 0xb0405e8d6301ba 0x25dc2c64d6382c2 0x1c436986bf0db6) (w 0x5640ae8123025a 0x10742c6872a9af3 0x2f46b48d7901ba 0x12c41b785a90b46))) (q (q (w 0x20c42d781cb0bee 0x1a126bcc2210582 0x358c6bdc71711ca 0x358e05e81611aaa) (w 0x11246b18d751af1 0x200c3944d638886 0x16a443989e304ee 0x171442c8b5f1a4a)) (q (w 0x2f425b84431ac6 0x35544d086c09ac7 0x16a44964d75823a 0x35f64d485f69af3) (w 0x2d444fa4d7f8396 0x35fc1604b5194ee 0x1a3a6b1cd631aea 0x1c840b08d7591ca)))) (q (q (q (w 0x358c60cc7211832 0x345415e4d63817a 0x123a6c1cd231b03 0x56424a8d85883a) (w 0x4740e58d690bee 0x1ef26c3c2bf057a 0x181c6c4c5e50bd2 0x36364d087209b17)) (q (w 0xafc08e82bd1afe 0x362a6b1cd631b0e 0x35fe16081451372 0x157c6bf8d690c0d) (w 0x21c4d983ac9aff 0x1c176800b05de 0x30a42fb8aed092a 0x71432f40878aa6))) (q (q (w 0x1a3a4d9c5e51b12 0xb02491c74f1246 0x363e09a8d878372 0x19c34b4d919656) (w 0x2f43e48d7f11fe 0x20042bf4087810e 0x58414d80869003 0x23246c84087845a)) (q (w 0x36461168d7f8536 0xa6c05e80871245 0x360c6b18d9102c2 0x248e31c8538810f) (w 0x2aea6c8c1bb0a9a 0x27c26c9c3cf0436 0x36446c9822d1b12 0x27c66b1808702f2)))))) (q (q (q (q (q (w 0x1e9436d849b17a1 0x8b404389f10b7a 0x4dc15f49f19ac6 0x21c4f88d9590f2) (w 0x21e6b1829b1192 0x1c824f8c6131af5 0x27c60b089f11aea 0x2bb4542ca850611)) (q (w 0x17842d7851d1ac7 0x23c45884d758bbe 0x11dc23789fb15da 0x1d5c3a48d979aea) (w 0x366614d86130c1e 0x1d3c3088d970f45 0x27c414d8d990ece 0x183c6c9875693e3))) (q (q (w 0x364c3d14d978c26 0x5e46cb874f0c22 0x21e05e808713e2 0x1f6247bc56911ed) (w 0xa6c47f49f184ee 0x7fc6aa87fc9b2f 0x19c6cb84f100ce 0x2f40b0868d03fe)) (q (w 0x1b4095886c9b2f 0x124458d83f906e2 0x131c2628337091e 0x3666091849b02b2) (w 0x366e6c887950bd2 0x1bac3c887610e3e 0x12dc367878f0c26 0xdc40388c249b3b)))) (q (q (q (w 0x124458d83eb07f2 0x131c2628337091e 0xfae2f281230936 0x37e06f86190c49) (w 0x367411683eb0f31 0x1d8405e8d970d9e 0x1d3430986eb0f22 0x189625b80870f1e)) (q (w 0x1b3c15e8d691b31 0x1e443b0871f1b06 0x12dc05e878f0dd6 0x289443c8840984b) (w 0x1894612829b1192 0x21c3c7874d0c26 0x346c3dc4087896e 0x12f41cf8c2a8c4b))) (q (q (w 0x1a5c34a82830a8a 0x15943128cf50d36 0x189606e855f0ad2 0x33d434d8d070d31) (w 0x189606e86070c4a 0x514577caef0581 0x1ca439385450bee 0x1894303855f0aca)) (q (w 0x20641108895017a 0x3096472869a8c4b 0x35dc47d4d079a36 0x1ca42a285f30b26) (w 0x1cac39381ff09c6 0x341c340895510c6 0x12dc31285e50bd2 0x35ec40c8221017a))))) (q (q (q (q (w 0x18960438161017a 0x346c683ca430db9 0x6226b4c8190442 0x35de4018291051a) (w 0x12dc6b488630d81 0x290c38b4d69912a 0x35a46cbc6c71af7 0x23fa312c0870c4a)) (q (w 0x1efa4f8c1ff13e2 0x27c26b4c7c30a8a 0x151434a4d9d80ce 0x15946ce8d9f8d2e) (w 0x2e546c44da18abe 0x1c2405e8da10c0e 0x15143aa4da1972e 0x368e2af85650eae))) (q (q (w 0x131424a89090b19 0x1d6422583e70bca 0x5846d087090eb6 0x35dc32983c29213) (w 0x172c19c86510c56 0x128425185f50b46 0x128626284c9092a 0x1f12251c99f0dad)) (q (w 0x1ec437b86dd07d6 0x1bc41f5462b8ef6 0x1ef436b87ab0ede 0xccc26e89d68ca7) (w 0x1b6c1f380e70b1e 0x126424b86c90da6 0x194c26284c90936 0x18ac2258b951b12)))) (q (q (q (w 0x1c2411080bd071a 0x18941168909045a 0x189604388950442 0x128a329c3cf1855) (w 0x30d439444a38896 0x128c3d5c5450de3 0x2d02484c5650abe 0x12f46a383a7000a)) (q (w 0x1b021d3c4b709ca 0x112c4848c2b0506 0x157c37883cf140a 0xe9c6884909817a) (w 0x368c3a9875501ba 0x15a42b289090e2e 0x7640ae43a7817a 0xa0c40141d991f2))) (q (q (w 0x275c3d586d693af 0x206452186070bd2 0x1b623d5c44b0d82 0xa0c521865313ae) (w 0x281422587ab0d82 0xe9c6cb86c1817a 0x21c44a8d8302f2 0x36140ac43a78c4a)) (q (w 0x33a43df47ab898a 0x48c31587ab0bd2 0x18ae05e86dd0936 0x13140ac847f0859) (w 0x344622585b7140b 0x9dc4a0c9410be5 0x3444064826f1aef 0x1912688c44b0b6e)))))))) (q (q (q (q (q (q (q (w 0x31846884d85879e 0x18941d38d830c56 0x1e821d3c087112a 0x15143d146258bd2) (w 0x1a3a315c8d30abe 0x344605e81611b3a 0x1e826c1cd9111a5 0x360c30385e91b22)) (q (w 0x1d3c4348c191a22 0x225405e84b7074e 0x230c34643a7810e 0x36143cb4c198e9a) (w 0x36642f487951006 0x217c60c81610d9e 0x1bac3c887610e3e 0xe9c3c7879b0e9a))) (q (q (w 0x12dc05e8087112a 0x1d346ce868c9833 0x2f40438895074e 0x1e52688cc19096e) (w 0x157c2b287971b0a 0x48c54e4d97896e 0x368625b81610d9e 0x12c41c4806303cd)) (q (w 0x2f342d681ab038e 0x3174086818b0bee 0x3684137894918c2 0x365c1f58799045a) (w 0x306468881610d9e 0x1d843c886eb0f1e 0x2f40438895074e 0x72c53a4087896e)))) (q (q (q (w 0x1e1c2f1878a874f 0x306604384b894eb 0x33fc2af85450f11 0x2ec42634d118ad6) (w 0x36862f487869b2f 0x28026d1cb9d0d09 0x25ac3d04a01892a 0x16bc27081a89b4b)) (q (w 0x284c1608437038e 0x1e34461868a8353 0x15ac2af87889b4f 0x1a6c14186809b53) (w 0xb5416981ff1b57 0x7660ec82609b5b 0x36be3a5806b0d09 0xafc1168a13172d))) (q (q (w 0x1f0455887ba9b63 0x1e8a6dac7091b67 0x36643664db79006 0x1c743ae86e90f06) (w 0x2ac20a80c69b73 0x8dc2c9853c8157 0x36ee15e8ae30c72 0x2c6a510ca210881)) (q (w 0x10545144dbd80ee 0x370658d86c69b7f 0x1f643454dc39716 0xf7a6e3c74b1b8b) (w 0xf7e574857d0706 0x1b626e4c051026d 0x9340f24dcb8246 0x15ac126c1ff0fb2))))) (q (q (q (q (w 0x373e19584409b9b 0x1e046e8c8bb1639 0x1c746d3874a9ba7 0x17dc0a283929b4f) (w 0x1a2c1268cff1a22 0x2f45bc871d0e96 0x64c4b786929bab 0x6ac0f181e703f2)) (q (w 0xebc0ad811d0582 0x365c2b58dcd098e 0x2f45bc8bc7017a 0x34541604dd79b46) (w 0x34546aa8c609a2b 0x37546eb84950bee 0x35826aac08702f2 0x62c0c986931152))) (q (q (w 0x7ec314823b0cee 0xa0c16b82d303f2 0x373433e86910d36 0x368c09d82a7178e) (w 0x369c5bc80bd1b2e 0x28bc6cf423b817a 0x1a6c14185b91006 0x12542fb856b1b9a)) (q (w 0xa441468628978f 0x7fc3ec82d51b47 0x1a046ebc72d1bab 0x2f1e5e387230dc2) (w 0x56c6ecc4830731 0x15ac5e386850772 0x2de409d8da70476 0x2f1e05e82a702f2)))) (q (q (q (w 0x2f1a6d3c8c30f35 0x14e25e3c0871aaa 0xd6c3aa85450376 0xee4035839906a6) (w 0x183c3a586850eae 0x21c5e385ff0c26 0x1ac6e64bc7817a 0x6a26aac68f0f02)) (q (w 0x1e8c2a985f7028a 0x2f40438d550c22 0x5e4390874f0ece 0x230c3d34d55978e) (w 0x1c843478d55112a 0x2f1e05e8bc70e9e 0xb5457e813d02b5 0x2f7209ec20100ee))) (q (q (w 0x34446d487850436 0xe9c6304afd8ad2 0x1e2c2f28db89aab 0x10dc27e89369b73) (w 0xc144a883ef0882 0x16a42ed8b5114ee 0x5846dc8873020e 0x36ec2f94db988d2)) (q (w 0x17da6ddc54d0376 0x117c24a8ddb9aaa 0x11a4401827710e6 0x377e6e58b1c9bbb) (w 0x37862be83d50961 0x10dc2a9821b0b5e 0x37746e14de395a6 0x12e46dc8de31bbe)))))) (q (q (q (q (q (w 0x378c3ab4db982c2 0x5846dc86130c1e 0x36826dcc1611ba6 0x1d743c08d991b76) (w 0x58436687830dd2 0x1b726e9c8950e3a 0x4f64018283027a 0x4f46eecb1b0d85)) (q (w 0x10446f0413d80ee 0x378621b855315a6 0x37962dc896b0dad 0x17dc2f983d51209) (w 0x7e46f2854504ba 0x379636e828305ae 0x377c6f0c21b1bc1 0x22546e180bd027a))) (q (q (w 0x2c6c36e413d817a 0x37426f3c0771b87 0x5846dc8dd3027a 0x2f1e04380bd178e) (w 0x6c4061883f0345 0xa6c074827308d2 0x14046ba8520907f 0xfd422082ed1052)) (q (w 0x5e41168273107e 0x316423480e91072 0xa6c46480870972 0xfd42204829978e) (w 0x68c0d8883f8a02 0x9cc6df8117006a 0x3a441c822d0bbe 0x58460c8c5908d2)))) (q (q (q (w 0x2f1c14d88c91052 0x36e659882729053 0x23fe16b827711fd 0x37465bc89f10d15) (w 0x2d926e9c9f10d35 0x2d965e689490356 0x1e142fb8ab5172d 0x1d7c67f85691a22)) (q (w 0x37466e880bc9bd3 0x1a626f5c0e916c9 0x37ac47f81ff1532 0x2f45bc8dd10ad6) (w 0x20a444a8bc71ba6 0x2f40438c1916f2 0x318431e8a2091ff 0x125422185f70bea))) (q (q (w 0x1a141dc84c70992 0x23fc3a7874b114e 0x225405e808716f2 0x2f1c60c80e91052) (w 0x71c1c489048c7b 0x2f342fb85f300c6 0x3164630810d1bd6 0x37a41f5878b045a)) (q (w 0x1d7437487830d9a 0x4360b080bd0f02 0x79a47fcde70179 0xb0430f81ab0036) (w 0x192408e80a1025a 0x114c22b83b102b6 0x1afc2628cc702ba 0x1dc2b586c90da6))))) (q (q (q (q (w 0x187a510c0771636 0x4b42418649034a 0x5740ad85a50142 0x125c36486d30d7e) (w 0x1dc510849b0932 0x1dc47f8cf30ad6 0x2254043810d017a 0x5845e38c191052)) (q (w 0x17b43d540878c7a 0x29ec38a410d825e 0x120e4fb88cc834b 0x1a0a0d2c8150349) (w 0x255403380dd0fb6 0x69600f81a5017a 0x151449d463d810e 0x1b12414c3cf0d93))) (q (q (w 0x288638a88ff9486 0x434097849b16d1 0x1ce2510c6131442 0x2da63908a99900e) (w 0x584510c01f1442 0x2d6231ec0870c7a 0x347c3404b598622 0x76c0ad4bc7900e)) (q (w 0x1cbc40387169833 0x18f6043863d003e 0x16bc1cf87f311e1 0x310c2a287f39066) (w 0x1d0439e873f0a2e 0x37462af85690aca 0x374e0ae80c91b71 0x7fc033829b1ba2)))) (q (q (q (w 0x107c00f4de78d06 0x1cd403583b90ad6 0x2f4341863d1bce 0x11bc5a8441f810e) (w 0xfac3a18b5190e6 0x1cec39886e30536 0x2f420f81610d8a 0x1fca20fc63d010e)) (q (w 0x1a546cf8c430a2e 0x347c3f9c6970d26 0x157c2b485651bcf 0x16326f5c29b017a) (w 0x30540c581e10552 0xaa62d185bd07ce 0xb5453b85f50d32 0x16a46214ded8bda))) (q (q (w 0x17042de86930d32 0x12546f6891f0c0e 0x2f403385ed021a 0xbcc4964ded8536) (w 0x21cc2d4824508de 0x37ac6f688149bdf 0x107c31e8087003e 0x1b6441486d69bd7)) (q (w 0xb526f6c2c91146 0x15940978ded1832 0x306605e855f0ad2 0x29dc2fa82a90db5) (w 0x1b52154c5ed05aa 0x1b641e7896f137a 0x126c15481f90402 0xaa62f6810d092a))))))) (q (q (q (q (q (q (w 0x2f46f581611832 0x18f414d8087003e 0x26b45ee441f883e 0x26f65bc8dd2935b) (w 0x37ae3c28a550f15 0x21ca20fc41f0971 0x35c449d4487890e 0x18ac3d1879f1886)) (q (w 0x35c63b3855f0ad2 0x7fc6f6c0671ba5 0x1e8a6f8c29b0d1e 0x7e45a382011576) (w 0x58436882c905aa 0xa6c05e8d711be2 0x21c20f87390c7a 0x58460f86d09be3))) (q (q (w 0x1a3c0ff8dd29be7 0x1e042b580771be6 0x18f414d80bd1be2 0x107e043841f0e72) (w 0x1a0c0bc813b1ba9 0x37c639d86e3017a 0x37c40b08bb90989 0x21c00f87450896)) (q (w 0x76c40a4df1883e 0x37d66b38b969be7 0x1a4a6fbcd1f0d2d 0x347c6cf86951bea) (w 0x15942b4855f1bee 0x37de20f8df1017a 0x1f0c36c844b164d 0x35f62a28d7c9bf3)))) (q (q (q (w 0xb2436e86d70896 0x15942af8df905aa 0x37dc0b08df3017a 0x2f400f841f1be2) (w 0x22743034df7810e 0x293468f869a9bf3 0x293436e4dfb8bda 0x5842f6810d0936)) (q (w 0x2f46f88df71bf6 0x37c620f8087003e 0x2f46fbcd1f0d1d 0x254c3684dfd8e72) (w 0x21c39c8dfd02c2 0x7e45a3825c9bfb 0x157c46987a31bfa 0x1ce42f68607017a))) (q (q (w 0x107c0438df110d2 0x56c15681e2883f 0x1e2412e8786968f 0x107e20f84b89be3) (w 0x210c05e8d931bed 0x184c30887a3010e 0x4244e985e09bef 0xa6c137826d144a)) (q (w 0x107c6fb84b88213 0x37de68f8684883f 0x1b1c6fec49b0219 0x7c05e8df702c2) (w 0x21c20f872f0e9e 0x1d540d782b69bff 0x4bc6fb83cf0c8a 0x17ec043872f017a))))) (q (q (q (q (w 0x183c3ab81090442 0x37fc44a841f0e9e 0x3732084c4b90c7a 0xa6c6dc441f8c26) (w 0x15ac20f871501d2 0x18f625b873503fe 0x1a0c31e8dd50e89 0x12dc5bc86e30e76)) (q (w 0x18f630981790276 0x12dc6e6cb791029 0x9ca6ffc0bd1bef 0x79416b818b04ee) (w 0x2f46fb863c9c03 0x1e0231ec109010e 0x381639c8e0387fa 0x12dc04380bd0c7a))) (q (q (w 0x36f4362463d8212 0x15ac57e4e078e6a 0xde46ac4afd896e 0x131c26283ff013a) (w 0x126c0a081430fb6 0x1e0c5c286cd0592 0x1dc036875d0dd2 0x205430984b700e2)) (q (w 0x1b0c2dc86dc813b 0x9dc1108c588283 0x2f404e8e0686f3 0x58408484b7010e) (w 0x21c05e8e050c7a 0x20521ffc109096e 0x12dc1ff872f1716 0x21e04380bd0212)))) (q (q (q (w 0x2684084c11d0725 0x2554033868d0d2a 0x17821ffc0bd0aca 0xffc0ad463d8a2e) (w 0x2f453d84f0970b 0xffc5c2811d15de 0x2bbe43c865a87ff 0x2e161168c7b1a8e)) (q (w 0x23340e281bd0ccd 0x19726acc8c90faa 0x1fca702c7b3038a 0x15941ff829b1b3a) (w 0x184c05e855f0ad2 0x1fce0d381e087ff 0x7fc3fec11d0ff9 0x1a62704c06702b6))) (q (q (w 0x2f82705c5e51bde 0x382434686810b8a 0x27dc34c4e0d817a 0x38342f485e50d2a) (w 0x81a704c0bd1c12 0x184c6ce4e0d83fe 0x17d41108a9a9c1f 0x1eac064849504de)) (q (w 0x2f2a708c3e702b2 0x55c15f88d10442 0x55e1f38e11023a 0x2e147058d7f0c0d) (w 0x383c346829b1192 0x184c05e83ff1c12 0x1ca46be872687ff 0x157c3098a7b10c6)))))) (q (q (q (q (q (w 0x1c7a5c2c0670aca 0x2e163098b851b4e 0x131424a8d9f0bed 0x2f2e346869b0896) (w 0x15942af8613170a 0x35f670780bc970b 0x2f41ff8e0f1709 0x2f42af85651796)) (q (w 0x9325c2c3ff0c26 0x375a126c0670c26 0x184c12687230dc2 0x367a126c13b054e) (w 0x181c4a085e913ae 0x1a0434d844b0506 0x184c40d824d0d1a 0x2f2e05e8e0f049b))) (q (q (w 0x179434a8ce90d31 0x1a6c2db86070bd2 0x2e141268bcb0d1a 0x93630980bd07fe) (w 0x1a2c4f88b791845 0x2f4126877f16f2 0x23946ee424d8c26 0xffe12680bd00ce)) (q (w 0x2f41ff8c410d01 0x335436743ff849a 0x2f41ff88e58d1a 0x184c55543ff849a) (w 0x21cc2028d0c93e3 0xfac34c8b858b52 0x19f4343829b1192 0x19ec24d8c7d0d22)))) (q (q (q (w 0x184c05e8d7d0d1a 0x2ab2126c24d07fe 0x2b2c15f82c10376 0x15a42af85e11966) (w 0x13142218ab3017a 0xffe05e81db0c26 0x2ab617982ed0a09 0x2f2e24a8a771bb5)) (q (w 0x1ca439288290e4d 0x15942b4855f14f6 0xffe05e8bcb07fe 0x2aa2414c6131005) (w 0x308e4fb8bcb8376 0x24ea5b3cb671bdd 0x3392620c3cf1a32 0x8044d08263014a))) (q (q (w 0x296414827f04f2 0x56a414c48502b1 0x86c12547fd8ffa 0x284c2be424b879e) (w 0x339661187bc98fb 0x20a42624d7d96ce 0x17a42f28d7c9053 0x35f605e861317c2)) (q (w 0x1eea6cfc3ff17c1 0x33944fa85530a9a 0x35f46cf85e90bca 0x2d9c05e43ff87fe) (w 0x1ca41ff8b5f0c26 0xffc2e280630496 0x2d9c4b8815c96cf 0xffe1ff8b5f1362))))) (q (q (q (q (w 0x185a4b8c55f17c1 0x1e5a30bc5e90bca 0x18c30b89710496 0x3c01a809096cf) (w 0xb0437c81b9038e 0x33ec4ab876300c2 0x18c38f80bd16ce 0x3394128880299cb)) (q (w 0x18c5b3824b0f2e 0x2d9e38f8613017a 0x1e5c1e7821b18f9 0x185c0ad8971023a) (w 0x1e5c10d8d128c2f 0x57412882d692e3 0x185c2e189710402 0x2f41ff871f16ce))) (q (q (w 0x290c36a43ff8c26 0x18c62084828c2f 0x145c41984ea8907 0x120c61a83cf1942) (w 0x2f42af85690c2e 0x268408486d68907 0x120c5f085e91486 0x36443934109810e)) (q (w 0x48c24d87ab0bd2 0x42630981090d86 0x2d7c36189b117a1 0x42453d44838b8a) (w 0x21c1ff86130906 0x120c0848ddd049a 0x21c12683ff0c26 0x1d843098d9a8213)))) (q (q (q (w 0x1c7c36786eb0f22 0x2f404383ff0212 0x15140234109849a 0x24343e187b90f7e) (w 0x15940ed8bd90506 0x76e05e855f0ad2 0x25f2052c0dd0149 0x2940c58cdb09ca)) (q (w 0x1f143bd87b10dee 0x17a42f289d70f7e 0x1c4309856f17c2 0x112c12587c2814b) (w 0x1312052c0a500c6 0x29406e81591022 0x29ec30980bd03b6 0x187c06b842c814b))) (q (q (w 0x172c19c864912ee 0x126424b85f50b46 0x76e26284c9092a 0x2f41ffc07100da) (w 0x1c6437087230c26 0x56c09681da8907 0x120c0edc15d01b6 0x1b8438c88630e5a)) (q (w 0x184c04380a50e46 0x296084881b049a 0x1242241c61303b1 0x172e24c84c706e2) (w 0x18a230bcb2502b5 0x337428682d3102e 0x7e410081fb0f2e 0x1bac3cd885f05ae))))))))) (q (q (q (q (q (q (q (q (w 0x2f409d80a50f22 0x206c12682a70c26 0x184c48440a58212 0x204430986c09023) (w 0x1e542a286528d83 0x200c3cb8d990bd2 0x1c7c3cd885f0d9e 0x1b043b087910dd6)) (q (w 0x184c05e8109014a 0x2c3a052c4b9049a 0xeac32e86670cb6 0x3562084c07b1876) (w 0x157c2b481090496 0x42614d88c9017a 0x8b463d865b1a8d 0x27ec1e380928497))) (q (q (w 0xd4072811900c2 0x197a329c0070536 0x4d408e89b31c22 0x194e03f86528d83) (w 0x4d44208d7f0d81 0x2f82408c29b1192 0x194c0848d7f1366 0x2102084c29b1192)) (q (w 0x204416081090372 0x23243098def0ca6 0x364446641098536 0x93405281091bc6) (w 0x48c3d54653810e 0x205e55388118db6 0x2f842de849b0db5 0x242430988169213)))) (q (q (q (w 0x205c6c88d88902f 0x1bac1f586ce902f 0x205c3cc87610f22 0x23240848653170a) (w 0x184c05e80870536 0x329a084c0a5049a 0x39413a819f19d2 0x4d40998d470cb6)) (q (w 0x67c5cf4653845a 0x205e01a80e500fe 0x2332484c1351a55 0x36c43298c5f172a) (w 0x243667484ec8ca7 0x8b46a3865b102e 0x24a4b8c133026a 0x110c0a384c9075e))) (q (q (w 0x1fc0a3c1190222 0x4cc360803501ca 0x200c6da46c18e12 0x1b0413b8c5f172a) (w 0x9dc0c046c18c26 0x39403f814718be 0x25c43608909006a 0x1840a841478c26)) (q (w 0x194c0a38db08303 0xc6314147817a 0x36446f088cc8ca7 0x9340528109028e) (w 0x6340ac46c1810e 0xe841e589df0346 0x13ac6f08b971a32 0x1ec329811d1b22))))) (q (q (q (q (w 0x47446481370a0e 0xdf40318c6e831b 0x2d940d1895b078e 0x38455e80b90962) (w 0x31842d681370bee 0x2f41168c5d10f2 0x200c40243a18ca6 0x1ec04b83af098e)) (q (w 0x31840e8822b026e 0x37841d08b971932 0x2f4360818d04ee 0x29408481470c26) (w 0x29fa0a3c087049a 0x128c3df418d9426 0x4240a38db0849b 0x532052c4b9014a))) (q (q (w 0x452084c2c10392 0x714411414781ee 0x2b9405243a1857e 0xc0028138814b) (w 0x1f5427288cc8947 0xf1c4d4810a8a0f 0x184309844313f6 0xf1c68c838a8217)) (q (w 0x304459830917f2 0x46408a803b0186 0x215c66f80610216 0x42e08e8a6f0946) (w 0x2b32360c8e9012d 0x43442449718436 0x4e403d86c09353 0x27ec5eb407b8c26)))) (q (q (q (w 0x30448584af15da 0x2bb4336413980c2 0x337c03d83cb078e 0x42c13b813900c2) (w 0x128c42b8cdf034a 0x24c01380f680f7 0x2bb44fd803b0232 0x2c4d4410b895e)) (q (w 0x26fc04d46c1800e 0x2bb41e5803b0216 0x54406084950d82 0x1ec3098061029a) (w 0x21c25c801f034a 0x14742f0407b814a 0x46a060c9fb0612 0x30418280c3007e))) (q (q (w 0x144196410b93f6 0x42c0618d368237 0x30614d89fb0182 0xd3c4e4826b0231) (w 0x177c2d78309044a 0x42e14d89fb0bc2 0x30520d2c4af14cd 0xa6c0d28def0216)) (q (w 0x179c0978e10865b 0x34595865f1092 0xcb46f780070016 0x3052196c6130536) (w 0xa6c0d2810b048a 0x7c043832c848b 0x288403dc07b014a 0x379c6e8432d814a)))))) (q (q (q (q (q (w 0x2f42af85690aca 0x335c34143cb8536 0x2d444f886da8d83 0x19ea42bc29b0592) (w 0x1b0442b8e0d1bfa 0xf2e30980bd0796 0x184c05e8c191ba1 0x1d0c2c3887290af)) (q (w 0x2ee409187ab0bca 0x215c15486130d8a 0xa6c30980bd0796 0x7c03d832d0972) (w 0xa0c241407b814a 0x1c543a280dd0553 0x1ca46c28726865b 0x2f1c2af8565100e))) (q (q (w 0x2f400f881b065a 0x7c309832d0fca 0xaa43c6432d9036 0xcb425c42a996f6) (w 0x1cfc2258964865b 0x19541e143cb8e8a 0x77415b43c38c86 0x9bc40a82210c06)) (q (w 0x2f6413b87db0192 0x15941e580bd025e 0x7c03d832d017a 0xf2c6f98613014a) (w 0x7c30980bd0aca 0x37520eec0a500f6 0xf2e30980671636 0x1cec371813b0c51)))) (q (q (q (w 0x120c25086c48907 0x184c5ec828d0522 0x1cec1e5844b0e62 0x184c16a80bd0dc6) (w 0xf3c55d43cb871a 0x7fc3a086830907 0x1d141e581f90402 0x1efa1e5c0bd10de)) (q (w 0x7844dc84a191da 0xb5c12385a7034e 0x184c0868495058e 0x81e07c8207017a) (w 0x35c16384171029 0x4bc2f68159056a 0xf3c2be8d6911da 0x81c0fc82010f86))) (q (q (w 0x37ec3bd87b10dee 0x1f92103c0bd0c26 0x7741e582070b6e 0x1ec196801f0c26) (w 0x2f8c30e407b814a 0x1ec25c40a584e6 0x9dc4b88dc680f7 0x36a467f85171072)) (q (w 0x2f42b585690f0a 0x2f42b58de9096e 0x77603d84b70c26 0x16fc3c58ab310e5) (w 0x11a40ee861317c2 0x81e03d84b70e3a 0xad62f289f70f15 0x16fc6f5432d9b42))))) (q (q (q (q (w 0x1a2c5f0875f0b86 0x7e410081ff0f12 0x77405e871d040e 0x81e03d84b7065a) (w 0x36fc196cd8f116d 0x45446485df0046 0xa6c139826f0232 0x12dc043820701d2)) (q (w 0x33c2103c07b08d2 0x184c16b824f849e 0x105e03b87fc8797 0xbcc52a4587817a) (w 0x4e45d445a78cc2 0x1ed46e588a91062 0x376426341398f92 0x7e463e81388c87))) (q (q (w 0x1c6406f4139823a 0x5f400d81390326 0xafc0d581e70316 0x32420c80f90582) (w 0x4a432183af023a 0x184c0ae815b025a 0x161c05e820100ee 0x21c03d81dd040e)) (q (w 0x105441f81a281bf 0x46408a8023045a 0x9bc46488390bbe 0x37c074829b04e6) (w 0x37e03d808708d2 0x4e615480d90c2d 0x5f625b84170f19 0x190c08e83af18f9)))) (q (q (q (w 0x1f0c0fc861302b6 0x1e3403b817d0402 0x2f403d81dd096e 0x16e45f040df81be) (w 0x81e1418bd882fb 0x1a2c1ed85451791 0x8040ff8df10f12 0x36842f4820703f2)) (q (w 0x2522103c75f02fa 0x16cc3c58bcd16d6 0xaa607484b717c2 0x1e2a30bc5b30f15) (w 0x12dc6d085e519d2 0x19566b08de08c87 0x1e2434584b70ebe 0xaa40fc820103fe))) (q (q (w 0x12dc103871d0c86 0x144c4bf8046840f 0x1ed42728b488553 0x199c0f3818b0326) (w 0x47416086f90356 0x1eec3e081c502b6 0x1382321c0771bbe 0x38142a2825d000e)) (q (w 0x22a415444e18f66 0x8ec37c80f509c2 0x379433d44e1896e 0x22a402346f98c26) (w 0x13846c487b70a8a 0x62c0c986f90476 0x121416081ab03ce 0x184c58d815b023a))))))) (q (q (q (q (q (q (w 0x190c0ff80770b8e 0x12dc0be85e90bca 0x81c2c381f90402 0x77406f80bd00f6) (w 0x1c1768b408477 0x1cac07a82a905e6 0x4f45f0881d0b66 0x1ca40fc85c7096e)) (q (w 0x7fc11d86810402 0x37c03d82070b0e 0x16a09ec0bd03ba 0xf545e4848585e6) (w 0x1c9c2a2825d15d2 0x1ca4340813d0bd2 0x7e410081ff0476 0x37c10384b70b0e))) (q (q (w 0x4f605e807b03ba 0x1dc0ad811d1b61 0x81c09e80bd0b8e 0x1ec0ee80df017a) (w 0x1e3457e8dfe81bf 0x12dc05e856b0e6a 0x8c5b78440827b 0x177c1398119180a)) (q (w 0x77614d883918b2 0x2c8c30d827f05ad 0x81e30981590256 0x1e0c374875d00da) (w 0x1c7405e82c7102a 0x95c3ed423b825e 0x8ec09785ed0c26 0x8ee25b87350e3a)))) (q (q (q (w 0x1a0a12bc2c90cf5 0x169c3a0427f9bfe 0x9fc1fe873d0e86 0x16fc0fc820103fe) (w 0x11a405e83cb0b86 0x9fc1fe871484ff 0x37c09e823b17c2 0x1d1213fc0bd00f6)) (q (w 0x4f411d827f07fa 0x4f605e807b01be 0x17943a289f70e85 0x77211dc89d0bda) (w 0x1e320eec0e908d2 0x4f40ee874507fa 0x12dc05e80870476 0x11a09ec0df00f6))) (q (q (w 0x4e213fcda91a22 0x23e41038b2900da 0x1c7409782c70b72 0x1cd43ae86e90f06) (w 0x4e62e384b70c26 0xff42b5817d0e29 0x1c7209cc13902fb 0x4e40be861305f6)) (q (w 0x3d41544139896e 0x2bb41ed864482fb 0x17dc257805b05e6 0x184c40187410a8a) (w 0x107c14182078d06 0x1cd4703871500ee 0x2f409c889d0bda 0x2acc6e94139896e))))) (q (q (q (q (w 0x1cd430980770ad6 0x184c37d42fb896e 0x3d439982a88797 0x16d42d9873d0e86) (w 0x1d04154c6830796 0xbec0fc820103fe 0x4e425b87351c0e 0x9fc3c242fb817a)) (q (w 0x12dc3af85691bee 0x6bc1b0849284ff 0x192c15882b70146 0xa4462c81890442) (w 0x172c03682d704ee 0x4bc3098b4702b2 0x1e0c374875d058e 0x5f43c54361896e))) (q (q (w 0x181c2da85b30f0a 0xd840fc82010f12 0x1d7c04e827f1bee 0xff405e84b70c26) (w 0x37c09e813905f6 0xaa204ec0bd00f6 0xb543a081f903fe 0x184c39a8e07163e)) (q (w 0xaca0bec0bd096e 0x4bc30982d306f2 0x4f409c809d02fa 0x368a04ec07b01be) (w 0x184c16b873b0dc6 0xb3c10341398276 0x4e644e813903fe 0x2ba41ea84850611)))) (q (q (q (w 0x7fc2a2825d0d06 0x2c7c16a874103f2 0x17943a180f50272 0x227425b86131c0e) (w 0x37c09e809d0bda 0x211a03dc0bd00f6 0x1e940de822d10f2 0x23242e085bd0f3e)) (q (w 0x181c61188d2813b 0x364c34740df8f4e 0x18443d18a7b00ce 0x2f439085c501be) (w 0x37e03d878f0972 0x1ec14d8d710c0d 0xf1458840f5817a 0xa6c6ba80c1095e))) (q (q (w 0x364c347806719e6 0x27407a86110f46 0x2f404380df0536 0x1e3c3d384b90ece) (w 0x110c468409d80f6 0x37e08e8a128183 0x346a07ac60d13ad 0x2b2c15f41398b6e)) (q (w 0x37430681d8827b 0x171c03d872110ca 0x18346ce417d8b6e 0x2740be868f017a) (w 0x34ba0ecc07b0f1e 0x205c0e288470456 0x81e2b488d30f3e 0x81c13fc5b71699)))))) (q (q (q (q (q (w 0x81e3c780bd0972 0x7641038d830c0d 0x2742db860d02fa 0x36da04ec07b0f1e) (w 0x37467a868f1b0a 0x17ec05e872110ca 0x27dc67485e90f42 0x17a43d085e50f4a)) (q (w 0x1ec04e878f00f6 0x1c8454c809d8972 0x9120bec07b0f1e 0x37d43cf41d98ece) (w 0x15a4469862b0f46 0x225443486070abe 0x27405e808703b2 0x351a0bec17d00f6))) (q (q (w 0x1ce20ecc26f01c2 0x184458f42079a3e 0x81c3478d930f46 0x1b4439c82c9017a) (w 0x5f603d809d02fa 0x81e0ac880b0565 0x1ce42f6817d0971 0x1ff204ec07b013a)) (q (w 0x12dc3c080770ad6 0x1d9c32a417d8e72 0x8040ff87a30d1e 0x2f404e817d03f2) (w 0x8c4e9417d80f6 0x14e2122c11904e6 0x6940dd854d06d6 0x151429542a9896e)))) (q (q (q (w 0xbee4c4879e859f 0x2740be84b71c05 0x28ba03dc0bd00f6 0x2fcc3c2409d8aca) (w 0x15ac2b48d110ebe 0x1c24483879a82fb 0x13b40cf865a86c3 0x1244129848e86f3)) (q (w 0xf2e67f860684a7 0x1eea1eac44b0ba1 0x17a43ca441f8bd2 0x2c006865c890b) (w 0x1c74141878c89c3 0x169e6d486068b0f 0x34943c985c30e3d 0x18ae24d845e8ba3))) (q (q (w 0x23143c985bd0f6d 0x192e1148be68c87 0x1bcc3d687731095 0x1664200859a8cab) (w 0x2ba420884de8803 0x2d2a26fc5f30bee 0x16a371c2f305de 0x2b6415e46f9935e)) (q (w 0x14a40d5853f0df7 0x14a626d84eb0a5e 0x14d4181837b0a45 0x31a239dc54500b6) (w 0x229c30347fd8b7a 0x151458688329007 0x27dc3ac480b8a2e 0x1bf241fc5e5103b))))) (q (q (q (q (w 0x1d4c3aa85e9162a 0x215e4b687569097 0x21be38b8b150ea5 0x241e2f68ad50e5d) (w 0x1bea4b8ca430d8d 0x20a2299c5330a62 0x1d644fb875b0896 0x1c5c3a780dd0bca)) (q (w 0x2a7c4b6482990de 0x351443649a9876e 0x25b41aa835d0912 0x26a422984570913) (w 0x27dc3ad873b0eae 0x1c5c3a386e50ea2 0x1cee2f287590e96 0x20ca4d8ca9f0731))) (q (q (w 0x26c24d9c569166a 0x26a43ab89b3075e 0x26a60c985c30ad2 0xebc06a80d910cd) (w 0x12243ab89b302ba 0x15a43a386e50ea2 0x115c26d81930b86 0x27dc3ad89a908a6)) (q (w 0x17943ac873b09b6 0x1d3425b874b1716 0x1c5c3a9874f1052 0x1c5c37e884b10de) (w 0x86c342448980f6 0x1cee1d783b90afa 0x1d3c1ad85530732 0x1d4c2b48b8b0e96)))) (q (q (q (w 0x1d543a7860f0eae 0xc2c2fc848a9053 0xf9c4688431097e 0xf3c28887590bf6) (w 0x170c03180670d0a 0x1d3406e860f0eae 0x1c5a245c717096e 0x12dc3a6848b14f6)) (q (w 0x1d3c44a87531052 0x1be44fb84e88917 0x183c3ab88950a8a 0x1bf4244848b0e9e) (w 0x71c12e44bf80f6 0x23ec29a839f0bf3 0x2bb44b848298a8a 0x1d3441484e913d6))) (q (q (w 0x151425f84b71852 0x225430787570916 0x1d2437e874f0912 0x215a244c07b0e2e) (w 0x215a245c74b0cc2 0x122c27585a913c6 0x1d3c1ad84b908d2 0x2e2c3a587550912)) (q (w 0x1d52245c07b0dfa 0x122c44086fd013a 0x2164517409d80f6 0x1d542b2809d096e) (w 0x207204ec07b0dfa 0x20fc38b88030b7e 0x200a245c07b013a 0x139448344bf9102)))))))) (q (q (q (q (q (q (w 0x12fc330c5e50eb2 0x274244807b0916 0x157c6c287568917 0x1a1425b88590c0e) (w 0x1d3225fc6fd00ce 0x12fc38b84b714f6 0x122404e848b0cc2 0xf3c5ff409d80f6)) (q (w 0x328426d88d88917 0x1cba25fc80b0b46 0x328427584bf1846 0x183c3ab85110eb2) (w 0x2742fd85fd112a 0x1d243a787170912 0x16ec558409d80f6 0x122603d86fd0ad2))) (q (q (w 0x12fe37e8aa10ea5 0xa6c330c46910e5 0x17ac4c5872e9007 0x200c3a685c1097e) (w 0x1d4c04e84890eb2 0x122603d84ed0eaa 0x28ba25fc5691311 0x1d6c2da86fd0ad2)) (q (w 0x1ec3a987550912 0x200e14d89c88913 0x1bf42b485bb1521 0x1ec3ac875300f6) (w 0x207655086fc9017 0xa6c6a686610e99 0x1cba330c09d00f6 0x1d4a41fc5ed1906)))) (q (q (q (w 0x1d6c41f86fd097e 0x1ec04e880b0cc2 0x2a443ac44bf8912 0x1d342e086fd0ad2) (w 0x2072330c753096e 0x12dc3a9874d0b82 0x1cba405c07b097e 0x198440585ed19d2)) (q (w 0x1ec04e8489097e 0x16a4237892c8913 0x91441c44bf90e6 0x91614d846901d2) (w 0x1d3c30787570972 0x274244889500f6 0x6bc4f64661810e 0x1d4c26e8be69017))) (q (q (w 0x9143a685fd0bf6 0x1d5c4018221010e 0x122444a874f0c1e 0x22ba40ec07b013a) (w 0x20743ac88730b52 0x91414d875509da 0x183c3ab8803010e 0x27424488950e9e)) (q (w 0x65c465424580f6 0x21cc3e88a5b191a 0x15142748c2913d6 0x1d5c33082451052) (w 0x122444a860f0536 0x27403d87490e9e 0x23240d280c6848b 0x3a40ee8309022a))))) (q (q (q (q (w 0x89414d81b108d2 0x1d2404384b90363 0x77604e824500f6 0x29e2244c49b0d8d) (w 0x19862c785a30442 0x200e2858a8904e5 0x42c0d283eb0d8d 0x13ac44183e71006)) (q (w 0x1d1c37287510eb2 0x1d240d8874d0536 0x265436343eb8dfa 0x27ec19a80c9034a) (w 0xfac4398cad0c66 0x1d3c3a481b10536 0x1ec043809d048a 0x27ec478887a866b))) (q (q (w 0x145c62185e10b5e 0x1d243a7860f0eae 0x152c4d743eb8536 0x220c14d88030216) (w 0x6c43a6875907ce 0x145c6b9410b8e92 0x136c33085888c67 0x220c2f283e70216)) (q (w 0x6c43a6829b0eb2 0x139425f410b8e92 0x1d240d8829b0216 0x21c0ee83eb066a) (w 0x21e122809d00f6 0xedc3ab85530e75 0x42e24d897a813b 0x2e2c1ad809d0731)))) (q (q (q (w 0x1bf43aa85650e9e 0x124a0d8c07b0e96 0x7762f4812d06be 0x12dc3a685b7145d) (w 0x1bf43aa85650362 0x1ec043875b112a 0x229c44a8a908363 0x1ec043887f0eb2)) (q (w 0x13942a686f8866b 0xcd60d88245066a 0x181c2af8c5f0ead 0x1d343ad85b70dfa) (w 0x22543ac85e5096e 0xd7e03d8087066a 0x359c2f68bef0ead 0x16dc37e8ad50e5e))) (q (q (w 0xd7c27284b70e9a 0x22543ad81b1066a 0x1ee03d8245010e 0x21e2df85bb0e49) (w 0x6c60438cc10e55 0x2aa2122c3cb0179 0x5b45bc81e30356 0xcd616e82df03f2)) (q (w 0x32fc3a185eb0f79 0xfae0e38aa886bf 0x12fe3cc85e30f29 0x181a330cb7903c9) (w 0x35545cb46f986be 0x1d4662f88908e77 0x200e3c383fd0e7d 0xb8440ec29d1931)))))) (q (q (q (q (q (w 0x282a414c16312e6 0xd7c122483f8936 0x1dc22381e29097 0x1c7414e81af088f) (w 0x16cc2df872d0e2a 0x2f44018cff1096 0x207416f480380f6 0xa7419a481d85c2)) (q (w 0xafc1d38b96866b 0x5b45bc83351056 0x2f467f807b103a 0xfac17043359006) (w 0xa7422343a782c6 0x6bc42585b90f8a 0x2f467f807b0e86 0xcd43de878b0e56))) (q (q (w 0xe9c08586da888f 0xcd43c587bd088e 0x2ac43d0433580f6 0x16fc05e8cff088f) (w 0xcd619a87a50e42 0x200e3dd8cbb0f7d 0x1b644028a0b0e81 0x1d1441f86dc9097)) (q (w 0x1e3241fc84b1976 0x20fa425c7891976 0x182c401835b1052 0x182c425807b0c1e) (w 0x20a619a807b0c1e 0x1e9411485fb1015 0x20a43d087210e72 0x1e22405c335017a)))) (q (q (q (w 0x370c414ccbb1bbe 0x182c40e816d16f2 0xe9c19a80bd0c1e 0x29721d3c07b1016) (w 0x20fe3d1880b86b6 0x1a3c3a887811976 0xe9c3d0881d02da 0x148219ac07b066a)) (q (w 0x32ec4398cad08ee 0x33fc6fc43a7853a 0xcd41d3881f017a 0x207c303481d80f6) (w 0x1d1242bccff1097 0x219e39e8741124e 0x1efc3c688ed1ab9 0x22f430588970326))) (q (q (w 0x33fc03d83a7103a 0x226a1d3c335017a 0x2f6c2be481d82c6 0xd9c10c85530bee) (w 0x2f440e83cb1036 0x21be03d8cbb066a 0x17dc2be838309bd 0x21bc17982190aa6)) (q (w 0x85c330486f80f6 0xa740fc897d0316 0x33fc03d82df05c2 0x21fe43783a7017a) (w 0x2de41e58b1b0281 0x50414e84868283 0xf2e0b1816d1762 0x4140a6811d02bd))))) (q (w 0x119c18f84410192 0x16440a081a515da 0x7340e78b790be6 0xb7c1708851042e) (w 0xbcc60e82451036 0x1ec43783cb10fe 0x22741d38335017a 0x283))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(11,18278953995426495997129024461418594338),(14,117660227911766),(15,117660630597718),(20,126456052375695),(35,8892393620046676730001),(45,1062978719843991756),(58,481935742965604378),(61,123158188638361),(67,126456051982451),(78,864744460205547584),(82,4516151380933638034257347990114923597803929606),(84,65289816507427531120648328),(85,134700644655253),(90,116009685147786),(94,1425454),(96,119304729845782),(111,15906332699),(113,136901546647657),(115,63227824889926),(121,117659959230615),(122,544997681681326127),(125,3283880759480446754830),(132,842261101785858196),(133,58830382293021),(134,576514084792098875),(141,4665469254465591466191652786364550),(147,14351864159359312551942),(149,14351864157160289263626),(152,129758144315567),(156,544983388030165042),(158,102816283287607),(160,4746638506658633448266434020900961),(163,4381530368342877992106098368331910),(167,1099011912291991699),(171,338952311890072673834463807389085687537679),(190,1094503915892629551),(191,19949416053143155257720838),(192,990879889489084561),(196,1819509228529057826),(198,129207784399002),(199,1085497268072161446),(200,129206173704362),(202,601696894284350887331099623488),(203,15772238001),(210,1679517),(212,1121528811387052186),(214,1085484072456175761),(216,133056343490679),(222,1040432681274515591),(226,129205166907531),(235,1008923976758902870),(236,73450582433781526690152601),(237,21270102396304771814487036087498981390),(238,7181320203),(239,752127529204400142),(244,119309226336310),(246,792729752825897095),(254,9187564032778806100113),(258,576496490122649617),(259,6789226044931160104986),(273,1237051),(274,1121523314298642585),(275,1121529913986039992),(285,12483256440),(286,8966185097194175643860),(288,921066079319194145931423055956),(292,599219200853962171641084895246),(293,73450139590326567721648266),(294,74962034594965422630248535),(295,4390680905253208326191),(297,2474738728081079476284038643400710),(298,8523269561548874842287),(299,5756032705081943482384),(302,132506923434160),(318,131957100691567),(319,549505682375368769),(323,1085494517682331823),(340,1058464122482696330),(341,14831665211),(343,121503618965583),(344,14942159963120948363279),(346,1121525513656950862),(359,132506923319472),(360,33853944789819433242918946),(369,828762948562706567),(381,69521499345714030058520672),(390,1121523315976626377),(393,495454788252196878),(394,136902151168176),(395,12027736546106405347334),(396,12027736550504451858438),(397,1121523315976560841),(398,7674777890850203615367),(400,1044962122311057582),(401,1040455773166624934),(404,963883583378350214),(405,1035941177416278150),(406,7600900817820115320910),(407,1035945575865442438),(410,73148646171831139583770777),(415,1094503917571219657),(418,136903225057464),(427,36876296268389994860224554),(428,1040455772629557383),(431,133056611958907),(432,136355683942519),(435,133605831139541),(437,113263389532298),(438,128656552321162),(443,901257224969821213615649800234),(444,8634098644228005576842),(447,129207784546474),(452,8154384215269987958920),(457,15772115098),(464,73450914385104508437086342),(481,2271877489007275099306782794203152),(490,38690090871215908446724152),(492,1013426478418247825),(495,72846488503912025076138128),(501,133053457809585),(502,12470512451469814947858),(505,117661972979858),(506,133055135768722),(510,5302083631),(511,174244678830528690704277799628792528125967),(512,1099011914909302966),(514,119311374639250),(523,842233608759803951),(527,131957099815024),(531,65426780905486),(538,1085497268139327633),(539,1999089),(547,70730425165326459807318112),(551,8929061901822569136274),(559,62128917282895),(563,977399330331181209),(566,1013429226861772953),(569,47834057613329),(572,1058470171071824010),(577,132505044123793),(578,128657222754390),(580,864776896872423488),(581,1117020814719967377),(582,62871706699349633019265160),(590,12550619187),(592,9150639005139001606187),(593,12483518599),(596,63228093284426),(606,1094504467595583690),(607,1089999767046414422),(608,131957033476281),(609,1085494518957662409),(623,8892393616199057424560),(624,126456924520550),(625,62128917250065),(627,1044962121035997319),(628,16242229475),(629,16242262243),(630,15705358563),(632,1121513962409213999),(635,64685131984468859614314543),(636,132506990428336),(637,1058472918307438767),(643,1094506666081501295),(648,16712098033),(649,1085494517279621265),(650,133055471313042),(657,9150670557827942711496),(660,70730536111505478767173706),(661,1085497268340539568),(665,1094503917302669499),(669,517970587902730319),(673,1085497265991729328),(679,129206375235754),(694,6604483882421463040082),(697,576522881220706321),(698,8486322025257252274310),(706,129750962806864),(707,9150512902143969075257),(722,576527279267110985),(723,8855364967280755523631),(741,576527829022908442),(744,126458199982199),(764,132506923434155),(778,14351864145614343323654),(779,1089984367642468430),(780,14499438098204019736582),(781,1747451634491129890),(782,14942159955973048975366),(783,15089733908562725388294),(784,1842027226665910306),(786,128657893843040),(787,1769969632627982370),(788,30225396254380090307395612),(789,62128917176349),(790,11745411131),(791,102816082608267),(792,932341891634380939),(793,9187564045425673101506),(794,8929021365024385925136),(796,111612980969628),(797,3350845),(798,1121528813870317752),(799,12550815895),(800,3187015),(801,133056343752823),(802,132506923434129),(803,133603213631642),(804,15052993570294320398402),(805,36876591447815424339042359),(808,14942313105852063088706),(809,10470252679),(810,72539681625894416395173928),(811,282280555275775397087943393298),(813,124804368777350),(814,1035908187906162790),(815,1089951383434608754),(816,7600707137191037755430),(817,136905372786864),(819,1080944184179867760),(820,702641815480746012),(821,1103448436743397464),(822,1121517267186155714),(824,1089999766509469807),(825,1053922586415644778),(826,657604719695413264),(827,544971292731129894),(831,8929309628392195866825),(836,1090000867430719627),(864,837755302262030383),(868,1121528814138876112),(879,120960507773122),(881,1925315),(888,1080963976596947031),(892,8929278076251399962734),(893,1094504467058352298),(896,128655075270710),(900,136355683164247),(925,136355683721398),(936,136355684024449),(981,4722915975356673089562),(995,8264925050529462878257),(996,8855301942176215605295),(997,508950743660183622),(998,508960089509019718),(999,126457662546031),(1000,121510599205058),(1001,102816082509963),(1002,131956831797359),(1003,495422350444281873),(1004,576496490189807633),(1005,483350),(1006,136351925075990),(1007,9150666047626010296409),(1008,12550815771),(1009,73450914556265487358607560),(1010,70376663924795),(1011,102816283967515),(1012,576527830432489575),(1013,576527830633816167),(1014,4464621029226963206169),(1015,6161744005855139651682),(1016,453139857111976738960368787554),(1017,4058540427786295001129),(1018,15839617219),(1019,954878033860771985),(1020,1058448728514674830),(1021,4058747597217511890986),(1022,36876480731324933842026546),(1023,828762948495417479),(1024,8892375575407167807576),(1025,1053948423730757738),(1026,1080949679992873053),(1027,5838954551),(1028,38690090871222505516490808),(1029,62129588264977),(1030,129205167055002),(1031,126458199482487),(1032,599210131844005008291847176279),(1033,136354878636151),(1034,483342),(1035,8523328107792261324935),(1036,136351656632407),(1037,136353804632183),(1038,132504104444057),(1039,136354878374007),(1040,481917598943272974),(1041,8965991420966902775942),(1042,4169459592354651783206),(1043,109962371203209),(1044,9187406396343937007663),(1045,1269774),(1046,1062978716085379211),(1047,3691192334),(1048,1999019),(1049,132506923630800),(1050,1044962122311065775),(1051,559606930624056423382736355374),(1052,1121523864993988761),(1053,136905506832562),(1054,132506923581642),(1055,8855446020527430950929),(1056,963850593868234838),(1057,1008911882130563130),(1058,864771402066083904),(1059,1008886590141939808),(1060,837749804301860922),(1061,9150620988538381877358),(1062,8301953677456122576942),(1063,123709890822338),(1064,14765531296),(1065,1040432131049119914),(1066,1117005969500332110),(1067,614088990132426187650467053615),(1068,963875885588340800),(1069,819735405792378934),(1070,12953444512),(1071,9150548936445525671993),(1072,1040432131183337622),(1073,9150593984536427307062),(1074,9150593972441799458873),(1075,5030631862444568640833098671931448),(1076,1117015867252465760),(1077,1121496924475826326),(1078,14315123807345938333762),(1080,7158178975446732234886),(1081,136905506881720),(1082,12550815921),(1083,106115422945458),(1084,12550815883),(1085,1121528813870252237),(1086,1062978718233223343),(1088,1116998272918937664),(1089,1089988770453708864),(1090,136905506963634),(1091,1094504467595583658),(1092,517964540521439261),(1093,136905507012824),(1094,136352327802993),(1095,9187528005075795230806),(1096,136355549806721),(1097,132504909906065),(1098,136354475802753),(1099,1117015865105063990),(1100,1099008066014814402),(1101,16174817440),(1102,15704998011),(1103,1044962120432017583),(1104,1040432130981970062),(1105,8486340029205837258813),(1106,8929061886975671803965),(1107,927847088032440384),(1108,15503745190),(1109,130303940485286),(1110,1085481871218172070),(1112,783706608773414958),(1113,14832328853),(1114,1035945575864721494),(1115,927821796849270862),(1116,8634085096041432768608),(1117,123155772080155),(1119,842269899086741643),(1120,1117025214578606256),(1121,4722911454162376318993),(1122,133055269232743),(1123,1035913683047768091),(1124,842274297670213779),(1126,131957100232815),(1127,481941790816600143),(1128,63227824889878),(1129,1053965469784858720),(1130,38690090871222504845148185),(1131,517946946456313882),(1133,6604483882421530288226),(1134,2028448957264014187361744988487686),(1135,247607957051741242705001398278),(1136,64683139596477515767930928),(1137,119306676412550),(1138,963856091828633647),(1139,752166012715458582),(1140,97315369525304),(1141,1116998270905163831),(1143,1085463728604979342),(1144,1085484072456282306),(1145,129207784136843),(1146,72846488503903778604712080),(1147,463901001410535438),(1148,576527277119430704),(1149,132506923581610),(1150,4353895502947090317359),(1151,837755298436825143),(1152,96216797241383),(1153,576496490391207965),(1154,1103505068840812700),(1156,7896048723000072126550),(1157,990879889489027212),(1158,1094501168523468983),(1159,531455546046693401),(1160,545000429789265945),(1161,75264524615080672010715312),(1162,127008761258150),(1163,1933429),(1164,1085497268072218825),(1165,136355885498604),(1166,8596759265629327523896),(1167,1080959577744744497),(1168,1080943079768596527),(1169,1062978717226451100),(1170,132506923581627),(1172,995414828352340162),(1173,1121520016837673154),(1174,1099011914909532372),(1175,35667370430758769427669039),(1176,8633940980853356912704),(1177,36876591452328369815248951),(1178,833230805940977686),(1179,9187577558973267247304),(1180,8966158054153384018055),(1181,1121528814205984976),(1182,8486326530506415587462),(1183,684627416971264024),(1184,8707439730071584833592),(1185,102816082534539),(1186,1116998822675087512),(1187,1085491219483205826),(1188,1094477526070509718),(1189,4169459582458442948622),(1190,1116992773347090489),(1191,1090000317876617386),(1192,133605831188693),(1193,576496490391142429),(1194,819750799357165583),(1195,1269782),(1196,5838684185),(1197,1094498968359362743),(1198,1013427025824710702),(1199,53332488683585),(1200,127007620407462),(1201,1099011915513651410),(1202,129201206992984),(1203,549504033309442113),(1204,495439944778072081),(1205,70376663900239),(1206,508960089509019662),(1207,1121528813870252208),(1209,106115221397657),(1210,6174621755),(1211,247614305056154502556540813318),(1212,72845455022316502953500697),(1213,58830046748701),(1214,1117024664487215270),(1215,1085497816552898754),(1216,5301813265),(1217,3959660566),(1218,316949224417041257691416559641),(1219,576527830432210991),(1220,576527830633791591),(1221,1121529913046163639),(1222,15772434602),(1223,1089971173032910874),(1224,67075712827451),(1225,133604756594739),(1226,237590),(1227,1116992771199787034),(1228,495449290626908177),(1229,5301780497),(1230,2587199538700616384697763089001288994284314769),(1231,70375254458397),(1232,5838921754),(1233,14362984545),(1234,837770698042949747),(1235,8929233021562958790748),(1237,1121515618656944322),(1238,5050916748231932654310808907808912),(1239,129758144512205),(1242,9187577559523492823249),(1243,133606435250351),(1244,1925340),(1245,132506990280809),(1246,62266468936210431640731695),(1248,807170154837630486127003123784),(1249,837771247530205330),(1250,1121530462130856089),(1251,123708011643033),(1252,1035929081647349934),(1253,1094477526137757862),(1254,136902151168160),(1255,67076383981627),(1256,9150666051479267909830),(1258,111608618254418),(1260,950360688727310483),(1261,70126220951341723301773506),(1262,1040455772629491847),(1263,9150666051479267770566),(1264,990894732896059540),(1265,1121530463808970968),(1266,121506437742674),(1267,123709622329528),(1268,1121531011081502914),(1271,3691200537),(1273,8855473078960982540406),(1274,16712098028),(1275,16712098027),(1276,126455515504777),(1277,1121515617918664857),(1278,544999334170386520),(1279,1121502421899804825),(1280,121510598541409),(1281,47832514355250),(1282,4722897960957895172118),(1283,4243233079294843084879),(1284,549489737040617501),(1285,50582501416989),(1286,1999083),(1287,1099008066551611586),(1288,807172572689278726433099333704),(1289,15906332826),(1290,932341891634348167),(1291,67076383981597),(1292,3959603214),(1293,121504625598544),(1294,5301837841),(1295,70375254392861),(1297,576496490122706969),(1298,101167352135815),(1299,1121530462130938039),(1300,116560246309013),(1301,53332220182593),(1302,102266795638798),(1303,70376663924843),(1304,576527829895405623),(1305,549497984585973839),(1306,1085489020191482032),(1307,9150670554527931408584),(1308,1035943925054292115),(1309,94018714427538),(1310,11745411214),(1311,123709890764976),(1312,549497983914860570),(1313,5838921757),(1314,132506990485703),(1315,133605831123122),(1316,1008927826257715356),(1317,16309256405),(1318,576527830633791575),(1319,123616834470152191827386402),(1320,9150621006130567921774),(1321,247614305056154502556540919818),(1323,64877025058838),(1324,36876591452328371157786706),(1325,121510599155912),(1326,62127709175825),(1327,12953321617),(1328,8892393607397863071800),(1329,8744779075131332714570),(1330,127558852591655),(1331,1802445),(1332,9150449852305653301398),(1333,576527830633791543),(1334,4169459600053044912142),(1335,1171482),(1336,85220339105866),(1337,5838708761),(1338,1089999766509543502),(1339,16712098012),(1342,75264598438093461523185876),(1344,75264598474125007858049218),(1345,1085496717376848066),(1346,1085488470704062658),(1347,8375371313497647243346),(1349,576527830231138359),(1350,576514084523597841),(1351,50583038287901),(1352,70376663965806),(1353,6604483882421530288210),(1354,1121530463137759433),(1355,106115154288793),(1357,9039454100151123722290),(1358,1237018),(1360,576527830432407599),(1361,7158129430352400441490),(1362,9039454100151123853394),(1364,133053457809578),(1365,70376462598231),(1366,15571148995),(1367,8965991420965225054342),(1369,101713416036400),(1370,73450951463264434129584322),(1371,576525631207882811),(1372,58829241442374),(1373,16174940336),(1374,842273746773524627),(1375,4501537042520553046103),(1376,2068998919981883390543564107759622),(1377,5838675982),(1378,9187577545772281372720),(1379,576527830231138407),(1380,1802417),(1381,10402586679),(1382,132506923630768),(1383,66526963761232),(1384,62128917250127),(1385,1974492),(1386,15772434619),(1387,1062978719844114637),(1389,1933405),(1390,5302083601),(1391,972895730300797011),(1392,1974365),(1393,12550750355),(1395,16175136976),(1396,132506990485680),(1397,1925213),(1398,121509458231453),(1399,1022419931696873606),(1400,74962293182699961126068424),(1401,132506923507913),(1402,132506990543019),(1403,15772385485),(1404,4722902464557790978074),(1405,549497984585949210),(1407,531487983854608409),(1408,63227824889881),(1409,1121526614914212056),(1410,1121526065225498841),(1411,9187564043225575653527),(1412,1094503917571096746),(1413,869290946491195534),(1414,9187577556774378152130),(1416,9187564037178396377293),(1417,1999025),(1419,576514084456497177),(1420,55011733179191314420039734),(1421,237582),(1422,5301985306),(1423,576522879072960559),(1424,15089733922307694616582),(1425,117269494144196338226946082),(1427,53332220059677),(1428,122105197422654854925770786),(1430,132502896590990),(1431,508942495712141337),(1432,752161614132011022),(1433,616564265231199967617458257975),(1434,8596714223584733315110),(1435,1117025214578606255),(1436,453136230334535913870138818642),(1437,873796744135131270),(1438,8966135548799832473746),(1439,1040432681274695830),(1440,8523413684433464967302),(1441,8634085135073625366571),(1442,65288783381671362860073107),(1446,549505682912428097),(1447,599232499111764944048062873734),(1448,9187573046574459355289),(1449,134155452711068),(1450,62126769504303),(1451,8855256863845254815798),(1452,292187098568775833105761493039),(1453,16174817464),(1454,35667554925223303713710118),(1456,599232499111764944048062873743),(1457,127008760782983),(1460,1008908583326974039),(1462,8486511180284925698087),(1464,302093037177474016524588507191),(1465,1121528814205796553),(1466,837748700830187546),(1467,927843787483856922),(1468,113259361722383),(1469,5301985302),(1470,43434400669721),(1471,62126769504304),(1472,48384350765111),(1473,66496823735047507567280266),(1475,927843788289327131),(1476,1080966175620202523),(1477,927847080649941007),(1478,873801143859667114),(1479,106665178693807),(1480,4501537042520552955954),(1481,133055739748507),(1482,16644980971),(1483,16644980972),(1484,8892204438074390962322),(1485,824256600088977543),(1486,576514084792033297),(1488,8523413693231168536710),(1489,1094503917571063974),(1490,8486466149785069477952),(1491,1094503917638443174),(1493,136355616964783),(1494,15772434607),(1495,12550791322),(1496,1080977169931051089),(1497,9150287705671201398812),(1498,8855491055974016057423),(1499,4169459600052776476686),(1500,1008908581582118970),(1501,968374537145409671),(1502,8670987641421523443850),(1503,1058470170803527855),(1504,8375371309099063795754),(1505,1040455770549117063),(1506,8670811983992216232071),(1508,129756399468738),(1509,133056679076022),(1510,133603213631658),(1511,132506923581615),(1513,1121530463741853880),(1514,15906234534),(1518,1121528814205984944),(1519,8597223194668955984042),(1522,16376537323),(1523,4501537041969656291378),(1524,436884901674221593),(1525,932341341542989959),(1526,4243246590093725286470),(1527,576527830432489519),(1528,545000433682071611),(1530,133606435250378),(1531,75264155684704996470218931),(1533,1099008064873840797),(1534,1121502422369714342),(1535,136355549880529),(1536,1117015867252736089),(1537,53331817357341),(1538,134704335896755),(1539,7896134288640320413774),(1540,8634085116382599127127),(1541,8929233021562488823895),(1542,1094503367748239538),(1543,12953518255),(1544,96768768655499),(1545,136902151168175),(1546,1089973376754573478),(1547,74962293209700666021634215),(1549,7158178969947227742342),(1550,136902150979737),(1551,3959660558),(1552,70126220825183748526301198),(1554,9150233644882815541295),(1555,136902150955161),(1556,1121528814205788361),(1557,8892393607397393309752),(1558,576523981604872279),(1559,1116998822675218584),(1560,128656552321179),(1561,73146875099735434166681735),(1563,114912791191690),(1564,8929260061856313491623),(1565,101167351849095),(1566,1094498966211616915),(1567,1099011914909589718),(1569,1121530463808970936),(1570,8265069165717538734161),(1571,549502382296875034),(1572,995358745406431261),(1573,8929233055646141317142),(1574,7379571414133529280652),(1575,85772310077578),(1576,129204428857510),(1577,128103306305670),(1578,8265136729060617158800),(1579,102816283811987),(1580,968375087236792473),(1581,606664070385771539623132397724),(1583,16644980977),(1584,15906332850),(1586,9150666051479267631279),(1587,8929151952371149840465),(1589,133053457809583),(1590,1058452577610760367),(1592,123615100178949695544115210),(1593,1090000867968204970),(1594,614085967227473224638873174070),(1595,106114684526737),(1596,896317493198766215),(1597,1094477526137757831),(1599,8929287105995609694383),(1600,102816149790886),(1601,136355213959351),(1602,56523554509473008675872866),(1603,8265114238003938115734),(1604,544998782669103126),(1605,1013431422596300938),(1607,8265010637067546493080),(1608,75263934283242612441890950),(1609,824254950485901447),(1610,828762948696760467),(1611,842274297670353043),(1612,16644980913),(1613,968375087236792467),(1614,1040432681274720431),(1615,576527279267217495),(1616,9187564043226314096814),(1617,9187577545776577298584),(1618,12550791315),(1619,128658296397871),(1620,4243237584543737667631),(1621,495422350444249105),(1622,136905507012792),(1623,1008919573410086987),(1624,131955220668523),(1625,9187527987483609186358),(1626,136905037258937),(1627,58830046748731),(1628,4243215040154167599151),(1629,16712081601),(1630,12550807706),(1633,117659959230487),(1634,8633913996085943459883),(1635,66526963794000),(1636,8264979098123574673466),(1637,8264843986837359870045),(1638,517946396499173414),(1639,102265050841115),(1640,963872585039691799),(1641,106115422945434),(1642,3154354193),(1644,66528171712537),(1645,9150620988537844391975),(1646,1085495067438088337),(1647,13087752347),(1648,495439394686681135),(1649,531472588544073766),(1651,126457662529583),(1652,133606434889911),(1653,576496490458308633),(1654,64684246648837509428469798),(1655,1008919572671488015),(1657,123155772080142),(1658,3154296849),(1659,136349911810070),(1660,75264155684702797849788610),(1661,133055269232695),(1662,70730646445173506249973774),(1663,128656685785135),(1664,136355549028417),(1665,106114617442449),(1666,1008906382558888023),(1667,1116978477548625975),(1668,6899915550115562381482),(1669,4169428061659769200654),(1670,1099011913835569335),(1671,50582501416986),(1672,130305953226799),(1674,14765482138),(1675,130307631538351),(1678,3154329617),(1680,1171515),(1681,995398333932773533),(1683,576527830432440367),(1684,102816284008587),(1686,13623853115),(1688,75264635291046463315312792),(1689,101712409403439),(1690,96218677125262),(1692,1058442681200525451),(1693,8523413693231168536719),(1694,113811198886023),(1695,102816082436238),(1696,1121530462734844057),(1697,8855364996965891506230),(1699,1094498968627724434),(1700,96768768655375),(1701,106114684526745),(1703,136905507086556),(1704,106114617417881),(1705,752167662586880050),(1706,133056813293750),(1707,4722902446963457187863),(1709,9150548930944343949422),(1711,20273039378030599676356903939780853778),(1712,132504171708573),(1713,1085484071852195997),(1714,8523413689380864647334),(1715,1094507216374653135),(1717,435798722628920782728800772188),(1718,1035945569489346646),(1719,96768768688187),(1723,8707696439098837221464),(1724,1121529913046384852),(1725,864791189852258333),(1728,14765482162),(1731,12550619275),(1732,16242262139),(1733,1089999761275011182),(1734,1008906378532282394),(1735,12550643851),(1736,15772115100),(1738,102816283852946),(1739,8855364976077251027036),(1740,2596450516863723903036167702200349),(1741,2386434293375775851967446876157194797878362141),(1744,128656685883470),(1746,8634085103189264957519),(1748,131955220668463),(1749,9150404794861318774800),(1750,74960116079538558556667951),(1751,7600923328665922953231),(1752,136351992701082),(1753,73148867577753135123136622),(1756,55617339886204340199088142),(1757,129205167112348),(1758,5301985309),(1759,134702188167317),(1760,105563585773582),(1762,62264992948950268467675183),(1764,85772310036623),(1765,131951865233435),(1766,113259361820719),(1767,569517707998579937309006938246),(1769,6789226038333284933646),(1775,1080949679992725551),(1782,6789226038333284933649),(1788,1053944575976980590),(1792,453131393819546643773136429070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91644d8c1d1121 0x1d141d3cc1f0db9 0x5b441480bd16f2 0x183c305824502c6) (w 0x50605e807b0282 0x1a52122c5e90f7d 0x215c6d085e91302 0xd3c01681128797)) (q (w 0x25f426085250342 0x22cc2c983cb0642 0xb0415e85f3023a 0x214410b81c7039e) (w 0xb7c170829d1136 0xf7c56943cb817a 0x117a1efc2190aa6 0x107c6d0896d0902))) (q (q (w 0x12065bc8cff0c0e 0xf7c113881f017a 0xcd40a083cb02da 0x6844be422780f6) (w 0x73c2f985930ca6 0x89c5a8887719a6 0x5b41ef816305ba 0x1ec19a81410796)) (q (w 0x120640f8480844f 0x25f42c98a1b0be9 0x318450986530342 0x2c6c36644878b0a) (w 0xa7424384808b0b 0x5b41ef8bb1044e 0xcd405e83cb02c6 0xb820a0c07b0282)))) (q (q (q (w 0x8641ef822782da 0xa746138b508797 0x1ec0a083cb1122 0x4844c04141866a) (w 0x1d040d787ba866b 0x12065bc8b1a87bf 0x31140358caf0731 0x226c3d182170d1e)) (q (w 0x33fc03d878105c2 0x121e0a087a1017a 0x1e843c083cb107d 0x121c0b681410d1e) (w 0x3a425c414180f6 0x121e03b87348797 0x5b45bc83cb1b71 0x33fc16e82df03f2))) (q (q (w 0x1ec0a08297017a 0x58c19a86d08283 0x1ec14b8b5a866b 0xcd619a868e8797) (w 0x1b12414c2df00f5 0x2d6c03d483f9636 0x131c40a8bb890af 0x20fe40a883e90df)) (q (w 0x2f45bc816310dd 0x21be03d816d1762 0x1e2434b8b891301 0x215c0b1886f0c1e) (w 0x215e03d882902da 0xcd63c083350e71 0x1ec414816d10ae 0x226c16c852a9053))))) (q (q (q (q (w 0x20a40a086e30a8a 0x89c03d452b80f6 0xcd44488d96844f 0xb842a685f7092a) (w 0x20a414e852b0282 0x2412113c22700f6 0x219a19ac5f306fa 0x139440f85a70bda)) (q (w 0x9dc2f985a31236 0x73c0e385371122 0x2f4414829d044e 0x89e295807b0282) (w 0x65c554853308f1 0x89c0e28d4b0376 0x5046dd807b0282 0x16dc3c641c5844e))) (q (q (w 0x2894070800e844f 0xcd42fb452b84de 0x25cc0a081cf032e 0x1ec0e2829705ba) (w 0x1dcc6cc86d88283 0x71639486f30f5a 0x137c19ac3c50af9 0x1b5a26fc77d0aa6)) (q (w 0x15942d3c7271486 0x58c26f860b0c0e 0x12dc65d881b05c2 0x22740eb80bd0432) (w 0x2da40a084b700f6 0x20a60a084b703ae 0x206c42bc8910c0d 0x219e44e8973053a)))) (q (q (q (w 0xb74437c29d1ab5 0x1a4433e8d9890ff 0xf0433d86810d0e 0x73c2fb8495098e) (w 0x21fc0e282df02da 0x1ec0a084b7017a 0x1ec0a084b710de 0x1f5c34b41c5919a)) (q (w 0xb7c16e816d03f2 0x183c44883df053a 0x1ec05e8867038a 0x23340a0889d096e) (w 0x12dc0eb8b691052 0x86412e46918282 0x17dc2f9841111e2 0x1ec34886e30a8a))) (q (q (w 0x19c68546e38282 0x1c54341873d0e82 0x17cc48d88870bda 0x181c0e381cf042e) (w 0x12dc40d82e103f2 0x221c5cb48299122 0x20a43ea81c7039e 0x58c4b982e1053a)) (q (w 0x1a4403d80bd0282 0xd8c48248678dc6 0x73c0cb85f70be6 0x17b447f436385ba) (w 0x15342fb849518ea 0x224425b81d710fe 0x2f414e882905b2 0x1a44371886706c6)))))) (q (q (q (q (q (w 0x75c682807b0282 0x1a460a08867096e 0x219c348855f0de1 0x50425b81d7017a) (w 0x86443f41d78dc6 0xb742a98d768d23 0x1a44122844b0432 0x12dc6c88cbb1036)) (q (w 0x1ec0eb881d0282 0x182c68388968d23 0x1ec40e8cbb0d22 0x1e6c3058d9a8d23) (w 0x1c7c37587610f22 0x32ec05e86910d9e 0x75c40e8141096e 0x34143c7469180f6))) (q (q (w 0x1ec25b881d0d22 0x9343ca46918282 0x207465d8141096e 0x2f434885650bfe) (w 0x20746c8424d80f6 0x1b8c12687a08dc7 0x1ec05e86910aca 0x12dc6ad424d83ae)) (q (w 0x91440484848d23 0x73c2f985a30d22 0x352c40d889104ee 0x1a4625b8c2712e6) (w 0xa745a883eb05b9 0xfac44881c487d7 0x75c0a088cd0d22 0x169a0e2c24d00f6)))) (q (q (q (w 0x1a440e284850bd2 0x1ec0a084b7119a 0x14cc56a41c5849a 0x309c6a5873b032e) (w 0x309c42b43eb9b22 0x14ce45d8158890b 0x3742e285e9090a 0x714390878f0f42)) (q (w 0x12dc12683eb119a 0x7160eb807b0282 0x43434141d78796 0x16f46e9806702ae) (w 0x55e5a88d891022 0x9360868ccf0f55 0x55c48d8bcd113a 0xb7c0b682dd03f2))) (q (q (w 0x25cc2fb85f3092a 0x335436c4157852e 0x5b40ab860f0d2e 0x2f414b897305be) (w 0x73c1b188cd038e 0x5044b981d705ba 0x55e03d81c5052e 0x5b40ab88e50e09)) (q (w 0xa5c4b984b705be 0x5060a0807b038a 0xb7c0b68cd50d1d 0x71414b89730da2) (w 0x1ee0a0870700f6 0x5062f285ed0e85 0x1a920abc7db0d49 0x1a920e2c6ad07fa))))) (q (q (q (q (w 0x16e43e141d78bda 0x34c453b43638e52 0x17b438a43cb8b52 0x1ad431986b687d7) (w 0x2812242c6b90d56 0x1cba2d3c44d01a2 0x2be4086811d0c8e 0x125453b875a8c67)) (q (w 0x169c44186330b6e 0x75403d86a70e9a 0x1a62319c4b70976 0x11342de87c109c6) (w 0x1b8e67a868c8d23 0x62c65546918d22 0x344139868d0de3 0xf2c34887ab8192))) (q (q (w 0x7e425d81d500f6 0x12dc2d386e28797 0x7e425b83cb0f56 0xf2c6f686788797) (w 0xc5416f81f902ce 0x75403d829916b6 0x59c52f43cb8976 0x1a4467a869a8d23)) (q (w 0x1e5a3d5c0d10b6e 0x1314271849515a6 0x1eac271c6910d1a 0x12ec0ea807b1802) (w 0x1eac2d384e28f57 0x12ec0ea807b1802 0x16dc1ff81da89c7 0x1a7c35786a90d7a)))) (q (q (q (w 0xf2c60084e30d66 0x12dc25d81d500f6 0xc5464782de83b7 0xffe25d83cb8532) (w 0x16dc271c9950d9d 0x34435e47ab99ee 0x267c36748098b6e 0x30043d588091023)) (q (w 0x12ec0ea807b07fe 0x1eae2d3815687ff 0x1a740eb849b0499 0x300440887ab01a2) (w 0x255c6d8424d8976 0x202651786b68f57 0x20240688a2f0f29 0xf2c1268c830f56))) (q (q (w 0x12dc0ea807b07fe 0x1b620edc4bb03b6 0x1ec35c879714e6 0x9362af84bb03aa) (w 0xb7c16e821d02e9 0x1eae6b38c5e87ff 0x1ada404c6d50dae 0x1e52408c6b50f56)) (q (w 0x204406887930f56 0x12dc1268809132a 0x1ec0ed85650ad2 0x9323d5c4bb03aa) (w 0x12dc3d5829916b6 0x20543a0424d83b6 0x233434b8c8300ce 0x59c10c855f03aa))))))) (q (q (q (q (q (q (w 0x1d023d5c2df05ba 0x1ae40688c830fb6 0x12ec0ea807b119a 0x250426f48098abe) (w 0x1ec60082190aa6 0x1e5a26fc4b70976 0x1eac13b84df1012 0x157c30284b703aa)) (q (w 0x2592126c24d03b6 0x13c42428803089a 0x15942b484b70b8e 0x75403d824d0abe) (w 0x76e31981db0976 0x1b32126c0771585 0x137e58e8485933e 0x18ce356845b0f19))) (q (q (w 0x47426f8bb31b7a 0x12ec0ea807b1b62 0x1eae03b883e89bf 0x1eac3194485890a) (w 0x75403d84df090a 0x75403d83cb0976 0x5f462f43cb8976 0x12166d48cbb19fe)) (q (w 0x1e1226fc5e915f5 0x16cc2da878b1272 0x320c0768da10c0e 0x2ec23d5c78d116e) (w 0x1eaa404c85102ce 0x4cc09a811d163a 0x20223d5c2991b62 0x202626284c9092a)))) (q (q (q (w 0x1a442a9821911e9 0x202625d8809034a 0xff4408c45b0e89 0x1eac4048633038a) (w 0x75403d82991346 0x19e20e2c3cb0976 0x18cc1dc869b08b6 0x26f23d5c4c5098e)) (q (w 0xb7c16e816703f2 0x71624283cb038a 0x12544dc83130ea9 0x229c3a5809d098e) (w 0x7540ed81c51716 0x71662d85f6813b 0x76e39b84b70e69 0x25621e5c8110d49))) (q (q (w 0xc72242c6ad170e 0x3443ed480986da 0x18cc1db87de9023 0x1f7e25d84c5098e) (w 0x1ad2113c2270efd 0x16dc367481d889a 0x16dc3e148298dba 0x117c3ab48678f2e)) (q (w 0xd6c5fa875490df 0x104c062487f86a6 0xb6a453c14d02a2 0x1f6c39a42db842e) (w 0x22ee166809c915f 0x1eda45ecb7b115d 0x1f12465c5b30b6a 0xee434c48d98b76))))) (q (q (q (q (w 0x23643dc48e58f16 0x117c3e048d99196 0x185e30b878c91db 0x1f0447ac5bb0f69) (w 0x1e142dd878a91ff 0x241e2f68734920b 0x117a493c5ed0e81 0x30e460a493995d6)) (q (w 0x18e429e49419392 0xbbc1b4800e92cb 0x1ae4226879692e3 0x268e6048794933f) (w 0x26a636a85c10d9d 0x26c6352844d0e6d 0x24404b83490081 0x26ce1be8c308693))) (q (q (w 0x317a3e4c1d50f91 0x2cc62b49bd9976 0x274e2e28ce2937f 0xaa246ac5b711a9) (w 0x179449942a99b1e 0x53e118814e9267 0x2d62489c3051225 0x179432549d78ace)) (q (w 0xb4627782d08c97 0x1ff2277c60b0b9d 0x149c29445cf8bc6 0x94e2f282528a53) (w 0x24ca2d2c60b0b49 0xbf448947fd8b8a 0x230e30688c29227 0x192a499c5c113ad)))) (q (q (q (w 0x183447c464b8b8a 0x7f610d81fc91f3 0x275e34685b70d35 0x1ce24f5c5ed0d05) (w 0xbc42cc49ed8fb6 0x281652b876093e3 0x2f3450dc1c705c1 0x2956115800e9443)) (q (w 0x295e39b844b0e71 0x1f3c3da85670f11 0x66c454825494f3 0x1ef42b087b694f7) (w 0x2a266b6879494ff 0x2a663cf85670f01 0x2a7e39f85610e79 0x1e7a553c9810d2d))) (q (q (w 0x158c3c24ab18fd6 0x2b962f6873c95b3 0x1cf257cc9810d25 0x1e8a57dc7410ab6) (w 0x2bf63e187970896 0x3262587ca570e89 0x326a58ac2e11442 0x136c3f74b258456)) (q (w 0x340588c1a9657 0x9946404b4781e2 0x2d2e1178c9a9693 0xd225a8c0791a71) (w 0x1e8a5acc1f30392 0x156c32e4b5f9562 0xedc55c4b658cce 0x2d9e0d18abc9573)))))) (q (q (q (q (q (w 0x1d525b4c1bf1799 0x295415f4b6b8bd2 0x2e161168d4696df 0x21225c3c5e50f15) (w 0x7e45514b898bda 0xfbc2ce4b8b85ae 0x2da44a78d8887df 0xb5a2cec05700b2)) (q (w 0x1d622b8c4c90ae2 0x1cba4a7c7550bc6 0x15c43034b698bda 0x45447181108ae3) (w 0x2e7e051865691c7 0xc225d4c1790225 0x152459b4a37946e 0x1f4e3e98b6e9767))) (q (q (w 0x2d3a4ecc0bb13b1 0x2e943a54a399472 0x2b6656c87b2969f 0x2f1e2b085670f0d) (w 0x32a43ac4ad995b2 0x2f463aa87530e5e 0x254a5ebc0b71879 0xa4c3ec495383f2)) (q (w 0x19ae33585f497b3 0x44a5edc1991a79 0x6cc0fb4be19452 0xc0c2a58a0e97c7) (w 0x247e48f8ab2941f 0x16821f7c5ad07dd 0x2fd61178bf387e2 0xd425fcc2a504e5)))) (q (q (q (w 0x1fbc60a403d807a 0x30661a0832a86a3 0x306e17e82ed13bd 0x1f6260ec4dd17d9) (w 0x62c6664c1f8502 0x309e14f85e09847 0x10442cf4c318a2e 0x6fc2ba459f880e)) (q (w 0x30d63ba83088aeb 0xbcc178800d1679 0x30f606381129873 0x1c9a620c54500b5) (w 0x23ac38b4c458b72 0x32c42ae87ba91d7 0x1dc58580bc98af 0x16e44b54b0b80c6))) (q (q (w 0x1e342da878498b7 0x318e1f089ce98bb 0x25d2634c5c312d5 0x1eac637c7a1195e) (w 0x31f6067899a98eb 0x1efa640c0cf0fb5 0x158c3aa4c45988a 0xe0c51a4c8d8e96)) (q (w 0x2bc61c18af0946b 0x323e1be81971469 0x32fe00280b31b9d 0x315e6588c570f0d) (w 0x2be2658c3f10465 0x22ec05e885d02ce 0x170c38e4af98f3e 0x2cc4e14cc18f0a))))) (q (q (q (q (w 0x176c27e85989387 0x1664658859a999b 0xd6c1554a27944e 0x1e04658c7a10557) (w 0x335e56e868e99ab 0x37e2671ccb70f75 0x34043ab4ce5854e 0x32bc505488d911a)) (q (w 0x1b42505c7a10da2 0x273a678c7a112f6 0x260a67bc2a7113a 0x1e0c36686570146) (w 0x195c1c888148caf 0x172c19b839187f2 0x33dc24884c7098a 0x4bc153889d18de))) (q (q (w 0x1e042b187a08caf 0x160c24a86569a03 0x34162598419112a 0x164c683cd170be5) (w 0x3a40cd8c6504ea 0x33da685c4b300f6 0x13142e58453173e 0x2bb40978331115e)) (q (w 0x10643c087830f1a 0xa9c44e8583092a 0x2e7e68284b3112a 0x2bb4689c5531231) (w 0x131c1d783b719c6 0x22546378b9f1a0a 0x110268cc4950966 0x2bb42f78a450446)))) (q (q (q (w 0x33dc67183e10b32 0x346427684c7076e 0x225424a8b9f18de 0x227a111cd050966) (w 0x18cc03d8d0b0a32 0x2154576831f098a 0x12cc24a878118ba 0x31762a28ae8973f)) (q (w 0x12c254cca9905f5 0x2ad4272838706ce 0x17bc631896299ef 0x258e2f68495156a) (w 0x12cc44a87a71532 0x292254cc2230bda 0xe442484a498606 0x131c2e58337091e))) (q (q (w 0x10642f6812f098a 0x23021c8c583092a 0xe4268cc545042a 0x1ed268dc4bb112a) (w 0x1f0a68fc5b508be 0x273a68fcd1f08be 0x153455a49cf8bda 0x2b7c4e74d258446)) (q (w 0x291456fc7db0192 0x29e43034d2b8a8a 0x17b425d88951a56 0x2e7c6958d1e9a5f) (w 0x12ec44a84951a5e 0x346c25784ad0612 0x88e69282231532 0x100254cca8f0da1)))))))) (q (q (q (q (q (q (q (w 0x184c3ab4d1f8bde 0x270c41d4d258c1e 0x101c5a94d2b887a 0x333666684409a5f) (w 0x21cc69585a91a5e 0x2d4a697c4b3054e 0x16a469784ed06ce 0x338c3c44d2f8966)) (q (w 0x31bc692809d16aa 0x20c458981f1017a 0x13b42cd840104ca 0x34bc576851d0a36) (w 0x21cc13b82a7092a 0x12cc11185a90bb6 0x2152111c22313ee 0x32dc4014ce3996e))) (q (q (w 0x32de637860b0f1a 0x34be3c686090f11 0x34de3df86090f75 0x34e63c0860b0f19) (w 0x6bc250860b0f41 0x1a6a6a2c2a7017a 0x195a6a6c6090776 0x160c24a8419196e)) (q (w 0x3566111856f0966 0xfbc6aeccbf0465 0x33dc57884b1080e 0x12cc52482a71ab2) (w 0x195e44886569ab3 0x29e43f2c8910fc9 0x33dc40f84b319ee 0x106424a85830cae)))) (q (q (q (w 0x35666ac86578966 0xb840b3816318e9 0x356425984950426 0xb40d04c758446) (w 0x146418f84410a12 0x2cc52284409acf 0x166459e85a10bde 0x318c5768d6709da)) (q (w 0x22746ac849518ea 0x88c24a8cb7054e 0x1f7a631c56f0966 0x22446724c759122) (w 0x338c6224ce598ae 0x12cc24a8c6319ca 0x338e10c8c5c98c7 0x31d43908c810d61))) (q (q (w 0x338c2598d51092a 0x36a43f24d6795da 0x2ad42728d1e8fcb 0x359c05e87e5103e) (w 0x2bb467184b3054e 0x88c6ac8c630fcb 0x2f545e488ac98c7 0x12c44a884ed0336)) (q (w 0x12cc5248213146a 0x31bc65b88ba92a3 0x12cc24a8951017a 0x2f2429149518ade) (w 0x254467b8d1f8a8a 0x31ba4a8c4b31492 0x125425988910fbe 0x359e14b8c0e9ab3))))) (q (q (q (q (w 0x2746374d599ab2 0x12546ac80bd1ad3 0x35662598891059a 0x1a3c58d80311615) (w 0x1b4456f89810656 0x12541c8812f0f02 0x356467b88911492 0x12cc1118c6312a2)) (q (w 0x25461098d608723 0x12cc16684951ad1 0xe446318951017a 0x12cc24a8cb70446) (w 0x2bb24a8c2230ade 0x88c4a88adf99c6 0x31d465849518722 0x2a5c24a8ce5173e))) (q (q (w 0xe44259889118c6 0x340a54bc9510446 0x335c3c04b0b82ce 0x12545858d971616) (w 0x1fac57c4b0b9122 0x1e043d1812f12c6 0x2c2c05e809d0f4e 0xe4416685ed152e)) (q (w 0x2544448822318c6 0x34ac22043918966 0x146c27e8309080e 0x28344fa84ed070e) (w 0x16a443985db144e 0x88e15382230722 0x30aa1c8c461109d 0x33dc57844618506)))) (q (q (q (w 0x257c3a549519492 0x27f44c982b292c7 0x1e7c09282c907c2 0x1d3c36887a31532) (w 0x2ac2159c5ed0f4e 0x346c1594993867e 0x12546828cf712a2 0x132c20684b10886)) (q (w 0xcfc5af42b38446 0x22543d38c6f15e6 0x110c24a84c50bda 0xacc57684cb112a) (w 0xe4450542b38446 0x335219fc223092a 0x254219fc33f0956 0xbea1c8ca83095e))) (q (q (w 0x22443d385ed19ee 0x1e041c887a30aba 0xbee111833f0966 0x1e8c17d899315d9) (w 0x12cc3d383911122 0xbee2f68223067e 0x88c24a8cb71401 0xacc2b782fb0976)) (q (w 0x264e44884c4867f 0x110c24a833f0976 0x195a19fc2fb0446 0x11f44a8807b1ace) (w 0x88c2068a490962 0xcfc17d84bb0566 0x27458580bc8caf 0x12bc54188910fca)))))) (q (q (q (q (q (w 0xbec25d833f0cae 0xace15982cd0446 0x16a4231840d16a5 0x119457682230566) (w 0x1dc2111c2230566 0x4bc2f7853509be 0xbc4177875f0b32 0x88e24a822305e6)) (q (w 0x1d2c3aa897b0d8d 0x1cd424a897a8567 0xbee11186c50e7e 0xcfe40f87e90f09) (w 0x2aba232c80b0d09 0x18cc4b146579286 0x6740f647e58f02 0x258e099800e83db))) (q (q (w 0x316c38a4a0b826a 0x1d1439a8a278e7e 0x67c0768948952f 0x191c02b89629533) (w 0x1f643474ab1979a 0x1ac463e868e95e3 0x6ac1614af38e42 0x2be656883628587)) (q (w 0x2c2e193819d0a15 0x195e4a189630cad 0x258e09a8133116d 0xb825afc1630545) (w 0x7e45c64b9f828a 0xe1c1be887c98c7 0x101c2088d0c98df 0x1ed40c9872898fb)))) (q (q (q (w 0x32c626287808327 0x1d0265bc4111945 0x1a43414cd588be 0x2a5e4218a9699c7) (w 0x31a639f8c690e79 0x3352500ca010e71 0x1ce424a8a0113c6 0x2a5c63485a91086)) (q (w 0x12cc38a87351086 0x42c36248438446 0x289a500c7350e7e 0x12cc39c87450c16) (w 0x2802513c2230e6a 0x2a546344a018446 0x28042578aed1356 0x16a465d87410c1e))) (q (q (w 0x1c5439a8843144e 0x210e11184b30e72 0x1cd424a895119a9 0x35724a8c2230e72) (w 0x12c420383ef081a 0x12cc5248cf712a2 0x23a462e49519086 0x280639c87450c16)) (q (w 0xa0c4a88aed19aa 0x210c39a84950e5e 0x12cc39c87450e2a 0x121c58d4a278446) (w 0x254456f8cd4890f 0x1ce439a8495144e 0x27dc42182230966 0x28bc3aa48439086))))) (q (q (q (q (w 0x1b744bd87be92a3 0x114c06a8d5e944f 0x13140ac85cb066e 0xe1c6154453998e) (w 0x33c4ca4a978706 0x114a634c6ad15bf 0x1e0c3c686cd0246 0x1064663c7811b42)) (q (w 0x12cc24a88950b06 0x2a5e1418a9699cb 0x2a5c2588411086d 0x12541598495144e) (w 0x25aa159cce50966 0x25ec36c4a27912a 0x33c45da84c7076e 0x10641598cc7112a))) (q (q (w 0x12cc44a8583092a 0x1c8408586c28567 0x12cc159871d0e4e 0x2a5e2598cf68567) (w 0x2ed607a845f0f4d 0x16125abcb570e41 0x8846a987f900c6 0x1ec63784b107de)) (q (w 0x1e34366871d18d2 0x31a65248d1e8b0b 0xa0c631cc6305ad 0x34fc34d4c6f8382) (w 0x48c58d898100c6 0x1ae2637cc6f0dba 0x1ec5da86d915be 0x225424a8c6f017a)))) (q (q (q (w 0x12542c28c6916ae 0x12cc1598a971086 0x1254634886e8b0b 0x2a5c2c2874f0e96) (w 0x1e8a159c4b30566 0x1eea07ac7a701ea 0x1bea2c2c45f12d6 0x67458581b317aa)) (q (w 0x28bc34a46fb8cae 0x33fc0fc81ff0a26 0x14a2437c94d05ae 0x21bc3008c4506b6) (w 0x3d2294ccff0986 0x1c8207ac5290fbe 0x1f9407a872d1632 0x225437d80bd00f6))) (q (q (w 0x14a608e8bae81eb 0x1e0c3c6871d08a6 0x160c20c87811b42 0x22546d24453912a) (w 0x22545d58585103e 0x2bb407a881f08a6 0x125442182b30956 0x16165be86b688a7)) (q (w 0x161437dc81f144d 0x161437d87268b0b 0x114c05e807b0fca 0x2bb4255849501ea) (w 0x210c15482b31086 0x32344a840f58566 0x3d41548881112a 0x3d642182b30956))))))) (q (q (q (q (q (q (w 0x1e02159c5e90d6d 0x16546ca445399e2 0x18cc658458587e2 0xffa37dc7811a72) (w 0x114a1ffc4b30546 0x12541ff88910fbe 0x2e3a1ffc4b301ea 0xffc03d84538416)) (q (w 0xffe259884301ea 0x1f7e07a8219185d 0x59c37d87ab15e5 0x12543ef8891128a) (w 0x1bee07a83ff0966 0x1bec0b1885d00f5 0xffe25980f507fe 0x1bee0e0820b1719))) (q (q (w 0x194c1f889bf1b9d 0xfbc15f8d9508fa 0xdf41c3853487df 0x28323d5c3670962) (w 0x1eac52483ef0b26 0x2a5c37d807b0966 0xffc259884301ea 0x3d642183ff0552)) (q (w 0x16a45a9840d196d 0x73c5c643ef8966 0x1ec1ffc1b313ea 0x3d442184b307de) (w 0x333432980ee87df 0x29245a98937080e 0x72c1608ae30966 0xe1c4d58873053a)))) (q (q (q (w 0x210c1f78cbb0be6 0x1ea1f7c0f50b52 0x2c4c0e58ca3171a 0x12bc25585a91356) (w 0x2c4c5cf82c0881b 0xfbc4fa840d0396 0x3d642180f50b52 0x158c2618a631231)) (q (w 0x2eac03d43ef87b6 0x1a0c1f78cc9081b 0x1cfc2b187451332 0x1cfc1ad8cd50e72) (w 0xbec2558aed0e72 0x88c24a8735113a 0xfbe2f48a3285f7 0x2fd43238a3b1799))) (q (q (w 0x191c02b8bcc8df7 0xa945a5800e80af 0x2a64107807b10f2 0x31f41168a35146e) (w 0x29a23d5c3830966 0x3ac09b47df845a 0x342c02b8aaf0fbe 0x13b437d47df9532)) (q (w 0x292425887ab0fbe 0x3d417d8c7d0966 0x1eae03d82a48df7 0x12ac5588bbb18f6) (w 0x3d417d822d0df6 0x346424380bc85f7 0x26043418cd50d8a 0x12543628cf70246))))) (q (q (q (q (w 0x12cc39c873505f6 0x165c22044878446 0xa4c35280e918b2 0xe44522805b04ee) (w 0x1d1407a85451402 0x2bb466a82230966 0x12cc39c8487095e 0x88c24a87350e5e)) (q (w 0x33a407a439185f6 0x131217dc2fb0722 0x27405e8d670796 0x125425987390c16) (w 0x3d417d8745059a 0x11f422043918446 0xa5c2768503090f 0x2c940758bf5157a))) (q (q (w 0x2d4c5248d950b0a 0x28822c2cc7d045a 0xbec25985851a46 0x33a407a8391045a) (w 0x1cd217dc0f50722 0xf841f7439192f6 0x176c69583410882 0x12bc57689ab10e6)) (q (w 0x125439f83910d8a 0x88c39a82fb0b52 0xd044fb82fa8683 0x2a6402b865a8683) (w 0x16a468683f11316 0xbec1a0898b121a 0x182c62d40f581ea 0xbec29a877085f7)))) (q (q (q (w 0x16a43be84b30ece 0x256c2cc885b0bde 0x34177875f0e66 0xbcc00382f10016) (w 0x1f1207ac22301ea 0x1cb2111c5b90b7e 0xbee111872b0b66 0xd063c685630f7d)) (q (w 0xe3e248838f098d 0x7da1c8c0eb001d 0x8ac135800f004e 0x16160138c9287e3) (w 0x854449892b0f89 0x5bc3e0824109b2 0x1aec1d783b50672 0xfb420e80d1119e))) (q (q (w 0x187c33786590c92 0x28c05e861d0002 0x12541fd849f0f4a 0x1dc03780730d32) (w 0x26044bd810b0926 0x1ebc3bc81591636 0xd6c09186f50eee 0x42c25987a48003)) (q (w 0x43db88c50f16 0x1f02000c78b0f6e 0x906307810b9976 0xce648981cf16e5) (w 0xce43bc884f15a5 0x1de44da8bfa876b 0x251c23583d70b5e 0x2f8c05e43ed8ef2)))))) (q (q (q (q (q (w 0x165e0f980bc893f 0xfb432ccb1b0db5 0xf7434c8069076a 0xed625a878b076a) (w 0x251a1eec2f313e1 0xc463c43ed85e6 0x19be6a783b48063 0xf237dc0c902b9)) (q (w 0xce4427403d865e 0xf74252892d07da 0x1474427432f8b52 0xf7419784630bb6) (w 0x5ac44d432f8b52 0xed4197866e8673 0x7c401481f2876b 0xd6c67e87948053))) (q (q (w 0x118e1ad872687db 0x19be0ac87db199d 0x78a3efc0670d19 0x7044b247e58bfe) (w 0x21be56f86ba9087 0x22060b3816d0db6 0x1d62449c4b719f5 0x233e0fc820113fe)) (q (w 0x9660f2825916f5 0x1dc30286990406 0x962486c8930f16 0x5b446780770c0a) (w 0x1f04449878b121a 0x33ec234829d0c7a 0x96611182470362 0x233e111820b13fd)))) (q (q (q (w 0x58c34c8a1d0db5 0x96405e88cf02da 0x74a12cc8930f16 0x355c4c148cf8366) (w 0x1d0c2fe86db114a 0x14e46968742921b 0x1ec52481b70552 0x146c27585db0bde)) (q (w 0x12cc12381b1061a 0x125467d822308d2 0x1ec635890c8553 0x12cc12382590eb2) (w 0x1de41548aed19f6 0x19b2154c5f704b3 0x9643bc82a90aae 0x26e427542a98446))) (q (q (w 0x6c412c82a9061a 0x9661118cfb048e 0x33ea154c99b0d31 0x2dec3c5490d8966) (w 0x96435d80cf1126 0xe144d58c309227 0x145c10a8bdd0afe 0xb3467d82230ef2)) (q (w 0x6c448980bd04b2 0x11643244223848e 0x17f4264493788aa 0x25962fe82d692a3) (w 0x262e1638c6b0e85 0x1bd449b8ceb149e 0x259448980bd0bfa 0x1aec140890d0f4a))))) (q (q (q (q (w 0x1ebc3bb824704b2 0x117c1b989c09333 0xdce1db86050c9e 0x2f42fe898b19d5) (w 0x17141b98a4f1226 0x1e943e089650dea 0x96435d8281121a 0x91c2e188930f16)) (q (w 0x1e9422c89990f5e 0x1f0412c86bb121a 0x88c3e083b70992 0x1e94449878b0bfa) (w 0x224c3c582a9121a 0x88e12c86bb019e 0x2f431a81ed16b1 0xaa634c806300ee))) (q (q (w 0xdce11188810eb1 0x6c41b982a9105d 0x96435d88930f16 0x266c34c82470446) (w 0x1aec06788930f16 0xf4443d422384b2 0xaa62a9893a84b3 0x24ac4f185af128e)) (q (w 0x190a12cc77904b2 0x96612c83738966 0x9dc0fc82550179 0x117e031815c87a3) (w 0xb5458f83d105a5 0x319c213839a87a3 0x1dc12c87c10c0a 0x1aea12cc4b50f16)))) (q (q (q (w 0x1e2c12c816f049a 0x1362213c799096a 0x10541ec8309094e 0x35045bd80c9022a) (w 0x1aec112829b08ea 0x88c3958779049a 0x109c3cc84b50f16 0x936259879904b2)) (q (w 0x7c45d081b709d5 0x66c12cc20d03da 0x2e8220ac2230e56 0x16141f8805518fe) (w 0x30540e381cf1142 0x66c59f825504da 0x266c06886ba884f 0x105434c84270536))) (q (q (w 0x1cac3bc84b30f32 0x2f425a878b0446 0xfd2126c373049a 0x2d5438843738812) (w 0x9342598360882b 0x22ec1008758849b 0x1e94111872b0bfa 0xd3c2f04427849a)) (q (w 0x25403081768c6b 0x131c24a8d1480c3 0x56408e812f0e86 0x18f43e083c10bfa) (w 0x1e94111872b0536 0x193e3218699049a 0x2cec5d081c309d5 0x228459f826d01ca))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c03b80bd0336 0x190c111872b0ef2 0x16bc0d2830890f7 0x126c36d85df044a) (w 0xa6c12687a50ef2 0x3052440c2230e56 0x1ec28088a1037e 0x224e14d85e1075a)) (q (w 0x27a2486c60113a9 0x8944868893078e 0xa6c12687790bbe 0x1cac40b865f1102) (w 0x193c321841b0446 0x9343848c0b0842 0x18c43d84430832 0xa6c20c842102ba))) (q (q (w 0x88c395824d1816 0x5845a243c78e12 0x23243a189830db6 0x88c395829b01c2) (w 0x193e67a86988837 0x38459f87110836 0x1084321829b078e 0x1cac20c87091816)) (q (w 0xf1e221824d0446 0x106e12681d500f5 0x1dc210c4b70f15 0xb5a43dc7990e13) (w 0x1aec43d815d01fa 0x22ec3ac83c70836 0x1e94111872b0bfa 0x172416b441b849a)))) (q (q (q (w 0x17f445d87590f8a 0x131a2e4c2230e56 0x2f243dc3b10932 0x1e942fe88bb181e) (w 0x1cac3ac8299049a 0x82c62848818446 0x23640cd897d09d6 0x22ec05e856f1102)) (q (w 0x88c39585fd0eb2 0x1d0a440c24d0f4a 0x7d403181b3102a 0x84c46c819b03e2) (w 0x22ec05e88810f82 0x1e94111872b0bfa 0x42a449c759049a 0x42e3ac88931102))) (q (q (w 0x7f4182845d197d 0x244ec84b70112 0x1de45c6488184de 0x9bc44088938472) (w 0x95432181f30332 0x1bec3bc82230e56 0x32fa440c1f300c6 0x1f4458248c9896e)) (q (w 0x3c64d89d91192 0x6d4574857d0af6 0x190c0cc88810396 0x1de4111872b04aa) (w 0x2326075865e9103 0x7d460882731876 0x1cac12a86431102 0xd5a440c7790446))))) (q (q (q (q (w 0x1cc59086490a82 0x1804302815d02b2 0x1ebc210845508b2 0x9343d286f50eee) (w 0xd5e0d587c10c86 0x954210c4b70c85 0x11563bc82230e56 0x11543c583b71455)) (q (w 0x70c3a187bd06ae 0x197c22f81f3037e 0x1e9408580ed01d6 0x190c07486bb049a) (w 0x1de4111872b04aa 0xd5e44087c10192 0x1cac1ab823904dd 0x115645f80090446))) (q (q (w 0x2422a80531125 0x88c395835704de 0x2c94690874280a7 0x9cc0cc8053001e) (w 0x1cac12a864306ae 0x17da22ac7790446 0x12dc3a1878b0556 0x7cc0e581b70f7a)) (q (w 0x14c0078b2508aa 0x190c1ab82730332 0x88c395877904aa 0x9560e388a080a7) (w 0x20c02982230e56 0x3b446442ab8842 0x11560e3858486af 0x190c0cd826d1676)))) (q (q (q (w 0x1cac3bc82ab06ae 0x1a62155c0530446 0x14c0ae8069041a 0xaae06482ab0f16) (w 0x1ef436d84b70001 0x8e46c388f3026a 0x13a413786010012 0x1cac1558b3f0c86)) (q (w 0x2bb2000c5fd0446 0x5ec23481170c6a 0x2b4452814d02a6 0x40078b25016e) (w 0x190c10681cd05aa 0x9cc59f826f0332 0x1de402981f90556 0x42c166824d0bfa))) (q (q (w 0x1d0a000c2230e56 0x1cac00082650c5a 0x117c51e40538446 0x88c39582750192) (w 0xd6c29a87bc8557 0x1e2c24a897506a6 0x13a43a184b70bee 0x88c395819b0c86)) (q (w 0x15040e58d6e8a83 0x9dc2fe88e90e86 0x14c15580010216 0x7cc03e869880a7) (w 0x1f0416b81f90412 0xb046528b990cbe 0x17f43bc80530366 0x14e085800104ee)))))) (q (q (q (q (q (w 0x9dc2fe87791715 0x14c0da80090216 0x229c36d407d8002 0x1e4026817b1636) (w 0x42c166824d00c6 0x88c39580010536 0x17f4474404d8012 0x42c00082770557)) (q (w 0x6d402681f28003 0x6029807d0002 0x2cfa026c0cb0c3d 0x236445080630df6) (w 0x2acc111872b0002 0x42c2fe81f103f2 0x1cac00088d90336 0x245462640538446))) (q (q (w 0x229427580ad016e 0x6cc0db81c9089e 0x42c2fe877905a6 0x9cc13a827700a6) (w 0x1cac00088d90336 0x85434c407d8446 0x574632878b00d2 0x70c60884eb096e)) (q (w 0x14c03e80c906ae 0x446c83610336 0x3c2000c2230e56 0x2002029c0030012) (w 0x86c12687a50bfa 0xf1c1b086430a2e 0x29c46e407d8f32 0x4a430c40a787f6)))) (q (q (q (w 0x1bd43bb83170c9a 0x1c403680a70856 0x1ddc3d7815902ba 0x1c440648b7b0dea) (w 0xef41df84c50002 0x1e941e385fd0992 0x231403e87c1049a 0x106c38840718f32)) (q (w 0xb043a1407d8002 0x100c04f88dc814f 0x43848710813f 0x193c064815d00e2) (w 0x1c600087110192 0x12c00d81a711bd 0x56c0f281e30142 0x3372025c23f02ba))) (q (q (w 0x108425b83610a2e 0x1c440ff869903f2 0x1e920d3c10b0002 0xdda11fc24d12a2) (w 0x4b430f866506b6 0x1ef40d581e70036 0xb1c3a1825d0582 0x180430286f50eee)) (q (w 0x1dc11f83af0ade 0x28408e810b03f2 0xc5e000871116f6 0x49c30e811f0c51) (w 0x29a08fcb7b0142 0x6c0f381ab055a 0xc5c5948b23023e 0x1bd43bb87af05a6))))) (q (q (q (q (w 0x7ec03b86050bfa 0x1c445bd811d0216 0x25fa00dc78b0002 0x1de4465857d0a26) (w 0xa5406680a4814f 0x194431b83f7014e 0x1ddc3d78b290c4e 0x88c39586050dea)) (q (w 0x1c440fd81f900e2 0x42c13b80a10002 0x29603d86ba8143 0x2dec00d80a10516) (w 0x1dc47283af0216 0xec41d980010e22 0x9343d2823f0f16 0x4388807702b6))) (q (q (w 0x12c16a401b8f16 0x1ddc3d7804b85ae 0x42c30285fd0dea 0x438880a180ee) (w 0x33e200dc01b0f16 0x103c2a2855109d6 0x1de449d8c430c7a 0x42c2fe82d704ee)) (q (w 0x29c25b8360814f 0x108400d823f075e 0x6e00d81a70036 0xf1c053c4b70f31) (w 0x18404c411f8036 0x1840288a1280c3 0x110405d8a390cbe 0x1cac1958c53127a)))) (q (q (q (w 0x1c408582cd0446 0x49e000824d00f6 0x2d840d3c82b1425 0x143c5807700e2) (w 0x15f42bf851d024e 0x438881ff0d32 0x88c39581f90216 0xf1c3cc811f11b2)) (q (w 0xb020fdc01b0886 0x209c0ad844f023a 0x88c39581cb00c2 0x1dc038810b059a) (w 0x1ec388811f0f16 0x140fd8001049a 0x15f42bf851d024e 0x42c0fc81ff0d32))) (q (q (w 0xf1c3cc80010e22 0x6c22188d9023e 0x1722093c01b00fa 0x1c4412687a50552) (w 0x7e455d41fb8002 0x49e00d812703f6 0x2963e2845b0149 0x2940fdc5af13c5)) (q (w 0x6b4221824d0f4a 0x6c03e81ff0d32 0x49c08580010e22 0x2fec32c40a58ef2) (w 0x23643bc85af136a 0x1a641ed81ad014a 0x1dc093807d03fe 0x6c221811f0f16))))))) (q (q (q (q (q (q (w 0x4388810b0ef2 0x126c6c786da8037 0x9cc64b819f0cbe 0x1cac038824d0f4a) (w 0x62c0f081ab0446 0xb5c262827704e6 0x1c408586050bfa 0x1e940008711084e)) (q (w 0x1cac00d87c1049a 0x1fcc00b40a58446 0x6bc4dc87bc802f 0x1ebc24a82d7002e) (w 0x88c30285fd0dea 0x13cc0008711084e 0x1d0c163801b0f82 0x17f4262810b014a))) (q (q (w 0x17f458f824d0f4a 0x1c4400d87c10216 0x109c03e40178002 0x4388801b0f82) (w 0x28200bc421002e 0x5c3c58711084e 0x6000801b0f82 0x181a00bcbef0f81)) (q (w 0x45f7401b8002 0x286304860680fb 0x2960b7846d09b1 0x1f02085cb2f0e55) (w 0x1de40fc8201059e 0x157c4b3411f9b12 0x88e30785a6824f 0x1ec3cc85a70d75)))) (q (q (q (w 0x1e9411fc001096e 0x182c12087c4849b 0xa56344836a8483 0x1ddc3d7811f0095) (w 0x47e30185fb0dea 0x3622156c297138d 0x6ec49142cf8a9a 0x36240a085f70956)) (q (w 0x6643fc42cf859e 0xd5e0428be2862f 0x3a1bbc0791a7d 0xb121d9cbeb0106) (w 0x29c2162c22b0162 0xeec18943bd87ce 0x9bc0cc8a548777 0x168c46a43c784e6))) (q (q (w 0xfee185843087ef 0x1d3a201c19b0a15 0x129c2fb441b813a 0x210a210c4b500b6) (w 0x109e25a8bbd1286 0x25021d0ca0b0741 0x24ec2bc85d5041e 0x36bc410442b8afa)) (q (w 0x2ba40fc820f017a 0x1d2421581ad1792 0x17cc2d7874f1a4a 0x1ea289c72f112a) (w 0x2ba41a2829f041e 0xb422a0c7491792 0x9ee353827b050a 0x2f403d8cb917a2))))) (q (q (q (q (w 0xc241b78c8f041e 0x15f449d8b730ea6 0x1b943a487170a82 0x1d3c692860f0eb2) (w 0x22542f985af0bee 0x144c3aa42858e5e 0xa1421585af11e2 0x34943a488950be6)) (q (w 0x11043a642d18e9e 0x12a413483e107ce 0x65c27483530a12 0xd140e382d111f6) (w 0xcf43e88ae9068e 0x1d24142842b1792 0x17cc3a78d250eb2 0x27d42fb8495112a))) (q (q (w 0xa540cb4285912a 0x23c4574839315aa 0x27d43a48bc90706 0xa562f985af0bee) (w 0x24ec168c4e915a9 0x321214ac9f5052a 0x24ec3a984dd038e 0x1d642fe85fb0afa)) (q (w 0x1d542f985a313ea 0x1d3c6928285052a 0x99c6434295912a 0x71c0d482bd1726) (w 0x23c43e88ae9068a 0xa1414a8bc9067a 0x27d43a78d250e92 0x22542f985af0bee)))) (q (q (q (w 0x32e413d8ca88353 0x2f403d87550e5e 0x71c1078c8f1552 0x2dcc3a9830906de) (w 0x1c5c2a0857d1276 0x17dc3ac85af0352 0x1d2444a89f50be6 0x1d3c692860f0dca)) (q (w 0x9ee25b84808353 0x137413d8abf0f1d 0xdfc05e86d10f42 0x1e940e3820f034a) (w 0x16a418481fd09d2 0x1e7c2f985a30b5e 0x17ec2be893b16e6 0x1e8c3b388950bfa))) (q (q (w 0x9ee0d486130c22 0x1e8429c83530951 0x1e940e383e707de 0xd1c3c08b0d0b52) (w 0x2f243b38c2915d2 0x225430887a30f1e 0x9ec0d486130ece 0x2bc0a6428595b6)) (q (w 0x3242208b9307ea 0x2914524817b16f6 0x2f2405e807b0fa2 0x16a40e6820f0bee) (w 0x6b414288f10f02 0x1e8c13d88950b5e 0x6a430987670c22 0x5346b08cf2829b)))))) (q (q (q (q (q (w 0x23c4347878100d2 0x1e8c3b385af035a 0x184c44a827b0c22 0x127a0a6c5f30352) (w 0x1e3a0d4c06300ee 0x154c3d1427b9586 0xa160a6874f0c22 0x2e9214ac3e71805)) (q (w 0x34921f7c30b0a0a 0x5360a682850aa6 0x146c3a98b4f1839 0x29dc3aa866d0eb2) (w 0x12d42ff854d0aae 0x14340a684b30e92 0x26c2324285911a 0x73c2a681d10eaa))) (q (q (w 0x10ae53986a687eb 0x133c266834f07e9 0x1d2c3a48285109e 0xa163ab814d096a) (w 0x13a402d893117d9 0x1d4c5a789f50eb2 0x17fc42784a70a36 0x53425a84b30e92)) (q (w 0x17dc44682850a1a 0x26043424285850a 0x1a140358dc087eb 0x1d2c5d5821b017a) (w 0x1464574814d096a 0x17dc255884f0a3a 0x154c1428749029a 0xa6c38b4285850a)))) (q (q (q (w 0x119606880dd0d4e 0x534259874d02b2 0x15e426685f68903 0x127e2a98285029a) (w 0x12062408513911a 0x13ac1f383ef0861 0x12cc3a685fd0eb2 0xa140a684b50e96)) (q (w 0x178423a842a87df 0x1b1c240849f111a 0xa140a684b30e9a 0x12060d2892a8857) (w 0x120224fc7490bc2 0x11941f744818e92 0x12042ed85a91372 0xa14259874d093e))) (q (q (w 0x144c215814d0956 0x1b1c2558d14850b 0x47409781230e5e 0x1f02142c14d050a) (w 0x22343cb8a771722 0x17ec63082210aa6 0xa1430884b30bfa 0x12ac2fb85f50b46)) (q (w 0xd6c62343ef829a 0x26e453b87bb0f82 0x12d42fd888d0f12 0x7c25582850c22) (w 0x4bc0a684b307de 0xfbc14286110e82 0x53425585f70aa6 0x10ae58e80bc87df))))) (q (q (q (q (w 0x17dc4278ae9041e 0x18343c6877d0aa6 0x183436e8123096a 0x1d7c50e867488cb) (w 0x1206003800b001a 0x10842708a070ce5 0x2c00687630ebe 0x213c274850d000e)) (q (w 0x13345b9893b0af2 0x160c25a84b30bee 0x53423283b50aa6 0x2a9a1dac3ef050a) (w 0xd3c0e781d10136 0x13342f7884f0bb6 0x1e243ba84cb099e 0x29043dd4421896a))) (q (q (w 0x16a43e083e70a9a 0x1e242fd84210bea 0x10862598797096a 0x5bc01d829b0231) (w 0x32435c87290d2e 0x5645398a431302 0x5bc1e984d888cb 0x1ae434b884f186a)) (q (w 0x1dd4539898108ca 0x136c29a87ba87a7 0x124c2c4835306b6 0x1f041f385fd0bf6) (w 0xf4a232c5a30b52 0x11942f884a50996 0x22343c487970842 0xfbc1da8dcb0db2)))) (q (q (q (w 0x18440a684b50966 0xdf41b5414d850a 0xed628b8aac850b 0x23aa1e9c0050651) (w 0xb2446b43ef929a 0x119653686848843 0x1dc224fc5d51829 0x251c49d44e18fea)) (q (w 0x150658185808a27 0x7f22e4c82b0581 0x18362a98bfb0b5e 0x144a30cc3af0731) (w 0x1f64381451383f6 0x7f45ee868b041e 0x7ec0a6874b0aa6 0x18f413b8517155a))) (q (q (w 0x187447882a88c3b 0x18760fd8517155a 0x329c0a681b11b15 0x13a447d820f017a) (w 0x154c2be81c713ea 0x16ec45182d48c4f 0x8e41388d8b00e2 0xe2c576811b0582)) (q (w 0x16bc2ea830906ca 0x2b1465389f5029a 0x7340fc814d0c4e 0x23ec10780bd0346) (w 0x15f40e389f509d2 0x2b9c28e8553001e 0x1d644a78ac680e3 0x2f465380710ea6)))))))) (q (q (q (q (q (q (w 0x13a447d820f029a 0x154c2be81c713ea 0x27d424f85f280e3 0x1be208dc1a315c6) (w 0x2f465381b1029a 0x83c57380710236 0x71c4fa84e911f6 0x46c55485530afa)) (q (w 0x83c0e38ae700e2 0x1c62a989f50afa 0x2f46538aa90df1 0x13a447d820f029a) (w 0x12dc321857d038e 0x289208dc55313ea 0x2bb432941b1996a 0x6c411c82c10bee))) (q (q (w 0x27d403880050236 0x14742a9857d038e 0x329c303407195ce 0x6c60a686068237) (w 0x1c2138c11b0179 0x271442d40718c3a 0x162406e86ab0b46 0x1dc426e815d0b4e)) (q (w 0x1704006800b000e 0xd961f385e50eda 0x1de41b285450fe9 0x18c3b387631af2) (w 0xbbc1d684b5096e 0x1c417982ed0602 0x131a038c61d029a 0xf343b383af15c2)))) (q (q (q (w 0x26d45e44365829a 0xe2e1e488f10b5e 0xf360a684c70e9d 0x1c603883650715) (w 0x2f221b2c5610f41 0x16a1c5c5450fea 0x1c0a24fc53506f6 0x189e56c8ce7179e)) (q (w 0x2f3c0fe8dc50e05 0x83c5c7462d8ebe 0x8842ea89c88c6b 0x86c0d6858b0a82) (w 0x1e1c26e87d90d16 0x1c0c2a985f70c5a 0x189c55b87350c6a 0x16a427489050f16))) (q (q (w 0x1e1421b85a30b5e 0x249453a45418ebe 0x241455b87350a82 0x16a427486270f16) (w 0x154c4d74541886e 0x1e0449b895e8c5b 0x1d742fb8495109e 0x1ba414786210aa6)) (q (w 0xc241b787830516 0x178428e85af0ebe 0x1d2c21b854104ee 0xdbe038814d0c3a) (w 0xd463c584dd06a1 0xd4431a88db1391 0x2e1c316878709ba 0x1784286851d0612))))) (q (q (q (q (w 0x189c1b786ad0536 0x16bc2d187850ebe 0x16a43c5890509d2 0xd46038861d086e) (w 0x1c41a88cc10c0d 0x13a21b7c14d0c3a 0xdbc56c854513ea 0xdbc31380710c3a)) (q (w 0xad21b7c61d00e2 0x29d215ac36f00e2 0x1c41b782b50a22 0x150614986ac86df) (w 0x368230ec1c118c5 0xf4c22746219372 0x1c740cd889f12c2 0xf4e3bf80c901ba))) (q (q (w 0x189e4ed833d0a09 0xcf4194802b0ff1 0x227c554402b8a06 0x36a438181c10056) (w 0x1d7c5ff862709ca 0x12d453c8c570966 0x227c325871c8057 0x1cd41e983fb0f16)) (q (w 0x13943c583e70056 0x1d7c5ff862709b6 0x315c25982270efe 0x12d46d4870314f2) (w 0xca648386068057 0x181a1e9cda10c0d 0x34bc25982270c42 0xae25a802b099a)))) (q (q (q (w 0x12d425982270c0d 0x18b60b982e08c43 0x2d440f88b2b08f1 0x1d2c10087030382) (w 0x18844838da10c5a 0x12cc113878d0a1e 0x2b5223cc1f9096a 0x17943c5862d89ca)) (q (w 0x12d431bc9071b42 0x12d425982270c0e 0x11e625a84790f0a 0x8f231bc6370c0d) (w 0x12cc25a8ab5094a 0x150416b423d89ca 0x5be0b9816f0e96 0x12cc69782270c6d))) (q (q (w 0xa122a0c4b50f0a 0x65c4dc839300b2 0x267453986ac8c6f 0x132c255884f0d9a) (w 0x12d4259877f0ebe 0x1364221866a8c7b 0x192c28f863c8c97 0x15042798607120e)) (q (w 0x1e343c4847902de 0x12d469784b3044e 0x161c3a5416f8056 0x3434518871c88f3) (w 0xa2453289d28a83 0x1e34356871d067e 0x13944fe8784867f 0x161e686895b0b46)))))) (q (q (q (q (w 0x1ab438e828907ed 0x320c6d043f78f1a 0x1c7431ec621120e 0x12d4259877f1702) (w 0x18f625a863c8c97 0x18f4326ca430e39 0x110c26c81650d9a 0x12d4259877f0c96)) (q (w 0x1e3447c871c8c97 0x18f625a82090c7a 0xb8430386371b41 0x133c345863d0e96) (w 0x12d425982270652 0x33a46d0463d8c96 0x12ac36686210c9a 0x5bc31e83e70f16))) (q (q (w 0x1dfc3c48d2f0056 0x2fa310c4b50966 0x17409f81430486 0x19430a89770c46) (w 0xcc458d88af002a 0x1d7c255884f0d9a 0xf8c374875d0f06 0x1254259877f07d2)) (q (w 0x188425a8735025e 0x5bc356863d0d16 0x12d43c48d2f0056 0x34bc113832880bb) (w 0xf4a032c4b50966 0x12cc11385f70a96 0x136425a875f08da 0x329400740bf82ca)))) (q (q (q (w 0x8b43818d291736 0x37458d871d16f2 0x1b34091875f02b2 0x1e2c02e8065017e) (w 0x1e24356863d07ce 0xac69784b30efe 0xfda015c4b502de 0x16b400283f30b0e)) (q (w 0x1e2c25585f50742 0x1dfc3af8da10bca 0x17625a84b30f1a 0x1c7419f82891239) (w 0x10bc3c5830b0c8e 0x1740ac811d1912 0x3444578a730d9a 0x1e2401580f908a2))) (q (q (w 0x12cc113878d0efe 0x109a015c4b51a5e 0x32459c405d89ca 0x66c69d84db08be) (w 0x1dfc1f381c11142 0x70402e878b1552 0x315c30184b3044e 0xac6d4870314f2)) (w 0x201c3bf405d896a 0x1cd438e84b50966 0x32c4b500ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241320050),(11,73148867100368276086997039),(13,1089941486756053102),(14,117660227911766),(15,117660630597718),(20,1035927981665935530),(21,1117024664083611726),(24,109413756493959),(30,38552277366826182375814960730726334598),(35,8892393620046676730001),(37,2596420806301637351269552212951054),(38,123615100178949695544049670),(41,117657945956491),(43,133603213631627),(45,1062978719843991756),(46,1117024664084242510),(48,554660008826812765283393061000),(50,1117024664084201550),(56,9187564034978701901902),(58,481935742965604378),(61,15033811097),(62,8928800659505587036207),(67,126456051982451),(78,824229107063062575),(79,16617236399593237087901235419493253126),(80,549505682912452718),(82,68010194857576208979402897),(83,133054799429718),(84,65289816507427531120648328),(85,134700644655253),(90,116009685147786),(94,1425454),(96,119304729845782),(111,15906332699),(113,136901546647657),(115,63227824889926),(121,117659959230615),(122,133605495595214),(125,3283880759480446754830),(132,842261101785858196),(133,73146727215000379636178969),(134,576514084792098875),(141,8634112124787297796143),(143,8928778137106114797582),(147,549504033309073455),(149,14351864157160289263626),(152,129758144315567),(156,544983388030165042),(158,102816283287607),(160,16241868923),(163,4381530368342877992106098368331910),(166,1572993),(167,134156727574675),(171,102264782127126),(190,1094503915892629551),(191,19949416053143155257720838),(192,990879889489084561),(196,1819509228529057826),(198,129207784399002),(199,1085497268072161446),(200,129206173704362),(201,8855473083357954695207),(202,601696894284350887331099623488),(203,15772238001),(210,1679517),(211,15906332686),(212,102815477915663),(214,1085484072456175761),(216,105561304514670),(222,1040432681274515591),(226,74055672654513127395033244),(235,102264782938136),(236,73450582433781526690152601),(237,102260353384506),(238,7181320203),(239,752127529204400142),(244,119309226336310),(246,1040428282691068039),(253,1121528813870317781),(254,1121528812595069073),(258,576496490122649617),(259,6789226044931160104986),(273,531486884946960409),(274,1121523314298642585),(285,12483256440),(286,8966176092743968465090),(287,73148277160370875917025377),(288,1089977221353717857),(290,136355146326136),(292,599219200853962171641084895246),(293,73450139590326567721648266),(294,8929233051803085439090),(295,4390680905253208326191),(297,284756435575684562473986506758),(298,1040432131116228750),(299,5756032705081943482384),(300,73148535446330700582928529),(302,132506923434160),(312,8634112150076467921014),(317,1008923970717818894),(318,131957100691567),(319,549505682375368769),(322,121509860958346),(323,1085494517682331823),(330,517967289300508701),(340,136905372786896),(341,97314765545528),(342,123708011634841),(343,121503618965583),(344,14942159963120948363279),(345,128653062004760),(346,9187564045424666345550),(353,102816283836459),(354,842273747041968275),(359,16242188411),(360,133056679428283),(365,106115221422225),(369,828762948562706567),(381,136355683680375),(390,1121523315976626377),(393,495454788252196878),(394,136902151168176),(395,8670811988390866698375),(396,12027736550504451858438),(397,1121523315976560841),(398,7674777890850203615367),(400,1044962122311057582),(401,1040455773166624934),(405,1035941177416278150),(406,7600900817820115320910),(407,1121529914053107933),(410,1085497266461581488),(412,132506252222621),(416,1117021364273741935),(418,136903225057464),(420,53198639705774138227523718),(424,9187564034977695195214),(427,932347938948300935),(428,1040455772629557383),(431,133056611958907),(432,136355683942519),(433,1117024661198004336),(434,1053965465556934752),(435,133605831139541),(437,113263389532298),(438,128656552321162),(439,1121528812863488078),(441,134706416476306),(443,102816082436235),(444,8634098644228005576842),(447,129207784546474),(452,8154384215269987958920),(453,132506923442376),(455,38690127733175009847926810),(456,7932973750638265581702),(457,15772115098),(467,1116978477548396558),(473,62569069289981063516536975),(474,136905372786883),(477,4169459615446543245326),(478,698125020169953354),(481,2271877489007275099306782794203152),(483,58639802162356030840946826),(485,9150422813660022513722),(486,1008911875821928512),(488,69822624243674542282121276),(490,38690090871215908446724152),(492,1013426478418247825),(494,16376553667),(495,8855491099955487432747),(501,102266796204086),(502,579425459515887713322801913870),(503,1116998272919207993),(504,480377259277109102104450097290),(505,117661972979858),(506,864770298594459674),(509,896281202871910422),(510,5302083631),(511,1121529910898679983),(512,1099011914909302966),(513,1040455772025577647),(514,119311374639250),(518,1117025214175903897),(522,8929007820690332065848),(523,842233608759803951),(525,8265006136764238659631),(527,131957099815024),(528,4243043903368260198426),(533,11677589530),(538,1085497268139327633),(539,1999089),(547,70730425165326459807318112),(551,8929061901822569136274),(553,106665581437103),(554,824256050333147271),(560,8892393607397393309751),(561,1053942373665038390),(562,475412500584551752264598421518),(563,977399330331181209),(566,1013429226861772953),(569,47834057613329),(572,9150512907648506642489),(576,113262785069085),(577,132505044123793),(578,7600896313671134404686),(579,5030592243830799285141530316308630),(580,864776896872423488),(581,1117020814719967377),(582,62871706699349633019265160),(590,12550619187),(591,1062978719844016334),(592,9150639005139001606187),(593,12483518599),(596,63228093284426),(606,1094504467595583690),(607,1089999767046414422),(608,131957033476281),(609,1085494518957662409),(623,58830046748698),(624,15839289450),(625,117658213859350),(627,1044962121035997319),(628,16242229475),(629,16242262243),(630,15705358563),(631,4464643554371925901368),(632,1121513962409213999),(635,64685131984468859614314543),(636,132506990428336),(637,1058472918307438767),(643,1094506666081501295),(648,16712098033),(649,75264524664630714883047618),(650,133055471313042),(657,9150670557827942711496),(660,12550791195),(661,7158165463548002771082),(665,123155772080150),(669,517970587902730319),(672,40546383016970704558707814778010263630),(673,1085497265991729328),(679,129206375235754),(694,6604483882421463040082),(696,316949526648496158049571446840),(697,576522881220706321),(698,69520134529876093897367686),(706,824254950485975175),(715,96768432914478),(718,69520134534379694397153403),(719,1094498969097773234),(722,66526963687497),(723,576525629999734809),(740,12550750222),(741,576527829022908442),(743,4243233078744013488178),(744,126458199982199),(764,132506923434155),(774,9187564026181736177809),(778,14351864145614343323654),(779,1117025762320244814),(780,941312800562167822),(781,1747451634491129890),(782,71031550081329409496195128),(783,15089733908562725388294),(786,128657893843040),(787,70126220951341723503149250),(788,30225396254380090307395612),(789,62128917176349),(790,133606435250363),(791,102816082608267),(792,932341891634380939),(793,9150512885652569923662),(794,132504171798703),(795,129206442221745),(796,111612980969628),(797,3350845),(799,12550815895),(800,3187015),(801,133056343752823),(802,132506923434129),(803,133603213631642),(804,15052993570294320398402),(809,10470252679),(810,72539681625894416395173928),(811,8965991420966634496134),(812,133051376877582),(813,124804368777350),(814,1035908187906162790),(815,1089951383434608754),(816,7600707137191037755430),(817,136905372786864),(819,1080944184179867760),(820,702641815480746012),(822,1121517267186155714),(823,12483526678),(824,1089999766509469807),(826,657604719695413264),(827,544971292731129894),(831,8929309628392195866825),(836,1090000867430719627),(840,12953297041),(864,837755302262030383),(868,1121528814138876112),(879,120960507773122),(881,963849490866233366),(888,752161614132011025),(893,1237006),(896,128655075270710),(925,136355683721398),(936,136355684024449),(981,1117015865776611502),(995,8264925050529462878257),(996,1080969473349263407),(997,508950743660183622),(998,508960089509019718),(999,126457662546031),(1001,7158178974346683564166),(1002,131956831797359),(1003,495422350444281873),(1004,576496490189807633),(1005,483350),(1006,136351925075990),(1007,963849490866233359),(1008,12550815771),(1009,73450914556265487358607560),(1010,580990743364321294),(1011,102816283967515),(1012,576527830432489575),(1013,576527830633816167),(1014,4464621029226963206169),(1015,6161744005855139651682),(1016,453139857111976738960368787554),(1019,954878033860771985),(1020,1058448728514674830),(1021,4058747597217511890986),(1022,522480784532529207),(1023,828762948495417479),(1025,1053948423730757738),(1026,1080949679992873053),(1027,5838954551),(1028,579418810166048820720061988999),(1029,62129588264977),(1030,129205167055002),(1031,126458199482487),(1032,5838954521),(1033,136354878636151),(1034,483342),(1035,8523328107792261324935),(1036,136351656632407),(1037,136353804632183),(1038,8486186877131357364311),(1039,136354878374007),(1040,481917598943272974),(1041,8965991420966902775942),(1042,4169459592354651783206),(1043,109962371203209),(1044,1117010365802012700),(1045,1269774),(1046,1062978716085379211),(1047,3691192334),(1048,1999019),(1049,132506923630800),(1050,1044962122311065775),(1051,559606930624056423382736355374),(1052,1121523864993988761),(1053,136905506832562),(1054,132506923581642),(1055,12483526670),(1056,963850593868234838),(1058,864771402066083904),(1059,1008886590141939808),(1060,837749804301860922),(1061,9150620988538381877358),(1062,8301953677456122576942),(1063,123709890822338),(1064,14765531296),(1065,1040432131049119914),(1066,1117005969500332110),(1067,9150666047623997079662),(1068,963875885588340800),(1069,819735405792378934),(1070,12953444512),(1071,9150548936445525671993),(1072,1040432131183337622),(1073,9150593984536427307062),(1074,9150593972441799458873),(1075,1117024663345487984),(1076,1117015867252465760),(1077,1121496924475826326),(1078,14315123807345938333762),(1079,1089954680358232093),(1080,7158178975446732234886),(1081,136905506881720),(1082,12550815921),(1083,106115422945458),(1084,12550815883),(1085,70375254384717),(1086,1062978718233223343),(1087,8966158056895183151168),(1089,1089988770453708864),(1090,136905506963634),(1091,1094504467595583658),(1092,517964540521439261),(1093,136905507012824),(1095,9187528005075795230806),(1096,136355549806721),(1099,1117015865105063990),(1100,1099008066014814402),(1101,16174817440),(1102,15704998011),(1103,1044962120432017583),(1104,1040432130981970062),(1108,15503745190),(1109,130303940485286),(1110,1085481871218172070),(1111,113262180548630),(1112,783706608773414958),(1113,14832328853),(1114,1035945575864721494),(1115,927821796849270862),(1116,8634085096041432768608),(1117,869295341987176495),(1118,113262180294678),(1120,1117025214578606256),(1121,544971292731105297),(1123,1035913683047768091),(1125,133056342990967),(1126,131957100232815),(1127,1062952328209227916),(1128,63227824889878),(1129,1053965469784858720),(1131,517946946456313882),(1132,136355684073591),(1134,2028448957264014187361744988487686),(1136,64683139596477515767930928),(1137,55616491349509745386061958),(1139,752166012715458582),(1142,8929305058264664997967),(1143,1085463728604979342),(1144,1085484072456282306),(1146,1080990362393010288),(1147,463901001410535438),(1148,66524816007216),(1149,132506923581610),(1150,4353895502947090317359),(1151,1090003066655006832),(1152,96216797241383),(1153,576496490391207965),(1154,1089997567486255182),(1155,113262180917326),(1156,7896048723000072126550),(1157,990879889489027212),(1159,531455546046693401),(1160,545000429789265945),(1163,1933429),(1164,1085497268072218825),(1165,136355885498604),(1167,8855270416978824659009),(1168,1080943079768596527),(1170,132506923581627),(1171,131953878589552),(1172,995414828352340162),(1173,1121520016837673154),(1174,1099011914909532372),(1175,35667370430758769427669039),(1177,3837386685927263756335),(1178,833230805940977686),(1179,123314123386405014953541657),(1180,129200200360015),(1181,1121528814205984976),(1182,8486326530506415587462),(1183,684627416971264024),(1186,1116998822675087512),(1188,1094477526070509718),(1189,4169459582458442948622),(1193,797207507151314973),(1194,819750799357165583),(1195,1269782),(1196,5838684185),(1197,1094498968359362743),(1198,1013427025824710702),(1200,127007620407462),(1201,7600900817820719300686),(1202,65425304387632),(1203,549504033309442113),(1204,495439944778072081),(1205,70376663900239),(1206,508960089509019662),(1207,1121528813870252208),(1208,1058459725509836934),(1209,106115221397657),(1210,6174621755),(1212,72845455022316502953500697),(1213,58830046748701),(1214,1117024664487215270),(1216,5301813265),(1218,316949224417041257691416559641),(1219,576527830432210991),(1220,576527830633791591),(1222,15772434602),(1223,1089971173032910874),(1224,67075712827451),(1225,9150666047622319145048),(1226,237590),(1227,1116992771199787034),(1229,5301780497),(1230,2587199538700616384697763089001288994284314769),(1231,8855401009271242760281),(1232,5838921754),(1233,8634085150470546735193),(1234,837770698042949747),(1235,8929233021562958790748),(1236,1035945572509343772),(1237,1121515618656944322),(1238,5050916748231932654310808907808912),(1240,7896044216647773003834),(1241,128657693171867),(1243,133606435250351),(1244,1925340),(1245,132506990280809),(1246,16242319553),(1247,12550594707),(1249,102266997989527),(1252,1035929081647349934),(1253,1094477526137757862),(1254,136902151168160),(1255,6174687291),(1256,9150666051479267909830),(1259,1117010364996706320),(1260,116010826260627),(1262,1040455772629491847),(1263,9150666051479267770566),(1264,990894732896059540),(1265,1121530463808970968),(1266,121506437742674),(1267,123709622329528),(1268,1121531011081502914),(1269,102264246067216),(1270,123157785346070),(1271,3691200537),(1273,8855473078960982540406),(1274,16712098028),(1275,16712098027),(1276,126455515504777),(1277,1121515617918664857),(1281,47832514355250),(1282,117655663566870),(1283,4243233079294843084879),(1284,549489737040617501),(1286,1999083),(1287,1099007516795838658),(1288,807172572689278726433099333704),(1289,15906332826),(1290,932341891634348167),(1291,67076383981597),(1292,3959603214),(1293,12953411744),(1295,70375254392861),(1297,576496490122706969),(1298,101167352135815),(1300,116560246309013),(1301,53332220182593),(1302,102266795638798),(1303,70376663924843),(1305,549497984585973839),(1306,132505983885488),(1310,11745411214),(1311,123709890764976),(1312,549497983914860570),(1315,133605831123122),(1316,123160135016604),(1317,16309256405),(1318,576527830633791575),(1320,9150621006130567921774),(1321,247614305056154502556540919818),(1322,7158178974346951868550),(1323,8265105217604838694970),(1324,36876591452328371157786706),(1325,121510599155912),(1326,62127709175825),(1327,12953321617),(1328,8892393607397863071800),(1331,1802445),(1332,9150449852305653301398),(1333,576527830633791543),(1335,1171482),(1337,5838708761),(1339,16712098012),(1340,131956832059503),(1341,1040432681274704047),(1342,75264598438093461523185876),(1343,1089999768120082543),(1344,75264598474125007858049218),(1345,1085496717376848066),(1346,1085488470704062658),(1347,8375371313497647243346),(1348,1053968771004096598),(1349,576527830231138359),(1350,576514084523597841),(1351,50583038287901),(1352,70376663965806),(1353,6604483882421530288210),(1354,1121530463137759433),(1357,9039454100151123722290),(1358,1237018),(1359,1053968769125048378),(1360,576527830432407599),(1361,7158129430352400441490),(1362,9039454100151123853394),(1363,1080943082922958874),(1364,133053457809578),(1365,70376462598231),(1366,15571148995),(1367,8965991420965225054342),(1368,8965991420967171367046),(1372,508965588275159110),(1373,16174940336),(1376,2068998919981883390543564107759622),(1377,5838675982),(1378,9187577545772281372720),(1380,1802417),(1381,10402586679),(1382,132506923630768),(1383,66526963761232),(1384,62128917250127),(1385,1974492),(1386,15772434619),(1387,1062978719844114637),(1388,128658297176175),(1389,1933405),(1390,5302083601),(1391,3691225113),(1392,1974365),(1393,12550750355),(1394,126456320450662),(1396,132506990485680),(1397,1925213),(1398,121509458231453),(1399,1022419931696873606),(1400,67705159137225995358502959),(1402,132506990543019),(1403,15772385485),(1404,74962256072982949050122319),(1405,1080990366889271354),(1406,9150666047630171045977),(1407,531487983854608409),(1408,63227824889881),(1411,9187564043225575653527),(1412,1094503917571096746),(1413,1040455773166362759),(1415,9150593984536695742522),(1416,9187564037178396377293),(1417,1999025),(1418,1116998823010820256),(1419,576514084456497177),(1421,237582),(1422,5301985306),(1426,968376736571383955),(1427,53332220059677),(1428,122105197422654854925770786),(1429,8375573975480476172391),(1430,132502896590990),(1432,752161614132011022),(1433,616564265231199967617458257975),(1434,8596714223584733315110),(1435,1117025214578606255),(1437,873796744135131270),(1438,8966135548799832473746),(1439,1040432681274695830),(1440,8523413684433464967302),(1441,8634085135073625366571),(1443,7896048732895475589254),(1444,6899915550115763716271),(1446,549505682912428097),(1450,62126769504303),(1453,16174817464),(1454,35667554925223303713710118),(1455,9150454357005060808861),(1457,127008760782983),(1458,8855473063568490938479),(1459,69520134534379144305860742),(1460,105565599522880),(1461,128655746359360),(1462,8486511180284925698087),(1463,7158178974345274146950),(1464,302093037177474016524588507191),(1466,837748700830187546),(1467,927843787483856922),(1468,113259361722383),(1469,5301985302),(1470,43434400669721),(1471,62126769504304),(1472,48384350765111),(1473,66496823735047507567280266),(1474,8966135550998922846354),(1475,133054732394574),(1476,837749804301860987),(1478,873801143859667114),(1479,106665178693807),(1480,4501537042520552955954),(1481,133055739748507),(1482,16644980971),(1483,16644980972),(1486,576514084792033297),(1488,8523413693231168536710),(1489,1094503917571063974),(1491,1094503917638443174),(1492,4543794599349140874029354768793736),(1493,136355616964783),(1494,15772434607),(1495,12550791322),(1496,1080977169931051089),(1497,1117025214511497391),(1499,4169459600052776476686),(1500,1008908581582118970),(1503,1058470170803527855),(1504,8375371309099063795754),(1505,1040455770549117063),(1506,8670811983992216232071),(1507,128656685785191),(1508,129756399468738),(1509,133056679076022),(1510,133603213631658),(1511,132506923581615),(1513,1121530463741853880),(1514,15906234534),(1515,133605830647955),(1516,4722911454161839267857),(1517,113811735830663),(1518,1121528814205984944),(1519,8597223194668955984042),(1520,534854176644378894203255701640),(1521,102816082608270),(1522,16376537323),(1523,4501537041969656291378),(1524,436884901674221593),(1525,932341341542989959),(1527,576527830432489519),(1528,545000433682071611),(1529,1094498968694833299),(1530,1094498968694874259),(1531,75264155684704996470218931),(1532,9150449852304847995030),(1534,1121502422369714342),(1535,136355549880529),(1536,1117015867252736089),(1537,53331817357341),(1538,134704335896755),(1539,7896134288640320413774),(1540,8634085116382599127127),(1542,1094503367748239538),(1543,12953518255),(1544,96768768655499),(1545,136902151168175),(1546,1089973376754573478),(1547,74962293209700666021634215),(1548,1049465170840576134),(1549,1117024664487215299),(1551,4722659247085148381201),(1552,70126220825183748526301198),(1553,752164363649351735),(1554,9150233644882815541295),(1555,9187523502581048852632),(1557,8892393607397393309752),(1558,576523981604872279),(1559,1116998822675218584),(1561,73146875099735434166681735),(1562,1080980472493310064),(1563,114912791191690),(1564,133603750527158),(1565,101167351849095),(1566,534854175943384603354314457224),(1567,1099011914909589718),(1568,1085496717980844236),(1569,1121530463808970936),(1570,1117021362663121002),(1571,549502382296875034),(1572,995358745406431261),(1573,8929233055646141317142),(1575,85772310077578),(1576,129204428857510),(1578,8265136729060617158800),(1579,131957100494959),(1582,132506923376816),(1583,16644980977),(1584,15906332850),(1585,58639802121816484214218808),(1586,9150666051479267631279),(1587,8929151952371149840465),(1589,133053457809583),(1590,1058452577610760367),(1592,123615100178949695544115210),(1593,1090000867968204970),(1594,74962256262181965846552668),(1595,106114684526737),(1597,1094477526137757831),(1600,3959873561),(1605,1013431422596300938),(1606,1053955575388168256),(1607,132506923540685),(1608,75263934283242612441890950),(1610,828762948696760467),(1612,16644980913),(1614,1040432681274720431),(1615,576527279267217495),(1616,9187564043226314096814),(1618,12550791315),(1619,128658296397871),(1621,495422350444249105),(1622,136905507012792),(1623,1008919573410086987),(1625,9187527987483609186358),(1629,16712081601),(1630,12550807706),(1633,117659959230487),(1634,8633913996085943459883),(1637,8264843986837359870045),(1640,963872585039691799),(1641,106115422945434),(1643,1008885487811289147),(1644,66528171712537),(1645,9150620988537844391975),(1647,13087752347),(1648,495439394686681135),(1649,837748700830187535),(1651,126457662529583),(1652,133606434889911),(1654,64684246648837509428469798),(1655,1008919572671488015),(1658,3154296849),(1661,133055269232695),(1663,128656685785135),(1664,1053965471932342368),(1665,106114617442449),(1667,134155922235567),(1668,6899915550115562381482),(1670,1099011913835569335),(1671,50582501416986),(1672,130305953226799),(1673,132506654998729),(1675,130307631538351),(1678,3154329617),(1680,1171515),(1681,995398333932773533),(1683,576527830432440367),(1688,75264635291046463315312792),(1689,101712409403439),(1690,96218677125262),(1691,1117024664687747178),(1692,1117015866715676750),(1694,113811198886023),(1695,102816082436238),(1696,1121530462734844057),(1697,8855364996965891506230),(1698,74962034901235487602073643),(1699,1094498968627724434),(1700,96768768655375),(1701,106114684526745),(1702,9150233649832362909775),(1704,106114617417881),(1706,133056813293750),(1709,9150548930944343949422),(1712,132504171708573),(1713,1085484071852195997),(1714,8523413689380864647334),(1717,435798722628920782728800772188),(1724,1121529913046384852),(1725,864791189852258333),(1728,14765482162),(1731,12550619275),(1732,16242262139),(1734,1008906378532282394),(1735,12550643851),(1736,15772115100),(1738,102816283852946),(1744,128656685883470),(1748,131955220668463),(1749,9150404794861318774800),(1750,74960116079538558556667951),(1752,136351992701082),(1753,73148867577753135123136622),(1759,134702188167317),(1760,105563585773582),(1764,85772310036623),(1765,131951865233435),(1766,113259361820719),(1767,569517707998579937309006938246),(1775,1080949679992725551),(1792,453131393819546643773136429070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2412c80891479 0x1f6c064844f000a 0x1940cd897d09ca 0x29e4381805d0e6a) (w 0x12cc0158da918ae 0x71c0fa402b896a 0xa6c4ac86ac80bb 0x1944d0871c80cb)) (q (w 0x2fe25a88ae80cb 0x1ab41108a9b1a81 0x2fc06480d104de 0xf9c2de89070056) (w 0x12d4259877f0f16 0x1c7406e80be827f 0x12d4259877f027e 0xac259877f00ca))) (q (q (w 0x2fe25a8735025e 0x16a453b8b13147d 0x34d209fc02b029a 0x1943bf4143836e) (w 0x1cd4097802b0966 0x82c0fa4065896a 0x12cc4ac877e82df 0x89e25a8735025e)) (q (w 0x89c35685a91a81 0x12d403280bf0056 0x17043e7860680cb 0x12d4259877f0f0a) (w 0x89e25a8789017f 0x222c121ca0f1255 0x12d43af8da10b52 0x96409f822684b3)))) (q (q (q (w 0x279c2f042278056 0xb8426785f68653 0xa6455481c70396 0x1ab2194c14d0652) (w 0x110c23a88d101a2 0x179419480be867f 0x12d43c482270f16 0x2cca05fc0650056)) (q (w 0x3741fd850509b6 0x179423a829b0e3a 0x1dfc3c583e70b7a 0x1412113c4b50966) (w 0x1dfc3c585bd07f6 0x1e2c2de85a3150e 0xcfc2ed43298efe 0x89c35680d10652))) (q (q (w 0x1dfc3c585e507ce 0x2fc01584b50966 0x34340a78404844f 0x110c3bf8b810e3a) (w 0x53c1f08540829f 0x11c42eb87e318ae 0x19425a84b30efe 0x4fc0158259017e)) (q (w 0x1f844ac40bf844e 0x89c05f888a827f 0x32b43c540bf8056 0x1dfc05f85e1067e) (w 0x2fe01584b50966 0x315c30382df0299 0x148425a84d309ca 0x53e01580bf08e2))))) (q (q (q (q (w 0x1e1438e84ff1395 0x21ca113c5c10b8a 0x2fc113802b029e 0x12d4259877f00ca) (w 0x16a41218872829f 0x89e25a875f1b42 0x21cc259846b14f9 0x2fc0158227029e)) (q (w 0x89e533866c829f 0x12d43af851b109e 0x1e12121c0bf0056 0x17942d1824314b2) (w 0x53c3c583e70b7a 0x12d43c384b30efe 0xca619f85de84b3 0x53c3c5802b04b2))) (q (q (w 0x2b5425a84b30efe 0xca4015425980ca 0x12cc3bf814f0f16 0x16f42f28aa5096a) (w 0x12cc3bf878b07ce 0x9640a784db096a 0xac2ea8a0c829f 0x2aa212cc0bf029e)) (q (w 0x1484182892d1062 0x194259824309da 0x2fc015814f0baa 0xa640d840bf84b2) (w 0x4116813e8487 0xa6c35682430b7a 0x9646d08c57017e 0x1dfc0158065029e)))) (q (q (q (w 0x92a015c4b3096a 0xe72032c22d192a 0x77a05fc15f0846 0x21fc4a480770402) (w 0x2c5462787bb0e1a 0x6ac0d984df0922 0xaf424a84cf0956 0x21e463085f713ea)) (q (w 0x8b415f811d0056 0x2f5c6a3414f89da 0x12cc11682bf029e 0x2f43e481e0829f) (w 0x7240458299012e 0x133426781ab038e 0x17dc5718ca5172e 0x1425a8c5718c2))) (q (q (w 0x9d40c5826f0012 0x17da045c2bf0162 0x22c43c8c611916 0x2142045c2bf029e) (w 0x17da04bc4ab02d6 0x273458a41a7834e 0x69e03b81a683bf 0x69c38986091099)) (q (w 0x147c01e85570056 0x25f426a84d3096a 0xb7413284eb062a 0x194c0b984b3039e) (w 0x77c26785f71426 0x1c3a01ec2ad012e 0x25c015803d1bbe 0x17dc0e782dd1692)))))) (q (q (q (q (q (w 0x22c0a781df099e 0xd8454a8642807b 0x4dc005884f0362 0x17d416084cb0956) (w 0x12d462b84b31062 0x1d8c5fb884e834f 0x12cc00086430b7a 0x25ec33441df8996)) (q (w 0x786003800b0ee2 0x78c3e480370135 0x71c0e480bd00ee 0x4dc16081ab0366) (w 0x2a443de4037801e 0xdc6c3811d09be 0x16c40ef81e1109e 0x133426784a50956))) (q (q (w 0x13ac0a6802b092a 0x8ac0d384b518ae 0xe6201bc14f0116 0x2e34215408b87da) (w 0x2c744ae409b85fa 0x155c0158309171a 0x284c08e81cb039e 0x16f45c8414f8bee)) (q (w 0x168c0a787630ef2 0x12cc01e85f5029a 0x53e0b98a5e807b 0x5c433d84730d39) (w 0x26f43cb41a782e6 0x7861e7857c83bf 0x5343ec861d0179 0x15dc5ef41e3859a)))) (q (q (q (w 0x7c427f8acc8487 0x1e4a125c1c1041e 0x73c4fa425991ee 0x71c19fcaa90653) (w 0xf4e20980c68743 0xf8e03c8ca51081 0x15240d9824b0a6d 0x158c3cb80bd0f2a)) (q (w 0x1dfc2ae88b50ad6 0x93e12789648497 0x12d403d8a230d5d 0x1c7c2fe824f0efe) (w 0x24ac562424f83aa 0x1d8c53b85a9094e 0xfb6294815887d3 0x2f42fe82d704a2))) (q (q (w 0x93e00e871f049e 0x562128c76308a5 0x1ec5ee8cc301be 0x7440d85d10432) (w 0x181420b40df8976 0x1b3a1fbc251017a 0x20bc56f87df0d22 0x1dfc25a807b0d5e)) (q (w 0x1c7c12880bd07ee 0x93e127874d003a 0x34fa1fbc07b08f5 0x1d8c31a43e387c6) (w 0x1a340f683e287f7 0x1d341fd87970412 0x7e400e85d104a2 0x330c4ca4251849e))))) (q (q (q (q (w 0x7e416e829d07c7 0x1d3434886cf1036 0x93c101868d0402 0xa7a202c251017a) (w 0x13444fd878f01be 0xaf42c989e30bba 0x2f744b781cb0aaa 0x10143cb888f1942)) (q (w 0x170c40d85d10ec6 0x7e400e871f19f6 0x1c7a06fc251049e 0x15ca127c6af13de) (w 0x47412742518c1e 0x20c416e82c1053a 0x93e00e85a91626 0x1d8c43989fb1a61))) (q (q (w 0x27ec14f44058b52 0xfa41c38405158a 0x8042d48a7713ea 0x1c14127814d0e9a) (w 0x743b183ff0ec6 0xe1e06f8606849f 0x2821f4c17100f5 0x1e6c2f487950ab2)) (q (w 0x28612780df0f2a 0x282127c0b907e5 0x318a050c01d0c5a 0x1d340a681b310be) (w 0xffe00e876308a6 0x6cc1ff83290051 0x138a1ffc0a1003a 0x1dc015440582ce)))) (q (q (q (w 0xf043078a1e8827 0x5b41f186ce882f 0x21ca1f1c2df02ce 0x157c4a5442393f6) (w 0x25cc58d86ce884f 0x1c143ef815d1986 0x2ec11b43e387c6 0x1e3c03d88e0885f)) (q (w 0x104c025444f8e3e 0x1d843758791089e 0x5342af856f0e0a 0x1c141f1874d0402) (w 0x9dc5aa870487c7 0x5b452f441387c6 0x104c52f874c889f 0x1d342278cc3080a))) (q (q (w 0x1b8c38244058826 0x1cec050825888a3 0x80c2288cc3053a 0x1c7c202868d0fbe) (w 0x104c3a683e30e0a 0x2a443cc40a1803a 0x2841ff879884b3 0x10160e08aa887c7)) (q (w 0x104e00e85830142 0x12fc228c5590c0d 0x5342c184130f2a 0x1fe21f1c3e301be) (w 0x2faa209c15b00c6 0x9dc676445f833a 0x84468182dd02da 0xf8c05080df0e3e))))))) (q (q (q (q (q (q (w 0x354466183ec8423 0x84434684170d9e 0x8461f1801d0142 0x56408e849d04c5) (w 0x8443c781711986 0x7438f80df07c6 0x8461f180a110ba 0xaf21f1c11d14dd)) (q (w 0xfb6050801d0366 0xfb415c820b03dd 0x8440c5801d0142 0x740508baf07c6) (w 0x37c2ac8a2e83df 0x1e520f7c1ef029a 0x7405081ef080a 0x77c050c0a107fe))) (q (q (w 0x1e5c1fd801c83bf 0x2aa400e41ef8142 0x846275801d0376 0x1a3215cccbb172d) (w 0x37c27b43e39186 0xe2a1f6c1ef0e0a 0x15943ca83ed0792 0x1e5c0f78705070e)) (q (w 0xe1e3cc85e50142 0xc821e4c0df04b1 0x15a43c9821103de 0x8460f787050792) (w 0x15143ca84bf1a4d 0x1d3442f8a610e0a 0x145c1c381ef01be 0x77c05087970422)))) (q (q (q (w 0x1e4c2b4825883bf 0x7bc38280df03be 0x77e4de814c81bf 0x37e050879701be) (w 0x226c5ad83e90545 0x32ec00e87630c6a 0xf8a0f7c0a10f2e 0x8463b18a61035a)) (q (w 0xafc2d08bd707e5 0x1e6c42f821084b3 0x18d44fa85ad0e0a 0x1c7c3b18553086e) (w 0x7406f80a10f2e 0x760f7874d029a 0x2492050c407049d 0x15943c9879509ca))) (q (q (w 0x15a43fd40df8ad2 0xfe402488dc83df 0x172c54789750146 0x4840ac815b002a) (w 0x5626384c5066e 0x1922051c5e50eb1 0x6c2108c4450892 0x340c387424f859a)) (q (w 0x53403480770d2e 0x1a401543378056 0x53419b81730d2e 0xe1e04b814c866f) (w 0xcdc1c38dcb02b5 0xd6c4b443378f46 0x168c5898b8c870f 0x14f43dd84dd0b16))))) (q (q (q (q (w 0x23fc27480590b3a 0x2f3433382210f82 0x66c3da8ae3057a 0x6cc0cc87750fa6) (w 0x4cc09a866680b3 0x4d602c82728267 0x114a1e4c0590c5d 0x2d8c45043e38eea)) (q (w 0xfa447f860687d3 0x1eec2758c570bc6 0xf8c0a689490f82 0x8ac33381b317d6) (w 0x1a5a1f4c0590792 0x9dc1f48bc503c6 0x199c1f18757026a 0xf2402c87750456))) (q (q (w 0x313a02cc05904ea 0x161415d813300a2 0x164133826917c6 0x1441f841338366) (w 0xaf4160826b03ee 0x13b44ad40518eea 0x7044e5819b016a 0xb1433340b5837e)) (q (w 0x4cc02c8c7b016a 0x199a09acdb3016b 0x2cea075c0eb01da 0x66c285826d064a) (w 0x13ac09a8c5704fa 0x16405a81330eea 0xb142c28666826b 0x4d20f1c0590382)))) (q (q (q (w 0x1e5c2de81e3029a 0x2d43e0805901d6 0x2d40998c0e816b 0x2d40df8050816b) (w 0xa0c397405180b2 0x25d436240598e8a 0x3ae0978740816b 0x3422099c5531181)) (q (w 0x4d6607820b0366 0x20dfca830569 0x37405341e38b76 0xda40e1853c84d3) (w 0x1ef41af8450856b 0xdec24642c58002 0x1dc2f2811e86bf 0xae4051411f970e))) (q (q (w 0x23b46c48545023e 0x3622051cb870bca 0x934051411f9372 0x125416787a50bf6) (w 0x197a051c11f017a 0x1a24274828508be 0x15340e0853710fa 0x28c0e0880d15c6)) (q (w 0x28e08f8d890282 0x2f208fc0b71b91 0xd34494414196aa 0x1ea088c111022a) (w 0x17ec3ec4115896a 0x28e2f280a28573 0x7c2167c6430c0d 0x18c37d434d841e)))))) (q (q (q (q (q (w 0x10e464883f686f7 0x28c5c888408793 0x22da1f1c65f0966 0x1ec07884b716f6) (w 0xf242ef85a307c6 0x99c06482211162 0x19740f1830105fa 0x9ac00788a9045a)) (q (w 0xdec1358a3d0456 0xc06051860683c7 0x99c0f1845505c5 0x1a3c111869685c7) (w 0x57403387df0cf2 0x88e32180bd1976 0x17dc049814502ed 0x71c0e781cd0582))) (q (q (w 0x85c16e43c980c2 0x5142fb43c98792 0xb7416f81cf02ea 0xc7425c43e399a6) (w 0x424524431d9366 0x2e0c5094109863a 0x5ec08485f703a2 0x13a456a83c907c6)) (q (w 0x8b41a585090213 0x840768c3b04d6 0x3141338345005e 0x8ac0f180e5060a) (w 0x178428d8108863b 0x3b461d822d063a 0x31413383450042 0x8ac0f180e5060a)))) (q (q (q (w 0xac5bd80bc8043 0x8449585e10a3a 0x78c00380c90606 0xf2010c2e304ce) (w 0xf605189b915a6 0x8b40038221109e 0x2dea084c02103c6 0xc1617180bd0192)) (q (w 0x168c0ac847f0b19 0xdb4183847b0bbe 0x131426483af075a 0x30ec06482211896) (w 0x99c0728021005e 0x190c05181090972 0xc7611681e301da 0x2741a88967133d))) (q (q (w 0x28c65386431176 0x22e43cf43458886 0x168c2c583450793 0x88418e84430bbe) (w 0x190c13380e50212 0xc1405181e301da 0x85c1114305845a 0x394064814d05ba)) (q (w 0xb8c13381e301da 0x932111c22d0212 0x8b425c8223060a 0x78c08482e301da) (w 0xb8c05e822d05a2 0xe4c57681368213 0x42428584eb1372 0x9ac115822d0042))))) (q (q (q (q (w 0x860f1802f000e 0x2017c44d0cf1 0x72404a41098b7a 0x78e4688796812b) (w 0x19b2111c99f0f45 0x174c1fb8d31060e 0x99e30788ba849b 0x6e4160811d1539)) (q (w 0x10fc28542e38042 0xdcc2ef43059742 0x17c1a4431d8a2a 0x2614385405f8006) (w 0x1c4c38386a10e1e 0x1e921a2c8d900f6 0x23641a288bb088e 0x1d4427588cd12fa))) (q (q (w 0x9dc1328299172a 0x99611689bd026a 0x99416e821707c5 0x21da132c13500f6) (w 0x21da1a2c2650532 0x110413d434984ca 0x2d9c1c4850300c6 0x10405c8bd71292)) (q (w 0x313c0ba865308fa 0x348c52484b11b2a 0x17cc5cb85f70b5a 0x1ac40e381cb10f2) (w 0xaf415f8a1b052e 0xd141a48265026a 0x9ea1a4c8bb04f7 0x224213dc3490c16)))) (q (q (q (w 0x1df43d388bb09f2 0xaf40e381cb04f6 0x4d405e834504ca 0x99625b80f4826b) (w 0x994600860b0989 0x125448d8c0f052e 0xf2a13dc5f30bee 0x20c5d88acf102a)) (q (w 0x72c0f980630aa6 0x227452843458416 0x182c1a28089096e 0x7cc2a9854d04fa) (w 0x232a1a2c20b0396 0x2274303880f17ea 0xd2613e84ed0c16 0x197449f87ed0ccd))) (q (q (w 0x7cc1a280790692 0x72c13b82970332 0x2f542a98d170a9a 0x4d413d8c0f0416) (w 0x18c34883a680f3 0x1e6c40985a684f7 0x1a6c405878d096e 0x1f0c3df81f304f6)) (q (w 0x345c2a681cb1122 0x82c09a87450aa6 0x1e460782970d7a 0x300424a899284f7) (w 0x17dc2f9891b04ca 0xa5e607829704f6 0xa5c6b08a350961 0x9ec2f985f70822)))))))) (q (q (q (q (q (q (q (w 0x1e603c877d0416 0x301a13dc35b0c31 0x305a14bc223076e 0xd160b781f30396) (w 0x1fa203ccc1300f1 0x1ce43cf85b50bda 0x34840b743498f4e 0x22443d183490336)) (q (w 0x304c09a80790e72 0xd16105834482df 0x35842a981c5086d 0x205439c41c58ea2) (w 0x5bc1a28063026a 0x1e3a03cc0791826 0x1f6c3c080d1096e 0x1ce403d86b107fa))) (q (q (w 0x4d403c816f817a 0x1a3c3e38caa868b 0xa645ad43498abe 0x1a5c3788c1486e7) (w 0x7e40e7821713ea 0x17fc1338373062a 0x1e405e83451176 0x1e3a133c299026a)) (q (w 0x22ec0b743739022 0x1e405e82671122 0x8640e2416f826a 0xd1445d860b0efa) (w 0x1e405e826702de 0x5be1f385ce80f3 0x12846a2860b0e71 0x99e65d8d38838b)))) (q (q (q (w 0xaa21a2c46314b9 0x34fc34043899502 0x18c03b8069017a 0xf2e0418b3a874f) (w 0x17821f1c5930bbd 0x1dd21f4c29b08ea 0x53c44843ed876a 0x1a3c305869a829f)) (q (w 0x1dfc156848487e3 0x1e425a83390966 0xce60158078855b 0xb8c13942ad855a) (w 0xfe614c8bfd05c7 0x15f21fdc9bd0671 0x86426a8bcd0396 0xfec19c81351136))) (q (q (w 0xbc44ad4135855a 0x26fc156c00f0cb6 0xb8e171826c8673 0xfee6c481b31799) (w 0x1e5435b811d12b1 0x191c19c80ed01ca 0x4d21fecd8900ae 0x7843c343ff963a)) (q (w 0x20940f387bb00ee 0x9dc15c86950c06 0x191c08e83ff0eaa 0x25240c581c70356) (w 0x2f45e681cb07fa 0x9ba0f3cd8907f6 0x15c0f38c7b0672 0x13ba0f3c5e91b12))))) (q (q (q (q (w 0x45415242b98896 0x1cbc2f58754822b 0x79e0f3889c8673 0x5321fdca1b0579) (w 0x1e40a642418482 0xffe2d4859887fb 0x5321b7ccbb06dd 0x99461f44059976)) (q (w 0x99e133814c880f 0x33820a7c14f0299 0xff420d44178ad6 0xe261da838887fb) (w 0x2d9a20dc55d176d 0xed42894439800a 0x11165568626887f 0xf420dfccbb037d))) (q (q (w 0x167c12c43d18c22 0x111e309857084b3 0x26721c7c5ff071d 0x20b4596445581ea) (w 0xb52231c1b70a92 0x1faa16ac2cd029a 0x1dc05e446b8c12 0x11ce2f4877088e3)) (q (w 0x227223dc2b9132d 0x4f60f38701027a 0x1b5a23ec1f91a91 0x360444e447f8bd2) (w 0x362409e801d04ca 0x58c50d413d83ce 0xcde6a68336890b 0x123634d86090d2d)))) (q (q (q (w 0x12cc0b581a70d9d 0x1a34539867a834f 0x2c6c0d344a18cf2 0x5c409a84a100d2) (w 0x1e4259817302d6 0x79c116889c82d7 0x79e42e80bc834f 0x5ac09a838d16f2)) (q (w 0x226a250c16b14be 0x5ac58a44bf82d6 0x134e1a98b0889a3 0x13563468add0e6d) (w 0x129417085b11625 0x13de03c816b10a2 0x134444e89870269 0xcdc1c38d3689ff))) (q (q (w 0x297a0a7c14f091a 0x202c3df433782d6 0xcdc26a89d70b6e 0x12ec0a784ff10ce) (w 0x1e425984d1097e 0x134a0a7c1350ad6 0x80c3eb8a5d0356 0x204c433833713ae)) (q (w 0x15ac03c84b3097e 0x53e0a784f7026a 0x1b12101c4a11635 0x80c36e86d917e2) (w 0x4d42b584d1097e 0x25c0b581e7029e 0x62c171414f80f2 0x79e59882e282d7)))))) (q (q (q (q (q (w 0x9242ff814f0532 0x2f40e781f913ea 0xa642ff8c0f05ba 0xb72101c4a1029e) (w 0xfe414c8c150652 0x5cc3304249829e 0x2f42b581f9071a 0x53c0c589cd026a)) (q (w 0x53c14c8c0f0492 0x1e603c814f062a 0x14e2076c0ed0721 0x118c107857d186e) (w 0x1cfa09ac549036e 0x180c1c7812f171e 0x2f410785630ee2 0x1b5a0a7cc570ad6))) (q (q (w 0x53c24d82499ac2 0x315c2b580bd041e 0x53e68085630ee2 0x12dc1328ad318ad) (w 0xc5625b81350533 0x12dc18a89b714f1 0x127c57a43158532 0xcde620837f0a8e)) (q (w 0xa6418a817d0179 0x2b4c63a417d896e 0xa6613284b3096e 0x107c6d0845b15a1) (w 0x110218ac2b3048a 0xc242ca831f13a2 0x350a1bfc2650bea 0x1e321c3c45b14d6)))) (q (q (q (w 0xe461c3872d16fa 0x1adc3568ab90d71 0x126c32b86dc87f3 0xfe41c880bd070e) (w 0xdfc18189df0616 0x12cc25b8891062a 0x8c411680ef02fa 0xd9c1328ad515a6)) (q (w 0xbb424342998532 0x12cc14c82fd05e2 0x8c411680ef06ce 0xc562e984408533) (w 0xbc41768aad07ba 0xc5618a8598870f 0xc5421985950bbd 0x2d04229829f062b))) (q (q (w 0x8b407783870a0a 0x10ec1ff40ef8462 0x2ea2077c29901de 0x363c1bb8a29007e) (w 0xbc421e882308a6 0xd9c186846907fe 0xfe25980ef00f6 0x2c2fb81cf171d)) (q (w 0xa66259807b04ca 0xbf41768ad313bd 0x3bc13282991046 0xa64423403f807e) (w 0x3be11884b3007e 0x8c44238d8f0a65 0x1c8407786b1019e 0xfe259803f045a))))) (q (q (q (q (w 0x96c42a82770629 0x2df411084b704c6 0x62c282822d019e 0x4744f040ef8a16) (w 0xe9c58d815b0d86 0x99425b80ef0e3a 0x7242e440ef845a 0x96c415815284b7)) (q (w 0x96c58d869c84b7 0x99407786ad00ee 0xb41188367018a 0x1ec05e83270a16) (w 0x12dc259803f1616 0x1cd201fc2651b02 0x32bc24940ef825e 0x21843d5826e8463))) (q (q (w 0x4bc118425b80f2 0x2902118c7390f42 0x146442b4299825e 0xbc421d85050dbe) (w 0x4a40bf43158966 0x124c296807300ee 0xb944b681dd0532 0xedc2fb853f0f96)) (q (w 0x21541ad8ad306c6 0x4f41188315188a 0x10f412d83e1096e 0x168444289b90966) (w 0xfc1b3817d04ca 0x8c66e686c082ff 0xfc1328c050be9 0x306c1bf431582fe)))) (q (q (q (w 0x154c2ab897d04d6 0xd9c13285a90bee 0xd8e18a859902fe 0x2a121bbc2310179) (w 0x299c1bf43878986 0xd9c13285a9070e 0x2cf40598c390b32 0x5fc01f831506c6)) (q (w 0x1ac46408738807f 0x6dc01440b38e42 0x9ac21e85a082ff 0xc5664086ac84d7) (w 0xd8e00280090111 0x2b606280ad17e5 0x2b4a062ca1b0581 0xedc189437f84ca))) (q (q (w 0x1ce439f87350e82 0x5dc0488b78870f 0x2b42518153107e 0x1ec05e81a313f2) (w 0xfc1b384b303e6 0x73c0e881cb00f2 0x24625b82650bee 0xdfc0318815070d)) (q (w 0x2b625b84b302fa 0x7cc048807b17f1 0x72c03c84b3015a 0x99453b85f7039e) (w 0x2b645e80bc8123 0x244064826b1156 0x12dc13285f7039e 0xfc448884a8123))))))) (q (q (q (q (q (q (w 0x10042d4817d113a 0x246048837f0966 0x5202cc0590e29 0x153402d40158936) (w 0x2441328af7096e 0x54e1328a768123 0x68e35a88fd0d45 0x68c48787010c0d)) (q (w 0xb7440f814d07de 0x8b415189b9017a 0x1ec5648d810442 0x17dc0e780288347) (w 0x68c6c081b3045a 0x12cc01f809102a6 0xdaa01fc17d04ca 0x74402785390702))) (q (q (w 0x9942c985f4809f 0x2461328d81007e 0x1cd20a9c4e502fd 0x11020bfc71d062a) (w 0xa8c087831f020e 0x16b427682dd0612 0x15342ab81cf0b22 0x21442fb85f514ee)) (q (w 0xfc179826500f2 0x140c1bd8440820f 0x2f542c8846703e6 0x17dc2fa85570396) (w 0x13b4259807b05e6 0x9945648265007e 0x43c5648152821f 0xfc13284b300f6)))) (q (q (q (w 0x54e4dc84ec821f 0x320439641a384ca 0x2b4c57c426b8e8a 0x22740d8826b08b6) (w 0x1af42dc824e84d7 0x227413586a70d46 0x12dc0bf81a309ca 0x41c087803f14ee)) (q (w 0x2cc132817d0122 0x43e04884b3021e 0x73c2768a7b0159 0x32425b85f70a9a) (w 0xa942fa859304de 0x17c2056c26514ee 0x99468b88610b26 0x54c07484b300f6))) (q (q (w 0x244083810f015a 0x1cba01fc03f04ca 0x2463a5868515ba 0x7da056c03f0145) (w 0xdf402d41078766 0x1d4a087c4d90a6a 0x1c920a9c7570ab6 0x179c3ac417d81ba)) (q (w 0x1e400e417f8e5e 0x27dc44e401f803e 0x146c44541a38146 0x99625a8a78849f) (w 0x3104274832f1765 0x129c6738ad9017a 0x95a132c265096a 0x235c40a809100d2))))) (q (q (q (q (w 0x1ca41a286808123 0x2054034869884af 0x20fa048c12f0122 0x24612b809119c6) (w 0x95e1a389e917fd 0x1cfa135c0c90cdd 0x2b2218ac7410ab2 0x12cc3b1431f899e)) (q (w 0x80c42e8b40865f 0xc7c1978c2d029a 0xbb43bc87710ab2 0x146c61a8309000e) (w 0x2b2425384a5087e 0xc7e0e789f509d6 0x1db42908a0706dd 0xbf43bc8771065e))) (q (q (w 0x28cc015432f8a1a 0xcbc427851d0146 0x27d45648495063e 0x1cfa1a2c3e7039e) (w 0x123c08e81250582 0x71c1f383450dae 0x73c4fa80a30956 0x1d0a1a2cac9092a)) (q (w 0x53410181251552 0x71c1ad86070922 0x1b6c08480a3092a 0x9940158ac90956) (w 0x73c4fa87bd1592 0xcbc427851d068a 0x2b240e789f5063e 0xcbe25987988407)))) (q (q (q (w 0x13742ea87ef05c5 0x1e54321801d0be6 0x14344fa801f0f26 0x994101832f0966) (w 0x2b240e789f5063e 0x213c28d8c728407 0x71c101853905de 0x80e56481cf13ea)) (q (w 0xd4c1ad85390f79 0x1e2a197c491063f 0x73c4fa8345896a 0x12540e38125065e) (w 0x2b2425586db0146 0x6c2197c1cf13ea 0x1e455443678212 0xcbc3a1836706d7))) (q (q (w 0x27d405181c704ca 0xdaa197cac9039e 0x27d40d88367838e 0x28243a1436b839e) (w 0x1e2c2ae831f06d6 0xcbc21f84b50f82 0x12ac24a81c70db6 0x27d40848ac90146)) (q (w 0x1ff4361431f839e 0x12542ed85a31112 0xcbe1018ac90956 0x2b2425588110d39) (w 0x3124101832f07d2 0x285a197cac9063e 0x2b24051849507ce 0x2a4a1b5c1cf13ea)))))) (q (q (q (q (q (w 0xdac36282bd07ce 0x168c05184ab038e 0x42456482030bb6 0xc7c19781cf13ea) (w 0x1d340a682d6863f 0x178413b801d00f2 0x12cc10181f9063e 0xc7e0b888508407)) (q (w 0x18c04981cd0131 0xcbe26784cd0133 0xd541988a5302bd 0x213c4e7812f06ba) (w 0x1b2c36686c5016a 0x125425a86d30d7e 0x2d6259801f0956 0x57e255832f107d))) (q (q (w 0x136c49685ef00b5 0x19fc36c405b89ea 0x1b2c366884f0aba 0xcbe25a84cd0956) (w 0x2c6c1f383950f15 0xd56091848f0922 0xcbc1aec5630dad 0x42430383550d9a)) (q (w 0x12ac24a84b50146 0x20a411286c2865f 0x158c30385c51352 0x1b3436b847f109e) (w 0x12ac25984b50d96 0x26458d4355829a 0x1434188805a8133 0x99422a89a90daa)))) (q (q (q (w 0x1b341aa884f047a 0x12d419780990d96 0x129c25284ab0966 0x53426584cf099a) (w 0x264367405b82be 0x133425584b300b6 0x2f34150405b899e 0x26610181c70152)) (q (w 0xaf20afc9bf1b29 0x2f8211ec2c1023e 0x15414243119386 0x1d7c4c0867480ab) (w 0xd56003800b001a 0x275c34982250d01 0x89634685c10b8a 0x894303809913d5))) (q (q (w 0x1a5c2ae8aab0d32 0x12cc58d80690d1a 0x53426584cf094a 0x12d42558481109e) (w 0x2f21b5c02b00b6 0x2c6c5bc837f841e 0xdae02d84b506d6 0x129419780990169)) (q (w 0x1b3c0a684cb099e 0x16c33d80690966 0xdac25584b50d9a 0x133c13581188133) (w 0xa8205ac4ab0996 0x246a048c0911076 0x24414d8861181a 0x20c40db857d0056))))) (q (q (q (q (w 0x133425a81f30396 0x12ac06380af020a 0x12d41184091894a 0x24405e40af8956) (w 0x9ac0894091815e 0x129405a83110122 0x12ac02d84cb099e 0x12ac6e040918132)) (q (w 0x2be25a80bd16f2 0x53416b8abb1241 0x133405780bd04ee 0x2bc0d981f2815f) (w 0x129426784cb0152 0x16c04c80910956 0xd8c37d8c3c8123 0x12d402d809100c6))) (q (q (w 0x132c26784a50956 0x181c44f826480b7 0x123c5bc8425017a 0x125425a883f0cde) (w 0x4bc2f684b3003e 0x4bc36240918956 0x222c15040998246 0x30e4427834f0153)) (q (w 0x53419740b58996 0x16c259801f016a 0x31e3a4884e816b 0x41625586cb109d) (w 0x1ccc42741139206 0x53406381130463 0x2ddc0a680908227 0xd3c01d83430132)))) (q (q (q (w 0x12d413b80b50226 0x2dd2048c05b0956 0x1cd411881230076 0x16c25584b50d8a) (w 0x343c1ca8606816b 0x12cc4c08225102a 0x4bc2f6814d092a 0x15fa089c05b0076)) (q (w 0x44c366802b12a6 0x53426684ab096a 0x44e05a805b069e 0x4bc62080750ee1) (w 0x197a112c75f05e6 0x14942ae88731556 0x343af8225186a 0x12d442780070016))) (q (q (w 0x132c25384a5092a 0x1de41038c38844b 0x12cc00f8aab109e 0x213a118c12f0bda) (w 0x8941188265155a 0x53408981050592 0x2d404884b3003e 0x31c01d83f48123)) (q (w 0x2d409780910e96 0x51a048c05b096a 0x2d61568d790542 0x15ac3b8880d0179) (w 0x42432f8aab12d6 0x4dc15f8a29016a 0x2c00687630ebe 0x12d401a884f05e6))))))))) (q (q (q (q (q (q (q (q (w 0x133c25284ab0966 0x16c048814d0996 0x48c25a83548017 0x2e005884f020a) (w 0x17845cb88b3155d 0x71c05781cb0222 0x129c4df8ca515c6 0xec1a784cb099e)) (q (w 0x2c17e8039001e 0xda05ac05b0122 0x2f340518c5f172a 0x132c08885e101ee) (w 0x240dc83d3069e 0x129c26782fd0072 0x24400584ab0966 0x3264057403780b6))) (q (q (w 0xbf414d8871179a 0x24400580390076 0x2a4554403980b6 0x2d40dc80370072) (w 0x2c1a780910996 0x2604015400b80b6 0xde00584cf1136 0x280c341822107f5)) (q (w 0x2f43408b79102a 0xb7c13b885d14be 0x12d401b8079003a 0xde267800b0966) (w 0xdc08e80c50131 0x2e00584cf0956 0x1e417082031289 0xde00584cb099e)))) (q (q (q (w 0x1b5a01cc4ab0cdd 0x48c366896b0726 0x138c0848159023a 0x53425984b50072) (w 0x94a01cc4ab006e 0x213c09180cd0662 0x1bac3bf87990d5e 0x12d43b186cf0f22)) (q (w 0x12ac00584950966 0x19fc35c403b8072 0x25ac30386b70aba 0x34435586ad109e) (w 0x12d401c803b0212 0xdc0a6800b099a 0x2ebc04c40398146 0x74a01dc159023a))) (q (q (w 0xe4c0dd8637009e 0x356a027c4b50a9a 0x1dc44ad8d790ac6 0xbcc178875f08e6) (w 0xec05e405b829a 0x30ac3c6403b96f6 0x330c01d802b0e96 0x9646bc85ef045a)) (q (w 0xe425584cd125a 0x12cc252800b006e 0x330c01d4091896a 0x36c402b80648077) (w 0x93c152803b00af 0x2442768d130056 0x213c26584cd0956 0x2c01b804f00b6))))) (q (q (q (q (w 0x12cc01c84b5094a 0x21cc02b83ee8077 0x2c265803b04ee 0xee01c84b3006e) (w 0x15f4107821b06ed 0x12ac26684b50aa6 0x240c34e404f8076 0x5640688cd10d4e)) (q (w 0x2c01b801f029a 0x12ac01d80990966 0x6dc142853880af 0x164c13789c900a6) (w 0x15344fa85f3054a 0x12d42a6810f09ca 0xfbc25984cf099a 0xe4265827710e6))) (q (q (w 0xde02b80370016 0x34434e897b0d6d 0xdc027802b02b2 0x12cc01d801f0132) (w 0x2e255800b092a 0x81a01bc35d0d99 0x1dc2cb403984ee 0xf64052403b80c6)) (q (w 0x72c0e7803a809f 0xac2fb883f00a7 0x2c2fb85530016 0x16e0e78c2e80af) (w 0x2c2fb8079063e 0x2460b4818080cb 0x7a052c0790361 0x2be25980a99022)))) (q (q (q (w 0xa641ad8053017d 0x4bc4dc86b70bee 0x7c25a80af0d5a 0x75a029c00b0966) (w 0x315a029c053015e 0x14c56980af9372 0x1a0a029c00b096a 0x57408e80690122)) (q (w 0x1cd402b800b02b2 0x14c2598cd1096a 0x24604b805680a7 0x16c406181d102a9) (w 0xd1c610808a816b 0xcf45bc87c9075e 0xc2402780bd09b2 0x242c66f8aa308da))) (q (q (w 0x72c0158c5702a2 0x6944dc81cf03a2 0x59425984b515a6 0x17dc048805700a6) (w 0x2d400585f50b5a 0x59400585f70bea 0x22a027c05700a6 0x337c12b803b088a)) (q (w 0xac2758c5702a2 0x26e410181d10396 0x17d453b838515a6 0xebc25984b50bee) (w 0x2c027847509b2 0x13e02b805302ca 0x1d8c3be84731499 0x2fc2494053829a)))))) (q (q (q (q (q (w 0x15e03b85e906b6 0x4e4393408b803a 0x22e00e808b0f7e 0x3604110822d0079) (w 0x14a01ec00b009e 0x25c01e8d5514ee 0x2e3c0f982fd047a 0x12d45698c570966)) (q (w 0x17dc0e581cf1372 0x1d52048c00b009e 0x2f4032808b00ae 0x12cc00e8d5514ee) (w 0x12d45698c570056 0x4746c082211372 0x13c00585f71426 0x26c01e40578122))) (q (q (w 0x73c0e5811d00ae 0x2b4c01585f71426 0x1ed2005c00b009e 0x1e5c3e087bb02de) (w 0x734049821e8057 0xd84171801e807b 0x7245e640578212 0x15f4121853680cb)) (q (w 0xfc409408b8af6 0xe144b7409191b2 0x12b4525409397ba 0x26e24a8250812f) (w 0x27a05ac1af03dd 0x2b5c620409f8676 0x24ac69840bf8a8a 0x30e2d4842310e6)))) (q (q (q (w 0x7d2063c38b1065 0x12d41fe4105982e 0x2f6c422410f80f2 0x43c05e411380f2) (w 0x21418b410f8226 0x4e60cc83568227 0xcc13980350549 0x256435b414780f2)) (q (w 0x71c04a41518f2a 0x5961078270812b 0xc18183471011 0x606225842882d3) (w 0x6c603c814d13e5 0x6e6349816f0d29 0x14f416083530779 0x1a340dc86988393))) (q (q (w 0x59450a80bd0fb2 0x28c27583590c86 0x9d44a482770442 0x43c03c814d04e6) (w 0x1a3a0dcc003000a 0x73634686790b4e 0x1e40a680671c01 0x74e05e81ff194e)) (q (w 0x7320d3c1a70145 0x1ec03c814d03a6 0x7be5c2864283a7 0x6640cf837903a6) (w 0xc002810f0372 0x291c32141b9896a 0x2f74478811b09da 0xaf40e381cb0afa))))) (q (q (q (q (w 0xb40108be3017a 0x1e40a681b9004e 0x860d38003000e 0x46e13e81a70149) (w 0x6e600284ed03de 0x2842058155189d 0x1944a482bf07e6 0x17542758d0d045a)) (q (w 0x67c273835905c6 0x4e403d817b0372 0xc00280790042 0xa9463d4021896a) (w 0x1ec03c835909d6 0x3247004065896a 0x7340ff806719ea 0x1ec0328813194e))) (q (q (w 0x43c03c814d017a 0x8425a8003000a 0x2860dd80218272 0x2fe209cc9570581) (w 0x28409c415580f2 0x44c03d81550192 0x286010819f096a 0x2841718517123d)) (q (w 0x1e40a6819f09ce 0x44c0018005021e 0x33a416840a18042 0x31ea010c0210142) (w 0x6c2050c079022a 0x44e05080a31026 0xc3c1ba84970785 0x1ac407384c9098a)))) (q (q (q (w 0x1aa435d84b51802 0xe3435786b30d6a 0x840468079029a 0x2a843db41158ade) (w 0x1e4a0aaccd90273 0x1e40a681551542 0x55608a80a31026 0x5543cd85a70f4d)) (q (w 0x5340898115096a 0x28440980bd00f2 0x139a050c4b500f6 0x44e01080a10916) (w 0x49c32281e30f81 0x30045d180a306c2 0x32408984b500ca 0x67c1928817028e))) (q (q (w 0x1408780bd0142 0x196010807f0006 0x46a050c1690a49 0x23bc05084e71026) (w 0x1fc0328199178a 0x36fc2ef40658042 0x28608c811702c2 0x11d423b846f07ed)) (q (w 0xf1c01080350142 0x39413780070006 0x18e201ac0650536 0x2b5404a836d034a) (w 0x1c00187f7075a 0x25601184e900fe 0x182050c5af17a5 0xf3c10d8061896a))))))) (q (q (q (q (q (q (w 0x8c03f80950142 0x1e463d82e30062 0x8e01a80650042 0x1f043cb81bb0391) (w 0x13a41108b550056 0xae05e822d0146 0xdb403080250759 0x7f4492821b060e)) (q (w 0x8b4274802b079e 0x14087800700f2 0x8401a807f0006 0x8e032802304ee) (w 0x9610d8c6103c1 0x69c2768d47059d 0x1e40a682bd0376 0x8c01287d5000a))) (q (q (w 0x18fc13a40238042 0x1e8c08485a6804b 0x8b45aa86b90f2e 0x145c13b84b5004a) (w 0x8c0cf84e705c6 0x140878079029a 0x2f401a80650006 0x86010807f1a7e)) (q (w 0x1ae2011cbdb00f5 0x6c2012c0eb12b2 0xae01081a317b6 0x2a2018c51709cd) (w 0x8c01240358042 0x12d40188021003e 0x6f469e824c80c3 0x146c00384c1096a)))) (q (q (q (w 0x67c01884b709ce 0x67c1f1826c80ff 0x43c699807f06b2 0x2f6c05e8003000a) (w 0x7a030c4b700c2 0x8c05e8bef004a 0x18400f810917b6 0xc425b80210346)) (q (w 0xc625a8079029a 0x8e2030c0051865 0x289401080050a22 0x154c2ec857880ff) (w 0x1fc03c838d00e2 0x1f6433c407f896e 0x53457884c9089a 0x1fc1e783af00f2))) (q (q (w 0x7c0018005021e 0x8c5ed80bd0042 0x1ad204ac4b5096e 0x28600f844d1542) (w 0x190c0508aa10f3d 0x53422185df0b56 0x2a82050c1a300f2 0x13240d1879f0b82)) (q (w 0x23c404a82770142 0x7c5ed8023017a 0x1fc1d784b70042 0xc403c814d000e) (w 0xd439e407f896a 0xac00f85c10d6a 0x12d401884b70046 0x12dc010402380fe))))) (q (q (q (q (w 0x1ffc03d40238046 0x8ec13b829303ae 0x12f40e381328057 0x28c01185450a72) (w 0x14615810e8063 0x1514018839f0006 0x84087823b0056 0xc05184b5007e)) (q (w 0x1ce2018c1a7000a 0x139c57240358bda 0xc4493850d0a1e 0xf5400f40318476) (w 0x12d401f802b006a 0x28c11d8b690062 0xae3008079029a 0x8c01584b700c9))) (q (q (w 0x351c05c86468057 0xaf2018c22d12b6 0x8b405884390382 0x191c01f803109ca) (w 0xc4577822d027a 0x28c015822d007e 0x8bc0db813c80cb 0x24f425a825a80ff)) (q (w 0x1fc03281a30056 0xac5c480a3045e 0x180c3f8407f80ca 0x143c0328ae50c02) (w 0x8ec29c8545124e 0x4f42728ae509b6 0xac03f8b89045e 0x245c15c409580ca)))) (q (q (q (w 0x9dc01a803f003e 0x8ec300826f096a 0x8bc09e853100ca 0x1940158b89012a) (w 0x2e24117813d131a 0x28c015806500fe 0x2562d381d680ff 0x12d401a860100f6)) (q (w 0x286051803f003e 0x20c0e1819103e5 0x69c1b480a10153 0x19403c814d00fe) (w 0xad459581f680ff 0x180430180830386 0x38404a40b18a1e 0x180405880959712))) (q (q (w 0x7c11d807f0056 0xd405080a3007e 0x53403281a7096a 0x53404a40b180f2) (w 0x7c01a80790c02 0x2c45d58926806b 0x68c0a68ae50142 0xd204ac07900ca)) (q (w 0x1fc01584bd06d2 0x69c04a84b5007e 0x69c2a680650146 0x53430588028057) (w 0xc0418574806b 0x6640d9834c80cb 0x2561a7850880ff 0x1d63a280750f7d)))))) (q (q (q (q (q (w 0x91c2e2803f0039 0xdba050c5bf0002 0x20743cf40b1871a 0x3964b5878a8173) (w 0x33d2087c26902b9 0x43c3954113819e 0x1962087c06700f2 0x2dec06786bb02c6)) (q (w 0x1e2c03380790e56 0x45634c8711021e 0x1f043de8c670625 0x1e2c2b5889b0726) (w 0x1a640338115021e 0xb6a05bc0b70e22 0x1aec0678001126a 0x1caa087c0790e56))) (q (q (w 0x59c36d807910de 0x88405b844f021e 0x1a6205bc079046e 0x43e3888d1d089e) (w 0x1b6a08ac4850575 0x43c08e81150246 0x28c5f7410f816e 0x418041158002)) (q (w 0x1c4408a87c0822f 0x5cc0898698822b 0x9043d282bd1436 0x2dc03c872b022a) (w 0x2de388810f0d76 0x1cac56f8c770db5 0x45635d821d00f2 0x1aec03c81130e55)))) (q (q (q (w 0x43c05b81150d32 0x13c3d240b78e22 0x13a087c0b70482 0x44c3404f816e) (w 0x1e94087823e816f 0x43c05b878b009e 0x1052027c7110146 0x2de02787590526)) (q (w 0x1c42087c14d0035 0x1f6027814d00fa 0x2fa40fc848301c9 0x12542fb85450f7a) (w 0x43888bef0f82 0x396027814d0eb2 0x1c4408ac56b021d 0x110c1b74119809e))) (q (q (w 0x12ec4d384c50f8a 0x43888bef0f82 0x39408c804f029a 0x1f12072c0a30d76) (w 0x1d6400089790552 0x41e78139009e 0x28c027814d0e22 0x5343888001002e)) (q (w 0x1f02000c0a3009e 0x116c3e2807d06a2 0x1aec1c680010886 0x39439580a3009e) (w 0x5e027810e8003 0x1c4400081150f15 0x109a000c04f0146 0x9dc140872b02d6))))) (q (q (q (q (w 0x1f6402787590e22 0x1f405b87c50346 0x1d6435d814d00d6 0x434c8711009e) (w 0x1d64015810a816f 0x1e2c03e8711009e 0x6fa03ec6bb016e 0x2f643e286c9078a)) (q (w 0x15942b487bd0f6e 0x1aec0a687110ef2 0x434c804f0eb2 0x1f63c5807d0f82) (w 0x5c0158c1f0e55 0x1aec0a6878b00fa 0x13c3ac80010d32 0x3fc04740178e22))) (q (q (w 0xee40ff8a8d0fb2 0x1d640a6871100d6 0x400b8699009e 0x4641a240018d76) (w 0x43d280178146 0x400b807a8003 0x28c120801a8003 0x1cac1348158802f)) (q (w 0x22b43388a7f0336 0x29a027c00104ba 0xe341b787c50896 0x31741c5406b8886) (w 0x1324035867100fb 0x2c3d2804f075e 0x1ae1078000809f 0x28c0ef801b009e)))) (q (q (q (w 0x1f0415382c48037 0x1e92027c14d0036 0x1f0400589b90136 0x410686990036) (w 0x13e000820b009e 0x1f043db855b022d 0x1e40cd814d0036 0x2684031872b03ea)) (q (w 0x6e027800102b6 0x5e00580170f49 0x71c160812f0e85 0x1524045404f823a) (w 0x159c0db87c10f6e 0x43c586710aba 0x4bc5c787428117 0x13e0008779009e))) (q (q (w 0x1edc2ad8bcf0f81 0x13a400b8a7f0002 0x7cc1d4853c811f 0x70400d87428137) (w 0x12dc3cc804f0002 0x29e53781f28037 0x6e02780010036 0x13ac6b2819b131d)) (q (w 0x425b87990036 0x5c045808f009e 0x6dc450401b80d6 0x56c06e80630e56) (w 0x12dc3cc800102b2 0x15742ac878b0f7a 0x13c047801b0f82 0x13449b4001802e)))))))) (q (q (q (q (q (q (w 0x6e03e825c802f 0x1192026c19b0699 0x18c0cb820d06a6 0x1d2c2ae81f10ff2) (w 0x66c1158749020e 0x1e40e0804d0eae 0x1cba026c1c1057a 0x18c064804d1432)) (q (w 0x6dc03c88611142 0x18c0688a18809f 0x1d34397819b147a 0x2f9a035c079009a) (w 0x83c14d897d09b6 0x13c110819b182a 0x1bf4026817f0002 0x1a9c441874d00f2))) (q (q (w 0x314403c86fd00d6 0x1ae03c86fd0336 0x1e40f88bc30329 0x73c443407d8336) (w 0x13c272807d038e 0x2425b808880fb 0x22841068239000a 0x71c026807d009e)) (q (w 0x66c03e806b18a2 0x15f2004c0790dfa 0x66c4be84030746 0x1346468606809b) (w 0x242758d89029a 0xe72026c0790dfa 0x243aa874b06b6 0x1e437e84030616)))) (q (q (q (w 0x171c2288836809f 0x13cc0a68247009a 0x242758d890eaa 0xc8c027404d80f2) (w 0x22ac02686051106 0x13ac0cd806303d6 0x28f403c86fd0012 0x13603c86fd0336)) (q (w 0x1e400780e10549 0x1341bd88a0809f 0x1d32035c0790dfa 0x106c3a583231586) (w 0x25f4342829b0d4e 0x2cfc107820d0eae 0x22840f8806300d6 0x13ac201830b009a))) (q (q (w 0x1e400486fd0336 0x8bc37d8860809b 0x1bf40428083108a 0x3042035c04d00f2) (w 0x9e0138089041e 0xce401f8a4d0e99 0x32340a680271292 0x66c026806b0012)) (q (w 0x9e03c875b0dfa 0x26b203ec20f14f5 0xaa4107838912c2 0x13437e819b004e) (w 0x1d5a013c07900d6 0x32343aa86850776 0x1ac3a580270012 0x174450400980f2))))) (q (q (q (q (w 0x1bf40cd8009004f 0x18c013400980f2 0x1e437e819b0012 0x1e410686fc8013) (w 0x72c4fa40278012 0x8bc4308a7b009e 0x7c4608804d108a 0x9c0f6819b0e92)) (q (w 0x2603c86fd0012 0x2013c1250d8d 0x66c171404d807e 0x125c24c886c809f) (w 0x1af465d86b880bb 0x1c72035c60b0c1e 0x1e32045c68100d2 0x2eba047c69b00d2))) (q (q (w 0x1e438d80b79596 0x39603c801d08a6 0x3fe17982ef177d 0xd22085c00b0971) (w 0x43e05e860f16da 0x43c394819304c5 0x183c390410f817a 0x1ac35841158e52)) (q (w 0x45e4d0811480d7 0xf9c4f28a93057d 0x72c6c485a30bee 0x42455481bb1062) (w 0x42603c801d0002 0x20c40e385a9185d 0xe844a2411980f2 0x16a08dc07905c2)))) (q (q (q (w 0x16e03c85f714ee 0x1c82092c47b1b19 0x168c09241279406 0x73c08e881b0be6) (w 0xb840628277053a 0x1e4005801d05be 0x4ce4aa815a818b 0x9dc00581250039)) (q (w 0x49603c829d1036 0xafc11082b9024d 0x2c00e8125023a 0x1e414e881b04ee) (w 0x47464f8d8c824b 0x20c424a88910582 0x4942d185f5086e 0xa7403c800b003a))) (q (q (w 0x494612872c824b 0x1e405e801d053a 0x496062816d01ca 0x47403c89a10265) (w 0x49416e81c70582 0x1e400e80c502da 0x315402d40c581ca 0x46c00582dd042e)) (q (w 0x42406281190582 0x47c0208d6a80b7 0x125416c8a490ca6 0x5140ba89f503a2) (w 0xa8c65d8a77022e 0x16c00582c1023a 0x31408c82bd0236 0x363403c801d0212)))))) (q (q (q (q (w 0x31408c82c1023a 0x1e400e81090016 0x1ac40698c4a80b7 0xf7c3078b42818b) (w 0x39605e81c51976 0x1e8201ac60f0069 0x532084c0350016 0x532072c1d501ca)) (q (w 0xcfc17041179136 0x2c07281171122 0x45e0d5814d00f2 0x1e402d803f1551) (w 0x46e0d58119829a 0x5cc35281130d05 0x46c66280e502e2 0x4240d7814d00f2))) (q (q (w 0x1ac0a640e5822e 0xd601a87a080d7 0x1f92084c2190299 0xd9c0a6411783f2) (w 0x224419482350652 0x4240a680790016 0x1e439d82348213 0x280c00e411b829a)) (q (w 0x32ec44b811b007e 0xb7413b822100f2 0xffa08dc109029a 0x46411980bb1782) (w 0x17ec4fa853f0396 0x224403c80350bfe 0x33c08740bb829a 0xc841958a4902ce)))) (q (w 0x175c2ea8441096e 0x26fc0e588310bee 0x10bc02d8aa9000a 0x2ec2758235046e) (w 0x224408a829d00d6 0x75403c85fd0236 0xb74170822101ca 0x160058109029a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1982578),(2,128654873993263),(4,127005874454574),(5,225),(10,316949525984341296757613019165),(11,16617317561419301641822431885672923142),(13,16175161520),(14,14362787926),(15,14362820694),(16,963884132261617799),(17,136903090692231),(18,1080966175351767127),(19,864776894657552411),(20,1035927981665935530),(21,13893034107),(23,5608458770086332391440),(24,1094498968627798199),(26,128657893892202),(27,1053955572972249116),(28,6752057803121543815194),(29,96768432398351),(30,594274090083949449775426945160),(31,1990871),(35,8892393620046676730001),(37,2596420806301637351269552212951054),(38,1761394),(39,9187518983037966016687),(40,1080966727188471920),(41,9150639020533574271086),(42,121509860958351),(43,8929188003163032305783),(44,9150449853955188408377),(45,14362878139),(46,14315123814493904764994),(47,6493974573458757107851),(48,8929061901823173116039),(50,8486434621845811880075),(53,123155503915032),(56,9187564034978701901902),(58,74962034730069012465180698),(60,1581239),(61,15033811097),(62,1085494516138827951),(63,1085470326815842439),(67,126456051982451),(69,927841588460568591),(71,1117005966950203407),(72,16644882551),(73,1121528813870227632),(74,1040442028130091145),(75,16309199005),(76,12483526683),(77,8670987641970541060266),(78,824229107063062575),(79,136128400686889749762659555718424179056646),(80,974903),(81,1982587),(82,100613502189678),(83,96768768688154),(84,1058459725442965643),(85,134700644655253),(86,1761403),(87,131956160970863),(88,136905372664015),(89,1008908583327432800),(90,3948067134974747607087),(91,102816081961015),(92,8486511163792654278743),(94,1425454),(95,1085496717980967118),(96,119304729845782),(97,75264598384043668052394168),(98,599230686755913535758472503351),(99,132506923630792),(111,73451135836105382411550767),(113,136901546647657),(114,128651517878315),(115,63227824889926),(117,131953878499355),(118,968380584794710154),(119,113262180548635),(121,117659959230615),(122,133605495595214),(125,3283880759480446754830),(127,129205704024239),(130,74962293209700666021634190),(131,7637825841062141542546),(133,1753294),(134,576514084792098875),(136,547231159739103878495264227476),(137,30239724085265),(138,1080987068086100022),(139,797208055699030030),(140,12550750337),(149,14351864157160289263626),(152,129758144315567),(154,132506923417775),(158,15704932475),(159,102816283287577),(160,95665095450680),(161,129204361502862),(166,1572993),(167,1053965471932342351),(168,1053959970750283802),(169,1080990367291924544),(171,102264782127126),(175,102816283852951),(178,72846414743933133511409782),(183,517972787932618802),(190,1035927976699158551),(192,4464643543925894299718),(196,1819509228529057826),(198,129207784399002),(199,1085497268072161446),(203,15772238001),(210,1679517),(212,102815477915663),(214,1085484072456175761),(223,9187564045423861055566),(236,73450582433781526690152601),(237,102260353384506),(238,7181320203),(240,1085497266461343889),(241,8855400988930277572630),(243,616550663635412399146966310926),(244,119309226336310),(253,1121528813870317781),(254,1121528812595069073),(258,576496490122649617),(264,123314123386405015691821122),(273,8855446079355061403737),(275,136903963246786),(286,102815746982031),(290,136355146326136),(292,8892384592505248497692),(293,963883582505214038),(298,1040432131116228750),(301,9150625515231444877462),(307,1085490669324083278),(309,12483526807),(317,941312802441256974),(318,131957100691567),(319,549505682375368769),(323,1085494517682331823),(330,517967289300508701),(331,594278926599015239825683587153),(340,136905372786896),(341,97314765545528),(342,8965959893568273334406),(343,121503618965583),(344,14942159963120948363279),(345,128653062004760),(346,1058470171138973835),(348,4464643554371925893176),(353,102816283836459),(362,4362567728),(369,1121499123901980838),(381,136355683680375),(386,8523413688830437548166),(390,1121523315976626377),(394,1080992565912526906),(396,12027736550504451858438),(397,1121523315976560841),(398,1121529362283692178),(400,1044962122311057582),(404,16712097969),(406,7600900817820115320910),(410,1085497266461581488),(411,132506923581646),(416,1117021364273741935),(431,7564079388915934544008),(432,136355683942519),(434,1053965465556934752),(439,136905372663886),(441,1008923970718097433),(447,16174686254),(455,4501505506876257329178),(457,15772115098),(474,136905372786883),(484,8634112177563386011744),(485,62569069307998209798430854),(486,1008911875821928512),(488,8523269560994420498492),(501,102266796204086),(502,136904701403248),(503,1116998272919207993),(504,1117015862554927120),(510,1008911881928704047),(512,1099011914909302966),(513,1040455772025577647),(514,16712081537),(515,134156727894237),(518,1117025214175903897),(521,1058448728514674714),(523,43435675926575),(528,4243043903368260198426),(533,11677589530),(538,1085497268139327633),(539,1999089),(547,36876591438807675395645496),(559,1040445325121503367),(560,8892393607397393309751),(565,67078330392679),(568,11677589519),(572,9150512907648506642489),(574,96218407903247),(577,132505044123793),(580,864776896872423488),(590,12550619187),(596,63228093284426),(623,58830046748698),(624,15839289450),(628,16242229475),(629,16242262243),(630,15705358563),(631,4464643554371925901368),(632,1121513962409213999),(636,132506990428336),(637,1058472918307438767),(643,1094506666081501295),(657,9150670557827942711496),(661,7158165463548002771082),(669,517970587902730319),(673,1085497265991729328),(679,129206375235754),(694,6604483882421463040082),(722,66526963687497),(723,576525629999734809),(741,576527829022908442),(764,132506923434155),(774,9187564026181736177809),(778,14351864145614343323654),(779,1117025762320244814),(781,1747451634491129890),(783,15089733908562725388294),(786,128657893843040),(788,30225396254380090307395612),(789,62128917176349),(791,102816082608267),(792,932341891634380939),(793,9150512885652569923662),(794,132504171798703),(797,3350845),(800,3187015),(801,133056343752823),(803,133603213631642),(809,10470252679),(810,72539681625894416395173928),(811,8965991420966634496134),(817,136905372786864),(822,1121517267186155714),(823,12483526678),(827,544971292731129894),(836,1090000867430719627),(998,508960089509019718),(1004,576496490189807633),(1005,483350),(1006,136351925075990),(1011,102816283967515),(1022,522480784532529207),(1023,828762948495417479),(1026,1080949679992873053),(1027,5838954551),(1032,5838954521),(1033,136354878636151),(1034,483342),(1036,136351656632407),(1037,136353804632183),(1040,481917598943272974),(1043,109962371203209),(1045,1269774),(1047,3691192334),(1048,1999019),(1049,132506923630800),(1050,1044962122311065775),(1052,1121523864993988761),(1054,132506923581642),(1059,1008886590141939808),(1060,837749804301860922),(1065,1040432131049119914),(1068,963875885588340800),(1069,819735405792378934),(1072,1040432131183337622),(1073,9150593984536427307062),(1074,9150593972441799458873),(1075,1117024663345487984),(1076,1117015867252465760),(1077,1121496924475826326),(1078,14315123807345938333762),(1080,7158178975446732234886),(1081,136905506881720),(1082,12550815921),(1085,70375254384717),(1091,1094504467595583658),(1093,136905507012824),(1096,136355549806721),(1099,1117015865105063990),(1100,1099008066014814402),(1101,16174817440),(1102,15704998011),(1104,1040432130981970062),(1108,15503745190),(1115,927821796849270862),(1123,1035913683047768091),(1127,1062952328209227916),(1128,63227824889878),(1129,1053965469784858720),(1137,55616491349509745386061958),(1139,752166012715458582),(1143,1085463728604979342),(1144,1085484072456282306),(1146,1080990362393010288),(1148,66524816007216),(1149,132506923581610),(1152,96216797241383),(1154,1089997567486255182),(1156,7896048723000072126550),(1160,545000429789265945),(1164,1085497268072218825),(1170,132506923581627),(1175,35667370430758769427669039),(1177,3837386685927263756335),(1179,123314123386405014953541657),(1180,129200200360015),(1181,1121528814205984976),(1183,684627416971264024),(1188,1094477526070509718),(1196,5838684185),(1201,7600900817820719300686),(1207,1121528813870252208),(1208,1058459725509836934),(1210,6174621755),(1216,5301813265),(1220,576527830633791591),(1224,67075712827451),(1226,237590),(1229,5301780497),(1232,5838921754),(1233,8634085150470546735193),(1234,837770698042949747),(1237,1121515618656944322),(1240,7896044216647773003834),(1244,1925340),(1245,132506990280809),(1247,12550594707),(1255,6174687291),(1260,116010826260627),(1262,1040455772629491847),(1265,1121530463808970968),(1270,123157785346070),(1274,16712098028),(1275,16712098027),(1277,1121515617918664857),(1281,47832514355250),(1282,117655663566870),(1286,1999083),(1288,807172572689278726433099333704),(1289,15906332826),(1301,53332220182593),(1302,102266795638798),(1310,11745411214),(1316,123160135016604),(1322,7158178974346951868550),(1323,8265105217604838694970),(1325,121510599155912),(1332,9150449852305653301398),(1335,1171482),(1337,5838708761),(1339,16712098012),(1340,131956832059503),(1341,1040432681274704047),(1345,1085496717376848066),(1348,1053968771004096598),(1349,576527830231138359),(1358,1237018),(1359,1053968769125048378),(1363,1080943082922958874),(1364,133053457809578),(1365,70376462598231),(1366,15571148995),(1368,8965991420967171367046),(1373,16174940336),(1376,2068998919981883390543564107759622),(1381,10402586679),(1383,66526963761232),(1384,62128917250127),(1385,1974492),(1386,15772434619),(1388,128658297176175),(1389,1933405),(1392,1974365),(1393,12550750355),(1396,132506990485680),(1397,1925213),(1398,121509458231453),(1405,1080990366889271354),(1406,9150666047630171045977),(1407,531487983854608409),(1408,63227824889881),(1411,9187564043225575653527),(1413,1040455773166362759),(1415,9150593984536695742522),(1416,9187564037178396377293),(1417,1999025),(1419,576514084456497177),(1421,237582),(1426,968376736571383955),(1427,53332220059677),(1428,122105197422654854925770786),(1430,132502896590990),(1434,8596714223584733315110),(1435,1117025214578606255),(1439,1040432681274695830),(1440,8523413684433464967302),(1443,7896048732895475589254),(1446,549505682912428097),(1450,62126769504303),(1453,16174817464),(1454,35667554925223303713710118),(1455,9150454357005060808861),(1458,8855473063568490938479),(1461,128655746359360),(1463,7158178974345274146950),(1464,302093037177474016524588507191),(1468,113259361722383),(1469,5301985302),(1470,43434400669721),(1471,62126769504304),(1479,106665178693807),(1481,133055739748507),(1482,16644980971),(1483,16644980972),(1486,576514084792033297),(1491,1094503917638443174),(1493,136355616964783),(1494,15772434607),(1495,12550791322),(1496,1080977169931051089),(1500,1008908581582118970),(1507,128656685785191),(1508,129756399468738),(1509,133056679076022),(1510,133603213631658),(1511,132506923581615),(1514,15906234534),(1517,113811735830663),(1518,1121528814205984944),(1522,16376537323),(1536,1117015867252736089),(1537,53331817357341),(1540,8634085116382599127127),(1544,96768768655499),(1548,1049465170840576134),(1553,752164363649351735),(1555,9187523502581048852632),(1557,8892393607397393309752),(1563,114912791191690),(1564,133603750527158),(1569,1121530463808970936),(1571,549502382296875034),(1579,131957100494959),(1583,16644980977),(1586,9150666051479267631279),(1589,133053457809583),(1590,1058452577610760367),(1592,123615100178949695544115210),(1600,3959873561),(1606,1053955575388168256),(1607,132506923540685),(1614,1040432681274720431),(1615,576527279267217495),(1616,9187564043226314096814),(1618,12550791315),(1619,128658296397871),(1621,495422350444249105),(1622,136905507012792),(1625,9187527987483609186358),(1629,16712081601),(1630,12550807706),(1633,117659959230487),(1637,8264843986837359870045),(1643,1008885487811289147),(1645,9150620988537844391975),(1651,126457662529583),(1652,133606434889911),(1655,1008919572671488015),(1663,128656685785135),(1664,1053965471932342368),(1667,134155922235567),(1670,1099011913835569335),(1672,130305953226799),(1675,130307631538351),(1680,1171515),(1688,75264635291046463315312792),(1689,101712409403439),(1695,102816082436238),(1701,106114684526745),(1704,106114617417881),(1712,132504171708573),(1713,1085484071852195997),(1714,8523413689380864647334),(1725,864791189852258333),(1728,14765482162),(1732,16242262139),(1735,12550643851),(1736,15772115100),(1748,131955220668463),(1749,9150404794861318774800),(1750,74960116079538558556667951),(1767,569517707998579937309006938246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083891 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a05dccc302b9 0x32ec03c8b5b16be 0x1ec25b80ba8213 0x1e40ea83f100ce) (w 0x2c0a68cbb04ce 0x19c10e848280cf 0x19e0058267029a 0x2ee3b3860b0ef9)) (q (w 0x43e0a6803f00b5 0xd6c2ff85fb0a59 0x46e01a806701ca 0x19c03b80e5022d) (w 0x17fc13d857c822f 0x46c29f811700ee 0xd60058067006a 0x19e3a0860f0e71))) (q (q (w 0xd40028875025e 0x17ec0338229056e 0xd4194800101ca 0x396005800510ea) (w 0x57c52486531b9d 0x17540a28b930642 0x13ac25b8d810bae 0xaf408782bf1062)) (q (w 0x43e0a6807900b6 0x53414e8c8100d5 0xb74005810f00ce 0x7540a680e505c2) (w 0x1db2002c035000a 0x2c08a40e5955a 0x140a68079006a 0xd40058890800b)))) (q (q (q (w 0x2f2c0334005800a 0x1ec01f806b1902 0x1e408a800503aa 0xd60058405029a) (w 0x168c2d487fd0001 0x740028115141a 0xd402d806700f2 0xd6202800b029a)) (q (w 0x754089807b00d5 0x8741f88079112e 0xd4448814d0036 0x13e2002c0050016) (w 0x2f444882130176 0x22442a9814d000a 0x82c05e40358016 0x19a05dc14d000a))) (q (q (w 0x2f42c18c8118d6 0x1e465d8115000a 0x32040334005829a 0x42d488310232) (w 0x1e408a806b000a 0xd416e829d1976 0x16005814d0176 0x181a01ac1210db9)) (q (w 0x243a94067800a 0x21642e0806b87fa 0x122426240bb8e9a 0x21ca087c74f000a) (w 0x11343ad86a70536 0x1d3408784430896 0x35ec005803f0e9e 0x43e01f874d0d8e))))) (q (q (q (q (w 0x2e3c061807b053d 0x17d42f981cf0aae 0x2c01f805b05e6 0x44e69081f4807f) (w 0x208ac0051515 0x168c5f24117910e 0x46e2cd80008233 0x13aa08fc4e50001)) (q (w 0x164c00041218b06 0x49e00282d6824b 0x1322099c583046d 0x142624139800a) (w 0x5362d48000828f 0x17320aac5ad0001 0x14263415f800a 0x58e116800082c3))) (q (q (w 0x20b3c5ab0001 0x141694169845e 0x5b62c1868882d7 0x20b9c58309d1) (w 0x160c5ca41759292 0x5fe2c18c5e82f7 0x20c8cbcd0001 0x160c5cb419393ea)) (q (w 0x68e6868000832b 0x20d3ccad0001 0x21cc00041af94ee 0x436002810c8363) (w 0x172a0dcc0050fb1 0x1410241bd800a 0x7262838000838b 0x169a0e6c58306c1)))) (q (q (q (w 0x160c55441d1800a 0x7562c1864283a7 0x204ec0050139 0x100400041d783b2) (w 0x77e002898883b3 0x185a0f5c5831209 0x160c17d41ed8b06 0x80e0028b9c83df)) (q (w 0x207ac0f50001 0x27dc00042059562 0x85e6748000840f 0x21ea10ecc390001) (w 0x14025421f800a 0x8960028aaa8097 0x36b2115c88b0001 0x2e9c000422d800a))) (q (q (w 0x37e06f8000845f 0x52118c005162d 0x1464f4015800a 0x8d620380008467) (w 0xc72051c5830145 0xab400042378b06 0x8ee32380008473 0x15a11fc5831b11)) (q (w 0x195c00040578b06 0x1600281648483 0x204bc0970001 0x160c03040c38186) (w 0xc6018800080c3 0x2062c5830189 0xfc000410f821e 0xfe6d586848003)))))) (q (q (q (q (q (w 0x1e9a0b2c5bb00cd 0x2b6403342438936 0x315c28b8ad8849b 0x946101874a849f) (w 0x1cfa129c3af02c1 0x19a12bc7350ac6 0x159405e42598146 0x1c9c2ac872884bb)) (q (w 0x99624a814684c7 0x99e39c8bb9028d 0x51a134c443028d 0x9c6221826d8936) (w 0x1b0a13ac1b303a5 0x12cc390427184e2 0x2c44541427184e2 0x740f4822484f7))) (q (q (w 0x19a138c2710503 0x12462341e983d2 0x17430a812d02b6 0x36c56781470666) (w 0x582142c8d101ae 0x126c01b4299892a 0xa760058766806f 0x2c31288d300cd)) (q (w 0x13e410781c711f6 0x1184122429d853a 0x11843aa424596d6 0x91403385650f7e) (w 0x83c0e380bd11f6 0x55427c88f10432 0x52c5d742ad829a 0x2d04258820f119e)))) (q (q (q (w 0x1c17682ff043a 0x15dc1228066800f 0x2fc05e832119fe 0x13e41568219041e) (w 0x55414e84bb000e 0x206a003c14d0bee 0x1e0a68007009a 0x2b3c23c83b9007d)) (q (w 0x30aa01fc44b0572 0xfe01f874f10ca 0x16020a5c1610f4d 0x14742a98833000a) (w 0xa761ed8434800b 0x15ec1c685d306dd 0x168c0af42bb95b2 0x183428e829c858b))) (q (q (w 0x2dc439942cf8aa6 0x15bc1f684e10eda 0xb4605180a10aa6 0xb4e5ee820f1941) (w 0x14ba002c2a90009 0x137c26e811d0586 0x1db4168813306b6 0x14576800d09c2)) (q (w 0x2fc56c85f30b46 0x28412382a902e6 0x12542a981930146 0x161b7838d15a6) (w 0x28c0b980bf0499 0xdbc1c685530326 0x6840018c36801b 0x83c090818f032e))))) (q (q (q (q (w 0xed45ee82d315da 0xdbc1c68005001a 0x154c0c980a1048e 0x51c3b3400395a6) (w 0x740a380c4800b 0x110c00289ab13f6 0x2b4c24a84af0006 0x154c12381930016)) (q (w 0xae2002c17f0007 0x18945b5801d0506 0x2840338247015a 0x17cc2d185f70956) (w 0x2eac05e8ca70aa6 0x24cc00e400d8006 0xa743c680f50a1a 0x2fe123821b03c2))) (q (q (w 0x71413c80b50c51 0x8b434d81b903fe 0x1efc3dc8d63017e 0x1ec437b877d0eb6) (w 0x91c5d580bd001a 0x17dc04b80030276 0x52a006c553000a 0x1df46b18919075e)) (q (w 0x17dc2558495012e 0x23e41e640b58aa6 0x246457483af03f2 0x91c1798006817f) (w 0x1e2a980050be6 0x2d400380bf1ac5 0x125404b8003001a 0x154c00285f70956)))) (q (q (q (w 0x1d3c1288684800f 0x24bc3a9400d91f2 0x11843a940b591f2 0x15e428680b50ad2) (w 0x136c08b800d11e2 0x23c459a8578801b 0x336c2b482030f1a 0x343dc87a70d36)) (q (w 0x2f447d811709b6 0x7e410d820f038e 0x1c293801b09c2 0x25c00180a1048e) (w 0x142fb84ab092a 0x12c2001c1090aa6 0x1617f857d09ae 0xa8c0b88a490a85))) (q (q (w 0x17cc208800516b6 0x86465d85530bee 0x1600182471136 0x1e3a28a5704cd) (w 0x83c006c25d00cd 0x2fe0da8630816b 0x19a062c1b30051 0x2f207ac0a30142)) (q (w 0x1db456a8ca70c6a 0x31454f41098e7a 0x15a405e820f179e 0x5cc12380f50212) (w 0x15f444c836e8213 0x83c59b8bcf0576 0x159c2b484e1017a 0x1d4a099c5530ac2))))))) (q (q (q (q (q (q (w 0x4cc46386d50842 0x4240b980050006 0xf5c52440f581ea 0x24ec09080c70bee) (w 0x5fc2a982d30a2e 0x31e12380f50006 0x3d623c815f0f19 0xd4084c28302bd)) (q (w 0x1b741218160806b 0x12240b04133875e 0xc05081330212 0xebc2bd850d000a) (w 0x1d3a099c5530afa 0x143409987a70212 0x1405085530af6 0x4ee2a981928267))) (q (q (w 0x52e0ec820709d9 0x4ce063813b0265 0xa9c07a803f00e9 0x54201fc5790a1a) (w 0xeb403d80631042 0x28401f82ad09fa 0x83c05e821b03f2 0xdf46478495000a)) (q (w 0x148c026801d0af2 0x31c52481930706 0x17cc20884b105fe 0xc2a981330bee) (w 0xd4013403f848e 0x2842bc850d007e 0xe0c0638193000a 0xc2f984110962)))) (q (q (q (w 0x26ea013c5530bee 0x1cfc44e8109016a 0x4243df40358e8a 0x15e4033850d04ba) (w 0xbfc1c18635048a 0xd42f984110962 0x1400180a10aa6 0x2f9201ac02715a6)) (q (w 0xd464784b102aa 0xd6063800315a6 0x323c3aa8b6b0019 0x18d42f984110962) (w 0xd43a4872f0bee 0x1400180a10aa6 0x31c2a98193004e 0x142d18436800b))) (q (q (w 0x154419a40058016 0x9e28d822a801b 0x7201ac3af0271 0x1c6c2de81ef1356) (w 0x1d61f38a10807f 0xfe051803f03d1 0x1ca456884b70e39 0xc0c38d83071ac6)) (q (w 0xa04221800b0e42 0x1d0201fc03f04e2 0x70409040a18aba 0x261fe8008816b) (w 0x1e32017c02f0d1d 0x156403340c7969a 0x117c05a89dc81eb 0x3fe07f8c6c816b))))) (q (q (q (q (w 0x426141844b088d 0x10c2099c3650f3d 0x1274501413b8b7a 0x40404f810282a3) (w 0x1343b0409f86ea 0x2812080c5bf0b8a 0x12dc0aac76101ba 0x5c620b86fe82bf)) (q (w 0x5fe17482e71321 0x1d7417382e5082d 0xba41728180831f 0x5fe2f6817e8303) (w 0x1d920c9c50d0589 0x17b403341a18f9a 0xb9425981a0836b 0x1d74002877305ce))) (q (q (w 0x163a002c15502be 0x120aac2e905d6 0x152409840058202 0x47c2fc88fa8203) (w 0x1341c6810a82bf 0x1d7401584928217 0xb9c11d811d0216 0x42e002871905d2)) (q (w 0x42e085817f0e61 0x5cc5e7415582aa 0x1dbc2ad87730216 0x1dac2b486ff0ac2) (w 0x14052871882ff 0x1dac08585bb02fe 0x1d82052c10b0146 0xba417284b70276)))) (q (q (q (w 0xb9409d417f8216 0x5fa09dc10b05d2 0x21ac3bd417f8192 0x34411086a90302) (w 0x1d842de813b02aa 0x1d94085817f096e 0x63c09dc0050e32 0xba4175856c82ab)) (q (w 0x572085c6050216 0x9dc0bfc12708fa 0x42c4308c9d0192 0x1c640cd80790e8e) (w 0x2940aa86ff000a 0x1dcc47786868217 0xe743e683b900c6 0x1d9417382e5072e))) (q (q (w 0x1438c81818336 0x42c05281550dfe 0x42c09d875c8217 0x1d7430181808217) (w 0x1c6408580a50056 0xac3ae8171000a 0x1c6417382e50216 0x2ea002c00b000a)) (q (w 0x1aa052c5bf009a 0x29402687170b76 0x4b40ad406b8176 0x32c63840a580de) (w 0x13425c40bb800a 0x14602887408217 0x65209dc19b0825 0x27b20aac54517ba)))))) (q (q (q (q (q (w 0x6dc04d4171828e 0x2c03d409b823e 0x3241398cc28303 0x8bc0c9811a831f) (w 0x8840c5813d023e 0x46e2dc825f04c2 0x11409480191581 0x5740ac84310892)) (q (w 0x141f385bd11a2 0x11606e88d08033 0x13b41a58a5b0a9d 0x69c0d888310186) (w 0x30e0a681af046a 0x26c0db81cf022d 0x2e605c87928137 0x4d408083a91659))) (q (q (w 0xe40b54101836e 0x1ea410f89368073 0x15f43da4117800a 0x45c1cc8ad1075e) (w 0x441ad86b50c3e 0x6cc52a87b300f6 0x71c50982bf031a 0x1bbc3b682c11b1e)) (q (w 0x46002879f02e6 0xb0400881b308e1 0x4b4094873d0daa 0x21c259812f0246) (w 0x4608e860503aa 0x74a08bc33714f1 0x9f4033413d8376 0x64e4028146831b)))) (q (q (q (w 0x187a0d0c9a10e51 0x1443641a7800a 0x6e600286148363 0x4aa0ddc0050561) (w 0x14025412b800a 0x71600289368097 0x520ecc0050421 0x1402e4015800a)) (q (w 0x5e002801680bb 0x27a0f0c0050509 0x9940d74005800a 0x7a6110825e813f) (w 0x7a00ac5ed0029 0x242400f4203854e 0x846125801e840f 0x2210cc07907f9))) (q (q (w 0x37c00f400980f2 0x87e2dd8b5c81bf 0x4220ebc04d03ad 0xe340a741098b6e) (w 0x58424c81c4829f 0x16f4033422b9456 0x8be06e8262845b 0x5920d8c1b90361)) (q (w 0x22840b941658146 0x70e0e182b50106 0x49a11dc5c100cd 0x754033424383f2) (w 0x4c0968004848b 0x56441781470272 0x1622d80cf0206 0x2dec3c484b703c5))))) (q (q (q (q (w 0x4bc02880bd08b6 0x1e5c43381d08027 0x5642e38013009a 0x1e3414486ac8027) (w 0x33e2b480bc809b 0x2b6a081c02b00cd 0xc3433641e3839e 0x16cc03342478242)) (q (w 0x24c4d589e28497 0x28605081da84a3 0x45e56c8173022d 0x42c08b825312dd) (w 0x282129c4b70966 0x7cc031813d102a 0x2f462b81b710a6 0x106408b82531b52))) (q (q (w 0x45e25984b70216 0x339c3af8093037d 0x24e2b58cff1b52 0x2f1c01b80e51ac1) (w 0x24c05e8135049e 0x12dc08b8495015e 0x8345d88160806f 0x78c049cda9017a)) (q (w 0x83c057c037096e 0x5b461b40e5806e 0x65c49282a90582 0x33fc67381c7039e) (w 0x12dc08580e5017a 0x39605780370966 0xdfa08bc11d1979 0x12dc077813d8ad6)))) (q (q (q (w 0xe3c134836e837f 0xdc05780ad037e 0x26e467f40e581ca 0x3941bf8495096e) (w 0x2f201bc037015e 0x15742b587a3026a 0xdc057cd010f02 0x2ba01bc4b3096e)) (q (w 0xada057c4b3096e 0x22c11486771202 0x22e0ad8063011e 0x23e3a58479024d) (w 0x2a9a045c08b0e95 0x82c106808b0aba 0xdc05684b30216 0x22e25b820f025e))) (q (q (w 0x22c0e38a6f1141 0x12dc1078a79025e 0x1b340238b788117 0x36a45938d1102b6) (w 0x15ac077875f19ce 0x8a44884047854e 0x11c004871d01cb 0x339c35686330f1a)) (q (w 0x11e05e807b0ad6 0x12cc25b810b0116 0x22e05780370c0a 0x11e30280470215) (w 0x41608281cb03e5 0x6fe53c84fb18ad 0x11c0df8d210209 0x12cc01b80af0116)))))))) (q (q (q (q (q (q (q (w 0x352c4024105896e 0x1ada0dfc7570d72 0x4d464686d71aa2 0x12cc0a741bf837e) (w 0x1bcc095805c8417 0x2942d2801b0f5a 0x6fc141825f0416 0x1574302822901ca)) (q (w 0x4bc1c7849b0ac6 0xdc04580ad008e 0x2bc25b84b30216 0x1ca409a87268037) (w 0xd0409a87c28257 0x15742b1812b0036 0xdc0578047020a 0x7d200dc4b70966))) (q (q (w 0x11e40ad80631846 0x115c0d8412b8e3a 0x5841b8804907ca 0x56c4ba8c03028e) (w 0x354436641b18936 0x56406c80d50362 0x1c7407286ad0256 0x6c3c186e90f1a)) (q (w 0x22c0238105025e 0x181425984b70216 0x2e3a00dc0af006e 0x6c0ed84b70ebe) (w 0x55467340478832 0x11c05e8cff1b52 0x11e25984b70216 0x53c2b580ff0179)))) (q (q (q (w 0x95a045c4b3008e 0x2f404580a1026a 0x12dc20c80470ad6 0x4f439a40478036) (w 0x45c1c7408b8142 0x6c023808b015a 0x28620c84b7015e 0x13ba06ac20f008d)) (q (w 0x1ab431982930232 0x35405e807b19fe 0x1e3405786050966 0x28403c874b006e) (w 0x2bc0238093096e 0x7040e94093896e 0x42c62b8da9017a 0x6c023808b0966))) (q (q (w 0x6e25b80930832 0x11c0fc8213011d 0x24c25b80370142 0x134002401b8036) (w 0x1c7400d807b0d5a 0x1e0c374878d0126 0xdc25984b70142 0x1602381e3015e)) (q (w 0x19a00dc20f1ac1 0x341a01bc005015a 0x20d41828b3f0baa 0x66c0f681211616) (w 0x42c0f585bf0e3a 0x17da023c4b3096e 0x2f54450853900aa 0x11c0cd84b7036e))))) (q (q (q (q (w 0x42c0f585bf0e3a 0x11e01b84b70966 0x9cc4d2862f01d9 0x13625984b70216) (w 0x2ca40c4828f024d 0x2743748783058e 0x1cd403385bf0e3a 0x2b4002807b0d5a)) (q (w 0x1e0402380bd0216 0x1e2202ac4b3096e 0x22e0fc820112de 0x15411583af05aa) (w 0x1e0c06580bb0376 0x2740f681eb0dd2 0x1ab403385bf0e3a 0x42c056800500f6))) (q (q (w 0x1b425984b70f02 0x3bc0ac8047017a 0x12dc39a8815096e 0x49c13b81e680ab) (w 0x2f404e8055000a 0x12cc25b8781008e 0xb04193896280db 0x103c0e586cd0882)) (q (w 0x2f741288b1b0812 0x1a2c3c481ad160e 0x7e40ff82010116 0x12dc3c0809d0ebe) (w 0x1ec05e806d0966 0x1b602a84b3008e 0x9dc5aa82cf0f11 0x12cc3c0809d0ebe)))) (q (q (q (w 0x2f425b806d16f2 0x67c196408b808e 0x12dc04582e3164a 0x2f2401e408b80aa) (w 0x32f40b6830d104e 0x42c02f81cf0436 0x5dc02a84b70ebe 0x22dc259804700f6)) (q (w 0x1541718b25033e 0x1b45bc806300f2 0x22c02380bd096e 0x7e43318788807b) (w 0xf413b812716aa 0x1e0402380bd013a 0x1e1201ec4b3096e 0x14085803d02ca))) (q (q (w 0x31a01ec4b3096e 0x42c04e803d03da 0x2f43c08005015a 0xf625b84b3008e) (w 0x42c01e81150e39 0x1405684b3096e 0x11e09481b8807b 0x42c4dc81a5048d)) (q (w 0x64c02ac4b3096e 0x16cc3ba87c311ea 0x2b4c25984b70216 0x17e01b8147092a) (w 0xed40d6845d03f5 0x2b4402f406d8552 0x1fc030405f807a 0x66c0fa8c110112)))))) (q (q (q (q (q (w 0x4406480bd00a2 0x266c40a81f903fe 0x42c2dd80fb1302 0x12cc03c806b096e) (w 0x82401e8069011a 0xf41dc806901f6 0x12cc01b807900d6 0x60c165406180be)) (q (w 0x12640e280170c76 0x3f40b58161019a 0x2c6c052881502ba 0x1f6c1654069876e) (w 0xb54093828b01fa 0x126c24c81c50c76 0x56203fc3b702c2 0x58424c8017802e))) (q (q (w 0x7d40cd86ef0022 0x1cc05e807f03f2 0x1a4031807700de 0x5a008c5bb076e) (w 0x5e1cd849900de 0xc6400b812d008d 0x5e22c805d0c82 0x5c03980cd02b9)) (q (w 0x1401e80370b76 0x106425984b70216 0xb3c37b401780be 0x1b9c379867d0d7e) (w 0x1842d9849b002e 0x1e4035805f0022 0x12dc085803d006e 0x56200bc1610966)))) (q (q (q (w 0xec40e280a50176 0x11e01e805f002e 0x2ec0d3807302b9 0x714023812d0252) (w 0x17c01e80170762 0x1bbc15486f6808f 0x5c1d780470de6 0x1e4035805f0022)) (q (w 0xdc2d985bb007a 0x4625984b70216 0xa7a00bccb3184d 0x11e07c8011059a) (w 0xc240d2862b0d85 0x177c2f0851b0b5e 0xf41668017008e 0x7bc04385bb01f2))) (q (q (w 0x16fc008803f0e36 0x12cc25b810b006e 0x1b0c5768054802f 0x1c6c090830d0c56) (w 0x1ca425984b70216 0x1ca449c803d1976 0x7bc00b806b1976 0x16fc01e8011010e)) (q (w 0x12cc25b810b006e 0x341c2ea804c8023 0x17da00bc19b106a 0xaa41d785530532) (w 0x66c17189a4808f 0x12cc25b810b009b 0x69458d86d280bf 0x1ec43b489ab00c3))))) (q (q (q (q (w 0x42c00880370b66 0xc22034c4b3096e 0x177c28d85af00c2 0x2f403b80690bc2) (w 0x1ec43b4803d00be 0x1c8c2dd87a90b66 0x42c00880370b7e 0x2f72030c4b3096e)) (q (w 0x2d5432a85530556 0xbd40c3818505ee 0x16cc3d8800905f2 0x16fc39185bb0f52) (w 0x12dc0858011006e 0x1a603082770966 0x1eb442981f916fd 0x5c0908135036e))) (q (q (w 0x18413b8069017a 0x16cc3d880090ed2 0x16fc39185bb0f52 0x12dc0858011006e) (w 0xa6c02f40118966 0x15200bc4b300f6 0x1ae4355803d055e 0x17e00b8011008e)) (q (w 0x1ae402f862b0d39 0x5c008803d008e 0x11e0b286b4802f 0x306422089d9046d) (w 0xa6c3ff883908d2 0x5c023807b01d2 0x1425984b70216 0x4bc39740178022)))) (q (q (q (w 0x2b40488066808f 0x65202fc017000a 0x12dc085807b1a2e 0x17e00b805f0966) (w 0x1400b824b0d79 0x12cc25b810b015a 0x1a8a00bc05f0022 0x154361405f822a)) (q (w 0x21c38d84950936 0x12dc08581ef0b7e 0x5c01b81610966 0x74c01d8a2c806f) (w 0x1a0410a857d0396 0x5c02f807b0e52 0x42c05680050022 0xedc1d784b3096e))) (q (q (w 0x45401e80370772 0x2b425984b70216 0x66c0894011800a 0x45439085bb0f3e) (w 0x12dc08580ad000a 0x1403384b30022 0x83466b4017815a 0x4401e8739002e)) (q (w 0x1ce4097842b0966 0x5e2598011007a 0x1a3c03681650f3d 0x42c10081ff0f46) (w 0x1e43a78005096e 0x2f201bc4b30022 0x12cc3b38037171e 0x1e9a01bc0170022))))))) (q (q (q (q (q (q (w 0x12dc08580370496 0x12cc0088005015a 0x1bb4002804a806f 0x12cc03c874f0f3a) (w 0x2ebc05e40558022 0xdc00b811d00aa 0xf24297403782b6 0x7d43d0819b06b6)) (q (w 0xec05e81ab0382 0x42c01b806300ee 0xf400280ad096e 0xde00b84b30022) (w 0xdc01dc1150e41 0x2b425984b70216 0x86201bc011000a 0x1ac45be87210096))) (q (q (w 0x12dc05e807b19de 0x1e74376803d000a 0xdc0fc84b30022 0x6a44158cbc8097) (w 0x19c2dd879f0336 0x1405684b70216 0x12c01b8017007a 0x4401d84b30022)) (q (w 0x2b425984b70216 0x2040a14005800a 0x5e002805a8023 0x156405e80111345) (w 0xa5c33c82250abe 0x1ac400286af0782 0xa6435840118ade 0x30040a68011006f)))) (q (q (q (w 0x3d46044011800a 0x1abc2de80a31372 0x440028c01029a 0xbc1dc80368023) (w 0x1abc35585af03fa 0x110c0028c0106de 0x88c2a985f70d62 0x1aba008c0050022)) (q (w 0xa7a017c005044a 0x156c05e80b91a0e 0x26c4111805b0abe 0x12e41c689cf06de) (w 0x442ef86b1005e 0x1abc1f384431802 0x442fa8495000a 0x40e58190805f))) (q (q (w 0x562000c2350be6 0x1abc4e7812f083a 0xbc00086a5092a 0x1460080110bea) (w 0x74438804e8023 0xbe0028763003e 0x7c1c982071b21 0xd7c1d64037800a)) (q (w 0x694346806302ee 0xc2465581e5075e 0x16bc0c5850102c2 0x1d8c2f085df05c6) (w 0x8c01780bd0402 0x7403c874d003e 0x363c5b7403b800a 0x2f4699803a807b))))) (q (q (q (q (w 0x10403c874d005e 0x8c01b81210636 0x1400e81d50972 0x12e41c6836f0446) (w 0x4422684431802 0x1254113403b800a 0xdc090831b0076 0x740ea84b90046)) (q (w 0x3004008844d0ec6 0x81c01e403b800a 0x143b1801f003a 0xee01d8258807b) (w 0xec00282250f1d 0x10600284b88077 0x12e0d7814d0001 0x146008005003e))) (q (q (w 0x13e01d8011089a 0x443c788110e71 0x3004025804f000a 0x2a2201dc0050076) (w 0x13c401b80bd005e 0x1400e82110046 0x14600844d005f 0x4201bc03b0022)) (q (w 0x1401b878f1022 0x21c45a38b3e8023 0x157c2ad80bd0172 0x1d9c01d836f0f46) (w 0x8c22180051802 0x1425c838d1802 0x13e01b80110e72 0x1e8c2af80b70179)))) (q (q (q (w 0x3004221836f0f1e 0x1c8400284b9071a 0xec0088739009e 0x141b94011806e) (w 0x73412c40378e72 0x2c008403b800a 0xf413686ce8023 0x7c25c8021007b)) (q (w 0x30aa027c0050f1e 0x1561188545075e 0x17e068801111a1 0x2bfa030c39f1079) (w 0x440278005039a 0x1a618580e6809f 0x4400288d10039 0x1be002806d9986))) (q (q (w 0x1b2023c04712b1 0x29a2027c005009e 0x81436789950192 0x1d8c03c810b0042) (w 0x13c002801f02c6 0x3442db87dc80db 0x42c015806700da 0x81436e4073809e)) (q (w 0xc417985b7132a 0x344039802100ce 0x13c002810b0056 0xd4615406d80da) (w 0x3443ee40358a8a 0x1de010820480e7 0x3444ca86dd00e6 0x1df4002879b0216)))))) (q (q (q (q (q (w 0x7c03c804680e7 0x1840af4047800a 0x18608f80d10026 0x1f603c82a500f9) (w 0x1f412e88110e7d 0x4a03fc005003e 0x18403f801381a2 0x18142238005003e)) (q (w 0x18630182930022 0x2a7a02ac29300a9 0x7c00980551022 0xa4c3028447000a) (w 0x11c00880610c06 0x13c085806d00e6 0x168c1f081a28027 0x126c09184ef091e))) (q (q (w 0x11c10286ce808f 0xbcc03c874d0526 0x58c09f40478062 0x42c010804700ab) (w 0x4c00286030c0a 0x44027806d00e6 0x13c02a80370027 0x4e00980050f1e)) (q (w 0x4c00e881903a1 0x3ac0d04037800a 0xcc04a8d62808f 0x25c042819d064a) (w 0x34c4f640338482 0x13e002801d0e42 0xa240278acb02a1 0x7401b87a70e42)))) (q (q (q (w 0x19a009c0050026 0x2c00940378236 0x1446886ae8027 0xafa027c0130022) (w 0xfbc0ac811d03d2 0x1f6c35280770d46 0x1af42db86ab009e 0x265434e80050d5e)) (q (w 0x1acc30d404f8026 0x33c35a40558d3e 0x10c49f819f0332 0x5a403380550372) (w 0xa44146818f04de 0x1af42db869f04ee 0x36c06b8cc30192 0x10e00280130d5e))) (q (q (w 0x10c22380350d71 0x1af42db801102f6 0xac00986a70d5e 0x12e402780051986) (w 0x2c00980050d62 0x1a8c40386ae806b 0xd402d86a500f2 0x39a01ac013000a)) (q (w 0x4400586b103c2 0x14357869f0d66 0x4c01a823f0d7a 0x1abc13f86bc8087) (w 0x19a027c6a7000a 0x1af42db85630566 0xd435b80050d5e 0xacc02740558026))))) (q (q (q (q (w 0x1a92027c013006a 0x1f407987db0066 0x1435589950d3a 0x97402a86ad0086) (w 0x158435a85590d72 0x4c01a86b7009e 0xcc03e8cc28067 0x158412e86b90d6a)) (q (w 0x1adc002804f0ab2 0x55a019c013006a 0x1e40028cc300b6 0xf2009c0130066) (w 0x7400884b90046 0x14005878f0026 0xd612c85bd0067 0x10dc0f981410049))) (q (q (w 0x49c0ae81f900c6 0x6bc69882771062 0x960098005029a 0xaa4621816711e1) (w 0x344012806a807b 0x10e00580350066 0x10c0b1813f0065 0x34c40d74043806a)) (q (w 0x4c002814d053e 0xd4021800b009f 0x68c24a81708087 0x10b41f0814d035e) (w 0x10c00580130022 0xce01a803301a2 0x13a021c495035d 0xce00580350066)))) (q (q (q (w 0xd6002805f003d 0x1400f80250011 0x2a7c0808afa80ab 0x34402a881100bf) (w 0x86202ac005003e 0x34402a80bd004a 0xd40058005003e 0x239c0bf40258066)) (q (w 0x26c2af80bc806b 0xf43ed83150e82 0x12e4009829f043a 0x87406880c3000a) (w 0x7c0128b01053e 0x4c0088033000a 0x26fc07840258016 0x2c04017801280ab))) (q (q (w 0x2182017c0330022 0x140b1802300aa 0xbc012804f0026 0x1b5a02ac0050972) (w 0x47c10280df14e6 0x12e401880230392 0x157c1f6825d000a 0x1e8a030c013017a)) (q (w 0x18414f803d013e 0x15405e855f07da 0xbc01280330022 0xce00284b90026) (w 0x14018821709d9 0xcc0178025009e 0x190402e40258016 0x4e4073833300ea))))))))) (q (q (q (q (q (q (q (w 0x1e4037402f828e 0x16c04f80b28063 0xc403c80050022 0x2c01280318026) (w 0x12e41c6802e804b 0x16f435886b30022 0x13cc01280050d5e 0x1740ee81b88067)) (q (w 0x39c13d830f0d6e 0x36c24a83af00e2 0x23440a3813901ae 0x1aac34f86b30026) (w 0x14ec1f384b90d62 0x1ad400880050d5e 0x56a019c0250066 0x6e409684930092))) (q (q (w 0x35c06d83bf00ba 0x1ae446881470272 0x4405183e70066 0x1abc358869f0d66) (w 0x1a92008c025000a 0x6bc24a8001021a 0x1ac400286af029a 0xc40098011004a)) (q (w 0x15c03340018016 0x1ec002829b0336 0x72008c03b0002 0x28c0088005045a) (w 0x269413b84468023 0x18143018005161e 0x4ec52a87e68027 0x14400980b50382)))) (q (q (q (w 0x22a400481c30202 0x26000807b0336 0x100c6b283ab04a9 0x66c00480138242) (w 0x1c52004c00100f6 0x1400e8b0f008a 0x24000807b04ea 0x1efa004c0110082)) (q (w 0x9657e844b0ab2 0x404090820f1ac9 0x345c09840318336 0xce0cd8a3d0752) (w 0xc4019812118c9 0x218a018c00100f6 0x51a01dc203100e 0xc4002803b15c2))) (q (q (w 0xea01ec0410012 0x2bac0a3403b800a 0x10400480310076 0x9411788d0808b) (w 0x80c018803d008a 0x10400880050012 0x4019807a8013 0x403d819b0026)) (q (w 0x1ce401d88d08027 0x374000807b016e 0x4c002878f0e42 0x132004c0410012) (w 0x65a009c0010536 0x6dc0f881f70752 0xd4c56d84a8804b 0xf9c0db854d0a72))))) (q (q (q (q (w 0x240028013003a 0x98a018c00100f6 0xc52019c03f06de 0x4c01880b104ea) (w 0x1ec00880410012 0xcc06e80c10002 0x4c00e838d0062 0x1ec00880410012)) (q (w 0x1a2019c0050002 0x98a01dc5050886 0xf6002801d100e 0xf428b803b0161) (w 0x7401881210066 0x1ec00280090026 0x2602080110002 0x5cc0008bad00f5))) (q (q (w 0x75412640118012 0x44009c23f000a 0x36c0d340318012 0x640de81d901ae) (w 0x241224019805e 0xbe008823f000a 0x1cf409781dd0031 0x1ea437783e70f66)) (q (w 0x4411f800903aa 0xc41c68005003e 0x2420680008033 0x5bc110852a8067) (w 0x7c000873f0e66 0x1dc4124403b800a 0x87c0718588807b 0xec601803d09ba)))) (q (q (q (w 0x8fc002801f07ce 0x414d89a50316 0x1400481d50066 0xc410780bf0022) (w 0xce00c800100f6 0x2eac038800d13f5 0x6401985610ee2 0x24000807b041e)) (q (w 0x36018838d0022 0x7c00681330449 0x3600880050012 0x6cc0f983a51575) (w 0x403d8013041e 0x360088009001a 0x5f406e85610e4d 0x1400e8a9f0fb6))) (q (q (w 0x340048011005e 0x6610780c48027 0x24009800100f6 0x240ea818d001a) (w 0x2c008823f000a 0x1414a801c8013 0x3600480790e42 0x1c540068d510d85)) (q (w 0x3600480790002 0x3406e8d510cdd 0x2403c801d0002 0x5c004400d800a) (w 0x40c0800b001a 0x1ca42ad87248013 0x4624d810c801b 0x171439087150d86)))))) (q (q (q (q (q (w 0x4436e4013803e 0x7c2db88690e8a 0x5a40e381068023 0xbe14d8c9d14f6) (w 0x4c0cd88a90022 0x403d8009000a 0x1c5400a86c28023 0x37439186e10e42)) (q (w 0x4e04c801f02b2 0x1400f82330e89 0x2a7459f40158e72 0x1ec5dc80150536) (w 0x2cfa00ac0990002 0x112c223827704d6 0x1400f86d90dba 0x403d8009021e))) (q (q (w 0xce16480388063 0xb241e840318062 0xc201cc6d10f46 0x5414380390022) (w 0x2640cd88a90216 0x403d8009021e 0x1ec0cd88a9005e 0x4c004810b0002)) (q (w 0x140034011800a 0x1b6423586dc800f 0x2eac04c80330daa 0x1e000807b000e) (w 0x2124665810d108d 0x13b405f81d702d2 0x1ec0048101041e 0x56002801f0002)))) (q (q (q (w 0x7c39e8afb0475 0x1b2c061402f800a 0xa6c0198009000a 0x8c00a802f0002) (w 0x26400080070536 0x42c08780110026 0xfaa003c0050012 0x264003802b1342)) (q (w 0x240858005003e 0x5a4070825a800f 0x2f6c51e8083001e 0x1ec0cd88a90012) (w 0xf2c51e40118002 0xa6c0118c9d167e 0x1ec0cd88a90022 0x2bec0ef40118002))) (q (q (w 0x40a00ac73d0e8a 0x42c00880051026 0x25c405440238012 0x4070802f96ca) (w 0xc613e80250332 0x241378169005d 0xc413e80250332 0x9413b8242804b)) (q (w 0x6dc053800100f6 0x4bc000807b04fa 0x1ec5d580150046 0x42c01580110002) (w 0x54c0ef40158012 0x2eac00a87530eb6 0x44015800100f6 0x8ea00ac0090216))))) (q (q (q (q (w 0x7c03d873d00be 0x8e00280010056 0x1400f80430219 0x42c00880150046) (w 0x1d9c06140238012 0x14000829b0046 0x240858011002a 0x16406e80368023)) (q (w 0x206400487150e8a 0x20640da8005003e 0x11a00ac005003e 0x1cbc3a281090006) (w 0x1400f87390e2a 0x1c00880150c06 0x8e08f8bac8007 0x8a012c00904c6))) (q (q (w 0x4243aa40238012 0x8c0d085590f7e 0x403d801b004a 0x2410e8005003e) (w 0x9609780150c06 0x1e8c01185590f41 0x1ec00180250036 0x4400a821d0002)) (q (w 0xd2001c009000e 0x1c54397805901ba 0x7c40c800100f6 0x340ef4015800a) (w 0x2eac40387250e5a 0x1400f800100f6 0x4400a85ed0006 0x2bb44fd80268007)))) (q (q (q (w 0x2400081af034a 0x1c0088003043a 0x5340a540078012 0x4400180070012) (w 0x1e400280128007 0x403d8d510006 0x20c11c40038006 0x840ba8a3d01c2)) (q (w 0x2400080050336 0x2ac0bc88e2800f 0x2ebc07b8d3f1626 0x117c571823d03e6) (w 0x1c00282a10366 0x1ec00480030216 0x2b2c42d400d8002 0x6cc22f8baf194a))) (q (q (w 0x42c003801d1b1e 0x403d80030012 0x12a003c00d000a 0xc003800d8012) (w 0x6cc0048190800f 0x32f465281368023 0x6cc00880650052 0x403d80090216)) (q (w 0x17ca009c0070006 0x6cc15e8009024a 0x56000807b0006 0x17dc0a481450221) (w 0x41c0168001034a 0x2b5413e8053001e 0x645d782a1002a 0xa40e78d8f194a))))))) (q (w 0x140d9810b0022 0x1ec00180070026 0xc00680090002 0x58003002e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h86 h94 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1191,(R u34 Z2134 34),(R u63 Z3237 63)⟩,⟨Z336,Z1400,(R u45 Z2284 45),Z3901⟩,⟨(R (R Z588 u16 16) u140 140),(R u98 Z1732 98),Z2630,Z4021⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R Z2911 u128 128),Z4105⟩⟩,⟨⟨(R u65 Z116 65),Z1235,Z2180,Z3328⟩,⟨(R u1 Z417 1),(R (R Z1442 u84 84) u90 90),Z2342,Z3922⟩,⟨(R u15 Z621 15),Z1781,(R (R Z2696 u84 84) u114 114),Z4041⟩,⟨(R (R Z964 u81 81) u84 84),(R u111 Z1989 111),(R (R Z2964 u123 123) u125 125),Z4136⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1303 18),(R Z2220 u123 123),Z3633⟩,⟨Z486,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2456 u47 47) u176 176),Z3943⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1828 98),Z2756,Z4061⟩,⟨Z1064,Z2031,(R u63 Z3035 63),Z4162⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1366 u31 31) u155 155),Z2254,Z3773⟩,⟨Z541,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2512,Z3983⟩,⟨Z814,Z1875,(R u63 Z2817 63),Z4081⟩,⟨(R (R Z1151 u31 31) u151 151),Z2064,(R (R Z3122 u123 123) u128 128),(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1202,(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨(R Z348 u79 79),Z1404,(R u45 Z2296 45),Z3905⟩,⟨Z598,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z4026⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1949 98),(R Z2933 u185 185),Z4110⟩⟩,⟨⟨(R u65 Z126 65),Z1248,(R (R Z2191 u47 47) u171 171),Z3489⟩,⟨(R u65 Z434 65),Z1452,Z2370,Z3926⟩,⟨(R u45 (R u15 Z631 15) 45),Z1794,(R Z2721 u181 181),Z4046⟩,⟨(R u18 Z983 18),(R u111 Z1999 111),(R u126 Z2992 126),Z4141⟩⟩,⟨⟨(R u1 Z207 1),Z1343,Z2228,Z3641⟩,⟨Z512,Z1503,(R (R (R Z2460 u16 16) u47 47) u176 176),Z3947⟩,⟨Z704,(R u98 Z1838 98),(R u86 Z2783 86),Z4066⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2043,Z3081,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1375,Z2259,Z3823⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R (R Z2538 u81 81) u114 114),Z3993⟩,⟨Z818,Z1894,(R u63 Z2824 63),Z4089⟩,⟨Z1156,(R u45 Z2077 45),(R u63 (R u45 Z3138 45) 63),Z1156⟩⟩⟩,⟨⟨⟨Z88,Z1216,(R u98 Z2160 98),(R u63 Z3273 63)⟩,⟨Z400,Z1412,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3910⟩,⟨Z612,Z1763,Z2653,Z4031⟩,⟨Z934,Z1962,Z2946,Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R (R Z2196 u47 47) u171 171),Z3498⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u157 157),(R Z2377 u109 109),Z3931⟩,⟨(R u45 Z638 45),Z1799,Z2732,Z4051⟩,⟨(R Z1044 u22 22),Z2013,(R (R Z3015 u90 90) u114 114),Z4149⟩⟩,⟨⟨(R u65 Z231 65),Z1351,Z2233,Z3668⟩,⟨(R u15 Z519 15),(R (R Z1628 u31 31) u160 160),(R u111 Z2466 111),Z3952⟩,⟨(R Z721 u94 94),Z1850,(R u126 Z2793 126),Z4071⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2051,(R Z3096 u188 188),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1391 u123 123),Z2266,Z3849⟩,⟨(R Z560 u79 79),(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z4007⟩,⟨Z822,(R u34 Z1906 34),Z2869,Z4094⟩,⟨(R (R Z1177 u95 95) u119 119),Z2106,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u86 Z1223 86),Z2170,Z3319⟩,⟨Z404,Z1427,(R u45 Z2331 45),Z3915⟩,⟨Z616,Z1770,Z2679,Z4036⟩,⟨Z960,(R (R Z1982 u47 47) u167 167),(R (R Z2959 u123 123) u125 125),Z4121⟩⟩,⟨⟨Z176,(R (R Z1286 u81 81) u90 90),(R u111 Z2203 111),Z3602⟩,⟨(R u65 Z450 65),Z1490,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3936⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z4056⟩,⟨(R u86 Z1057 86),Z2020,(R u63 Z3025 63),Z4156⟩⟩,⟨⟨(R u65 Z238 65),Z1361,Z2241,Z3703⟩,⟨(R u15 Z529 15),Z1649,(R Z2487 u128 128),Z3957⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u45 Z1860 45),(R u63 Z2808 63),Z4076⟩,⟨Z1135,Z2055,Z3117,Z1135⟩⟩,⟨⟨Z329,Z1395,Z2270,Z3895⟩,⟨Z565,(R u34 Z1726 34),(R Z2619 u179 179),Z4017⟩,⟨(R Z827 u79 79),(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128),Z4098⟩,⟨Z1182,(R u34 Z2119 34),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,(R u34 Z2135 34),(R u63 Z3238 63)⟩,⟨Z342,Z1401,(R u45 Z2285 45),Z3902⟩,⟨(R (R Z590 u16 16) u140 140),(R u98 Z1735 98),Z2636,Z4022⟩,⟨(R u18 Z887 18),(R u98 Z1942 98),Z2912,Z4106⟩⟩,⟨⟨(R u65 Z117 65),Z1236,Z2185,Z3412⟩,⟨(R u1 Z421 1),(R (R Z1444 u84 84) u90 90),Z2344,Z3923⟩,⟨(R u45 (R u15 Z622 15) 45),Z1789,(R (R Z2697 u84 84) u114 114),Z4042⟩,⟨(R (R Z966 u81 81) u84 84),Z1991,Z2965,Z4137⟩⟩,⟨⟨Z194,(R u18 Z1305 18),Z2223,Z3635⟩,⟨Z498,(R (R Z1498 u94 94) u125 125),(R (R (R Z2457 u16 16) u47 47) u176 176),Z3944⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1829 98),(R (R Z2779 u22 22) u62 62),Z4062⟩,⟨Z1065,Z2034,(R u63 Z3036 63),Z4163⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u155 155),Z2255,Z3774⟩,⟨Z542,(R (R Z1657 u95 95) u128 128),Z2513,Z3985⟩,⟨Z815,Z1881,(R u63 Z2820 63),Z4082⟩,⟨(R (R Z1153 u31 31) u151 151),(R u45 Z2065 45),(R u63 Z3135 63),(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u86 Z1210 86),(R u98 Z2152 98),(R u63 Z3270 63)⟩,⟨(R Z352 u79 79),Z1406,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3906⟩,⟨Z606,Z1746,(R (R Z2646 u119 119) u123 123),Z4028⟩,⟨Z917,Z1955,(R Z2934 u185 185),Z4111⟩⟩,⟨⟨(R u65 Z127 65),Z1273,(R (R Z2192 u47 47) u171 171),Z3493⟩,⟨(R u65 Z437 65),Z1453,(R u126 Z2371 126),Z3927⟩,⟨(R u15 Z632 15),Z1795,(R Z2722 u181 181),Z4047⟩,⟨Z1023,(R u111 Z2002 111),Z2994,Z4143⟩⟩,⟨⟨(R u1 Z211 1),Z1344,Z2229,Z3642⟩,⟨(R u15 Z513 15),(R (R Z1525 u22 22) u62 62),(R u111 Z2462 111),Z3948⟩,⟨Z706,(R u98 Z1839 98),(R u126 Z2787 126),Z4067⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2044,(R Z3092 u188 188),(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z310,Z1381,Z2261,Z3842⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),(R (R Z2539 u81 81) u114 114),Z3995⟩,⟨Z819,(R Z1900 u109 109),(R u63 Z2826 63),Z4091⟩,⟨Z1158,(R u45 Z2083 45),(R u63 Z3139 63),Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1217,(R u98 Z2161 98),(R u63 Z3274 63)⟩,⟨Z401,Z1413,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3912⟩,⟨Z613,Z1764,Z2654,Z4032⟩,⟨Z935,Z1971,Z2947,Z4118⟩⟩,⟨⟨Z139,(R (R Z1282 u81 81) u90 90),(R u111 Z2197 111),Z3500⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u157 157),(R u127 (R u111 Z2414 111) 127),Z3932⟩,⟨Z650,(R u34 Z1800 34),Z2745,Z4052⟩,⟨(R u86 Z1051 86),Z2016,(R u63 Z3019 63),Z4153⟩⟩,⟨⟨(R u65 Z232 65),Z1355,Z2235,Z3690⟩,⟨Z522,(R (R (R Z1629 u16 16) u31 31) u160 160),(R u111 Z2468 111),Z3953⟩,⟨(R Z722 u94 94),Z1852,(R u126 (R u86 Z2794 86) 126),Z4073⟩,⟨(R (R u86 Z1126 86) u94 94),Z2052,Z3111,(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1392 u95 95) u123 123),Z2267,Z3854⟩,⟨(R Z561 u79 79),(R u98 (R u65 Z1695 65) 98),Z2594,Z4009⟩,⟨Z823,(R u34 Z1910 34),Z2897,Z4095⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2112 u109 109),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u86 Z1224 86),Z2173,Z3323⟩,⟨Z405,Z1430,(R u45 Z2333 45),Z3916⟩,⟨Z617,Z1778,Z2681,Z4037⟩,⟨Z961,(R (R Z1983 u47 47) u167 167),(R (R Z2960 u123 123) u125 125),Z4122⟩⟩,⟨⟨Z185,(R u18 Z1293 18),(R u111 Z2207 111),Z3604⟩,⟨(R u65 Z452 65),(R (R Z1494 u94 94) u95 95),Z2435,Z3937⟩,⟨Z671,(R u34 Z1812 34),(R Z2751 u125 125),Z4057⟩,⟨(R u86 Z1058 86),Z2021,(R u63 Z3029 63),Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1362 u31 31) u155 155),Z2242,Z3756⟩,⟨(R u15 Z530 15),(R (R Z1653 u94 94) u95 95),Z2488,Z3958⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u45 Z1866 45),(R u63 Z2811 63),Z4077⟩,⟨Z1139,Z2056,(R (R Z3118 u123 123) u128 128),Z1139⟩⟩,⟨⟨Z330,Z1397,Z2271,Z3896⟩,⟨Z574,(R u34 (R Z1729 u2 2) 34),(R Z2620 u179 179),Z4018⟩,⟨(R Z828 u79 79),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z4099⟩,⟨Z1187,(R u34 Z2122 34),(R u63 Z3232 63),Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1199,(R u98 Z2145 98),(R u63 Z3241 63)⟩,⟨Z345,Z1402,(R u45 Z2286 45),Z3903⟩,⟨Z594,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z4023⟩,⟨(R u18 Z893 18),(R u98 Z1943 98),Z2920,Z4108⟩⟩,⟨⟨(R u65 Z118 65),Z1242,Z2186,Z3424⟩,⟨(R u1 Z423 1),(R (R Z1446 u84 84) u90 90),(R u126 Z2367 126),Z3924⟩,⟨(R u45 Z628 45),Z1791,(R (R Z2699 u84 84) u114 114),Z4044⟩,⟨(R (R Z967 u81 81) u84 84),(R u111 Z1993 111),(R Z2990 u62 62),Z4138⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1306 18),Z2224,Z3637⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1499 u95 95) u125 125),(R (R (R Z2458 u16 16) u47 47) u176 176),Z3945⟩,⟨Z701,(R u98 Z1836 98),(R u126 Z2781 126),Z4063⟩,⟨Z1069,Z2040,(R u63 Z3037 63),Z4165⟩⟩,⟨⟨(R u15 Z302 15),Z1369,Z2257,Z3817⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),Z2525,Z3987⟩,⟨Z816,Z1882,(R u63 Z2821 63),Z4085⟩,⟨(R (R Z1154 u31 31) u151 151),(R u45 Z2070 45),(R u63 (R u45 Z3136 45) 63),(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u86 Z1211 86),(R u98 Z2154 98),(R u63 Z3271 63)⟩,⟨Z353,Z1407,(R (R (R u45 Z2298 45) u47 47) u173 173),Z3907⟩,⟨Z608,Z1751,Z2647,Z4029⟩,⟨Z922,Z1958,(R Z2935 u185 185),Z4112⟩⟩,⟨⟨(R u65 Z128 65),Z1274,(R (R Z2193 u47 47) u171 171),Z3495⟩,⟨(R u65 Z440 65),Z1455,(R u126 Z2374 126),Z3928⟩,⟨(R u45 (R u15 Z633 15) 45),Z1796,(R Z2724 u181 181),Z4048⟩,⟨Z1037,(R Z2007 u119 119),(R u126 Z2997 126),Z4145⟩⟩,⟨⟨(R u65 Z221 65),Z1349,Z2230,Z3644⟩,⟨(R u15 Z517 15),Z1606,(R u111 Z2463 111),Z3949⟩,⟨(R Z718 u94 94),(R u98 Z1840 98),(R u126 (R u86 Z2788 86) 126),Z4068⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2045,(R Z3093 u188 188),(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1389 u95 95) u123 123),Z2262,Z3847⟩,⟨Z558,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),Z3999⟩,⟨Z820,(R Z1903 u109 109),Z2829,Z4092⟩,⟨Z1161,Z2088,(R u63 (R u45 Z3140 45) 63),Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,(R u98 Z2163 98),Z3317⟩,⟨Z402,Z1418,Z2329,Z3913⟩,⟨Z614,Z1765,Z2656,Z4034⟩,⟨Z938,Z1974,Z2948,Z4119⟩⟩,⟨⟨Z172,(R (R Z1283 u81 81) u90 90),Z2198,Z3524⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u157 157),(R u127 (R u111 Z2416 111) 127),Z3934⟩,⟨Z652,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨(R u86 Z1052 86),Z2017,(R u63 Z3023 63),Z4154⟩⟩,⟨⟨(R u65 Z233 65),Z1356,Z2236,Z3691⟩,⟨(R u15 Z524 15),(R (R (R Z1630 u16 16) u31 31) u160 160),(R u111 Z2470 111),Z3955⟩,⟨(R Z723 u94 94),(R u45 Z1854 45),(R u86 Z2795 86),Z4074⟩,⟨Z1129,Z2053,Z3112,Z1129⟩⟩,⟨⟨Z319,(R (R Z1393 u95 95) u123 123),Z2268,Z3866⟩,⟨(R Z563 u79 79),(R u34 Z1721 34),(R Z2615 u179 179),Z4011⟩,⟨(R Z825 u79 79),(R u34 Z1916 34),Z2898,Z4096⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2115 u109 109),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1228,Z2174,Z3325⟩,⟨(R u1 Z408 1),Z1439,(R u45 Z2336 45),Z3918⟩,⟨Z618,Z1779,Z2690,Z4038⟩,⟨Z962,(R (R Z1984 u47 47) u167 167),(R (R Z2961 u123 123) u125 125),Z4133⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u18 Z1297 18),(R u111 Z2209 111),Z3613⟩,⟨Z455,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2446,Z3938⟩,⟨Z681,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨(R u86 Z1059 86),Z2025,(R u63 Z3030 63),Z4159⟩⟩,⟨⟨Z262,(R (R Z1363 u31 31) u155 155),Z2252,Z3765⟩,⟨(R u15 Z531 15),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2499,Z3959⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u45 Z1867 45),(R u63 Z2814 63),Z4079⟩,⟨Z1145,Z2057,(R (R Z3119 u123 123) u128 128),Z1145⟩⟩,⟨⟨Z332,Z1398,Z2275,Z3898⟩,⟨Z575,(R u98 Z1730 98),Z2623,Z4019⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),Z4100⟩,⟨Z1189,(R u34 Z2125 34),(R u63 Z3233 63),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1200,(R u98 Z2148 98),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191)⟩,⟨(R Z347 u79 79),Z1403,(R u45 Z2295 45),Z3904⟩,⟨Z597,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z4025⟩,⟨(R u18 Z898 18),(R u98 Z1948 98),Z2926,Z4109⟩⟩,⟨⟨(R u65 Z125 65),Z1247,Z2190,Z3488⟩,⟨(R u1 Z424 1),Z1447,(R u126 Z2369 126),Z3925⟩,⟨(R u15 Z630 15),Z1792,Z2700,Z4045⟩,⟨(R u18 Z972 18),(R u111 Z1995 111),(R Z2991 u62 62),Z4139⟩⟩,⟨⟨(R u1 Z206 1),Z1341,Z2226,Z3639⟩,⟨(R (R Z510 u66 66) u90 90),Z1501,(R (R (R Z2459 u16 16) u47 47) u176 176),Z3946⟩,⟨Z702,(R u98 Z1837 98),Z2782,Z4065⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2041,Z3071,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1370,Z2258,Z3820⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),(R (R Z2537 u81 81) u114 114),Z3990⟩,⟨Z817,Z1888,(R u63 Z2823 63),Z4086⟩,⟨(R (R Z1155 u31 31) u151 151),(R u45 Z2076 45),(R u63 Z3137 63),(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u86 Z1212 86),(R u98 Z2157 98),(R u63 Z3272 63)⟩,⟨(R (R Z378 u16 16) u136 136),Z1411,(R (R (R u45 Z2299 45) u47 47) u173 173),Z3909⟩,⟨Z610,Z1754,Z2652,Z4030⟩,⟨Z926,Z1961,(R Z2938 u185 185),Z4115⟩⟩,⟨⟨(R u65 Z129 65),Z1277,(R (R Z2195 u47 47) u171 171),Z3496⟩,⟨(R u65 Z441 65),Z1464,(R u126 Z2375 126),Z3929⟩,⟨(R u45 (R u15 Z634 15) 45),Z1798,(R Z2726 u181 181),Z4050⟩,⟨Z1038,Z2011,(R u126 Z3003 126),Z4147⟩⟩,⟨⟨(R u65 Z225 65),Z1350,Z2231,Z3651⟩,⟨(R u15 Z518 15),Z1617,(R u111 Z2465 111),Z3950⟩,⟨(R Z720 u94 94),(R u98 Z1841 98),(R u86 Z2789 86),Z4070⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2047,(R Z3094 u188 188),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1390 u95 95) u123 123),Z2265,Z3848⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z4005⟩,⟨Z821,Z1905,Z2859,Z4093⟩,⟨(R Z1176 u95 95),Z2093,(R u126 Z3220 126),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u86 Z1222 86),Z2166,Z3318⟩,⟨Z403,Z1426,(R u45 Z2330 45),Z3914⟩,⟨Z615,Z1769,Z2678,Z4035⟩,⟨Z941,(R (R Z1979 u47 47) u167 167),Z2958,Z4120⟩⟩,⟨⟨Z174,(R (R Z1285 u81 81) u90 90),(R u111 Z2201 111),Z3582⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u157 157),(R u127 (R u111 Z2425 111) 127),Z3935⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨(R u86 Z1053 86),Z2019,(R u63 Z3024 63),Z4155⟩⟩,⟨⟨(R u65 Z237 65),Z1357,Z2240,Z3697⟩,⟨(R u15 Z525 15),(R (R (R Z1631 u16 16) u31 31) u160 160),Z2476,Z3956⟩,⟨(R u15 Z735 15),Z1855,(R u126 (R u86 Z2799 86) 126),Z4075⟩,⟨Z1130,Z2054,Z3113,Z1130⟩⟩,⟨⟨(R u15 Z320 15),Z1394,Z2269,Z3868⟩,⟨(R Z564 u79 79),(R u34 Z1724 34),(R Z2616 u179 179),Z4013⟩,⟨(R Z826 u79 79),(R u34 Z1917 34),Z2904,Z4097⟩,⟨(R (R Z1181 u95 95) u119 119),Z2117,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1233 u84 84),Z2179,Z3327⟩,⟨(R u1 Z411 1),(R (R Z1441 u84 84) u90 90),(R u45 Z2338 45),Z3920⟩,⟨(R u15 Z620 15),Z1780,(R (R Z2695 u84 84) u114 114),Z4039⟩,⟨Z963,(R u111 Z1986 111),(R Z2962 u123 123),Z4135⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1299 18),(R u111 Z2214 111),Z3632⟩,⟨(R Z483 u2 2),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2447,Z3941⟩,⟨(R (R Z693 u16 16) u142 142),(R u98 Z1827 98),Z2753,Z4060⟩,⟨Z1063,Z2028,(R u63 Z3031 63),Z4160⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1364 u31 31) u155 155),Z2253,Z3767⟩,⟨Z536,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2511,Z3981⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u45 Z1872 45),(R u63 Z2815 63),Z4080⟩,⟨(R (R Z1150 u31 31) u151 151),Z2059,(R (R Z3120 u123 123) u128 128),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z333,Z1399,(R u45 Z2283 45),Z3900⟩,⟨Z585,(R u98 Z1731 98),Z2624,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),Z4103⟩,⟨Z1190,(R u34 Z2132 34),(R u63 Z3234 63),Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
