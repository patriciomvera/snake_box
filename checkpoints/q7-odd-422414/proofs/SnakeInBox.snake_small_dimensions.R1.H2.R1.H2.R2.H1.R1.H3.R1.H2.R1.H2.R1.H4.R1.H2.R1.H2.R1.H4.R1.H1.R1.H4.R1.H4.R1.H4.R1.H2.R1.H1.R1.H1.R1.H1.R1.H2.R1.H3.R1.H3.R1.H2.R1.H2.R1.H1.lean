import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876131) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 99740291233316286277107722) (lf 16309313747)) (node (node (lf 5301739535) (lf 16107724912) (lf 5301739535) (lf 5301739535)) (lf 792729753094504590) (lf 8929206032956583854226) (lf 3293467)) (node (lf 5838659591) (lf 16443154581) (lf 12765570287955624935450) (lf 3359063)) (node (lf 8117414155484147122316) (lf 581699) (lf 1044962122311188646) (lf 95667175669776))) (node (node (node (lf 4764852231) (lf 117659421818926) (lf 4764852231) (lf 4764852231)) (lf 12416524425) (lf 15906480331) (lf 1103514964915290292)) (node (node (lf 927820697673220230) (lf 15369683030) (lf 927820697673220230) (lf 927820697673220230)) (lf 7583703081) (lf 1761367) (lf 3162411)) (node (lf 10330573015638421454856) (lf 101167352037526) (lf 14832853149) (lf 3424615)) (node (lf 270361) (lf 1876169) (lf 136904835915945) (lf 10200834072))) (node (node (node (lf 756688309946753158) (lf 15369420854) (lf 756688309946753158) (lf 756688309946753158)) (lf 783720904639398026) (lf 13893157006) (lf 1990875)) (node (node (lf 3422773267) (lf 1876074) (lf 3422773267) (lf 3422773267)) (lf 63225610018867) (lf 118211594469526) (lf 3522871)) (node (lf 1946378259) (lf 33539064422427) (lf 1802400) (lf 3441009)) (node (lf 1466531) (lf 127007486189767) (lf 7584194667) (lf 10469269532))) (node (node (node (lf 13624369291) (lf 133053390143546) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 50033618214931) (lf 3227907)) (node (node (lf 99516339626131) (lf 136355683172466) (lf 99516339626131) (lf 99516339626131)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3227973)) (node (lf 120409073885339) (lf 4094124085) (lf 1908965) (lf 3375485)) (node (lf 56628003282983) (lf 7047159881) (lf 132506990739632) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 1335402) (lf 1335431) (lf 1335431)) (lf 8486322021408760414342) (lf 981897982156300482) (lf 2007157)) (node (node (lf 3154239495) (lf 16644595832) (lf 3154239495) (lf 3154239495)) (lf 96768768655502) (lf 6241820755) (lf 3440927)) (node (lf 100615582834823) (lf 170427993702438) (lf 14832853203) (lf 3539287)) (node (lf 6375563287) (lf 1630403) (lf 66528037642343) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 126455514972206) (lf 9597689991) (lf 9597689991)) (lf 32438747504683) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 88520417992841) (lf 133055269191766) (lf 88520417992841) (lf 88520417992841)) (lf 97318524493969) (lf 12617996333166656897094) (lf 3359023)) (node (lf 119307280490633) (lf 101717107875993) (lf 14832738461) (lf 3211625)) (node (lf 2214797329) (lf 1026937276964864194) (lf 136904835670185) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 7583948873) (lf 7852630109)) (node (node (lf 12013707411) (lf 16242221170) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 66526426882121) (lf 3506491)) (node (lf 50029725442067) (lf 1414162721943142426) (lf 63229100089443) (lf 3391859)) (node (lf 1384611) (lf 127008023109831) (lf 7584194605) (lf 102265050841116))) (node (node (node (lf 95117487743115) (lf 14362001475) (lf 95117487743115) (lf 95117487743115)) (lf 26941189349415) (lf 102158438002440724053245970) (lf 3326211)) (node (lf 954862087519248530) (lf 7852171315) (lf 16711885001) (lf 3211591)) (node (lf 981886983818403986) (lf 499765) (lf 57731273482279) (lf 3539325)) (node (lf 56628003266567) (lf 15638143177) (lf 1990771) (lf 12215148598)))) (node (node (node (node (lf 1597579) (lf 16241680498) (lf 1597579) (lf 1597579)) (lf 7046832169) (lf 630859) (lf 7852679221)) (node (node (lf 96216999387275) (lf 15369617486) (lf 96216999387275) (lf 96216999387275)) (lf 3288719401) (lf 14564368595) (lf 3178789)) (node (lf 118209782145159) (lf 101717107957927) (lf 990912328639266970) (lf 3490139)) (node (lf 1288081172622163982) (lf 598083) (lf 66528037642313) (lf 9664503824))) (node (node (node (lf 11208351879) (lf 136351119769646) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 52232104534087) (lf 136905641238745)) (node (node (lf 792721505079378060) (lf 126458467762266) (lf 792721505079378060) (lf 792721505079378060)) (lf 132503030800529) (lf 119311441748167) (lf 3522863)) (node (lf 119309428072601) (lf 136901614182553) (lf 778331) (lf 3441003)) (node (lf 10805780625) (lf 56630687948871) (lf 9150666052578913616040) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 113262180548666) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 7583899665) (lf 208914994790460)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 14564384981) (lf 3408193)) (node (lf 3959644171) (lf 12550824091) (lf 1035953273856082082) (lf 3375481)) (node (lf 1482921) (lf 7896134315035445444742) (lf 130307430383788) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 1876035) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 133605361361107) (lf 3514795)) (node (lf 47830433718291) (lf 12416622771) (lf 9150562459341049888920) (lf 3457359)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 1612345848116068390) (lf 3441023)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 1666395641519816786) (lf 1597475)))) (node (node (node (node (lf 1105927) (lf 102266258800686) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 893005) (lf 136905641320661)) (node (node (lf 113811198713999) (lf 133054732320846) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688721) (lf 14832836821) (lf 3309861)) (node (lf 963870386017198214) (lf 828762948696850582) (lf 6241869853) (lf 3309923)) (node (lf 2214830105) (lf 1679555) (lf 136905372803303) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 13893189830) (lf 136905574121688)) (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (lf 1080961229026295952) (lf 118761685926086) (lf 3359031)) (node (lf 7969822190145161576596) (lf 1116994424628641944) (lf 14832836769) (lf 3260781)) (node (lf 417827) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 10201415704))) (node (node (node (lf 10403045515) (lf 15369453626) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 50033618231379) (lf 3129438)) (node (node (lf 7748434236364146507923) (lf 16241279082) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619585683) (lf 16711885015) (lf 3522881)) (node (lf 102814874558611) (lf 4094124085) (lf 860261) (lf 3473785)) (node (lf 1876149) (lf 598087) (lf 7584161841) (lf 126454307012636))) (node (node (node (lf 1171471) (lf 15436636262) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 133605092909203) (lf 3375385)) (node (lf 47832447000599) (lf 12685090997) (lf 51133398278171) (lf 3162451)) (node (lf 6936696433977169445004) (lf 21475328032) (lf 128108608413863) (lf 83572547584016)) (node (lf 100616656707719) (lf 50033081278475) (lf 16443662563) (lf 14362001443))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874339) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875298439) (lf 120410416455883) (lf 16309182643)) (node (node (lf 43433863553039) (lf 16241279043) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 8929206034056095482002) (lf 3391773)) (node (lf 5838921751) (lf 9002857885867424759956) (lf 12765561280206010400794) (lf 3408215)) (node (lf 2214813719) (lf 614467) (lf 127558852591782) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 119858445107246) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 13758980237) (lf 1117027413064843444)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 48934106587207) (lf 3244331)) (node (lf 101715631349911) (lf 100617260679318) (lf 121510733455517) (lf 3457383)) (node (lf 270353) (lf 1745101) (lf 136905372803273) (lf 10939990040))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 837764100167843978) (lf 113813011087502) (lf 1990843)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 63225878454323) (lf 1777753) (lf 3359035)) (node (lf 1946378251) (lf 1414163272303001642) (lf 1769632) (lf 3457393)) (node (lf 1859747) (lf 113812943986823) (lf 7315742797) (lf 10940022812))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 63227757748243) (lf 3260675)) (node (lf 99516339658901) (lf 8929061900174174208146) (lf 16711885013) (lf 3293509)) (node (lf 120409073868947) (lf 4094124077) (lf 1941733) (lf 3391869)) (node (lf 56628540153895) (lf 14564270279) (lf 16175169712) (lf 11677319203)))) (node (node (node (node (lf 1597575) (lf 16107044899) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 927853687049044106) (lf 8121131123)) (node (node (lf 5301723143) (lf 117661569302606) (lf 5301723143) (lf 5301723143)) (lf 96218677297294) (lf 7852433491) (lf 3473695)) (node (lf 118207768879239) (lf 170427993702422) (lf 121510733439131) (lf 3359067)) (node (lf 6375563279) (lf 1663171) (lf 62129454243913) (lf 113259361976336))) (node (node (node (lf 11208302727) (lf 11677810734) (lf 11208302727) (lf 11208302727)) (lf 58827026571307) (lf 1062970472097464460) (lf 206716307144808)) (node (node (lf 97317584773263) (lf 136353804124246) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849705) (lf 12617996333166656897046) (lf 3440943)) (node (lf 119309428007061) (lf 136901614297257) (lf 995415378645057692) (lf 3342697)) (node (lf 88521223381137) (lf 1630279) (lf 9150666052579048063176) (lf 10201096216))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 5302198289) (lf 7852630077)) (node (node (lf 14161191059) (lf 16643981413) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 48934106505241) (lf 3522875)) (node (lf 50031738724379) (lf 12685107379) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 1417379) (lf 118211393151111) (lf 110016382146554406048989228) (lf 10469531676))) (node (node (node (lf 112709673787531) (lf 14362894422) (lf 112709673787531) (lf 112709673787531)) (lf 26941189349391) (lf 120410953392339) (lf 3350935)) (node (lf 954862087519273109) (lf 4094074901) (lf 14564270233) (lf 3342663)) (node (lf 981886983818403978) (lf 499757) (lf 57731273252903) (lf 3359103)) (node (lf 56628540137479) (lf 14564270217) (lf 64329148555347) (lf 12482723875)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 6241755211) (lf 8121131093)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688745) (lf 14832804051) (lf 3195173)) (node (lf 819738705199775878) (lf 101717107957911) (lf 1810525) (lf 3539291)) (node (lf 1288081172622131214) (lf 696397) (lf 66528037642281) (lf 15369109520))) (node (node (node (lf 13355835527) (lf 102266795671606) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 43435743043599) (lf 136905641238713)) (node (node (lf 792721505079378056) (lf 14630600794) (lf 792721505079378056) (lf 792721505079378056)) (lf 797232803100295312) (lf 119311441748119) (lf 3162419)) (node (lf 119309428007049) (lf 833265998702641304) (lf 6376054863) (lf 3457387)) (node (lf 88521156264080) (lf 47834057990151) (lf 59930564976683) (lf 119856968712216))) (node (node (node (lf 9597722763) (lf 117660227125306) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 1513271052682756168) (lf 208914994659388)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 100617462112403) (lf 136903762043093) (lf 3440961)) (node (lf 6107127819) (lf 12550758555) (lf 1089996469384528034) (lf 3408249)) (node (lf 1876137) (lf 8486430125394151096454) (lf 1974385) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 1597541) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417102) (lf 133604958691475) (lf 3547567)) (node (lf 1677910023) (lf 12685058227) (lf 1794139) (lf 3490127)) (node (lf 85837127663781805736280076) (lf 103916332548268) (lf 1612345298024710182) (lf 3473791)) (node (lf 100617059377319) (lf 50033081294923) (lf 1666395641519816754) (lf 1597603)))) (node (node (node (node (lf 1006706695) (lf 11677491246) (lf 1006706695) (lf 1006706695)) (lf 12416589993) (lf 7315628109) (lf 136905641320629)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (lf 3288702993) (lf 16443449557) (lf 3326245)) (node (lf 963870385950048390) (lf 101167352135846) (lf 6241820701) (lf 3342691)) (node (lf 2214830097) (lf 1745091) (lf 132506789404873) (lf 133050571571216))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 113813011087502) (lf 136905574121656)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 1080961228892078224) (lf 972895731106496662) (lf 3408183)) (node (lf 7969822186296669536392) (lf 1116994424494424216) (lf 1802456) (lf 3285391)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 126456320278586) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 63227757764691) (lf 3162371)) (node (node (lf 15944596496403) (lf 16643981418) (lf 15944596496403) (lf 15944596496403)) (lf 133603213631667) (lf 14564384921) (lf 3547567)) (node (lf 120407060603027) (lf 4094124077) (lf 893029) (lf 3539321)) (node (lf 1026919682631073954) (lf 5973286983) (lf 1657386792527921200) (lf 10469851164))) (node (node (node (lf 1140973579) (lf 868419) (lf 1140973579) (lf 1140973579)) (lf 97318524510351) (lf 8929206034056162730178) (lf 3490073)) (node (lf 3691175955) (lf 12416622741) (lf 50033349713947) (lf 3277139)) (node (lf 8117288054694580748428) (lf 175925887369248) (lf 127008828350631) (lf 85771570872336)) (node (lf 127005875314855) (lf 58829174300683) (lf 16443662547) (lf 14362632278))))) (node (node (node (node (node (lf 1138823) (lf 15436374118) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 113813212455051) (lf 133605898215603)) (node (node (lf 3154239499) (lf 16241942642) (lf 3154239499) (lf 3154239499)) (lf 792729753094504590) (lf 1744981) (lf 3359007)) (node (lf 100615582834835) (lf 1499191) (lf 12765570287405265141786) (lf 3424599)) (node (lf 2214780943) (lf 680003) (lf 127008761233574) (lf 102264245534736))) (node (node (node (lf 4764917767) (lf 11677769774) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 15906611405) (lf 2039929)) (node (node (lf 2214731791) (lf 14362165334) (lf 2214731791) (lf 2214731791)) (lf 97318524526737) (lf 48934106587159) (lf 3309867)) (node (lf 119307817394327) (lf 101717107974297) (lf 121510733389981) (lf 3539303)) (node (lf 2214830105) (lf 1876173) (lf 136905372803241) (lf 95667712540696))) (node (node (node (lf 900812294652502150) (lf 12214681654) (lf 900812294652502150) (lf 900812294652502150)) (lf 837765199679471754) (lf 7583948877) (lf 1794235)) (node (node (lf 5570453523) (lf 16108003440) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 66526426882133) (lf 3391803)) (node (lf 3959660571) (lf 1414163272303001626) (lf 14765719712) (lf 3482023)) (node (lf 434217) (lf 127008023060679) (lf 7315742765) (lf 95667980976156))) (node (node (node (lf 7453250302387237781643) (lf 13825065027) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 63228026183699) (lf 3285391)) (node (lf 954848893111279762) (lf 1482805) (lf 14564368537) (lf 3342661)) (node (lf 120409073868939) (lf 4094124061) (lf 2007269) (lf 3416479)) (node (lf 30239724199943) (lf 15638012103) (lf 16175136944) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 981896882577490058) (lf 66528306159701)) (node (node (lf 5301985295) (lf 119860592590926) (lf 5301985295) (lf 5301985295)) (lf 1450033) (lf 6241853525) (lf 3490079)) (node (lf 118209782161559) (lf 170427993604118) (lf 14832853195) (lf 3391835)) (node (lf 1288047087359016974) (lf 1728707) (lf 66527500755017) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 131953073193006) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 1695823) (lf 206716307144792)) (node (node (lf 720655664502898824) (lf 14630559834) (lf 720655664502898824) (lf 720655664502898824)) (lf 132503030849681) (lf 12617996333166656798742) (lf 3457327)) (node (lf 101715631349897) (lf 136901614297241) (lf 6376087639) (lf 3359083)) (node (lf 10805813401) (lf 47834058006599) (lf 8855486620552901755048) (lf 13087473688))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 7583948817) (lf 7852499005)) (node (node (lf 10403111059) (lf 16644874360) (lf 10403111059) (lf 10403111059)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3350935)) (node (lf 3959644179) (lf 12685107371) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 1482915) (lf 127007486173319) (lf 132507057627309) (lf 13087506460))) (node (node (node (lf 95118293049483) (lf 14630469699) (lf 95118293049483) (lf 95118293049483)) (lf 26941189316623) (lf 133605092925651) (lf 3449251)) (node (lf 1237015) (lf 7852236853) (lf 16711884953) (lf 3244363)) (node (lf 981886983751221386) (lf 499741) (lf 1612345848116297798) (lf 3383707)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 64329148555315) (lf 12483584058)))) (node (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (lf 12416524455) (lf 7315497035) (lf 8121131061)) (node (node (lf 96216999387271) (lf 13825294414) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 16443416787) (lf 3227941)) (node (lf 963853893275631750) (lf 101717107859607) (lf 6241869909) (lf 3318163)) (node (lf 1288081172219478030) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 12322848423038629232654) (lf 136905641107641)) (node (node (lf 792721505079361672) (lf 131956025983066) (lf 792721505079361672) (lf 792721505079361672)) (lf 1080961229026328744) (lf 119311441649815) (lf 3277107)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 778327) (lf 3539307)) (node (lf 319523) (lf 56630151012359) (lf 58830516477995) (lf 15369175064))) (node (node (node (lf 11476770955) (lf 119859250413626) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 1513252360850833424) (lf 208914457788476)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 133602945179827) (lf 119311441764505) (lf 3473729)) (node (lf 6107389979) (lf 846779546229620890) (lf 1876069) (lf 3424633)) (node (lf 1482925) (lf 8486466154191170060422) (lf 62129722695729) (lf 10469810204))) (node (node (node (lf 918828891648401546) (lf 1876163) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899384334) (lf 133605361377491) (lf 3383707)) (node (lf 3691192343) (lf 12148170901) (lf 52233044189267) (lf 3211601)) (node (lf 88521223397517) (lf 4094042145) (lf 128108608643271) (lf 3506559)) (node (lf 96218610196615) (lf 58829979623499) (lf 1666395641519685682) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 13087653934) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 7315496973) (lf 136905641074869)) (node (node (lf 113811198697607) (lf 119861129461846) (lf 113811198697607) (lf 113811198697607)) (lf 7583703085) (lf 16443482325) (lf 3162407)) (node (lf 48930482233367) (lf 101167352135830) (lf 14832853205) (lf 3359079)) (node (lf 270365) (lf 1679561) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 84122371432583) (lf 119858981978166) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 113813011087502) (lf 136905573990584)) (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 118761685926038) (lf 3424567)) (node (lf 7969822190145161560200) (lf 1531963) (lf 14765719712) (lf 3375473)) (node (lf 1368227) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 12483117114) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 63228026200147) (lf 3187075)) (node (node (lf 86321931657363) (lf 133057014022256) (lf 86321931657363) (lf 86321931657363)) (lf 133602945163411) (lf 136903762043081) (lf 3178821)) (node (lf 102814874558603) (lf 4094124061) (lf 958565) (lf 3187075)) (node (lf 1368103) (lf 7047028807) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 1140973575) (lf 1597546) (lf 1140973575) (lf 1140973575)) (lf 97318524477583) (lf 8043744303020015894674) (lf 3522841)) (node (lf 5838659603) (lf 16443187381) (lf 12765570287955625001034) (lf 3293523)) (node (lf 8117414157133615939732) (lf 21475229728) (lf 127558852821190) (lf 9663963152)) (node (lf 100617059360903) (lf 58829979607051) (lf 16443662515) (lf 14631067738))))) (node (node (node (node (node (lf 1204359) (lf 868387) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 120410416439435) (lf 1099011914909499570)) (node (node (lf 5301723147) (lf 16643981379) (lf 5301723147) (lf 5301723147)) (lf 96768768688270) (lf 5973385299) (lf 3408159)) (node (lf 118207768879251) (lf 30239992635415) (lf 121510733439179) (lf 3490135)) (node (lf 1812127759) (lf 811075) (lf 1908841) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 15369355310) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 14832738445) (lf 66528306077785)) (node (node (lf 88520417992845) (lf 131955757547606) (lf 88520417992845) (lf 88520417992845)) (lf 132503030849709) (lf 47834326425623) (lf 3326251)) (node (lf 119307817394325) (lf 136901614297269) (lf 14832803997) (lf 3178857)) (node (lf 2214830097) (lf 1876181) (lf 132506789159081) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 5302231057) (lf 16242131130)) (node (node (lf 10134659219) (lf 16241279077) (lf 10134659219) (lf 10134659219)) (lf 63225610002451) (lf 48934106603545) (lf 3473723)) (node (lf 6107144219) (lf 1414163272302936090) (lf 1859683) (lf 3359091)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 7584194637) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 13826023502) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 102157552558725185994768402) (lf 3293443)) (node (lf 954862087250813074) (lf 4094074931) (lf 136903762026649) (lf 3162439)) (node (lf 981870491076804746) (lf 4094074909) (lf 1892455) (lf 3441021)) (node (lf 56628540203047) (lf 13490512009) (lf 132506990739632) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16241279011) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 1679437) (lf 7852679253)) (node (node (lf 81605370723237347941498886) (lf 13825253454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288719405) (lf 7852499029) (lf 3522847)) (node (lf 118209782145171) (lf 1396146124410372118) (lf 14698569931) (lf 3440987)) (node (lf 1288081172622163990) (lf 1859779) (lf 66527500754985) (lf 119856431841296))) (node (node (node (lf 10134610055) (lf 133052584837166) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 5302181903) (lf 206716307046488)) (node (node (lf 792713258540826760) (lf 15369715802) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3506479)) (node (lf 119307817394313) (lf 136901614280857) (lf 6376087631) (lf 3391851)) (node (lf 10805813393) (lf 56630687899719) (lf 9150634525732254580904) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 13087752250) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 7583932433) (lf 208914994790492)) (node (node (lf 12013723795) (lf 15435907174) (lf 12013723795) (lf 12013723795)) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3375425)) (node (lf 6107127827) (lf 12550824107) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 1417385) (lf 127008023044231) (lf 131957302001836) (lf 113260167282716))) (node (node (node (lf 112710479093899) (lf 14631329882) (lf 112710479093899) (lf 112710479093899)) (lf 25841409253391) (lf 118211795902611) (lf 3482023)) (node (lf 1677910035) (lf 7852171285) (lf 136903761928345) (lf 3342667)) (node (lf 1286173) (lf 103916399665309) (lf 1612345848116297766) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 1044953874296258696) (lf 64329148424243) (lf 548899)))) (node (node (node (node (lf 873787397950750854) (lf 100067235512366) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766217) (lf 761933) (lf 112434528969722038816768052)) (node (node (lf 113809185431687) (lf 131955220676686) (lf 113809185431687) (lf 113809185431687)) (lf 7583703087) (lf 14295916693) (lf 3260709)) (node (lf 963870386017198226) (lf 100617327796375) (lf 6241869901) (lf 3514795)) (node (lf 1318945) (lf 1646787) (lf 108807751488355205353373736) (lf 9664544784))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 113813078204559) (lf 136904835801273)) (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 118211661586583) (lf 3309875)) (node (lf 7969714099905612644488) (lf 1116994424628740248) (lf 778319) (lf 3244397)) (node (lf 352291) (lf 56630687883271) (lf 1630362445917470794) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 12483076154) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 1728595) (lf 1711431637323710524)) (node (node (lf 14161436819) (lf 16107044970) (lf 14161436819) (lf 14161436819)) (lf 102816485367955) (lf 14564384969) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 827491) (lf 3449251)) (node (lf 1876141) (lf 1646665) (lf 7584194609) (lf 15369207836))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360112928808026126) (lf 120410953375891) (lf 3244303)) (node (lf 5838675991) (lf 16443154611) (lf 51133398278219) (lf 3244369)) (node (lf 121506572181645) (lf 21475328048) (lf 128108608643239) (lf 3539327)) (node (lf 127005338443943) (lf 58829979639883) (lf 1666395090623021106) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 113261375242286) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 14832738507) (lf 1117027414004498644)) (node (node (lf 783705509597364358) (lf 14362124374) (lf 783705509597364358) (lf 783705509597364358)) (lf 3288670225) (lf 16443416725) (lf 3309863)) (node (lf 10330573015638421454868) (lf 828762948696850582) (lf 14832853197) (lf 3408231)) (node (lf 2214797329) (lf 1745097) (lf 136904835915977) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 837765199746654370) (lf 13893189774) (lf 136904768684216)) (node (node (lf 5570224147) (lf 868453) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 118761685827734) (lf 3506487)) (node (lf 1269787) (lf 33539064487963) (lf 14765719712) (lf 3408241)) (node (lf 1400995) (lf 118211393167559) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 131953878499386) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 63228026216531) (lf 3195139)) (node (node (lf 99516071190675) (lf 136355548954736) (lf 99516071190675) (lf 99516071190675)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3195205)) (node (lf 120407060603019) (lf 499771) (lf 1876195) (lf 3219847)) (node (lf 30239724216359) (lf 860233) (lf 16175169768) (lf 133051376877596))) (node (node (node (lf 3154255887) (lf 16107044931) (lf 3154255887) (lf 3154255887)) (lf 96218744414351) (lf 8929188018558074372242) (lf 3244315)) (node (lf 3691175943) (lf 16443220149) (lf 12765570287955625000986) (lf 3342675)) (node (lf 8117414157133615939724) (lf 1597507) (lf 127558852821158) (lf 10939924496)) (node (lf 127005875364007) (lf 99739700883462732043010058) (lf 134706483585203) (lf 1876003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e02471c4750971 0x15b2472c2a3052e 0x1c72473c381070e 0x1db4342471d8eda) (w 0x63c474c6cf0d0b 0x1c843ab86aa91d7 0x23b63b686ce8d57 0x10fa477c155031d)) (q (w 0x19cc36c48f18132 0xdf433886d68db3 0x1d5c3aa48f38d1a 0x1d0247bc6d311eb) (w 0x11023a0c7550eae 0x19cc3ad48f9805e 0xea247dc68f0c5a 0x1db435444df89be))) (q (q (w 0x23fe2c4862891fb 0x240633a876b0cb1 0x18b2481c76d0ea1 0x1daa482c66d0eaa) (w 0x1c743a849078eda 0x162447f856d1213 0x1b0e3b686c29217 0x71c37187150d31)) (q (w 0x19bc391490d872a 0x1d64488c573121f 0x241e48387509227 0x245e47f89158cb2) (w 0x1aa248cc7510c55 0x240c35c46a991da 0x246e25b84389207 0x10e248ec3ab0871)))) (q (q (q (w 0x8642d8491f8792 0x248e02e84409243 0x10fa492c4050751 0x19cc347492780b2) (w 0x24a604b84408d1f 0xdf2495c1e704e1 0x1dd432c492d852e 0x24c63468671125f)) (q (w 0x24ce35687450d15 0x1e449ac3ab0881 0x24e60ee8322926f 0x9ca49dc1550321) (w 0xf24458493d845e 0x1d74359493f913a 0xf942bc85ae8d67 0x250e20284389283))) (q (q (w 0x188a4a2c35f06ed 0xd84328494785fa 0x164c2ed49498c2a 0x1d042ed42938526) (w 0x252e2e085890c5e 0x1b3a4a6c2f105bd 0x1d3c370494f8d86 0x254e0ff857e92a3)) (q (w 0x64a4aac4e10c7d 0x150a4abc37b11d2 0x13b42a1495989d6 0x21ac3fd801692b7) (w 0x1bc63a286f092bb 0x1af2379c7170de5 0x1d9436846bd8cda 0x25861bd895f8ec6))))) (q (q (q (q (w 0x258e0ad815f002d 0x1b224b2c76d0e15 0x1d9436249678ce2 0x259e4b387108d8b) (w 0x213c3f6896310a9 0x21bc3fe801692c7 0x5840ac815d0ffb 0x25943b0496392c6)) (q (w 0x213c3f6801692d3 0x1dc63b886588fdb 0x227226ac4d509bd 0x1ab226fc52f0a66) (w 0x340b4496b8cde 0x14d4445416982d6 0x200400b416b8a6e 0x1ae63b686b89003))) (q (q (w 0x1b3a4b6c8f70c59 0x25c6186896f8d72 0x1afa47dc8fb0319 0x1d5c38246bf8ce2) (w 0x12b44b9c6890e0b 0x1c063b6870092eb 0x1af434449778ea2 0x20dc3f4801692f3)) (q (w 0x25ee3a287728fd3 0x9d4356c6590d5a 0x1ac633986b092fb 0x1d8a4bfc1ff0645) (w 0x19c434649818eca 0x1a36270863c8ce3 0x1a5c16786650d69 0x22843fd81da8ccb)))) (q (q (q (w 0x1fee36e83948d2f 0x19ae0e3866b0d35 0x1a6e0de81c10645 0x260e1c4838d0981) (w 0x1c0c4c2c7650e19 0x26264bc818c930f 0x6324c5c3c90881 0x1664451498d8d1e)) (q (w 0x26c220498f914e 0x264e29a88209323 0x110421c805d013d 0x265e1c483d4932b) (w 0xea24ccc5351141 0x150421c838b083e 0x20844ba81929337 0x147c0b48064933b))) (q (q (w 0x14dc40f499f883e 0x14d4298889c9343 0x2696202843e9347 0x14d443549a78136) (w 0x26ae0ff828a9353 0x110421f83d500c6 0x23b43b549ad8136 0xdb43b5c65906f6)) (q (w 0x26c61b687c4935f 0x26ce1c4838f0b09 0xa9c2f182570505 0x26de29888b8936b) (w 0x226a4dcc5890ae1 0x23cc0c949bb8a6e 0x1f9440e8016937b 0x260c34d80168fcb)))))) (q (q (q (q (q (w 0x219c3fb80168d37 0x3a617a80e88fef 0x26c17ac23d050d 0x270623784bc937f) (w 0xb8a103c1bd040d 0x1f622fec2f70bfa 0x1dd24e1c85b028a 0x24c40c947758e2e)) (q (w 0x15842b2863a938b 0x41416c831c938f 0x272e1f485e49393 0x1cb24e6c66f0e85) (w 0x273e3a8872d8eda 0x17924e8c3cd0881 0x8bc1a349d38b0e 0x74419b49d586ca))) (q (q (w 0xa541be43378672 0x1d2e3ab874a8673 0x178a3a3c76d0e8d 0x16fc2f0476d8b7e) (w 0x27661e5844093af 0x10e24edc09d0881 0xde24eec3890716 0x278632989df92be)) (q (w 0x1aee3a487650d75 0x1d9a4f1c7510c5d 0x19b63aa86530cda 0x16fc2e085e3114d) (w 0x27962b185d08eab 0x1d4a4f3c0370881 0x27a6315864f1302 0xde44f5c94f0689)))) (q (q (q (w 0x27be3ae865a93db 0x27c60e380030d22 0x1d224f9c22b0462 0x1d1c3a847498eca) (w 0x27de14685e293eb 0x177a4fcc22f04ed 0x1aa41bd49fb8b7e 0x196c00146a984e6)) (q (w 0x101c21f465b8cba 0x241648287668cbb 0x1cfa4fec6c50e3d 0xe4220473f9302) (w 0x280630585f493ff 0x240e18689030c5d 0x90a501c94f06f5 0x253c1a34a0584a2))) (q (q (w 0x281e1628348929f 0x194a339c6730d95 0xd9432946cb8c16 0x282e0f385729413) (w 0x18ba506c58913c5 0x19bc36a4a0f8b12 0x1d0e1be866f8e86 0xc2a508c3bf0871)) (q (w 0xc2a509c37912de 0x1cca50ac0f51312 0x1d1636387338e8a 0x285e1298259050d) (w 0x281a50cc213050d 0x79c117857313fa 0xb141a249fd8a92 0x1cbe3b2872e940f))))) (q (q (q (q (w 0x1d161a387450b71 0x179250dc6730685 0x1d7437c4a1d851a 0x1be61ca84670dba) (w 0x287e41682950f31 0x287a510c267052e 0x170432a4a1f91ca 0xefc26883a89447)) (q (w 0x12fa512c4c1097a 0x14ea513c4d7077e 0x1c82514c4910926 0xf2422147218eae) (w 0xea428f853a8eaf 0x28b628f83a89457 0x1302517c51d0a75 0xea2518c0350072))) (q (q (w 0x75415d4a338932 0x178c10f85ae946b 0x135c1d44a378bbe 0xf2c2604a3989a2) (w 0x28f627483a89477 0x12ea51fc9f50c59 0x16fc4fb44bb9472 0x290e15e83229483)) (q (w 0x12ea522c1cf0675 0x14ea25dc41f0a0e 0x124c1d44a479472 0x18fc17e86209493) (w 0x14745164a4b8c72 0x293e266862c949b 0xade15c81cf056d 0x18e431e82230b59)))) (q (q (q (w 0x294639985ba8573 0xc8c18e8215040d 0x1eb43d1801694a7 0x295626c85428f47) (w 0x19d633a87610ca9 0xe5400189ef0db9 0x7260e480168dbb 0x27be31c85651495)) (q (w 0x295e3c7844d1169 0xe741d184f10a85 0x2234296888a94b3 0xa342f344df89be) (w 0x29761f4854294b7 0x297e410852d1045 0x29862e085190ca9 0xf422a8c55f0aa1))) (q (q (w 0xb6c1914a6387c6 0x27ae4f5837a94cb 0x2ba332c665038d 0x1b3c1bc4a67884e) (w 0x14d407b818e94d3 0x29b63b2868694d7 0x241e32c89070c59 0x26143b74a6f8c16)) (q (w 0x29ce32c84fd14e3 0x29d61f983f90db9 0x29de0ce836d14d1 0x64a53cc4d90979) (w 0xde253dc30b12f2 0x25b41bc4a7d86da 0x174621285d092db 0x16da33ac6750e15))))))) (q (q (q (q (q (q (w 0xf9c0224a7f8b82 0x886110802d805a 0x1c321f3c5990bc9 0x1404477870d94da) (w 0x254437b4a6d82aa 0x1b7222ac455072a 0xea222cc46108b2 0x274a37bc4eb09ca)) (q (w 0xdf43178951851a 0x28f62718a3c9503 0x2a0e1fb81470a01 0x17942ef825d0ba1) (w 0x2a1e0a2818e950b 0x2a263bc819b0f3d 0xa2a545c3c90981 0xc44ca4a199432))) (q (q (w 0x1844934a8d8882 0x2a3e0cb8378924f 0x63a35fc6bf0e0d 0x25e41854a919262) (w 0x2a4e04089c492f3 0x64a21ec0790879 0x63a54ac4ab12e6 0x15fa4bac10312ea)) (q (w 0x1c1a54bc1fb0b3a 0x12b43bac6590eea 0x2a6e49888ee9533 0x1d9454ec76f0cb1) (w 0x2a863278a9f8ec6 0x1d8e3b187650edd 0x2a62372c6e50729 0x25ec391476f8206)))) (q (q (q (w 0x25ee2b687238cb2 0x10fa54cc95f0ca9 0xd7c40c4aa38126 0x1c1e38b8706954b) (w 0x1d8e32c87630ca9 0x2a9e24d849d0a75 0x1dda554c1b10a85 0x19641a48aab8ce6)) (q (w 0x1b0636d86c08693 0x2ab632c830b0eee 0x12f2557c3650f89 0x10e2558c4b9006e) (w 0xd12559c43f0066 0x65c2a04ab586ca 0x2ae6261853a956f 0x12e255dc6c1061d))) (q (q (w 0x12e255ecab107a6 0x2acc1ea4abf8986 0x136415c43d58872 0x2b0e26c853a9583) (w 0x14ea562c103031d 0x11343c04ac7884a 0x2b2e0d887a49593 0x15fa566c5890ad9)) (q (w 0x1b841ca4acf83f6 0x2b460cb81388dc3 0x15f42bf803907a1 0x2b561e6858495a7) (w 0x24862be89210b09 0x16b256bc5990c71 0x42418e4ad98432 0x2b760d7878095b7))))) (q (q (q (q (w 0x2b7e3e2844d0a82 0x13b425680f70f49 0x5542804ae18986 0x113456e854495c7) (w 0x2b7628985190f8a 0xde2371c6e30729 0x1dcc32c4ae5834a 0x15cc10685968ee7)) (q (w 0x136455e420d8ada 0x15b42c385de95cf 0x1c4638b871095d3 0x1c2a555caab0cb1) (w 0x40c185470b91da 0x20a448b882c91db 0x2bae2688abc922f 0x150a555caab0689))) (q (q (w 0x29c427f4aed8986 0x12642a14a718cb2 0xf2425c4aef8a82 0x2bce2cc85de95e3) (w 0x3a257ac0810321 0x70c2a840e98192 0xb8e0e082e28aa3 0x187a102c1bd0409)) (q (w 0xe3423e461f8aca 0x18862b2862088fb 0xf422a9c1c30aa5 0x70417043d18712) (w 0x12061c6848085c3 0x90a11fc1bf047d 0x6fc1204243837e 0x11ee1c6847a8483)))) (q (q (q (w 0x120a23fc38d08fd 0x6f41044483871a 0x25062b089408413 0xb7a1e9c38907a5) (w 0x15944a342df8382 0x188e2b28622928f 0x1032122c1bf0489 0xe2c205440d8716)) (q (w 0x10261c584088817 0x16b22d5c5610b55 0x15842d845ad8ac2 0x173e2b185ce8b63) (w 0x25322d7c5610b5d 0x7042fe494d8382 0x28160df8a048bfb 0x1652531c38914c5))) (q (q (w 0xe041de45958ab2 0x10061c18400877b 0x8da1ffc38307fd 0x15642cb4237836e) (w 0x185e2ae86168b2f 0xb32167c1b9059d 0x6e416542cd8372 0x7b60da81ec8597)) (q (w 0x119a2e5c55b0b95 0xe142344467870a 0x8d60db823488d3 0x7ba0f8c1b503e1) (w 0xe041dd41ef836a 0xee61c083b88777 0x152a2a6c1bb0a99 0x6ec2a7454b8376)))))) (q (q (q (q (q (w 0x23be29888ee8a9f 0x267a57bc5270a75 0x444d6499f8a52 0x28964c18a24935b) (w 0x29d24f9c1b713e5 0xe2c25d4a758706 0x11661c284588977 0x2b8257cc39d1335)) (q (w 0x264c4ce4ae18a6a 0x199e3338002933b 0xa334c6690005 0x1984001465f8cbe) (w 0xe33180028cc3 0x71a331c691038d 0x1a540e346918d26 0x71e34c81c68d27))) (q (q (w 0x19621cac6df0729 0x1d9434146598eee 0x19ee38b867a8d07 0x1b9a33ec6db0cf9) (w 0x1d7434e46958eba 0x1a763ae86a08d33 0x1a4232fc75f0cbd 0x1d7c1ca46918ebe)) (q (w 0x19863a78660872b 0x1b82349c74f0d25 0x1cec39c46a18e9e 0xe39d80028db7) (w 0x1bf2340c7150d01 0x1c5433346df8e2a 0x1b8638a86e28ccf 0x19a2353c6cd0d4d)))) (q (q (q (w 0x6f400b46698d9a 0x7360e68016837b 0x5a0e1c1c3002d 0x70400b41bf837e) (w 0x72e0e580168383 0x5a366c805002d 0x203400b46e39022 0x1bf63e180168dcf)) (q (w 0x5a38ac815002d 0x1dfc00b47179012 0x2600481da802f 0x76a007c00f03b5) (w 0x1fcc0ed40138026 0x15361c3854c83b7 0x153a2a5c3870a95 0x155c2a6454f870e))) (q (q (w 0x152e2ab854a8a9b 0x20022a7c5570a9d 0xe3c2a8473990ea 0x154e2af85528e77) (w 0x70a3a7c2191281 0x21d40ed41c3871e 0x1b3643c86cc83b7 0x1b9a371c8850dc5)) (q (w 0x1f3437e46e79102 0x1c5644487148dfb 0x5a38bc87d0e2d 0x14d456240178f12) (w 0x1d7e2988a6c8ebb 0x26b23b2c427133d 0x14d43b74777800a 0x1dfe1d28af88edf))))) (q (q (q (q (w 0x1f0e26484c50dc1 0x10d23f9c41f0a75 0x1bc428284af030e 0x1dc43b989850e0a) (w 0xd945554801953a 0xaf429387c50296 0x14ec26189e2900b 0x16bc2f248098b12)) (q (w 0x20364f2825d039e 0x20244168811946e 0xea441888051202 0x2064411881d104e) (w 0x2ad2402c82914be 0x149c3e288098296 0x138c54e86c50a76 0x209c1d48a5f100a))) (q (q (w 0x206415e8823103a 0x20b42df8a36900b 0x1b0c3b08a610caa 0x1f140a58365068a) (w 0x14ec41385130a4e 0x253240ac2bd1056 0x33c40a863d0626 0xea440284d1097a)) (q (w 0x20643038823104e 0x2a9c40e85510c86 0x201640e88270752 0x201240ac9011231) (w 0x207441383a91452 0x240e048058c82 0x5545354875801e 0x25060cb81ad0f4a)))) (q (q (q (w 0x20243e285290a82 0x24bc54e86710d8a 0x208c4cfc82114be 0x1e429889c4935b) (w 0x1f940cb8405087e 0x2af42a180ed019e 0x278e40e84bd1562 0x20243e285290a81)) (q (w 0xaf42988a9d0d8a 0xd7c50f837a94c3 0x20243e281af1502 0x240436286d90ea2) (w 0x14c40cb8a9d0cb2 0x26b44f184c314c2 0x181c32182bd1032 0x208c402881d0aa2))) (q (q (w 0x278e2898540935b 0x207a530c5311045 0x1e41f883f70876 0x29b60aa81910a0a) (w 0x1f12553c35d06f1 0x144c29484ff0296 0x12a41d58a6c956b 0x2b1626181971042)) (q (w 0x65c56284b114d9 0x1c4455a85410a76 0x20ac49786710e0e 0x190c40c853108ae) (w 0x208c4028831135a 0x20241b28a02935b 0x14a42f187c5051a 0xae40cb853b084a)))))))) (q (q (q (q (q (q (q (w 0x267a404c8270a86 0xaf440c880909b2 0x20742a886070c86 0x15464d68823100a) (w 0x29ca404c9851539 0x16cc32a499f87ee 0x25944c083470a06 0xdec36786d10d86)) (q (w 0x206414683650296 0x14a43e286430bc6 0x65c29d8513084a 0x201441385430572) (w 0x205a281c4571056 0x1c1c25580f914a6 0x1c06880d7125e 0x208452f847d0f4a))) (q (q (w 0x140c26184d909da 0xe8c4d6855108ae 0x178a281c823100a 0x23d43154551884a) (w 0xd942c486530ece 0x14a454287c5105a 0x16bc29d88270a26 0x190c311881903a2)) (q (w 0x182440283a31052 0x14c448b48179062 0x24324d6c4c31046 0x1454501c58d0b1e) (w 0x1944327862906c6 0x2a7448089810ea2 0x26b451b85bf0a62 0x190c311881905ca)))) (q (q (q (w 0x209c41888170986 0x20a43f1881b104a 0x208c402840f0746 0x240240bc5030c12) (w 0xd9432987610a62 0x208c28985290f8a 0x140c30488050a76 0x194a4d6c6431032)) (q (w 0x144c2948a6d955e 0x1f1428c8a0894e7 0x19c453985411282 0x297c480892f0ec2) (w 0x20644d684d91042 0x208c40288170c86 0x1b3a281c5030c12 0x1b641bd48059202))) (q (q (w 0x26b61a085ba902f 0xd1c28085b30cad 0x195e36289851302 0x12aa504c6670d6d) (w 0x12aa4bbc62d12ee 0x2abe3ba8a7381ee 0xf52281c6410a05 0x1742064ab58806)) (q (w 0x2be62208439158b 0x279257dcaf1103d 0x2bf62ef85e504ba 0x20b453f87330ee5) (w 0x11b452f4aff9056 0x3f4334447188e2 0x19aa580c1930202 0xfc421f4b0386d6))))) (q (q (q (q (w 0x23944d8837a960b 0x20264048500960f 0x144c29387c50296 0x1402584c3f71032) (w 0x14640a5865512d2 0x170456f8b0b86ca 0x2c241fb8819105a 0x190c3208823103e)) (q (w 0x20ac40e88270752 0x2c3630c8ad695bf 0x2c3e1d983ad0db9 0x1d442a081971501) (w 0x28f441889010d9e 0x2c2456f853b0986 0x209c1d4882b103e 0x19044118643103a))) (q (q (w 0x20b42e0876295bf 0x2c4641583651613 0x15d430382bd1555 0xfc4588843915fa) (w 0xd94249849d0a26 0x2c4629387c50296 0x65c589c28d06f5 0x20b436c85430bc6)) (q (w 0x14042df85c10e26 0xd940a58b111616 0x20ac28985270f8a 0xd7c1bc4b118a76) (w 0x150458bc197162b 0x2c6e48086cf1633 0x2c4424c86431032 0x209c1d4850315be)))) (q (q (q (w 0x208c3218819103a 0x134457d4adf8c82 0x2b7c2388a5f0a5e 0xea428186411046) (w 0x2a0a238c81d104e 0x19d45414a5f8a32 0x19d63e289b10a32 0x1d8a564c1af1591)) (q (w 0x1d8e28985291362 0x11f256fca9906f5 0x6bc2a04afb81a2 0x194258ec5291623) (w 0x190c552473f8e7e 0x2016402837c954b 0xfc41fb891f103d 0x195c17482cc963f))) (q (q (w 0x199c1af83450d6e 0x40427d84f71032 0x12b4254864301fa 0x24bc3b786c50e0e) (w 0x17a43f1881b153a 0x207c21c83ab07fa 0x13de41083f107ee 0x195e1be88f70c5d)) (q (w 0x178c2ef828d0b0e 0x161c0ee85829643 0x2c961d684589647 0xd1a584cb091055) (w 0x2a743b186c50b66 0x52c29487c506ca 0x144c40485290f8a 0x11c429487c50296)))))) (q (q (q (q (q (w 0x1d8e32188191056 0x140c4158b1f09ed 0x13de3b1853b0986 0x178c389828d102d) (w 0x2c2c58485010b7e 0x1f144d881550a32 0x20260cb84f1035a 0x1e04001807d0321)) (q (w 0x1f142348b1d0df6 0x8cc28a8519018a 0xd1c1a285010a0a 0x5540cb87e31036) (w 0x1b3c34286c312ca 0x2024250835f06f2 0x14ec2a0819709ee 0xe8c41585e90ec6))) (q (q (w 0x13de321881908e2 0x2c243b1c5991509 0x144c29487c506ca 0x205e41385411013) (w 0x2672404c8271011 0x1e4410819701ee 0xa3456f4b278f4a 0x16642ef85e50b7e)) (q (w 0x130c2768b2695bf 0x10e41d588090a76 0xfdc58f881f087e 0x202640b882b07e2) (w 0x20b458fc5c11615 0x209c29487630f8a 0x17044164b279056 0xd7c28c8b0b15be)))) (q (q (q (w 0x2c2e3428a6895bf 0xd7c56f87c51282 0x20245938ac31042 0x206427b8817032e) (w 0x11c4281882b0c86 0x13de320882288e3 0x11e4260447188e2 0x20261e784c08a07)) (q (w 0x11c6238864114c1 0xde240bc9810ca5 0x25a427f4adf8db2 0x25de07c8976964f) (w 0xd940a58b270ca5 0x205e40b8a9c964f 0x20aa594c5c11541 0x20b454f864f0b82))) (q (q (w 0x11c441788310c16 0x147441185310a26 0x2cae40e88270752 0x2bf42e881cf0b5d) (w 0x2cae5958827146e 0x29dc0a3896509fd 0x1f14289882108be 0x20bc28e88230a4e)) (q (w 0x207441383a908e2 0x2a744c28a5e965b 0x2bc440f882b165f 0x124c24c8b2b165a) (w 0x147441185270f8a 0x14c440e88270752 0x209c1d4851d1046 0x265c2204b2b903a))))) (q (q (q (q (w 0x2cc6206805d000a 0x207c41585c10ce9 0x209c41682b915e2 0x20ac2a4897a8ceb) (w 0xeac33a8ad71052 0x149c2498b2d0972 0x11c4417851d1046 0x127459586390b0e)) (q (w 0x207441383a90932 0xea428e88230a62 0x14ec33ac81d104e 0x29d426484a892f7) (w 0x64407e81010866 0x24bc38386711522 0x2cae54e89850a0a 0x14641b689610ca5))) (q (q (w 0x1b6453e49618c16 0xdb43298769165b 0x65c30585191667 0x2cde01881bc966b) (w 0x18b259cc6750a81 0x182c28c836d0cda 0x3dc0cf8a948cdb 0x130c5574b3b899a)) (q (w 0x1f140a38b2a955f 0x65c3f18825035a 0x29ce3808a729657 0x2cf634887290b29) (w 0x152447f89cf14fd 0x20459d49cf8c16 0x2cfe0cf8a6a9677 0x1e024c9c4d11325)))) (q (q (q (w 0x19b43e281af1676 0x117c59587a5099a 0x2cae3678b148cdb 0x14645934b419202) (w 0x17242e3890c964f 0x243615e85f28b93 0x182c3168a730ea1 0xd7c4b64a7388be)) (q (w 0x20645a2c60b1687 0x29cc4118b478c8a 0x20843d28b39032e 0x25ec26184d109ca) (w 0x20c440e88270752 0x14ea539c471105e 0x209c1d48a731326 0x271233ac675103a))) (q (q (w 0x115c25e499381ee 0x2ce61d8856c94e7 0xea433a84e312f5 0x13fa33ac81d104e) (w 0xdf24bdc1470a32 0x1e925a4c19711ca 0x6bc0d687811676 0x2d260d78b489677)) (q (w 0x2cd432c87c50db2 0x2d2e1468960966b 0x109429485e30f8a 0x65c59a882d0a76) (w 0x20c441186750a86 0x1c3a59ac471105e 0xcc260470f8e96 0x20bc5378830969b))))))) (q (q (q (q (q (q (w 0x2cd659a84c308e2 0x193a5a7c1dd0afd 0x3442404b518b82 0x172a5a9c4bf0972) (w 0x166c2be47378e6e 0x161c4fd4b55878a 0x2d662a385f296af 0x177a5adc5530af9)) (q (w 0x7421a4b5d87ca 0x102a5afc3b3095a 0xaf45ac440b8842 0x2d8621180ac96b3) (w 0x63a404c1111011 0x104c2db4b6381da 0x182c5a84b658836 0x2d9e074813a96a3))) (q (q (w 0x2da62c283e50afd 0xea25b5c3cf097d 0x1b3c1be4b6d878e 0x14f6261853c96df) (w 0x17d427f833f0ca5 0x2a743a589851302 0x29b25b8c5130ee2 0x2bf2536c5130a42)) (q (w 0x29b458d4b7387d2 0x20bc3058a9d1302 0x2dc42a04a6d9062 0x117c59387c51676) (w 0x20bc3058a6d1046 0x29b640c88211062 0x29b258dc2a11289 0xd7c3b54b278c82)))) (q (q (q (w 0x25045b985429677 0x20644108b190a56 0xe7c5938823073a 0x1a3c36c8a6d08e2) (w 0x26b428049418cb2 0x20ac58483f70b82 0x261459388231032 0x25044168a9d0e5e)) (q (w 0x196436c8b1713c6 0x26b632289419032 0x144c28a866d0a81 0x26b4411845f133e) (w 0x20bc41088311056 0x26b61d884a88cdb 0x19b633686431281 0x6c43e288e5135d))) (q (q (w 0x2b924a0c197035a 0x2c1a536c7c51362 0x2b963c087c5034e 0x29b65728a6d1595) (w 0x184c2e482a106ed 0x172632a86530c2a 0x29ba536cb4914d9 0x20bc29d8acb8986)) (q (w 0x26c440b4ae59062 0x182c57285130a42 0x150a40bc831105e 0x2c5e59a8b0789ae) (w 0x2c661cf83c516a5 0x193c146858713ad 0x23d44c0837d0c56 0x19643b88a9d0db2))))) (q (q (q (q (w 0x182c3368b17032e 0x275e2898831105e 0x2b2c36c8a6d0a85 0x2b944eb882d0cb2) (w 0x205e418882f102e 0x11c24ebc4d70a75 0x19b63368817160e 0x196436c8aa506f1)) (q (w 0xe742cd8afc94db 0x2a960768a728b37 0x19b40cb8a6d102d 0x205e564852a8cdb) (w 0xc6a536c6451031 0x21c0ca4ac985b6 0x149429183a895cb 0x15f401c82048a47))) (q (q (w 0xbc417145258afe 0xea2583c3230642 0x134c1d44b178b46 0xf8c56944d389ba) (w 0x139c1d44b278afa 0x127452544e789de 0x2cd62cc8ad709df 0x2d261cf85a31495)) (q (w 0x19525b8c35f06f5 0x1d841b689af0bae 0x1bba5bac1971202 0x2dd441646ef8cd2) (w 0x1f142898b490a86 0x14ec28f86750a42 0x2dd6413866d1046 0x2dde331869d0469)))) (q (q (q (w 0x2de63b8874b0be1 0x1fec32d815115c9 0xecc1d6845b08c6 0x206407b8ae10956) (w 0x1f8c40d88250c8a 0x13b43d2840f0986 0x28f449787070ce2 0x2084411881d104e)) (q (w 0x20bc3368b7509b2 0x209610d85e48fc7 0x15c2572c2d90645 0xc9c31e4b758b0e) (w 0x2df6289853a96f7 0x2dfe1cf83a30ce9 0x18825c0c41f1585 0x193a5c1c5ad03a2))) (q (q (w 0x1d8456e899f0bd6 0xfdc417890115fe 0x20ac41685c10fc6 0x19b44138a4b0b32) (w 0x2d4c41045eb96fe 0x16fc57483ab0762 0x2bfc390872f0b6e 0x20a42a48771153a)) (q (w 0xfdc41784f30bd6 0x17ae5bf87e31056 0x1e924d6c45f1359 0x208422f84ed155e) (w 0x20bc2f5866d09b2 0x1dd44d645eb8fc6 0x26b630d8b7a8fc7 0x1302557c0f5031d)))))) (q (q (q (q (q (w 0x205c29d4add81da 0x13cc238839d0a86 0x17ac23884e916fe 0x13de2f584f70cda) (w 0x20b440bc5a315f9 0x17ac238839d09ee 0xfc448e44f78cda 0x19b61f884388bd7)) (q (w 0x259425485eb09f9 0x60c27f4ae98e02 0x2dee1e4857c95ff 0x2e1621c83e307a9) (w 0x6425c3c403123d 0x15242b64b8980f2 0x247c1d588291717 0x187431e4b8d8872))) (q (q (w 0xf2c47c84be971f 0x2e2609f8b8891f3 0x2e461cf83bf16a5 0x19aa5c9c4570981) (w 0x15ba5cac29d0542 0x64a0f1c58f03c6 0xeac2b6458f8206 0x2e6603c8440972f)) (q (w 0x18ba519c41f1465 0xf9421c4b239646 0x11e408784bc9737 0x2e7e21085de973b) (w 0xea25d0c4b10871 0x33c4a64817902e 0x12f431e86070c86 0x247c5628440929b)))) (q (q (q (w 0x2c8c1864ac58792 0x2e8e08188ee9647 0xe745d2c3bf15f1 0x2036210880c974f) (w 0x2bf25d4c15509fd 0x203451b4b9f973e 0x110a5d5c3d5101b 0xf9457e4bad87e2)) (q (w 0x2ebe1ce864115f2 0x18ba524c41f1491 0x1ad41654915922a 0x2ece2cc8b7a9763) (w 0x14425dac58715f9 0x15b25dbc4c1086e 0x80c56a4bb987be 0x80c1e685829777))) (q (q (w 0x2efe2488480977b 0xf2425f80d115e1 0x3540668a8a9783 0x15f41f489209787) (w 0x2f1e1098204978b 0x2f262d0832b0c75 0xbb61bc82ed0c55 0x12aa5e5c3c30881)) (q (w 0x117c2544bcd88be 0x15b45ab85b6979f 0x264e4c9882096af 0x264a5e8c60b122d) (w 0x1e9422080790342 0x19d437b8a3907c6 0x13dc40f8543163a 0x2f4e0d7881d104e))))) (q (q (q (q (w 0x12e24b6c60b12d9 0x245a5eac3bf08f2 0x13c430583c91642 0x11c441784c31062) (w 0x11041f186750842 0x13dc40f8b7f087e 0x20843ba8ae097af 0x11041d58bd709b2)) (q (w 0x2a52570c4f7103e 0x20c254ac0f708be 0x2a5441084d91596 0x135c4c94acb8986) (w 0x2b2c5ebc82f08e2 0x1e944118ae100f2 0x3dc1d5899c9597 0x136420188210872))) (q (q (w 0x130c413881d147a 0x26745a38830933b 0x1e940cb853b0986 0x1e45eb8541035a) (w 0x6b43d28acb15c2 0x207c29d8541032e 0x24045064ae189ee 0x1bdc4c987a4941b)) (q (w 0xf8c22080791472 0x2b8429486750a86 0x207441384f7103e 0x150c37b87a5033e) (w 0x2f4c3c0881d104e 0x12ba3c0cae10a52 0x20ba5a3c4fd130e 0x20645a3845f0c86)))) (q (q (q (w 0xefc41080f70ebe 0x10fc22083f10756 0x1e9433a84f7103e 0xefc47c89949033) (w 0x1e9440c80791326 0x1e040cb8539035a 0x14a429086751046 0x13dc40f8ae10a26)) (q (w 0x1dd45e7478197a6 0xe742a989208eeb 0x20c451b8bd09033 0x13dc40f84d90792) (w 0x2082570c4c3104e 0x10941d58ae10eea 0x130c295839d0efe 0x207c5bf85430a82))) (q (q (w 0x1dd63c0882309ee 0x207c48b83c91031 0x20c440e882709ee 0x16140558a8c9033) (w 0x108440685530bc6 0x2a825e8c4410872 0x20645e88ae10b7e 0x135c51c88310c16)) (q (w 0x209c27b881f09b2 0x208c28c85e9103a 0x130c3ba87810f8a 0x20c42768aca9033) (w 0x1d844d886530c16 0x2064410845f15d2 0x146427b881f0986 0x65c3c087c51046))))))))) (q (q (q (q (q (q (q (q (w 0x161c52548198eea 0x20ac5a88b8d1062 0x1dc454e87211302 0x1f144118519105a) (w 0x1e04295841f0bd2 0x209c5bf88190a76 0x2e32565c4f7103e 0x177c2c3882b0e46)) (q (w 0x14ac20f8ac71596 0x2dfc40c853b0f02 0xd1a391c4f7103e 0x26c4584496792ce) (w 0x1e043e288230a32 0x178c5a588309363 0x1c8c1ea89b1166a 0x14ac1ce8ac7083e))) (q (q (w 0x1dd40cb88190a76 0x13dc40f8b7f1046 0x1e043e2881d104e 0x24c45c447238bd2) (w 0x10fc0cb84b10a22 0x147c20185410872 0x209c27b881f1472 0x143421c4775903a)) (q (w 0x147c33a83e31033 0x208e39184f7103e 0x1e9421f80791339 0x207c51e84ed0806) (w 0x65c40e882709ee 0xe744a084f09263 0x2d6a4a0c82d16fe 0x250433a83e907c6)))) (q (q (q (w 0x24c4418860b122e 0x17a440e88230a82 0x207639187750986 0x1e92411cb730ce9) (w 0x15040cb84ed133a 0x100c21f80790a3e 0x249c23f8510922f 0x13c40d8809f001a)) (q (w 0x1504559843f122e 0x208c1ce851f0806 0x207c5bf8775103a 0x1dd639185e909ee) (w 0x12ec03c80ed1389 0x207c1df84410872 0x19d40cb882709ee 0xd9453644bb8a3e))) (q (q (w 0x144c3c087c51612 0x1f1639187750a76 0x20762f488271691 0x15b42f884a30c51) (w 0x1dc4390874b11ea 0x2a1441485870a92 0x20c4305882b0b36 0x1f1425d8821103a)) (q (w 0x150c29d851f0cea 0x128e41387230eea 0x1e9422080791325 0x135c27583e3032e) (w 0x2dfc295853b0a82 0xe743c084f7103e 0x1904251882f08e2 0x12e2251c4a3105e))))) (q (q (q (q (w 0xf8c57c44bb877e 0x1c8e339834689ef 0x1dd61d484250bbd 0x1e061e48a8d0b09) (w 0x18823d2c5990af9 0xbfc31d47c58936 0x207e1a5831a903b 0x208e01a80d10379)) (q (w 0x12fa413c3cb097d 0xd9432a482989b6 0x245e11382869057 0xde2498c09b087d) (w 0xa44331494186d2 0x253c5b84993851e 0x54c333499d86be 0x149c1d449b1829e))) (q (q (w 0x2b2e29d8a6d8a52 0x71a570c35906f1 0x1fa2574c28f0522 0x2c264208013001e) (w 0x17c25adc36d0f8d 0x9f45e34b7f8c16 0x245844b898062 0x2e3604a82889613)) (q (w 0x110a5e3c2a7050d 0x124423e4bd18136 0x2864104828a97a7 0x28b624c8a2c97af) (w 0x2f661448a050515 0x2bea5edc1f70afd 0x261c2544afb8922 0x21045844bdd8a0a)))) (q (q (q (w 0x2f7e58e86f69613 0xb25f0c15902f9 0x2f8e05680b1043a 0x195a5f0c0e117c1) (w 0x15c232bc2970b12 0x822484c62f1212 0x7dc1414be58432 0x51c298819097cf)) (q (w 0x2fae1e5892897d3 0x18e25b9cb731019 0x249c28844ef89de 0x292c5c182b897db) (w 0x12e441184be9707 0x161c0ee890297df 0x17c2481c57d0b0a 0x16e25f8c8ff13ea))) (q (q (w 0x1ccc2ed856f04d2 0xdf25f9c9cd121e 0x2efc25f497192e2 0x2fde06781c097eb) (w 0xf4a5fcc5c50ca1 0x2fee26084bd07c6 0x7fc1904bfd88ee 0x6fc0de828a97ff)) (q (w 0xf240318bd69803 0x812601c441087e 0x30162be85850432 0x69e1ae81a706f5) (w 0xf2c51d8491097d 0x30261e48584980f 0xc72605c3c91809 0x81c0e8821505c6)))))) (q (q (q (q (q (w 0x2fd42604c0d960e 0x7a40f089f0981f 0x30462a485f083c3 0x176a609c3bf1705) (w 0x18f42c386090e7e 0x1d242fa473f8c7e 0x305635882708beb 0x22f260bc2c50611)) (q (w 0x30662af856116f6 0x27c260dc4b10881 0xffa60ec3870aae 0xf9425f43ff8dde) (w 0xc458346ef87d2 0xcc2c24c0d981a 0x2c142dd4c1f8062 0x2bf41f284409843))) (q (q (w 0x2906520837a9847 0xd0a612c5990afd 0x114a1b0c2bf06c2 0x290a1cac3950dea) (w 0x107c206445383ba 0x290e1f289968deb 0x1942132c265001d 0x127431e4c278b82)) (q (w 0x30ae1f189969853 0x36e0a480db02e1 0x1e120a4c5490be5 0x1fc3c54c2d889a) (w 0x26842514c2f811a 0x30ce26c816a9863 0x2712356c6ad04ed 0x79c4be4c35811a)))) (q (q (q (w 0x30de08184aa92fb 0x30e642881450f9d 0x30ee42f81450fb9 0xd7c50dca1b0cb1) (w 0x8d433386a4987b 0x3c00486e2987f 0x243f64c419192 0x2c7a621c859001e)) (q (w 0x6f41414b1f87ee 0x76c0078009037e 0xa0c02c8b36988b 0x4c6214b37850e) (w 0xd5432182e09887 0x31160098c44988f 0x142e28584930901 0xea624c2570bc5))) (q (q (w 0x2da41e8403b879a 0x86c10a82829897 0x313e1d58584989b 0x11f2628c49308f9) (w 0x1bbc2d74c53897e 0x19ac38d854c98ab 0x316651c854298af 0xc8a62dc47917f5)) (q (w 0x182c44c4c5d83fa 0x318630588b698bf 0x311a607c643181d 0x210a631c355019e) (w 0xfcc22c4c658a92 0xd4c14543f387f2 0x31a61a68c4c98cf 0x14aa03ac42700e9))))) (q (q (q (q (w 0x1504635c39d073e 0x2244226879298db 0x18b4289853c98df 0x31c62f088468a7b) (w 0x31ce25e8ab10225 0x307c63ac2010511 0x7d60fa8b8c98ef 0x2e3632185530afd)) (q (w 0x31e601780350511 0x18ec31e83e915b1 0xe7c56c863e98f7 0x31f663d86210936) (w 0xc6a63fc1970a85 0x16c1214c8184f2 0x8540e78c4d0512 0x16242ed4c838436))) (q (q (w 0x1782643c297190b 0x16942f24c898b32 0x323615585e49917 0x16e2412c8250c7d) (w 0x1402647ca9d0e5e 0x1c1e94c9187ee 0x16c2649c48116a6 0x18dc1118c9587d2)) (q (w 0x7c40e282cc992f 0x304333869f0d6e 0x9cc1a18347003e 0x1b3c47e86c304e2) (w 0xd1a0e2c22f06ee 0x23f436182730092 0x8bc1bb81c50d9e 0x1ade11785b8838b)))) (q (q (q (w 0x11f264cc5a10afd 0x25da64dc3d1000e 0x2ad451e4977899a 0x107c57c4c9d89d2) (w 0x1dca64fc3d5132e 0x2d1a488c5491222 0x13343d44ca188be 0x13343d34ca390c6)) (q (w 0xe45f74ca59096 0x32a613085e2994f 0xbdc2ff80d705c5 0x32ae17b831a8bff) (w 0x2af2656c69b12b9 0xa0a657c4b907ca 0x33c1714cb180b6 0x300a171c3210636))) (q (q (w 0x32c41444c038136 0x32ce37b85429963 0xa2240fc81f05c5 0x110265ac21f0432) (w 0xe746114cb79486 0xe74206843e9847 0x2abe0cc8aae9973 0x32ca65dc5210a81)) (q (w 0x23441c4cbd8a52 0x154e1c78552997f 0x2bea411c38d1045 0x3542854afb8966) (w 0x17462b185d08a17 0x28ca56cc56115b1 0xe345244a338716 0x2b8e2988ae29493))))))) (q (q (q (q (q (q (w 0x21d25f0c36f17c1 0x14d461b48758026 0x2f362968bcc986f 0x2a0a62ec11118b9) (w 0x14c44bd4a838a5e 0x2bd629b8af492f7 0x24ea52fc52f14bd 0x137458c493b8a62)) (q (w 0x2d261d08b489983 0x30722c7c5350b1d 0xe8c3bf4c1d8376 0x1f8e29787e28eff) (w 0x30fa601c0051805 0x271c63d4c3f836e 0x2d7e2998b5e98f7 0x2f7255ac39d1569))) (q (q (w 0x14b45a34bdd8a5a 0x2a562988a94968f 0x280a0f0c1b503c1 0x14d45804a038ab2) (w 0x200629b88009603 0x45e08b80070231 0x2f3a08cc1db10e9 0x13745c848758a5a)) (q (w 0x303e3228c0e979f 0x32824cfc52f133d 0x19dc0474ca18a5a 0x2164621408f8cc2) (w 0x2d360178b4c8cef 0x14fa621c1fd160d 0xab42f24cc38a26 0x331e2a4856e998b)))) (q (q (q (w 0x332601c857917c9 0x90a0f6c02703d9 0x332e1418cb104ae 0x2792666ca430871) (w 0xec42b84ccf873a 0x153e38d854e99a3 0x17862b085630bc1 0x178a669c3d3097d)) (q (w 0xbc1904cd59996 0x333e66785ae99af 0x265a66cc1ff18f5 0x18c21f4cdb9972) (w 0x337e66c832099bb 0x16c62bf8b690b61 0x279a670ca330a81 0xbdc18e4ce3813a))) (q (q (w 0x16244704ce58c76 0x162446d4ce791a6 0x4c6004ce9919e 0x3c009871499d7) (w 0x1612676c8cd0012 0x182c4544c4b9896 0x33c61fb85bc99df 0x194a679c0cd02cd)) (q (w 0x11267ac97b12d2 0x143429d43ed87da 0xc7267cc43919ef 0x272c29d4cfb821a) (w 0x2ed65da862a99fb 0x28e267fc45f0be1 0x182c4644d018a52 0x182c6204d03919a))))) (q (q (q (q (w 0x2400780130e2a 0x113444c4d059a06 0x11443704d078f36 0x14ec25e8c9e88a3) (w 0x3c00981c29a13 0x16c2685c55f0012 0xb4408c4d0d83fe 0x344600981bc9a1f)) (q (w 0x22da689c60b11b9 0x2dda68ac7df0a32 0x3941814d178496 0x346651e853a81cb) (w 0x2f3268dc60b1095 0x329441d4d1d81ee 0x347e2a48acc994b 0x2b0c690c49d1705))) (q (q (w 0x2ce62a48b389a47 0x10e25cdcb9b0b59 0x10fa5c2cb850712 0x16243154d2584f6) (w 0x1a9e35386e49a4f 0x5060a181410cd1 0xc82694c2ad050d 0x343c18e4d2b806e)) (q (w 0x34be01a81f91a5b 0xc8a698c2390505 0x11143724d33869e 0x335e0188cd69a6b) (w 0x188616d82d10c41 0x178a69bc1fd0515 0x34ee51e8d398b9a 0xb641aa80cd0639)))) (q (q (q (w 0x34fe13c85e49a7b 0xc72667cccf0bc9 0x7fc18d4d41821e 0x337602d8cdc9a87) (w 0x179254fca9f0d95 0x58c59b4d458b3a 0x18ec3e2863e9a8f 0x352e162830a9a93)) (q (w 0x3536193832b1a15 0x353e49786f30869 0x354625c85070871 0x1eba6a9c5310f65) (w 0x2438b4d558a6e 0x355e4608013001e 0x35660098009037d 0x4c00780090fed))) (q (q (w 0x1aac13a4d5b9122 0x35760a287d28d57 0x14926afc1911276 0x158c2ef45258b32) (w 0x15244584d618ac2 0x35760aa8d5c9ac7 0x1ec26b2c3f70ebd 0x21126b3c10301ea)) (q (w 0x329a6b4c833045e 0x1f22653c0050016 0x3dc4294d6b828e 0x3dc41d4d6d8f52) (w 0x5a6b7cd670f4e 0x243664d71801e 0x35ce45e800f0026 0x1962620c0131881)))))) (q (q (q (q (q (w 0x105c36e4c15982a 0x35de081830c9aeb 0x321a6bcc145155d 0xdea3a1c2970e86) (w 0x6841bc4d7b852e 0x41c08581be9afb 0x126e24d861e8217 0x35fe2b285610c71)) (q (w 0x14e02d805304c9 0x24f442281e7119d 0x2a644a2426584ea 0x2b410e82b49533) (w 0x6843db4d818162 0xdb428c8cf49b07 0x29160ea8a4499eb 0x2c24b3c9670a01))) (q (q (w 0x5fa6c2c26304ba 0xda45814d878a26 0x362612a82429607 0x315a6c5c5e905c5) (w 0x194462bc60b0c2a 0x2b561008ad49b1b 0x16c20f7c02303dd 0x176a6c7c57f196a)) (q (w 0x1be26c8c62b0c96 0x2a8a27ac4f50912 0x25c4e846f9880e 0x364e03c8b049547) (w 0x162456681ed0add 0x7b6331871d0d32 0x16e26cac09105e9 0x26c1434d978e66)))) (q (q (q (w 0x366e60f8c4a9b33 0x196a6cec4071045 0x166431d4d9f82a2 0x33bc29e86ca9b43) (w 0x18f229ec8a91156 0x7dc64c4da389da 0x1a4e34987369933 0x195229eca8f0a79)) (q (w 0x170464747379482 0x1ccc3b685b89483 0x1c8e3918658951f 0x323e15582a70d2d) (w 0x6266a581890689 0x1f445efcbdf0a85 0x65c0d1819d0f1a 0x35f41bc87b11b4b))) (q (q (w 0x21ac45089010d9e 0x65c4ad4da786be 0x147440b4da98f62 0x21ac450853b156a) (w 0x1b3c0c18378902f 0x36ae4808aab155a 0x27846d6c4c316f9 0x36be4548cef12da)) (q (w 0xb1435c86c30311 0xde46d4853c8313 0x1b3c3a887611afa 0xb141af8dab0312) (w 0x36920c4c83b1152 0x369a29ec86b1142 0x1ec26d2c6411346 0x62229ec1a10a7a))))) (q (q (q (q (w 0xc3a0c4c8531b4a 0x16cc2804da583ba 0x1e448b4da78caa 0xa2248bc191068e) (w 0x7741404da980f2 0x278c5114dab80f2 0x36ce07f865a9b63 0x1512142c2270509)) (q (w 0xc45f24db58dee 0x36e634c86629b6f 0x17926ddc079050d 0xb145554dbd8b46) (w 0x229c4c785e49b7f 0x370e14b8b3a9b83 0x15bc2b983dd0b2d 0x272c21283a89b8b))) (q (q (w 0x166c1d449cb8bc6 0x554320889c9b8f 0x9dc0c3830e9b93 0x5360a68d9e9b97) (w 0xd8c0f281df0cc6 0xd241a183611b96 0x196433986c10d62 0x367e07d8db286c3)) (q (w 0x150c2a0851f1479 0x372e51e85429b67 0x372a50dc22f1435 0x37362a08dcb8a52) (w 0x373e04480850ccd 0x9ca4e5c4991395 0xab42f14dd19266 0x17942e68b169ba7)))) (q (q (q (w 0x31e45fb4b178bc6 0x7fc5ff831b1962 0x375603f878c98f3 0x31ee63d82f718f9) (w 0xa0a63ec5490bed 0x25726ebccb10486 0x88c5674dd9820a 0x376e0ee8570959f)) (q (w 0x37126eec2970ed5 0x19ae3358ddf8e56 0x245e44e8155122d 0xbce17982f90635) (w 0x245e4298641122d 0x245c67787550ca1 0xa343b086710d8a 0x2cec480892f153a))) (q (q (w 0x22ac429835f114a 0x137c5d78baa8eab 0x137e43588a10c82 0x245e2b683db0c51) (w 0x2d942e28a0309ea 0x194424480c50586 0x23d460881490d96 0x1c7439687471302)) (q (w 0x152436786d10da6 0x22a4677837909eb 0x1fe444f886909be 0x1d54455885306be) (w 0x7b25d5c8a51146 0x2dc458d8761053a 0x152427a86511282 0x268c32088a919de)))))))) (q (q (q (q (q (q (q (w 0x22945d588a70b82 0x1fe444f88691146 0x22ac429835f060a 0x7b641087550312) (w 0x144c2c38ab90c51 0x33bc2a986cb12a6 0x23d44d186411152 0x2c5436886d31302)) (q (w 0x624410875503da 0x7b6455885306be 0x214a27acb4110a5 0x27dc0e247559b92) (w 0xc143fc88690b7e 0x716429835f0312 0x1ccc3b08d8d0d6d 0x1b1c3618291051e))) (q (q (w 0x8bc1af8347133a 0x321a0e2c1c50eaa 0xa5c2e08b710cde 0x214c45184df114e) (w 0x229427a81ed1156 0x19be2908b1089bf 0x17a43fc889f0389 0x1d544ce41c590a6)) (q (w 0x159c0e288a7052e 0x214c452822f09be 0x36ba0e2c1ed1156 0x22ac0e2885306be) (w 0x7b6046893a838b 0x288a26fc1af1b99 0x28f440b88a716fa 0xd7c43588a1156a)))) (q (q (q (w 0x325c63c46b7914a 0x176c289828d0a76 0x263c2cc85c11446 0x1adc2b389530b0e) (w 0x1b4436a8981139a 0x2294429835f10d6 0xde40c486410aa6 0x214c1af816b1346)) (q (w 0x2c5a363c1c509ea 0x370236acd3b145e 0x159c49e828d052e 0x26041a386b70316) (w 0x1b3c36888fd0d86 0x229411789a306be 0x2ad44f2418b82d6 0x37042f186d50ace))) (q (q (w 0x2dc41468297114e 0x21ac450816b0316 0x13d436388211346 0x16ea0c5c853038a) (w 0x2ad468c41c59b26 0x1ade0d889e289eb 0x1502363ca3d0a7d 0x14f40c546d58362)) (q (w 0x1d5630587de8317 0xb3a40bc45f1401 0x2042c742cf9412 0x1db63b688de90a7) (w 0x19fe330867f02ad 0x24ce0c9893304ed 0x12ba504c09d0511 0x128a517c381070a))))) (q (q (q (q (w 0x1e40ee826d0512 0x3041674bab851a 0x27463a42cf8372 0x31d614f837c975f) (w 0x25e608189790eb9 0x255a68cc0550301 0xdb43e7495780fe 0x36361d88a0a9a77)) (q (w 0x19fa6c9c2b11915 0x32226d7c0870116 0xa2a6e0c26104b2 0xa544ab4dc9813a) (w 0x378622f897a92af 0xce26f1c49d0c41 0xa1a6f2c9010d9e 0x64a6f3c239054a))) (q (q (w 0x37ae07b8de9811a 0x37b615481f30511 0x35660ed800f1ab1 0x37be0f383b11221) (w 0x1aa2620c8c91881 0x102a354c2950106 0x127c074406380c6 0x102e1b687dc81d3)) (q (w 0x37c63ee81471169 0x15c26f9c68f17d1 0x2a42355c1e70d56 0x1f3a6facc351872) (w 0xb8a6fbc88d0296 0x9ac49d42e383f6 0x24bc59d87230ce2 0x18a26fcc15506be)))) (q (q (q (w 0x18fa6fdc55d0ab2 0x40c41e4dfd8b32 0x53c36e4dff913a 0x380e3388be89c03) (w 0x38161c783890af9 0x42404b82030075 0x1c0b3403b807a 0x4c6b84167800a)) (q (w 0x3a409e4d718012 0x14003816c81d3 0x57c0ad87f6827b 0x381e071813882db) (w 0x18f2704c2971009 0xec42b94e0b8c42 0x4400a86cc9c1b 0x384619780089c1f))) (q (q (w 0x384e44a85c1112d 0x3c00480130dcd 0xdcc12f817a9c2b 0x385e30d8da084bf) (w 0x1b72627c1dd189d 0x27dc13a445b88b6 0x117c57f8bcc93ef 0x54c1fe850495ff)) (q (w 0x38661288d5887fb 0x1c4a70dc1e7198d 0x349c4314df39be6 0x235a70ec85b10be) (w 0x297a70fc85f045e 0x2d9c67d4df39be6 0x2344284b67821a 0x3c00487fc9c43)))))) (q (q (q (q (q (w 0x231470a4e238026 0x38961d888d09c2b 0x35c2711c8af1c45 0x30e45354d718f26) (w 0x25cc4774e278f5e 0x10842f14e29979a 0x1102715cac5123e 0x1a40574e2d8126)) (q (w 0x38c65e284be9c5f 0x1fc3c781550f09 0x70a719c193031e 0x144271ac10f0222) (w 0x29bc46e415f82be 0xf2460c8e309c6f 0x2c646ce891e9c63 0x30645e2892115e2))) (q (q (w 0x36762d885670792 0xb8a718c5671c61 0x15842be42e383a2 0x38de71b88de9c73) (w 0x294a71dc3c9097d 0x344271ec1190012 0x344600781db0012 0x38fe2f1842115f1)) (q (w 0x298e01b84b514c5 0x39063e4814710a9 0x237446b8d130291 0x233c3058c269c87) (w 0x1f4a613c8d111a6 0x1ee2722ca8711de 0x87c2bf4e479446 0x288c45a4e4983f6)))) (q (q (q (w 0x1c5450686e69c97 0x8941f64e4d8d9a 0xff629883fc87db 0x339255ac3991569) (w 0x6dc5bb4ce5864e 0x345e0db8d1696ef 0x1a4a62bc1bb18ad 0x6ac5ef46938ab6)) (q (w 0x37ae2998dea97bf 0x255a4bac53512e9 0x75c58b49578346 0x30d629b8c34962f) (w 0x353a299c5331bdd 0x271c63d4d4f8a5e 0x14b62968afe98f7 0x315a297c52f1921))) (q (q (w 0xd7c54c4aff8aba 0x17862f089ca9533 0x23424e5c2af162d 0x1e5a62bc8df1c86) (w 0x293a648c5db0b82 0x1eec46f88a71a26 0x2d340198bf4949f 0x2fd612b8d58969b)) (q (w 0x14ea6f7c0f7150d 0x166450e4e4f9bc6 0x150c57784f0943b 0x215428c87c895df) (w 0x394e0cf877a9ca3 0x1f7272ac19b17d1 0x6645434e578332 0x1b5428f8cb29cb3))))) (q (q (q (q (w 0x2a240cc8e529cb7 0x2f341d888b09513 0x19c46af4e53895a 0x13dc5774e5d925e) (w 0x21a227bca590a86 0x1d0447f4a59945e 0xb640e04741990a 0x2fc62a48bf095df)) (q (w 0x309a5d8c0031761 0x26cc63c4c2786ca 0x333c2f14e5f83fe 0x194428c8754999f) (w 0x1d563288c610caa 0x216c3db8def0fb1 0x395c3dd4c619146 0x32a66548cce9bdf))) (q (q (w 0x179466782191bad 0x216c61387d89caf 0x184c28d864e984f 0x71c22784508a37) (w 0x114672886ca889f 0x302471882191b39 0x19146f846cb96f6 0xd940a283449b3b)) (q (w 0x398665383229c63 0x371e28e851f1b8d 0xb342e586db0d69 0x194c114841d05de) (w 0x5cc0b880db0caa 0xd947188519068e 0x15ca06dc7db0f72 0x115c1d585f708a6)))) (q (q (q (w 0x35020b8c4bd097e 0x8e46ac417385b2 0xbbe0f98cb0859b 0x110220ec2dd1a81) (w 0x43c529445399b6 0x191445a45cb85b2 0x1b6e06f813a8d6b 0x376266dc6030645)) (q (w 0x2a6c4464dd9821a 0x43c5724e3190a2 0xfc449a8bdc9cc7 0x26c32e4bdd887e) (w 0xbec095833a9ccb 0x2e7419180d903e6 0x43c16e8479083a 0x127e24f81808257))) (q (q (w 0x12041cf849119a5 0x6e40dd85f69ccf 0x39ae0488d289cd3 0x2fea63ec45f18f9) (w 0xaac1774bfb9cce 0xe942108a3685df 0x399e57c8439073a 0x39b615581f30505)) (q (w 0x33c2737c4030a21 0x118c22d4e718a92 0x118e36b837888b7 0x2f6236bc4c30979) (w 0x19043228b07005e 0x39ce0fe8007000a 0x2aca73ac4031479 0x2c55a8a3d19ee))))))) (q (q (q (q (q (q (w 0x154c5dd816b1332 0x28aa73bc16b0c82 0x12fc6bf846b078e 0x39dc08884d9097a) (w 0x28ae4d183c78016 0x39de29885371119 0x44426c84bf0796 0xaea1e3c3c71456)) (q (w 0x14d40c54a2b8436 0x303421d4e798c8a 0x2fcc3ac4e7b8806 0x162447f85490b82) (w 0x230446488c51a06 0x28e433a88cd117a 0x2c0038e7b0986 0x12fc5138641078e))) (q (q (w 0x19d673c81110796 0x1d660fe809d17b1 0x224233ac0050cea 0x11ac5b64bf38a6e) (w 0x2c51c8ab1097e 0x170414b87409563 0x14dc44a889718be 0x2db629b88928e83)) (q (w 0x26ec29d84c30e81 0x1d064d08b6d078e 0x1d0273dc1a10f5d 0x2fcc558851f1886) (w 0x39e408880070cea 0x14dc44b46758c82 0xa2c10d82cc8e83 0x191433a42cd8512)))) (q (q (q (w 0x28ec2878ab28ceb 0x280a621ce790222 0x184c30582291106 0x18b431781b71c42) (w 0x23f447a827104ea 0xb941be86cf0da6 0x28dc14685cd1c7a 0x7740fc8c550bca)) (q (w 0x2db44dd8007160e 0x65c261840f073a 0x14ec1e386410a82 0x2fcc0888ab10a3e) (w 0x19d462189a11cf2 0x1612114ce730c8a 0xf3c23a83c78aa6 0x39e411482031012))) (q (q (w 0x19d61af89ea8453 0x22c2369c2291345 0x336c51d48fd8a62 0x306a4d0c6d30222) (w 0x12fc51d89a10062 0x120436981110796 0x39dc60380071476 0x8a636981110452)) (q (w 0x22ca369c531115d 0x28ea4d0c8b51296 0x28ee0038c070902 0xc7a558c0071699) (w 0x30243028583192e 0x301e29b87f6969b 0x22d2621c5310ff9 0x12d421c4c558a62))))) (q (q (q (q (w 0x21546ae867499b7 0x246a33ac2970a62 0x6ca48dc4b71246 0x250c51c4e3d9596) (w 0x6ca739c011096a 0x298273ece770126 0xaf418b828b0cea 0x1d94295849d0c0e)) (q (w 0xefc0cb8acb1cfa 0x39cc25c853b0a86 0x190c008810d19ba 0x43c62186d31236) (w 0x2b0233ace770452 0x1cec33a491b8c32 0x19d632089a318aa 0x181c26c84d1128d))) (q (q (w 0x11e45ce841d883a 0x269c529494785ba 0x260c23686030752 0x239429889a0934f) (w 0x26dc21f809b0126 0x289426184d9080a 0x251c62189a7097a 0x23f462a86d30e76)) (q (w 0x268c33a8a270452 0x19d63208e770c82 0x2afa3a1c5c10e85 0x304431483ab08ae) (w 0x1c743a388f5159a 0x16242a487610ece 0x251e29888b691cb 0x268662a88fd139e)))) (q (q (q (w 0x2d424d3c5311165 0x340c4668a2591ca 0x2afe46288c91182 0x23943274e73917a) (w 0x17044648d03119a 0x39fe26c8d7e9cfb 0x2252740c5371131 0x11ac55e4e838a6e)) (q (w 0x182c5f84e859706 0x2fc626184d91376 0x2e42512c60b1449 0x348c5604e8789ae) (w 0x7744844d2389b2 0x16434d80d30646 0x10e41d584b10a22 0x28e4201843f19b6))) (q (q (w 0x242a484c4c30452 0x15244e785eb8bd6 0x3a2646488c11a06 0x130c74489dd1211) (w 0x3cc1ff49098b12 0x1a3c397818d14fe 0x15cc11987250e3e 0xc8c1b281dd0e8a)) (q (w 0x2dc0ad80d30fc2 0x144409f80590e2a 0x10e403c83ab0962 0x100c0cb843f19b6) (w 0x28e42a48541081e 0x23843df88630b82 0x236c40988871112 0x13cc1148909119a)))))) (q (q (q (q (q (w 0x8ce26d842d0c8a 0xe245168e891199 0x130c119850d0872 0x244c316423389ae) (w 0x1a6c069832303ba 0xeac2588bb700b2 0x100c21f843919b6 0x277426182291472)) (q (w 0x4400a86e687ff 0x1c7c51683fe8e3f 0x235c68988dd0a92 0x8a411988c511be) (w 0x2414613423389ae 0x2edc02c869b02b6 0x10fc21c8cdb0962 0x19141148a390806))) (q (q (w 0x234c30588bd0986 0x383c51689dd0cea 0x135c11988d5117a 0x8ce73c86750452) (w 0xffe1c683890971 0x12e41df8abf0751 0x144c28f851d0a12 0x8cc33a853b07fe)) (q (w 0x12ec1d4471f9cf2 0x147c28e84bb8a12 0xffc38f88bd0a76 0x1f3a119ce790466) (w 0x1444428816d06ca 0x273c22b843107e2 0x15242618bf11216 0x144c328853b0c16)))) (q (q (q (w 0x182c51285c111ca 0x1d047418e811376 0x8a473c823316da 0x13d20b6c6450cea) (w 0x2b0c0b689a91332 0x3334525423382da 0x10c64d48999147a 0x136425c8d7f1825)) (q (w 0x1474284850d0862 0x19d411482330a3e 0xffc742423382da 0x13d62848cae8863) (w 0x10c41cf8a4b0a76 0x5ac5f98c3307fe 0x5b633a816d0466 0x250c260810f1885))) (q (q (w 0x8ce73b89a30452 0x10c600880151885 0x1c7e22b8c11134d 0xeac4858549134d) (w 0x1d443a3871f0466 0x130c51c860b0c52 0x10c44a386d31346 0x8ce47e85890452)) (q (w 0x1c7e1468287143d 0x315433a82330a75 0x28944d3423382da 0x31544a382330a26) (w 0x19d40b689a311fa 0x8cc69189b68467 0x268c73b86d31d0e 0x2e120b6c67502da))))) (q (q (q (q (w 0x26644d48a3d16e6 0x290c67c89a3156a 0x8a44d18ab515fa 0x15845cf423382da) (w 0x15844084675901a 0x28dc212874595fa 0x395a406ce67077e 0x34c529832304fa)) (q (w 0x17345db80590d36 0x10fc66d8a370962 0x19d41d2851f0872 0x8a426c84d70e8a) (w 0x2046322823302da 0x2bf450885610751 0xffc28f851d0a1a 0x8cc0b688110a76))) (q (q (w 0x23960c081b29023 0xdcc07389270126 0x190c16e82d51886 0x5221b9c5410452) (w 0xdcc4a3860b147e 0x9f46674373857a 0xdcc529832303e6 0x10a44d3843f19b6)) (q (w 0x28dc2e684250842 0x134426b8a39136e 0x5b426184d909b6 0x10c436988fd0466) (w 0x38ba1b9c8110452 0x310c049800f055e 0x43411083270366 0x127425e863d021e)))) (q (q (q (w 0x150c57c852b0926 0x2a142d18acb0b4a 0x1b4c11484310a76 0x6cc1968b668443) (w 0x10fc2f180ab0086 0x8841d18b81158e 0x2a142d285a31596 0x10c43698233101a)) (q (w 0x14ec2a188110452 0x5ac110c16d06e6 0xdce0878bfc8467 0xd7c268c53710a1) (w 0x26ec408ce8112da 0x39dc32081970986 0x14ec2a086450442 0x8841198e771586))) (q (q (w 0x14246578a84920b 0x44482851f1472 0x2fcc73b8373180e 0x8cc110816d0452) (w 0x8862038bec82db 0x2f12119ce791345 0xe2c73a43739c72 0x2fbc0e18c08920b)) (q (w 0x140a484c3c91782 0x140e2a981c31c6a 0x1e0671580ab0f01 0x24842a08c0903fe) (w 0x28e451984030a06 0x17448484d909ae 0x247c1e484410716 0x5b42b382291832)))))))))) (q (q (q (q (q (w 0x5460345038466 0x191440849138022 0x65c26189bb0c82 0x2046281853b0a82) (w 0xea41e285090971 0x204428f851d1472 0x5b41148bf31226 0x13ba114c5030466)) (q (w 0xea41e2859f11c6 0x2b0c1ff851f0a3a 0x5b411484d91afe 0x5b62818e770466) (w 0x20e2114cacf05c5 0x352a119c16d0a6e 0x18b43ad86c101ea 0x130c26d860b1aaa))) (q (q (w 0x5ac561853b1376 0x244a0b5c4d10466 0x19140b542e38016 0x7742c0416b9d02) (w 0x277c32844d18b0e 0xe2c2018a388a07 0x14de0cb8b448a13 0x1efc07a89891a95)) (q (w 0x65c0b685371096 0x280a29bc13f00f2 0xd1c28d862f045a 0xd94362898111ea) (w 0xafc3ef86870d12 0x3d450a815b031a 0x236442488e10dc6 0x234c3de8883101e)))) (q (q (q (w 0x1e40cb816d0a6e 0x3d447d415b827e 0x218443187a90c16 0x19140b6815b1066) (w 0x144409f8079032e 0x10fc55985410442 0x16fc20784b102d6 0x247c21c8a370e8a)) (q (w 0x130c0b58d610a12 0x56e26b84db09b2 0x6362df835f0a05 0x10ac0ba80a70365) (w 0x10e428883891472 0x136c2a08509087e 0x22f474488c4814f 0x130c305818d014e))) (q (q (w 0x56c3658541032e 0x5d626c855302d6 0x27f41048ccb1061 0xeac09f81cf04ba) (w 0x2acc21c85110b9e 0x235446d8509014e 0x5b40ba884b119a 0x5ac0ad86cb0c8a)) (q (w 0x2632053c4d90aa6 0x14443ad8079027e 0x142407a862f087e 0x1ef4673884911c2) (w 0x5ac0b688dd1192 0x5d626d84d90986 0x182c21c83ab1215 0x218c42f85090a92))))) (q (q (q (q (w 0x29c42c885b10ba 0x1b2c0ba84c30c8a 0x56c26c855302d6 0x2e82053c541032e) (w 0x29e0b580a70a1e 0x5b405385350311 0x178a053c53b0c8a 0x262c56284211712)) (q (w 0x20f20adc91f1812 0x345a0b5c16d0a62 0x16dc028855903ce 0xb042b685730ca2) (w 0x16fc0f185b9058a 0x28dc2a481490756 0x26040ad88fd1cce 0x1d4c38e872d0e8e))) (q (q (w 0x130c26b862d0ea2 0x39dc4d1816d0a76 0x26dc305816b0da6 0x154c05389a7128e) (w 0x39dc2f589a082eb 0x23f42a48c550c16 0x5d43658ab9128e 0x269c4db8e771346)) (q (w 0x21520bac553014e 0x48c089418d8a62 0x268c56181748247 0x2c21840a7814e) (w 0x88632080a682eb 0x247c218c4211641 0x5d451c84c31cee 0x268c56189b70da6)))) (q (w 0x143e2a081970442 0x181c15e80f51425 0x12c45a1835f0c12 0x39dc287873b1cce) (w 0x26dc26d8d530986 0x65c0b589a31586 0x29c321818d0a82 0x50f8442)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(22,109412682498185),(29,8523328107792261324935),(41,584376614251204040031361687691),(49,130305953980587),(58,995390085313699978),(71,1582191371073917348503010435743750),(83,16242147423),(109,284378443695651270381430212006221789148420606079008794),(114,4949432886693967323635782427803794),(116,606655908033303576105819775112),(133,7932973744041330139274),(139,117659959230615),(140,1026919683100868776),(145,6826115050925536198790),(149,74962366902101368617779347),(158,119859250946183),(160,15089733908563463725062),(164,13651113095330943262770),(166,14351864159359312551942),(173,72846304045476838572155062),(175,8117553796212875042955),(179,119857237680263),(180,119859250954395),(181,14630510646),(182,1499231),(184,7505377983709173572520184189345890),(185,968376736571383955),(186,14631329887),(196,117660227911766),(197,14362820694),(198,119859250454586),(211,1441184319573041169),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,13356375013869389955087),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(240,2089335797133173826439968242941962),(241,13208413748962376736809),(246,10551947481162623344672),(247,10847144907794660253719),(248,10847144912192706764806),(250,792729753027223687),(258,819750800968704134),(259,1035923583082487942),(260,1035927981128999046),(262,7302553858654636807934968194465862),(272,14765744223),(276,8929264587446643253417),(281,13825204278),(282,10994520702001000833034),(283,10994736881380184383498),(287,102266259734699),(288,95669055742090),(289,102266125508746),(290,102266259726474),(303,544750745893543643508466991252),(306,91282385702865980080119822),(322,792729752825872427),(329,13577348635934796931113),(347,131953275027600),(348,75264635363109006095352008),(357,11289668611578937106450),(358,68915671633582329186009230),(359,282270278373146871828672757766),(367,837769598330101906),(368,1089971177462849682),(369,13826023519),(374,13873392761837774610464),(375,1085468127255666827),(377,103916131229862),(378,842269899086741643),(411,136351858475160),(412,175925014822929),(420,423370803921633306),(432,2028473713042005681053955724230690),(441,9150666051479267909830),(458,33853612676369613555564610),(476,12027664488512367419398),(477,12027736546106405347334),(478,12027736550504451858438),(483,133056410730662),(488,963883583378350214),(489,1035941177416278150),(490,8486466158039662133442),(499,136905372786864),(502,128103306305670),(505,2028466291749516073564784185065478),(510,1558304301049856011),(511,14497276099),(512,12175328519691929477130),(516,119860593524939),(517,131951865233469),(518,119860459298954),(526,601707171408358357520178626707),(536,8892253993060165943328),(542,113813011087375),(551,2292159898610373250297334113517585),(552,940900323176949429703350386746),(553,69521278372141444151459974),(554,30226244894692669781458960),(556,2028466291749516060052333485178886),(557,19109680895795185690677187267669344262),(561,28723085344),(563,12470404365078758055954),(564,12470512451469814947858),(568,133604085973038),(573,1089990970954121427),(574,981902380739747986),(575,1089988771796639890),(576,1089990970819895442),(577,1089990970954113170),(589,136355885498585),(591,74054823978158554413744268),(593,11677712430),(605,4624936625326603580472750557987010),(616,1040455772024938535),(617,9187505488733838868674),(618,8412692696941886718105),(623,1121521664561225873),(627,9187505488733100589209),(631,9187568547375831818456),(634,576949579696062336940239339714),(635,9150566962940341387416),(641,63778922659872),(644,8412701705241391390923),(645,133055739748507),(647,132505916874847),(657,8412710713539151020189),(658,75264524642109965081100456),(662,856757874586225719177231654945),(663,12765628834750780792858),(665,34760565381070958293868591),(670,14362001441),(677,194620672491619),(678,194621209362531),(679,224308023345251),(680,132505983885488),(681,1982691),(711,1288077325875019790),(714,13282160193960348811304),(715,13282196226605859799080),(717,16175128777),(725,1117024664621465800),(726,1080992019110232232),(727,1117020816129196200),(728,9150666051479267508390),(740,63144820470472317848695823777978089506),(741,69521167570066619963170950),(743,16108069036),(744,15906611372),(752,1085489020795371696),(762,1878064824006098994),(766,134702658117778),(767,134704335896755),(779,13724918087124272185396),(783,136355885498580),(784,1103498469489172659),(785,136355885252788),(811,4464621029226359152672),(812,3539038),(813,14351864145614343323654),(814,120410415939723),(815,14499438098204019736582),(816,14647012050793696149510),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,14942159955973048975366),(820,15089733908562725388294),(821,487304290122605574901487157182466651111458),(822,13893156939),(823,14698127505),(824,3514655),(825,3547451),(826,1117025214175731912),(827,837768498281513018),(829,3514649),(830,3547417),(831,1825580289944514897476308764278790),(832,3318043),(833,3416349),(834,3383583),(838,1121530462063755417),(839,3547423),(840,14499591230488700059682),(841,277331515939561726010775109666),(842,3187015),(843,963869287847886934),(844,3186983),(845,7932924192900087103622),(846,3186987),(848,14647165200672710262850),(851,11031603362225638146114),(852,2914855805465093472273),(853,31435871654541756417302542),(854,423364206314962958),(856,3547439),(857,3186995),(858,131953945608282),(859,10268844125),(860,3383607),(861,3039543),(862,3449143),(863,2810167),(864,3547447),(865,3383611),(866,3416379),(867,9187505490382368030880),(869,74962330121229603585056975),(870,1035908187906162790),(873,15369715807),(874,14765203601),(875,118211594076249),(876,3547457),(877,65288783476244755810246792),(878,2028448957264014187361744988487686),(879,3318099),(880,14942313105852063088706),(881,1089951383434608754),(882,15052993570294320398402),(883,1080944184179867760),(887,128107534688406),(888,3481935),(889,3514703),(890,121510666264714),(891,1026940025743884441),(892,120410415964299),(894,702641815480746012),(896,3383639),(898,3449175),(899,3514711),(901,2842945),(902,2842911),(903,3039579),(904,3514715),(906,1116972981198831736),(907,80273610948714),(910,3383655),(911,1080957378722119729),(912,3449191),(913,423371354281426970),(918,3383659),(919,3416427),(921,3481963),(923,14020966780397343440928),(924,125903880405126),(925,1884387),(927,75263602093174969743147056),(928,131955220676703),(929,4464621031426389041184),(930,1117025214175740104),(931,3383667),(932,3416435),(933,3449203),(935,136355079839911),(938,114856882069391935814860860),(939,1040449725315760270),(940,7637789816663504404615),(942,1288077325875019802),(943,3394610777814538125334),(945,1121528813870416093),(946,8154384220769223819403),(949,51681073430560),(950,1116989472665108589),(951,48384350666807),(952,3440734),(953,3473502),(954,72846340947973834312057026),(955,7896138818633998917771),(959,113813212414112),(960,4888632711090554974888707707117711),(977,684627416971264024),(978,1121528813870399686),(993,122408203798455938494070850),(994,134706416525492),(1009,4243215057748501389391),(1010,783706608773414958),(1012,819735405792378934),(1014,837749804301860922),(1017,14497194187),(1019,927821796849270862),(1021,14315123807345938333762),(1022,981864992377716826),(1024,3357699279667998572614),(1026,6308626464),(1028,1040449725516931207),(1030,614091105752709613889842241743),(1034,66528238960734),(1035,13651135613328006242354),(1036,121510733406406),(1038,1121523863249158325),(1039,8929075413172348158118),(1041,116009685147786),(1042,1121528813937426601),(1043,972895730904776839),(1044,118210788794518),(1045,1711427238203187229),(1065,10551929466763845304337),(1082,12618090910408166268998),(1137,1094495120471548102),(1138,544750442739634438176733528204),(1139,196819561537603),(1140,2629919),(1141,1445707159580131350),(1142,170430141227058),(1143,1288079525166710806),(1144,113813010899089),(1145,19260637216),(1146,3449209),(1147,3088705),(1148,118761685901447),(1150,126458467762271),(1151,13872496542763753201752),(1152,3383390),(1153,69823804902845404135481366),(1154,9187505489833484738763),(1155,66528238878808),(1156,69823436044572409723961478),(1158,1666430276203339874),(1159,3481959),(1160,4243233078744483151910),(1162,66527433572440),(1163,931039112868096016611281748041),(1164,226507516444776),(1165,616567590663134074275762970824),(1166,13893189703),(1167,127008023109834),(1168,74962256293719262832951494),(1169,113813078196363),(1170,68916594069877852527411339),(1171,13892804747),(1172,113812742217863),(1173,11142297321521979711530),(1174,175929444130848),(1175,3506270),(1176,113813010899083),(1177,28411490944058791521599502),(1178,13892698183),(1179,13892116495),(1180,100617260548135),(1181,1288079525166710798),(1182,11142315338119512449038),(1183,8043712770668483002454),(1184,21475270688),(1186,21475319856),(1187,133055537627231),(1188,1711434386102509621),(1189,4464621031426389377072),(1190,616567893005251421379734683830),(1191,1445688469694529562),(1192,16174096433),(1193,1044962122311065775),(1194,1121523864993988761),(1195,423371353475956753),(1196,13490192537),(1197,16711418009),(1198,963850593868234838),(1199,3121473),(1200,4464630029825859649565),(1201,707150362641645626),(1202,3383643),(1203,232760536037143348928926007322),(1204,3121499),(1205,3481903),(1206,544998782736498720),(1207,2629943),(1208,247724370334842902),(1209,2810143),(1210,3247018808627060539418),(1211,36574286111353832382849049),(1212,391843407506702362),(1213,190221619183645),(1214,3800452647788931833870),(1215,1040432131183337622),(1216,3416445),(1217,14430003350),(1218,3416411),(1219,2842967),(1221,127008023109774),(1223,9187528005075795230806),(1224,113812742463627),(1225,14315123789751940145186),(1226,932353986194964614),(1227,1035945575462789254),(1229,8412670174545434951840),(1230,265738769112760346),(1231,481935743771099215),(1233,14631485535),(1234,113813211955339),(1235,14630600799),(1237,1040432130981970062),(1238,1121529912375042229),(1239,51680267993117),(1240,14942272563556993163270),(1241,15503745190),(1242,132502896615590),(1243,136354072559711),(1244,13208413754460270542886),(1245,136353267253343),(1246,423364755399557134),(1247,932347939015483531),(1248,972895731307430035),(1249,1035930179346415643),(1250,51679194169358),(1251,16711983288),(1252,842274297670213779),(1253,9187564032778806075537),(1254,3481969),(1256,127007485706375),(1257,16174678121),(1258,11585037195888474431514),(1259,14765711561),(1260,118211392684167),(1261,113812742463623),(1262,1695939),(1264,63777848918048),(1265,1310813),(1266,15906472108),(1267,113809588076679),(1268,544999333834850396),(1269,2213875028714173235226),(1270,270248416590954522),(1271,1121529363693240532),(1272,2028404384168011861222355525255174),(1273,2170465435547780508135207559380998),(1274,3088755),(1275,11142918917776291971086),(1276,11142315338119445266446),(1277,16175136877),(1279,113810661818503),(1280,1666398390298755122),(1281,2454431560583041301546289728946210),(1282,102266461053066),(1283,11585073225236054728730),(1284,932341891634348167),(1285,13208332681418425950255),(1286,544997684231782488),(1287,1693419987928932440),(1288,118211393175753),(1289,270246217567698966),(1291,103915594293390),(1292,96218677321870),(1293,3948026603128125538351),(1294,136905372786737),(1295,131953073455153),(1296,131951059410991),(1297,1711429987989159996),(1298,64984227434328242588016732),(1299,118211393167510),(1300,1745107),(1301,1080965627274166416),(1303,1540282755446235158),(1304,118211594215559),(1305,1026942225639629000),(1306,1080963428250878096),(1307,9150670557827942875336),(1308,1026940026482163906),(1309,8929206034605582499975),(1310,1121521666105114818),(1312,508965588342390826),(1313,1049465171377447046),(1314,136351858401432),(1315,1026941675749605570),(1316,1026942225236975816),(1317,9187568547375831777492),(1318,1026942225773822146),(1319,113648177718838767941517424),(1320,1914089222441615402),(1321,8486326530506415587462),(1322,16711868576),(1323,1080983767000760399),(1324,1540348726613663766),(1325,132506990739505),(1326,15638012064),(1327,1558304301049831453),(1328,119858445148206),(1329,119310837670039),(1330,1094477526070509718),(1331,8154384215269987958920),(1332,27649343520),(1333,1288077324331466777),(1334,1026942224498704541),(1335,66528171769944),(1336,423388948615282714),(1337,118761685434451),(1338,2028466290842674116885172300431366),(1339,3375133),(1340,136903627784342),(1341,3468235611326839439374),(1342,21475098653),(1343,1630365194696540234),(1344,13873392827809613414432),(1345,12765628834750780792861),(1346,132506722271453),(1347,10551960980964577091606),(1348,85772108693537),(1349,1040449725517127830),(1350,932353986195153040),(1351,15680817926927519858730),(1352,51679194202134),(1353,423381797829787665),(1354,34759975017706602023297038),(1355,1085494518957400233),(1356,59379802398768),(1357,423388396711575574),(1358,3407966),(1359,544998783139414076),(1360,63778922938460),(1361,127007485730951),(1362,118761684885527),(1363,175925820129309),(1364,14496768145),(1365,423371354281492506),(1366,51680737902614),(1367,10551960978765352484889),(1368,8929206034601757237383),(1369,13893189767),(1371,1802273),(1372,1802329),(1373,1950088878576943126),(1374,69521204589670402503540930),(1376,75264635363109006095343816),(1377,16711909591),(1378,1040451375120113868),(1379,15906570445),(1380,1094477526137757862),(1381,1026939475719635101),(1382,13208413754460270772294),(1384,7969822186296669536289),(1385,70126220951341723301773506),(1386,1040455772629491847),(1387,1121530463808970968),(1388,1080992019110232231),(1389,828762948696744071),(1390,118211594469399),(1391,29058629664),(1392,175925820301344),(1393,1558296054712582203),(1394,842273746773524627),(1395,75264118741673954950840514),(1396,14905419600110645796898),(1397,69521167687175055829696706),(1398,1310809),(1399,7158178974346951868550),(1400,1040450275608510671),(1401,136905372827879),(1402,1288072926284955665),(1403,14497259677),(1404,119860660633798),(1405,119861331779735),(1406,16175136972),(1407,4464639043075850993704),(1408,1012721393541574235948188811274),(1409,1842027227269890082),(1410,13892698187),(1411,8929061901822569136274),(1412,819754099772031030),(1413,19260735520),(1414,9187573055923462799573),(1415,16617114724944771795730637837180223498),(1416,14765236369),(1417,175933739204640),(1418,21475319840),(1419,9187564032778806100141),(1420,8929264583050610270409),(1421,175929444229161),(1422,13758603409),(1423,34156102430733446083469341),(1424,1085497260689260576),(1425,931024609816913641791572860950),(1426,16617195862012035674647215093927985158),(1427,70126220951343373106135234),(1428,522479686363365468),(1429,27649335328),(1430,29058400285),(1431,481936843282702365),(1432,69521278372141448312742088),(1433,63777848688669),(1434,75264561580636860640370904),(1435,7158129430352400441490),(1436,108203104088588605979287631),(1437,51681006321696),(1438,2271889873848535090615370251567138),(1439,1288077323928805393),(1440,6308716576),(1443,27808651550416138681237526),(1444,1121529364297220297),(1445,6530692400876118867997),(1446,330794342172799683370721218246018749218966),(1447,127558852821031),(1448,14020070494803673833564),(1449,8929206035155875692742),(1450,1085494518957662409),(1451,896376796195283413657660768326),(1452,1666456668710273139),(1453,100066027610166),(1454,132506990485703),(1455,103375480398456633684475911),(1456,7564079388915934544008),(1457,1288112512864354330),(1458,1630361895557636173),(1460,127008761258150),(1461,1040450275608019079),(1462,126457662455903),(1463,27649245216),(1464,175925820260384),(1466,1612416766616059942),(1467,247605539200129040543652315146),(1468,522480785271013458),(1469,1044962122311327951),(1470,1769565),(1471,1666398390298886226),(1473,616567288431679170618536394952),(1474,1035947225669820618),(1475,1040451924875927757),(1476,100067437764751),(1477,13208386729564038815814),(1478,1044962120163614886),(1479,1121515068766748853),(1480,8929206035155875651785),(1481,118210788769875),(1482,15089945614031377539106),(1483,1612398074985767010),(1484,13893156879),(1485,8855486620551492485288),(1486,1094493471136735379),(1487,16175136971),(1489,10551947485560669921312),(1490,981902930159960265),(1491,119861197529289),(1492,12765570287955625001019),(1493,51680335159311),(1494,113812742193227),(1495,1040445325188653191),(1496,1338782651207984607975840436797446),(1497,9187564043226314367183),(1498,1693485964733653108),(1500,1612345298024734790),(1501,1040455772629557383),(1502,1044962121035997319),(1503,1089990971155439762),(1505,1040449725315375251),(1507,1085463729074946190),(1508,1121530463137489065),(1509,113812943519879),(1510,12618090910408166268950),(1511,9187568539678377894089),(1512,932356186829086859),(1513,981904030141407378),(1514,8966090515553747280019),(1515,8486322025257252274310),(1516,837765749099577482),(1517,1044962122311000233),(1518,62567150450249943745183770),(1519,1026927378205712529),(1520,8117409665079062012051),(1521,7342524800849396482188),(1522,1049465169229701254),(1523,1040428282691272873),(1524,1288079523354746894),(1525,118211392708743),(1527,7969961822627082592394),(1529,15369617503),(1530,1067478468093370536),(1531,873796744135131270),(1532,1711431637256339501),(1533,599232500292500697545736077446),(1535,1040432681274695830),(1536,7158124910807975280774),(1537,968387731553378443),(1538,8523413684433464967302),(1540,1040455773166624934),(1541,69823804979453883109982342),(1542,599232499111764944048062873743),(1543,968382784086392978),(1544,13651113095330943262802),(1546,423364756406353958),(1547,1396179110363324454),(1548,125908511481958),(1549,977399330801049742),(1550,29922832695026112912244742),(1551,127008760782983),(1552,13356375032561155268650),(1553,132505044328590),(1554,1121528813870399654),(1556,1121517817747382456),(1557,1035947225669755014),(1558,837748703112060986),(1559,113259361722383),(1560,13825851438),(1562,43433863675926),(1563,1540279456911474743),(1564,927843788289327131),(1565,1080966175620202523),(1566,51681006338090),(1567,163425616307353245215308726278),(1568,1089970077414260850),(1569,981864992377716831),(1570,8412526042313250930856),(1571,56826413423925238221193362),(1572,132502963724459),(1573,8523413693231168536710),(1574,101716571013289),(1575,127008760193063),(1576,995415378779332754),(1577,65894427117316265315844242),(1578,131956025983071),(1579,111834788989416825252872242),(1580,1026938926232256672),(1581,73450730012249808406995078),(1582,968374537145409671),(1583,1089984367642452046),(1584,5801338663746843256998559864307744),(1585,56826413423925238221193367),(1586,8486321992267675230262),(1587,842269348727054478),(1588,851283146326794409),(1589,121510666248348),(1590,119860257620124),(1591,125907906986097),(1592,8707908137971828523062),(1593,7969961829223346929810),(1594,175924612169745),(1595,1040455770549117063),(1596,8523269561548874842287),(1597,75264561576132708304052391),(1598,111829881547431942942285874),(1599,1769505),(1600,6789226075725338370219),(1601,102266997956777),(1602,13577348635934797389872),(1603,13577348635934797389871),(1604,1121528814205984944),(1605,136905372336297),(1606,132506721837225),(1607,8892294512816187367510),(1608,13577452218725958025232),(1609,4908912642396202648349303235002568),(1610,1117024664621359272),(1611,131957033476281),(1612,1121523315976298665),(1613,65894353330339971014918343),(1614,616563661211448923318633750722),(1615,569519219266552934985998286982),(1616,34760011924705551143452694),(1617,9150422813659485626426),(1618,9150548930945954291766),(1619,118761685573767),(1620,9150670554526656102568),(1621,1103483076057931942),(1622,6752183951195412414550),(1623,70428415467721786926940354),(1624,96768768655499),(1625,1026932878246936729),(1626,128104850071694),(1627,8597218683924583137414),(1628,981898531710288010),(1629,14698152093),(1630,8412710699792571015321),(1631,927841582420713487),(1632,9187568546825404866761),(1633,14496825437),(1634,132506721837201),(1635,13208386729564038815782),(1636,128106460790951),(1637,1067455378080784550),(1639,9150670554525783654568),(1640,13208337187767973437478),(1641,69521204589668203077222534),(1642,1085469776590266534),(1643,101167351849095),(1644,75264635363083714307678375),(1646,13892935819),(1647,75264635363083714307678358),(1648,1026940025676824736),(1649,113811198763143),(1650,1121523862846480534),(1652,1117019159009247337),(1653,4624869764775942602002249773301894),(1654,1116991675178483832),(1655,1089988765688963158),(1656,13355924648408021327914),(1657,981870491076845706),(1658,63777781989405),(1659,14698610891),(1661,968375087236792473),(1662,132505916743856),(1663,13651113095330339184727),(1664,8412710712440646025373),(1665,136355684065397),(1666,9150675030637351862389),(1667,1089984369185931377),(1668,4665494015986755447363744308576390),(1669,124806650757288),(1670,74962256293718160435437736),(1671,8412557571359201657000),(1672,1026919682631073959),(1673,1090003059340124272),(1674,1089990967061004381),(1675,247606446115881703097323814922),(1676,66497856824778177679360139),(1677,1116992770998689846),(1678,12618090910408166268953),(1679,108203325485551235583762502),(1680,5050926655077383331691285249196232),(1682,932356185419800747),(1683,1693419988130340967),(1684,1085463728873414798),(1685,896317493198766215),(1686,68915671629080378624770198),(1687,68915671629080378624761991),(1688,842269899086995622),(1689,842273747109200022),(1690,123314603015258981706301506),(1691,824254950485901447),(1692,132504909906093),(1693,113260167282749),(1694,6936818046012461760659),(1695,1085495065290563751),(1696,968375087236792467),(1697,1040432681274720431),(1698,132506654736553),(1699,66195846802871445708161179),(1700,1121529363692978356),(1701,1396179110363324438),(1702,1121521114201645228),(1703,409871001766641678),(1704,8154447287659701854406),(1707,98967590600810),(1708,1026919682631098536),(1709,927840490828922958),(1710,119857236893723),(1711,86446239585475346231984142),(1712,1974501),(1713,8486484121854260568154),(1714,32342160285471893740584982),(1715,117657945169943),(1716,837769589873303595),(1717,837755298705260571),(1718,963872585039691799),(1719,117659959230487),(1720,810742502202146832),(1721,1035926881885814886),(1722,2028471242602572963435951522136070),(1723,170430141227046),(1724,10551960980966120595481),(1725,1441214007192444960),(1726,21475328025),(1727,16711983320),(1728,72541969418522507976229004),(1729,126454038577185),(1730,1067448230181216398),(1731,6936696433977169379421),(1732,102266058154122),(1733,6863017558368784269427),(1734,108202661326189092844003375),(1735,74962256293718159898493070),(1736,113652604392411076950990896),(1737,136905372278929),(1738,842269899086766219),(1739,1914089222441812010),(1740,932341891634380939),(1741,8523413693231168536719),(1742,1080966725376016411),(1743,14351864157160289263626),(1744,1121530463808970936),(1745,136905573728409),(1746,1396207697397170198),(1747,7708172336237054321208571025776666),(1748,96768768655375),(1749,792729753093464079),(1750,761945),(1751,1825612478804273427330400673480719),(1752,1711455826915188796),(1753,1121521666239250592),(1754,8412706201692783509657),(1755,1049465169229701263),(1756,10884029392041627942946),(1757,96768768688143),(1758,136905372541104),(1759,4243174508307478405146),(1760,1121528813870096557),(1761,508958438899179552),(1762,891425031574052344718489354278),(1763,8892371100401084883138),(1764,932341341542989959),(1765,9187505490931452477597),(1766,1121521664561250461),(1767,14942159963120948363279),(1768,1292559484488859662),(1769,132506990272657),(1770,963849490866233359),(1771,837766299459616934),(1772,6752197464743073595478),(1773,1612380482799722566),(1774,508958438966288416),(1775,1010267275345448851108805279782),(1776,1558308699096408093),(1777,1103503417291497651),(1778,51680200884241),(1779,842269349196734606),(1780,10551960991960700026902),(1781,10551929466763308433433),(1782,824254950418817166),(1783,1080949682677350433),(1784,1080983767806246939),(1785,3948013102772791779342),(1786,62266542601562044521250838),(1787,8043708243427744768027),(1788,423388396711698464),(1789,206716307021912),(1790,1121528813870317752),(1791,981902378725490711),(1792,16617195854582279560451134473835200518),(1793,1932094270068727822),(1794,15571148995),(1795,65288783476248604570755222),(1796,62128715587616),(1797,75263602219316446341030067),(1798,13208332681419566997542),(1800,75264044819568778020069511),(1801,131955220652110),(1802,1080962878159519856),(1803,9187573055923462537397),(1804,1026919682966642856),(1805,108203104088588605979025455),(1806,113648177709826069249294394),(1807,1080966172666880043),(1808,927843781712404495),(1809,981883686357368922),(1810,8855473044873370263623),(1811,708163969013839111175342243872),(1812,34759975017706603835293718),(1813,8892371094903123992752),(1814,113812742217867),(1816,65894058065276871328923670),(1817,708167595791243879978815979542),(1818,1022435325195247754),(1819,9150675063618673557592),(1821,1040450275608486038),(1822,68916741612300294392316048),(1823,8892312542059848843440),(1824,981886983817609243),(1825,111834567619415312622739506),(1826,86446239585475346231984150),(1827,14020210105291201019928),(1828,1040455771018895529),(1829,114856808282388700995469372),(1830,614090803520885369427733495896),(1831,1103500668512428211),(1832,981886983817895994),(1833,6937153602757642903437406078885910),(1834,1288079523153321998),(1835,74962293182680717524852908),(1836,10551960980964375732246),(1837,8412701692593316241553),(1838,8043483029360240492558),(1839,1040432681274704047),(1840,7969961814379671502983),(1841,968376736504135827),(1842,120410416210059),(1843,9150670554528602513606),(1844,203417369329699),(1845,1085463728873414795),(1846,1085468127255675049),(1847,8117553796213210980506),(1848,109412029908202684592807978),(1849,74962330121229054030569564),(1851,14631419999),(1852,14698594399),(1853,113259898847265),(1854,614091407947212423223483097180),(1855,16711983319),(1856,133054732320863),(1857,13825294431),(1859,1089990971021189321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b436088f51645 0x29fc54587350e62 0xdcc1f885470c02 0x146e261891f0792) (w 0x332c1418d890855 0x7740f384711806 0x5b421c83ab1372 0x11e456e830c8857)) (q (w 0xa0c21b8c4303ba 0x8bc2388287013a 0xfc420285bb044e 0x1b0438e872d0856) (w 0x252c3ad8751051a 0x170428d88fd141e 0x190c0c6850f18aa 0x130c4d380a71cee))) (q (q (w 0x1b4c0ba8a3909ae 0x5ac4d18ac3136e 0x101448440a78442 0x14ea110c91f158a) (w 0x134431540a7814e 0x1d9c36088f5061a 0x12fc5a880ed0ed2 0x144c2cd83c50e82)) (q (w 0x182c7418233014e 0x28e46578afc8467 0x29c28f82e317e6 0x1d1c3a88bb48857) (w 0x1d0421584571822 0x182c28f8513144a 0x8cc7418b6d014e 0x2fcc51c851d0752)))) (q (q (q (w 0x8ce053851f05c6 0x26ec525859f09e9 0xea42a98e810466 0xb8c5f98a390a3a) (w 0x266a119c0a70a3e 0x14e426b8a390712 0xb8e6b0851d0a3e 0x358417183ff0975)) (q (w 0x260a215c51d0a3e 0x28e400580150226 0x230473e88bc886f 0x233444483a888e3) (w 0x1b2a268c4d909ae 0x39cc21b44f58aa6 0x29c28f851302da 0xb8c27a84db09b2))) (q (q (w 0xb8e053823309b2 0x11c221bc3c91aa1 0x10dc25d88c51afe 0x147c289842b07fe) (w 0x29c11982e30a3a 0x10ea119ce790c82 0x107c56242e38a0e 0x29c406842b923e)) (q (w 0x8cc3698e771346 0x1b2c51288fc886f 0x269c2a9843718aa 0x39dc4a389b70a26) (w 0x11c611980a71346 0x63425dc35f1445 0x283c3a986431302 0x130c519891f11fa))))) (q (q (q (q (w 0x11c44db8e770a26 0x10dc62a89a71346 0x63611980a70da6 0x65c4d3874314c1) (w 0x2fdc30344f58466 0x300c62184791a12 0x182439d816d09ea 0x88447e858913d2)) (q (w 0x17044d18e7708e2 0x5d421b8c55134e 0x29c2898233136e 0x268c73b818d11f2) (w 0x2e9c0c685430466 0x6361198e771346 0xea403c842513ed 0x12f45248493087e))) (q (q (w 0x1ac4360830d01da 0x29c0f3856f0e4a 0x5d40b586d31cee 0x8cc4d1818d09b2) (w 0x41c19786da886f 0x4c15680430366 0x300c2e88c430bc6 0x29c2a1816d136a)) (q (w 0x23e40ba86d31596 0x268c0c684d91cee 0x10dc238ca610466 0x23f44a385490b4a) (w 0x13bc5f28587134e 0x23e411080a70da6 0x39dc0ba818d09b2 0x10de0b682331346)))) (q (q (q (w 0x10dc27acd210571 0x23e411080a70da6 0x39dc0ba818d09b2 0x11c221bc2331346) (w 0xeac03c828d0d56 0x109421c843f0bc6 0x169447e816b083e 0x1b4c5428be50b0e)) (q (w 0x136447c8221014e 0x268c73b8175031a 0x2532238c16d0466 0x29c0b6846d093a) (w 0x8cc4d1818d09b2 0x79c14b82748a0f 0x5ae1198c5502d6 0x11e425e81070365))) (q (q (w 0x2984478809b1886 0x193c3b486b102d6 0xae403c85c10c12 0x107c238843f18aa) (w 0x1cec21b85070752 0x144c47c822111fa 0x136456585431cee 0x1b4c0ba89a3031a)) (q (w 0x5ae11989a7014e 0x44a0bac1ad18d5 0x2f54513817511f2 0x5b42a1816b1722) (w 0x63426c8e77014e 0xc22053c2331346 0x5ae42388d103ce 0x5b60de81c90b61)))))) (q (q (q (q (q (w 0x2b4059825b00ed 0x5d61b68a2280ef 0x271a0b5c16b1059 0x6360ec81d30666) (w 0x217a0e4c599164d 0x8863e4885d02ea 0x1f444528175114d 0x15fc1098c8a8467)) (q (w 0x2b9a21bc5250b32 0x11b626c8b0d08da 0x11c6249849d0c0d 0xea2283c23d17ad) (w 0x259a287c8c51102 0x1e141fb822f06be 0xa543c587970f1e 0x29c14682870946))) (q (q (w 0x102c70f87228a37 0xa1c251829710be 0x1f2228ec0a7051a 0x240228fc7a9034a) (w 0x89c4a74525814e 0x178c032828d06fa 0x65c5638427083e 0xa344f5453186be)) (q (w 0x1d3c2388cb1057a 0x14ac24984b90aea 0x31ac65a85af0a62 0xd7c6b08a85032e) (w 0x14d63618a688a63 0x392c4594537868e 0x26044c285eb89fe 0x33245f746ab814e)))) (q (q (q (w 0x16145638a368da7 0x12e424986010a56 0x2782300cd6118d6 0xa3440246db86be) (w 0x11c42958ac70bc6 0xdc5fb83d30aea 0x1b4c300819718d6 0x11c60538d61150a)) (q (w 0x1fdc3fe899f0e2d 0x14ac5638a3716d6 0x12f422b84790926 0x11c46b08c6b0a26) (w 0x15d60538b3a88e3 0x3884419897d10b5 0x282300c0a70aea 0xa9c15681b31c22))) (q (q (w 0xa3430084a317b2 0x2b1c2fd85e30c7a 0x1d8c2d2852b157a 0x2a14369847108da) (w 0x65c63586431ac2 0x182436d4471814e 0x15ec25e8bf70c0e 0x329c0de83d308f2)) (q (w 0x31ac2898bd917de 0x20122bdc643032e 0x9140538d5d0a3a 0x11c432181970af6) (w 0x217459787c888e3 0x29c28ec85510a2 0x29c3218e5d0af7 0x15ec238860180f2))))) (q (q (q (q (w 0x2252238c1970c86 0x8bc34288b303da 0x15ee1bd899d0d9e 0x1f3c3e9852f0fb5) (w 0x1b144c2834706ca 0x29c6ae8e450d0e 0x1b6e3428b2a8da7 0x1ea238ec0a71cb9)) (q (w 0x1c4c0d8868f155e 0x89c28d47258f0a 0x1b14367834716e2 0x128a28dc6870d0a) (w 0x146c6af8c2f0a62 0x357432181690a26 0x14c6053819706be 0x14ae11387650a55))) (q (q (w 0x6c463985370926 0x65c1af8d5d0a62 0x1cda298c00d0c86 0x1a1c34289810d9e) (w 0x1e4053835f1abe 0x14c60cb85130a62 0x17ec25f81230c79 0x35843b18abd07a6)) (q (w 0x48c298851c8247 0x34002864318d6 0xde2091c0a708e2 0x147622b86ab0da2) (w 0x146c72280ed097a 0x146e053835f1aba 0x146c0d8851d18e5 0x3574321819706be)))) (q (q (q (w 0x1c443b085ea8a37 0x29c1a386c90d86 0x34289851a868f 0xd1a28dc1970c02) (w 0xd1e22b84930a56 0x113452f81470e49 0x214442e87c910be 0x48c28d883310aa)) (q (w 0x48e053864308e2 0x12fc301874f0645 0x35943fe4471897a 0x3b408887170fee) (w 0x32b43018e608a37 0x2e74250851b097a 0x26041af87368a3b 0x14ae34286cf0d0e))) (q (q (w 0x30c411780db1165 0x39ac0d940db9aba 0x1a0c362898101b6 0x39143698687044e) (w 0x17a423880ed021a 0x174c0cb851d060a 0x4340d940db814e 0xf4c00784bf1396)) (q (w 0x11b43b189ad0b4a 0xf4e6b08a85000a 0x31ac6b08a8501b6 0x144c0cb81230a3a) (w 0x3b41a384bc81b7 0x1c7403c86db1c8a 0x3574321851306be 0x144c0cb851d014e))))))) (q (q (q (q (q (q (w 0x11c206dc12301b6 0x39821a3c0a716c6 0x2af43f686030222 0x2a141a3876307a6) (w 0x190c42c8b9d032e 0x259434787610442 0x1f240a38a830e26 0x36c42a885110ba)) (q (w 0x31ac32185130246 0x68c0ce877a81b7 0x1ebc58f87b28247 0x29c0cc8def0f72) (w 0x36e06d8542868f 0x225c3c582a31531 0x2043c743d39c26 0x11b60538a9b138a))) (q (q (w 0x11c642080f50f69 0x65c28ec0a71681 0x29c2368e308a63 0x17ae0538ba888db) (w 0x11b2300c8ef0e1a 0x2a1453686ef01da 0x150c0cb81af1ac2 0x2b2c637850e8c07)) (q (w 0x235c1af85c88a1f 0x1b3c40388bf11b6 0x1a141c283f71302 0x23bc300875f0d0e) (w 0x1e5c25d87988d07 0x2594347876115ea 0x12f422b85eb0e26 0x295c0aa868301da)))) (q (q (q (w 0xa8c4a244bb87a6 0xfdc36788d70f2e 0x3b4477875f0d0a 0x3b437745eb897a) (w 0x115c2fd86010c72 0x12ec1e98a570bd6 0x65c0d7850f07ae 0x180c29485270a26)) (q (w 0xf4e2a1864301b6 0x1bbc3c280ed1525 0x150c5428197035e 0x12ee053885914da) (w 0x217c2a181af1859 0x36c1e988510976 0x29c49740db8c86 0x118e388846287a7))) (q (q (w 0x1b444b289811b4d 0x37dc29b8b150d9e 0x223426b835f14da 0x29c28988951122) (w 0x1b641468b708977 0x143e0aa852f0e26 0x2bd425182ad0f1d 0x35741af852b0af6)) (q (w 0x1e5a2f5c0a7051a 0x15ec57a84a3055a 0x554287835f0a56 0x1784536828d0bd6) (w 0x29c28984d71ac2 0x2c52287c0db0976 0x17043e9882b12be 0x14ae45788b514da))))) (q (q (q (q (w 0x144c571835f08c5 0x118e289852b07ee 0x1d94095802b0d35 0x3b4422828b015a) (w 0x35e42518797044e 0x23404085371c8a 0x5a43ed86db00f2 0x35741af871d084e)) (q (w 0x23043dc8a3914da 0x136c26b853908c6 0x29c06d864309b2 0xae06d84bb0a1e) (w 0x29b43d781a50f9d 0x4ae44884db09ae 0x29c1fb815512cd 0x118e0ce87d2834b))) (q (q (w 0x696117835f034a 0x69425dc19d0fb5 0x29b454482ad1862 0x136c26b8d610bc2) (w 0x1e7a095c12b0a26 0xd1e1a381a58342 0xd1c53681a10f69 0xac09584db09ae)) (q (w 0xd944b3402b81b6 0x4ae1fb80a70296 0x1f2452f870b06f9 0x216426d8a6d0a3e) (w 0x2a142f083e9051a 0x217442a80db10b2 0x52e321802b10a2 0x1f24110896914bd)))) (q (q (q (w 0x144c0a58d0110ba 0x214442a885901b6 0x146a015c6430056 0x36e00a80110342) (w 0x1fa448187451c99 0x136426d87ad01b6 0x213c26884c301da 0x541cc83ff1306)) (q (w 0xe5c1c4839b0022 0x190c015838f0016 0x23aa015c0a70a26 0x36e0538d7d01ea) (w 0x1ab20a5c61b15ad 0x33ea110c0a703ce 0x35fc15c4347865a 0x13460d785428573))) (q (q (w 0x29fa0d2c19d0349 0x68c3c5450f87ee 0x147e14b83768a37 0x150a295c0a70ed5) (w 0x124c575453789b6 0x15ee4bd87ce8a73 0x15ec1fb897b0fb5 0x1e0a2f5c0a709fa)) (q (w 0x2cda2fdc79503ce 0x18060ae8159037e 0xac615782b10ced 0xf3e1e782010b09) (w 0x180e0ae81590fed 0x2bd2341c23d037d 0x79c42346ab8346 0x127415c46ad91a2)))))) (q (q (q (q (q (w 0x1b2604087848d87 0x2012368c0a70ee1 0x6743eb46d3814e 0x1c4e0538a708e17) (w 0x324a38ecafb0639 0x14e60158abd0a72 0x2c62392cc5f1135 0x36aa396ca6d1a02)) (q (w 0xdf40c9830d051a 0x29c36c868f0d82 0x317408781be8e63 0xaf44f647358646) (w 0x63a3a0c1ff0646 0x29c0c9418f814e 0x12a605384a88327 0x6520c8c0a70321))) (q (q (w 0x29c2804195814e 0x13fe05384fe8a03 0x12b227ec0a709f9 0x29c25744ad814e) (w 0x12ae05384aa895f 0x10d2282c0a70a09 0x29c4e24435814e 0x1d1e05389bc8e87)) (q (w 0x29ea3a7c0a7135d 0x29c5374753814e 0x1dae0538a868ebf 0x241a3b8c0a71559) (w 0x29c40a47e9814e 0x19660538658900b 0x1dca406c0a71539 0x29c4bb4773814e)))) (q (q (q (w 0xd2605383489023 0x128a40ac0a71521 0x29c61e44a3814e 0x20b605389109057) (w 0x2aba418c0a716f1 0x29c55048eb814e 0x23f60538d5e91f7 0x2aaa480c0a7153d)) (q (w 0x29c5204907814e 0x242e0538da69213 0x370a488c0a71435 0x29c1b04913814e) (w 0x24be0538c1486c3 0x2eaa4a1c0a712f9 0x29c3914947814e 0x252e0538a2e8e47))) (q (q (w 0x2a4a4a6c0a712ad 0x29c6fc4957814e 0x25960538e0892bf 0x36fa4b3c0a71bb9) (w 0x29c5064969814e 0x25f60538e3692ef 0x24ca4c4c0a71651 0x29c7294933814e)) (q (w 0x26660538e44931b 0x31824cdc0a71c65 0x29c72c499d814e 0x245605389149343) (w 0x29624d1c0a71be9 0x29c6f249a7814e 0x26be0538a9a9353 0x34da053c0a71bd1))))) (q (q (q (q (w 0x380c1e949b7805e 0xf542108b309377 0x1a3c0c749bd8bc6 0x14e65268538938b) (w 0x24124e7c7070959 0x277e26c8b851ac2 0x30ba38ec71d0c0d 0x7224f0c0790882)) (q (w 0x34aa0e4c7a50712 0x27ae22089e98072 0x1c7416e81c119ae 0xf5400286f493db) (w 0x25cc25746f5993e 0xcc01483ee92e7 0x27f6526853a93ef 0x27f2506c0310411))) (q (q (w 0x36dc1434a0f93be 0x117c2bd4a158506 0x35aa2bdc88b111a 0x371250dc18f11de) (w 0x2040c94a2583ba 0x28be0178ab0945b 0x1cb251fcbdf0fbd 0xbf4199472d8a42)) (q (w 0x1b6e36d893a8667 0x29061938cab0c79 0x9444db85531895 0x292e0ff8bff18f2) (w 0x295e10183cd078d 0x64252cca451bad 0x69e0a281a711d2 0x29862a085e10a85)))) (q (q (q (w 0x2702169c2d31a81 0x44441349c1821e 0x29a625a863e904f 0x1e6a537c36d0fbd) (w 0x5140c84a718546 0x2a0e6e8819294f7 0x2a1e002800d0229 0x2a2624480c30db9)) (q (w 0xf9a548c4771515 0xdf212ecaf304ba 0x2e40c74a938db2 0x65205cc0ef023e) (w 0x1a3c32c4a99827e 0x1d8254ec1951537 0x2a8632a8a9f8a4a 0x1e6a555ccbd0a81))) (q (q (w 0x67451f4aad8346 0x2ab655688851192 0x1c8a557c6c11aed 0x6843de4ab1844e) (w 0xfac0224ab5955a 0x2afe146852a87d7 0x35da562c36d1af5 0x2b763448acf8d7a)) (q (w 0x702573c9350959 0x1102575cdc90136 0xb640de4afb84fe 0x2c36190831d03fa) (w 0x161258fc5c11841 0x3ac06c4b2383fe 0x117c38940eb88f6 0x2cae22f85049653)))))))) (q (q (q (q (q (q (q (w 0x1412597c54911b5 0x243c5c5470d8e1a 0x3c0048cea9663 0x103469282409677) (w 0x35625a0c25119ba 0x10325a1c331065e 0x1c4429747f38fe6 0x2d8e2cc8e04968b)) (q (w 0x14fa5b3c1a11bd5 0x1c3c27f4b6d835e 0x2b4e7028ad28e1f 0x5400b4b738b32) (w 0x1fc0c84b798022 0x216c4a188329703 0x117c27f426584ca 0x2e8603c87429717))) (q (q (w 0x21525d3c45f095d 0x26a24ccc9991436 0x1d2c36841a98352 0x3d40d089709437) (w 0x36e0d080da92e3 0x15b25d4c96f1aed 0x3dc2554bab875e 0x1c1c1e94bb5899a)) (q (w 0x2f060818814976f 0x23a5e2c1a114d5 0x54c0a783b70546 0x12bc0c9892d06fa) (w 0xede07b81a1178a 0x19425f2c707095d 0x6743e74a9f953e 0x17d62fa880c97db)))) (q (q (q (w 0x145428283fd1c01 0xecc1d689850a2e 0xfdc400880d133e 0x15742ab8830875b) (w 0x6dc0dd85bc87fb 0xff41c083ac97e3 0x1cbc5f8845f1002 0x6521d6c3f7101a)) (q (w 0x10cc25743fd811a 0x19625f8c505032a 0x29443b94adf95be 0x2fce49688a694a3) (w 0x2ff6450886b17bd 0xf9a40ec2f91039 0xccc31f4c03991e 0x1ccc3b943338c72))) (q (q (w 0x2a7e2e08a9e980f 0xa0a608c9470619 0x1dca506c287141a 0x14f43694c13921e) (w 0x308606b82e0982b 0x1992613c4eb1551 0xc2418682e7017a 0xa7436c86c106f2)) (q (w 0x30b636986590542 0x3722618c2e70cc9 0x2ff46b74c338402 0x1b043e8878d061a) (w 0x1b4c32c8a7d0546 0x20ec29e85250d9e 0x8ce35b8232987b 0x3044d8804902ad))))) (q (q (q (q (w 0x64c1858815003e 0xda40e386811ade 0x1fe444f837914fa 0xcf441d853d10d2) (w 0xf4c3388c3d0312 0xa7415086590d82 0x174c5fe8232803f 0x55c00f837c82af)) (q (w 0x7e3b086cf0a7a 0x1e340abc2a306f9 0x1494367853d003e 0x8ce1088b3c803f) (w 0x7742f2828d12e1 0x1ade60188aa8d03 0x1adc19786810f61 0x22ac2cc857f0c76))) (q (q (w 0x1ade17e86b68d03 0x1fe65cf8b89087d 0x1adc6fe8b270bca 0x15fc41d886b0d02) (w 0x7c45388ab0b32 0x1ade14686d28d03 0x6b455549718a7a 0x2cf629287509557)) (q (w 0x25c42f285871009 0x7c453868119de 0x229c6458a0c8d03 0xc1c0c94b89803e) (w 0x1d2c2b785f3128e 0x1b442c3868f121e 0x30542a486590ee6 0x14f44b888a50bca)))) (q (q (q (w 0x7c45388a91076 0x1dca4b8c6811146 0x89c4528549151e 0x228c00f88a71712) (w 0x25c435b860b1156 0x154c454853d0d02 0x36843e28dfc8d03 0x2a3e677880492e3)) (q (w 0x17945c4c28d1525 0x386c4c788aa97fb 0x7c41d8587151e 0x1dcc48788211152) (w 0x229432c8bfd0d02 0x190c00f88a70a7a 0xfdc528401f8312 0x64c07f81408313))) (q (q (w 0x2a6c0c846818322 0xdc41b78c449043 0x263e1fb85049077 0x20e44228a5188be) (w 0x107c21c4a8f907a 0x1b3c3a88a8097fb 0x30562248d349807 0xec44e7c9cf07a5)) (q (w 0x93c17589f0987b 0x2e408f820f0036 0x83e0c9812106fa 0x23ea127c35f1541) (w 0x116425449f18c16 0x11041f18a329543 0x367461d43e3887e 0x2b0c26c85389877)))))) (q (q (q (q (q (w 0xa409680409887 0x160c22082150152 0xf042a1863f07de 0x2a9a014c4e90b3e) (w 0x15244184041833a 0x385417c831c825b 0x8560f988c51a1e 0x1f721f7c35715bd)) (q (w 0xdc41f78aa7833a 0x5c44534215842a 0x130c26687210e96 0x237c4be87bb0da2) (w 0x385418e8327064a 0x5c646e88c51a1e 0xc4463d8a1b18ad 0x5c411c8355057a))) (q (q (w 0x190c46e88d70a92 0x8540ff88d103e6 0xeac5c988a682e3 0x8564168b290e26) (w 0x2e4e0ac815d0dcd 0x22d446b85190429 0x4fc46881dd02c6 0x7f40b88b930fba)) (q (w 0x315632181ff11ba 0xa3415281230e9d 0x16411c87dd050e 0x5c45c98c550dce) (w 0x85446b4c5583fa 0x22d4321851911ba 0x85609f88d102ca 0x190c46f8d131665)))) (q (q (q (w 0x1f7419283271bde 0x58c45a8519161a 0x315470a82150dce 0x7cc0ff81dd1102) (w 0x7f40b88b930fba 0x385210ac32102e3 0xbe41418c4d04b2 0x31560d186d29667)) (q (w 0xa0c048828d0f32 0x317e0b8823d0516 0x1e640d186b70505 0xb440b882cd012a) (w 0xb6437388c5042a 0x1d2c7214c6198be 0x154c60f86d111a2 0xb4415e88c5059a))) (q (q (w 0x85462f82d90dce 0x29960b88a6511be 0x318262fcc1f1355 0x29941958e150472) (w 0x385210ac2d1042a 0xc8a532c3250652 0xde20b8c171042a 0x19c4367820f841e)) (q (w 0x149440a80490cf6 0x21fc0d0874307a6 0x1cd210ac8c31016 0x1e44538281047a) (w 0x8540d08743099a 0xc4c18a80ed1102 0x1eec46f821b02e2 0xaea630ca651c2a))))) (q (q (q (q (w 0x8f4658828b0122 0x3b40d0874298d7 0x31be0b880790f76 0x852635c1d118d5) (w 0x1cd410ac8a7099a 0x31846378c6b0516 0xc54076888111be 0x29943dd81710626)) (q (w 0xc9c1958e1498c3 0x1646794c6198c2 0x2ccc4db83551726 0xc544628645059a) (w 0x8e40ea81710626 0x67440a42cd98c2 0x4fc5c987dd062b 0x3b4145831706aa))) (q (q (w 0x255a599c171136e 0x24444b87990346 0x1b9c5998b938136 0x26dc16680ed1a7a) (w 0x37c418a4b3382e2 0x3b4462883b0fba 0x1464480431582e2 0x96470a836f0fba)) (q (w 0xd2c18d81f3062a 0x237445a8b3306ae 0x237c16686430c8a 0x85610a87ba862b) (w 0xc6c5fb81090222 0x220411e88df01da 0x318618a8171059a 0x1b9c08281730429)))) (q (q (q (w 0x237c0768c6103fa 0xc540b882cd047a 0xb4465a8d48842b 0xbc11c831b1a1e) (w 0x5c446289b7006a 0x1ad218ac215059a 0x18242a4883108be 0xc6c0ff8cd911a2)) (q (w 0x5c4440831517ee 0x190c46e8215059a 0x444373431591ae 0xc5445346b5821e) (w 0x336218ac1710d6a 0x68c3a149b785fe 0x8f45c9828a98c3 0x2e4e18a817101da))) (q (q (w 0x225c3cc812312ad 0x26c04883551076 0x3b4462805904fa 0x5c418b8315047a) (w 0xc520b8cb9303e6 0x38520b8c17105ea 0xb340b88259136e 0x2ccc5c981f3042a)) (q (w 0x2f420b8c315047a 0x6743a742158756 0xbd61f18542859b 0x1f6a18ac5410132) (w 0x301c2de43e38a32 0x21d46ff84ac8b7b 0x150c2758ce0936f 0x2ab4296853c9667))))))) (q (q (q (q (q (q (w 0x261438386d308c6 0x2ab6289880d07a6 0x30dc0f283dd08b1 0x2b243e389150ede) (w 0xf4c383819d0f92 0x23d46fd81b503ba 0x8c40ce87e10da2 0x1ac413a8273127a)) (q (w 0x6743f041e58cb2 0x14f40f284ba9593 0xb343ed41e588c6 0x16443218e1e9727) (w 0x6d401182311542 0x9d413984ad0bbe 0x1ac4383855d0b0e 0x19641e987e9122a))) (q (q (w 0x1b4c231853d1592 0x136c26184390756 0x2ab45c984a309da 0x109420784db0986) (w 0x2ccc18a828d00f2 0x150c37b8bdf1cb6 0xc56599843f0daa 0x2a864248ab50b1d)) (q (w 0x2ab645a815510bd 0xd2255dcabb0cb1 0xa5c1384b33858a 0x2e4e1558be684e3) (w 0x25be6a5896f1629 0xe0c1c385b710f5 0x31be04c898a98d7 0x93c328848f0c2d)))) (q (q (q (w 0x93e292876106be 0x4e230bc1091bb1 0x10d2054c13b0152 0x368c08a4139811a) (w 0x87c6584c7389b2 0xc4c16882db1a92 0x3b43a14c79862e 0x382a649c079191f)) (q (w 0x35242d6839f07d2 0x4621f4c2d105b6 0x39b41418ca7854e 0x393c31e4cab85a2) (w 0x4641f48a4b09b2 0x32ac00882d105b6 0xc5c11e8313138e 0x1e8a525c09b18f2))) (q (q (w 0x1d0c63cc1a11b46 0x1e416c831301da 0xb640e0839b0c42 0x7041cd8620995b) (w 0x30d43fb4caf85b2 0x3b4657844318f2 0x32b41c583890626 0x1f9616c81c10fca)) (q (w 0x1f9463cc34f0515 0x222a3f2ccad062e 0x226444a889318fa 0x1d2c2208cad911a) (w 0x154c2c28c350da2 0x2c740d786c6995f 0x37340d246c794da 0xec45d34cb5832e))))) (q (q (q (q (w 0x128c65a8cae974f 0x3b415e864518f2 0x42466b800b062e 0xc4c4e380370222) (w 0x4523f2c2db0fca 0x1512273c4d309ce 0x5244594c79832e 0x5243ed4caf916e)) (q (w 0x52665781470fbe 0x5243ec81471161 0x31e440688150e92 0xaf431e86091bc6) (w 0xb6c168897101da 0x31ca0a4c6450626 0xb640a487c58f8a 0xc4c16d87e5000a))) (q (q (w 0x31cc31e414985a2 0x127c3104971800a 0x52403689711bc6 0x169408c8351103e) (w 0xb4416c82db1a92 0xc5c3f28313138e 0x5264c6888c80db 0x26ac140821f07d1)) (q (w 0xb4416d8d491496 0x8f403683170626 0x207e251849f8fca 0x5fc03784e70a89) (w 0x44002815d14da 0x368c27680e880df 0x16a4112806f034a 0x1512074c197138e)))) (q (q (q (w 0x6946d184ed1bc6 0x3a41f4859f00de 0xb4416c82db1a92 0x65c03689c70fca) (w 0x102c1bd406f8626 0x273436785db01d3 0x1cfa205c68b0d0a 0x102c05388971a76)) (q (w 0x29e0538e128817 0x1a2e44b8ac50f9d 0x2b1411b87cb0d4d 0x9342ad85c10b8e) (w 0x23454180e90892 0x29c34286cf0d16 0x11c076833d0816 0x3a60768c34814f))) (q (q (w 0x29c0748297112d 0x143e28d490b0e 0x1214037806d103e 0x143e2863d0c42) (w 0xb6c16c82d10fca 0x18f43108af70626 0xb4416c82db0f8a 0xd2c3f280050626)) (q (w 0x1be1a5806e814f 0x324a074c5531811 0x139c27a440b80de 0x143e2448594ce) (w 0x4400284850a76 0x32443cc4485938e 0x1214510874300fe 0x16a411285250e7a)))))) (q (q (q (q (q (w 0x3b416c83e9043e 0x35242c3806f0fca 0xb6c25182d10626 0x1b6205806d093e) (w 0x1fc3cd845f0f1d 0x1d0c3838dd5095e 0x127436a422587a6 0x101427383a90c7a)) (q (w 0xeac112806900ca 0x46408a834f06a2 0x167c07486450b0a 0x154c205806d0b42) (w 0x1418b80ed05b2 0x271c05387e50022 0xc4c16d8d4900de 0x1a624f84a305a2))) (q (q (w 0x1e4036ca9b14f5 0xc7415e890680df 0x277443340a781da 0x4561938e1681d3) (w 0xb5430d871d1359 0x13b431f4225864e 0x2d8c44042db865a 0xd4607c84ac8627)) (q (w 0x30aa1f4ccc90bc9 0x7cc6eb440b896a 0xe2c2214485988a 0x15e4220449d8712) (w 0x139e1ce840c893f 0x20522cfcad91736 0x274c2b740a7814e 0x16a603483208b43)))) (q (q (q (w 0xf2423c810f0981 0x18862d28c8c8c37 0xc6a345ccfd0751 0x136c29d45a98b52) (w 0x7e419585a88d4f 0x1c762b18bf483f3 0x387a39fce2d1329 0x1c2e547c5852e)) (q (w 0x1f961ff8bee8b97 0xc52095c5190255 0x358454243158362 0x25c66b08a36903f) (w 0xf524c6c3ff1579 0x381459343d593ba 0x13be6bf84ee935b 0x2cea48dc39f1235))) (q (q (w 0x35c25e41db83b6 0x69e0ce81a6938f 0x1cfa119c5590465 0xe14544473f800a) (w 0x26de25089b6939b 0x2e0a22dc38508b5 0x2d345454a379afe 0x13d66bf84f49497)) (q (w 0x27b229cc3ff0a71 0xdc20549ed93ba 0x246e1d3891a8817 0x292a4e3c0cf138d) (w 0x2342514a4b8792 0x2a0e147823294cf 0x262a542c28d1b51 0x2fe2544cc0b183e))))) (q (q (q (q (w 0x34e451c436386c6 0x3dc3d94abd83ae 0x2b660408d70958b 0x141427e813f1b0d) (w 0x7ce0f984a295ef 0x20f2593c2131a89 0x5f259dc7b301ea 0x2c9c102425f84be)) (q (w 0xade05682b6840b 0x2c9e5ed821f17cd 0x2d36446815510a1 0x6424c7c155131d) (w 0x28247ec8fd1c82 0x1c8a5c1c007001a 0x23444b4b9b82aa 0x2fbe08380d897b7))) (q (q (w 0x2fd61af836d0f91 0xa2a5fcc2ab194d 0x2744ec4aeb95d6 0x302e039817e93b3) (w 0xb2622c6950e4d 0x31ce05880af0356 0x12ba4ebc9d712e1 0x2aaa35fc30f0d7e)) (q (w 0x389444b4c8d9ac2 0x1dd624c87749923 0x83a24cc4990d85 0x161c6ed46c38092) (w 0x329e50f852a9927 0x248e1df89231421 0x150c36a8c271465 0x2c7462c4a3391e2)))) (q (q (q (w 0x31661a381b2963b 0x11e430d873b0839 0x2cd220ecb9d05ba 0x242a3bac5990eea) (w 0x20345cd8761130a 0x692485c1550a4a 0x368a5cdc19712b6 0x2cb432c4b9d865a)) (q (w 0x32be1d88d1e965b 0x37f265ecd5d1c81 0x6743e64ccd89da 0x20e457a878299b3) (w 0x20541e981030ce2 0x33862668c0299b7 0x20c2673c22f0e45 0x68c3c14ceb8a96))) (q (q (w 0x33e60d1878e99df 0x28843cc81a31525 0x33f639985b699f7 0x34265f4858f0f8d) (w 0x22d446b8c7d11a1 0x22c268fc8a711ba 0x22e4459889d195e 0x96e12d82b6913b)) (q (w 0x316a15bc6410055 0x3e461e4c5b800e 0x34862f48b4881f3 0x348e20884190b6d) (w 0x253e1ae894f0081 0x349629286cf1289 0x34ae42e854910b5 0x165a632cc651089))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc21a45978e56 0x1a9635282369a6b 0x2aea69bcc271499 0xed436e4d3983ba) (w 0x119422e8cf1009a 0x14bc21a8d2307b2 0x1bc41fb899f0a92 0xf4c38887730e66)) (q (w 0x350649a882c8dbb 0x1e626a8cd0f0645 0x1e4c5554d538346 0x6840d187790f12) (w 0x1ccc5ab47938246 0x2e5e2c38b9696af 0x2a4a6aac1550a09 0x19d421f4d5f852a))) (q (q (w 0x35961b687d88ceb 0x295a6b5c60b0be5 0x29742d74a578c86 0x18dc6e5853e94bb) (w 0x2c0cb812314ba 0x2be252ec2230ac2 0x16b41e1c39d0786 0x178c2e6840c8b5b)) (q (w 0x1adc6bcc0051566 0xf0c2d783270012 0x297411185610c8a 0x88c32285ad14ae) (w 0x167c2d445ad94ae 0x16aa2cfc00503f2 0x27fa1e1c59f0786 0x227a2cfc5a919ae)))) (q (q (q (w 0x155c45688c719fe 0x87c4de45ab8aba 0x167c0058cb90b5e 0x16b40028a570786) (w 0xcc733489f8c8a 0x295c1e1859f113e 0x1e72019c6450b5a 0x36421e1c78f102e)) (q (w 0x68c3ce87950b12 0x21c41db87b48b3f 0xcb46c18dcd0ffe 0x117c2cf8197085a) (w 0xddc6a9812319f2 0x1cf43a8853d156a 0x1b4c33887070db2 0x28841e986590a4a))) (q (q (w 0x295c32286430016 0xa2411c8a2a876f 0x128c04e81fd1b92 0x167c1bb43b7876e) (w 0x1cf432c86d90da6 0x27aa2cfc5250ea2 0x357a2d6c3b7013a 0x1964251878d0a7a)) (q (w 0x31f43cb48178b5a 0x2a4c67c81a30f2a 0x1d2432c8a1f102e 0x191452b85ad101a) (w 0x205c55a8a92902f 0x190c2d68659143e 0xc7401a831a8b5b 0xede1db85ad057a))))) (q (q (q (q (w 0x10322d6c02f13cd 0x2acc2ef88178842 0xedc0198645000a 0xc8c1118d0e8067) (w 0x23421dbc5610642 0x195c527489f925a 0x1b6444f85250ea2 0x34743df46578cb2)) (q (w 0x279e45588e11172 0xebc20c860d08a9 0x183643a8c8711fe 0xf4c383865713cd) (w 0x106422a46578c8a 0x1eec26484c5190e 0x2fca20cc7b10f56 0x237a22ac419099a))) (q (q (w 0x227c32b8455125a 0x1cf432c86d90146 0x20343a485ab0a4a 0x11560198645085a) (w 0x183232bc1a10f7d 0x1ecc3d587bb0832 0x2ad46c186570342 0x1d242d584550a7a)) (q (w 0x2034383873d0ea2 0xcc05183d30a4a 0x1914321842d0946 0x2f2c40b89708147) (w 0x25c32280051566 0x1da051c0a30066 0x6c45598c8d16c2 0xf404b800b000a)))) (q (q (q (w 0xad203bc0330146 0x2cc18a825b03a6 0x2c04b803d0362 0x2744051803300ee) (w 0x354203bc033012e 0x37245a08ce3074a 0x379c0fe82891bda 0xcc32280a3812e)) (q (w 0x24a4019407780ee 0x1dc196825b93d2 0x11560058cb48833 0x2712306c2af1af1) (w 0x1acc16580c101e2 0xc1468f82e71326 0x1d242d5865915be 0xa5c40588a7101a))) (q (q (w 0x1b4c14b87bb0da6 0xc9c004860d0c86 0x7e4322833d04b6 0x1dc20c84550946) (w 0x190c2a940098066 0x2652b800881e3 0x1c1c6bf84c31a39 0x1ed43218c4107a6)) (q (w 0x7640eb88a1115e 0x1dc0fc86450012 0x191401980a30832 0xce20f8ab28013) (w 0x2b844c9814d1789 0x230c405885f00ef 0x1b6414b87bb10fe 0xf4c32c86d30ce2)))))) (q (q (q (q (q (w 0x1da051c4a30032 0x1eec43f88c31016 0x196436c89670a56 0x5362cc8bbc80ef) (w 0x96e5dd86410aa5 0x38d45b58a4b1475 0x10665dd8203000a 0x39c0c08357194d)) (q (w 0x4f466f831f05aa 0x138c12d84190012 0x1dfc0d981970066 0x2e74003814d192e) (w 0x2acc2118aa30c62 0x15841e68203147a 0x2744017800b177a 0x14ec0198af8827b))) (q (q (w 0x154c12d83cd027a 0xcb456d413d9776 0x1c1968da30bfa 0x80e00385fc829b) (w 0x27ac0178031063d 0x27dc71e40318406 0x80e2a1800b012e 0x2c0028cb90de9)) (q (w 0x18cc29d820304b7 0x4f42b280310c6a 0x2e7c0514031829a 0x18dc0cb8bd90407) (w 0x14ec2a0803913d2 0x4f412d84411566 0x96e0c58005029a 0x27b455b86370405)))) (q (q (q (w 0x13a439d86f51566 0x62c002814d027a 0x96c04e800b0062 0x29b42d180a28407) (w 0x150c29d81970366 0x25c04e82030c72 0x62c0a6800b04b6 0x3dc4d740318062)) (q (w 0x21643da88af0342 0xc60c5814d0062 0x68407b84c31c51 0x1ed46bf88af1192) (w 0x137c4cd40a390b2 0xf4c40a8671197a 0x96e00287588407 0x1dc1468dbd1379))) (q (q (w 0x64005835f16e2 0x196436c83d30ce2 0x128c0a6818b027a 0x35b4101401984b6) (w 0x62c051800b0032 0xc412d84a3029a 0x62c01880a3196a 0x209a00cc14d0016)) (q (w 0x6600c803189b2 0x2400c850d1565 0x54410740778062 0x21643da80f7178a) (w 0x32742aa87ff10e2 0x14ec0cb84c309da 0x19ec0c580770a82 0x196436c83d30ce2))))) (q (q (q (q (w 0x2409e80190016 0x257c45840198062 0x1404d85068063 0x8e4153828280ef) (w 0x136c63f40a383fa 0x6920a6c1a5027b 0x1c3a0a8c123184e 0xaf416c8a01197a)) (q (w 0x2d4099831c8407 0xb7463f86f7084e 0x5418a8105032e 0xf3638581a50246) (w 0x80c06c89c902d1 0x2d422f81290266 0x109c23d8ac908c6 0x1bdc27284ed149a))) (q (q (w 0x14f40cb8c7f02a2 0x5418a8105029a 0x144c09181a50e16 0x69436a83cd156a) (w 0x67437e41298246 0x1ac66e8064829b 0x1960498927080a 0x25c01e83150165)) (q (w 0x1ac659403d8016 0x4404983150162 0x65c094803d029a 0x1ae3858123034a) (w 0x150c36a84270ded 0x4e45af8b24812f 0x17ac29783f702a6 0x1bcc38387110fb6)))) (q (q (q (w 0x1f3c3e087d507a6 0x4a60cb85430986 0x1f4c0a8cbb71799 0x65c2a18e5b0986) (w 0x5a655a87cd0fae 0xa5c099807903c9 0x128c05a80b1081e 0x25c26184ed0dee)) (q (w 0x12842a18e5b1466 0x1f5c0918315032e 0x5a43e787cd034a 0x69403587c70206) (w 0x28d204bc7cf0246 0x8046c7413383a2 0x88c2d84169983e 0x123432741e58afe))) (q (q (w 0x2c0c37286130fd2 0x14943b086cf06ee 0x149439e85db0b22 0x182c4c487da8407) (w 0xa8c36942238fc2 0x130c5be8222879b 0x13fa111c7e10ebe 0xa8c3cb4405930e)) (q (w 0x34446858c248833 0x109e215802a8847 0x2c1a22ac5a51049 0x312c00380371a66) (w 0x33aa1e3c553078e 0x199c53a87190c1e 0xcca272c3f907ee 0x33c440344ff94c6))))))) (q (q (q (q (q (q (w 0x2bea283c1b70376 0x2852286cc090792 0x1d3412745559892 0x26c38a424f972a) (w 0x17ae0d78b1c8b23 0x17f632b8bdf0f39 0x2bfa306c2830945 0x23246e64613845a)) (q (w 0x14542974633910a 0x153438c86e11362 0x220c40783b30762 0x11644004635918e) (w 0x1b862f588a88cf7 0x21c045842f0cf6 0x11141fb88c7101e 0x341c46488850892))) (q (q (w 0x1c4452f87df085a 0x1b82217c8dd07a6 0x1f7c21784350c6a 0x1bcc44288c914be) (w 0x143c1fb83d30e22 0x112422287730e66 0x174c46e842d1a0e 0x18d60d78a70885f)) (q (w 0x19ee4ac8a4d0a81 0x1dcc3a187330389 0x264c1b38ade838b 0x17ac3ef81430cb6) (w 0x64407780f31152 0x23461a8b671526 0x1e6c34788851192 0x203c44188c71abe)))) (q (q (q (w 0x20bc3de81a10cb2 0x1ef40d08ade81df 0x1d0c13581c486cf 0x22a42f58a6e838b) (w 0x178c2df81c501ee 0x259436988dd051a 0x1e6c077889906ce 0x68446c86591abe)) (q (w 0x20bc44288c90f7a 0x1e6c1b68a3e81df 0x2214464833915be 0x149436780ef105e) (w 0x2ad436940ef956a 0x150c18a85e0838b 0x141219cc1b10daa 0x1c440a78815017e))) (q (q (w 0x19c206436787a6 0x6c19f82ce8dc3 0x484185804905d6 0x1b04550875d023e) (w 0x2ad4441868f0cfa 0x47e26688490206 0x2fdc1aa835706f5 0xa1c145828d006a)) (q (w 0x1d0c367813f00f2 0x3bc4428525102a 0x34fc612403581da 0x4fc40a42eb8b32) (w 0x1c3e0768ab50deb 0x36643cd8a2d1131 0x1d36077823d1b2a 0xaf418b830f1091))))) (q (q (q (q (w 0x14aa3acc1dd01da 0xa2c3ac835506ae 0x1d34146874300f2 0xf4c32c86710d82) (w 0x1c3c077823d01da 0x2ad401a470f956a 0x166427840358e1e 0x14ec092840b096a)) (q (w 0x2e7c1d1841f0a82 0x49665c843f081a 0x11040928b1f11b9 0xd4113870f11b2) (w 0x4963b987330c8a 0x178c1568a2d0f35 0x6242df85c111ba 0x2ad407781251132))) (q (q (w 0xd411388d901da 0xf4c3388645116e 0xd60768ab51742 0xa1a092c51d10c1) (w 0x5141b280ef1562 0x15d2387c8610fbe 0x21843878197051a 0x21843ef819700de)) (q (w 0xa241f4844080df 0xd46266835087d3 0xc72387c35f0e45 0x3f45f8474d865a) (w 0x774186475988c2 0x205e178897e9003 0x1102412c1ff15c9 0x2a82417c2891992)))) (q (q (q (w 0x20436d48ff80f2 0x24b614681c49253 0x24524acc4d91929 0x13642f288e10b0e) (w 0x14ec454892d0986 0xd4037854292cf 0xea45368493097a 0x371c2a885e11632)) (q (w 0x22a444288c912ce 0x1cb45374551925a 0x236440689811446 0x22a444288c90a26) (w 0x22624b3c55111ba 0x38ec46c8457133e 0x14fc0378035097a 0x345445b89671152))) (q (q (w 0x261c322806e930f 0x341a037c9670a7e 0x154c56186cb16da 0x259c2a888dd1152) (w 0x10bc44c406f80de 0x23742a988d90d96 0x22a403784d90aa2 0x2ad40928645116e)) (q (w 0x4960ee8d7680df 0x10be1af8ab515bd 0x205456f833f0ee1 0x1b3c17686648aa3) (w 0x1a1414f829b11ea 0x1d4c3a3879b0d12 0x40c03c809911fe 0x2dc4128849105e)))))) (q (q (q (q (q (w 0x2ebc4df85870dc6 0x2ad4463880f0bca 0x23842178861006a 0xa6e077806f07ce) (w 0x2a840818c110da5 0x1a3c0378ab51092 0xa0a14fc6590d82 0xa6c14f81ff078e)) (q (w 0xa6e03784a101de 0x7fc4a98d31076d 0xa240ee8c2c853f 0xa7c4248aa100f2) (w 0xa6c46e86590d1e 0x203c2178861006a 0x1bc0778ab5118e 0x29ba037c92d0aa6))) (q (q (w 0xa6e44288c914da 0x27f207cc0f91131 0x2fa445488b709b6 0x255c04081b30206) (w 0x1e6c55a88851192 0x6b43de429f8fbe 0x2ad44ab829f01ea 0xa7e32c868f0f36)) (q (w 0x15042f0829b1625 0xbb655a88850a86 0x2ad4289829b0e6d 0xa7c1ea8898885f) (w 0xfc417686d509b6 0x1bc50a82270b76 0x1ccc46c85e5060a 0xa342f185bf0ee6)))) (q (q (q (w 0x1d84217853b038a 0xa7e07785250d9e 0x136445483d501f1 0xa7c3de8c0311c2) (w 0x16fc11385bb07e2 0xa342f285e3142a 0x10bc29d84c3038a 0x1dcc36787610e66)) (q (w 0x1bc4698ab50a4a 0x3e607788d9060a 0x1f7c292876102e9 0x14ec5658513053f) (w 0x237446c88851192 0x29b414f42ed81f2 0x236444288c90a26 0x64a14fc0f911ba))) (q (q (w 0x1ef407a88eb0d86 0x18d43cd87df0362 0x1b3c33c868f0546 0x15042928659038a) (w 0x203c17684c3053e 0x237455a88c71106 0x47c47040f981f2 0x17ac0d786331152)) (q (w 0x1ef456f8a7d0fbe 0x2ad444288c9184e 0x1b3c32c80f9060a 0xf343cd411f8a4a) (w 0x333a08fcab5023e 0x169c369828d0aaa 0x47c46e8afd0b46 0xc140378ab501de))))) (q (q (q (q (w 0x300a07cc0f9073a 0x238208fcab50986 0x22144648a3d12ee 0x1be261806f11a6) (w 0xdf453e86350fbd 0x2ad446e85250d9e 0xd431b8d2c853f 0xa3443085e5162e)) (q (w 0x232456f86d306be 0x3e44248ab5110a 0xa7c27180ef0c42 0x47c14f40ef8a82) (w 0x149407788e10a82 0x2384292811e81df 0x13a414d852a81f3 0x22142f0828d01f2))) (q (q (w 0x236207cc0ef156a 0xe743b0829b1446 0x3e446e806f0a4a 0x2182037c0ef0a26) (w 0x14943678ab5162a 0xd43778afc81df 0x1b3c217839d01de 0x1bc29d85250ec2)) (q (w 0x1b3c55a8736806b 0x14ec28985250ec2 0x168c27740ef80de 0x2aac3de8ce111c2) (w 0x22a4077836d0fbe 0x1d8429d842f006a 0x221446485250d9e 0x1f7a01ac06f156a)))) (q (q (q (w 0x150c28981af02ea 0x1d8403788d90a76 0x714151879b0a4a 0x14fa01ac03511ba) (w 0x67c516406f8a42 0x397c16a8bf881df 0x5540ca40f99a86 0x1efc2618976823f)) (q (w 0x25c43dd417589b2 0x135c26c842102ea 0x1edc3da87ad1472 0x65c49d87a8833f) (w 0x19042a086430f66 0x10fc4b88079084a 0x1eb43d78a3909ae 0x136432c868f0f6a))) (q (q (w 0x25dc3dd419f833e 0x1efc3db84c3033e 0x1d7c3df419f89b2 0x1364261819f006a) (w 0xa340cb86d2833f 0x154c3658e2b0a82 0x100c20f84d90bd2 0x28e43d7819f123e)) (q (w 0x1ea20e2c7b50f5a 0x65c14686430aea 0xd420f8e2b0a82 0x67c48f8403038a) (w 0x1ed43d68a390f5e 0xdcc2a38a7e838b 0x1dcc39981c50f76 0xfc41e487b909b2)))))))) (q (q (q (q (q (q (w 0x67e3d7819f123e 0x7163058b3d0c51 0x130c321875f0069 0x1eea14dc4d90f7e) (w 0x2a7c328858713f6 0x190401a429f8c52 0x130c14f860b05db 0x1d843a884d90f7e)) (q (w 0x1ea41af87b90a4a 0x17ac3bc429f8536 0x8bc09586a90f3e 0x1ee40cf87ad0f6a) (w 0x14c42a0412b86be 0x24021b9c29b0f52 0x109c3cf803506ca 0x1ed41b9851314da))) (q (q (w 0x13643df84d70f5a 0xa6e14f829b0f52 0x245214fc60b153d 0x5d43db43738986) (w 0x194a0bac7bb0536 0xb0c501835f0912 0x1d2c31483630be6 0x1b4441887510ec2)) (q (w 0xd42a4860b0a4a 0x1edc20787ab0f42 0x2af472b43638f7e 0x2dc4095828d0946) (w 0x1ecc0158541032e 0x10b432c86d90c82 0xa6c0ba87a906c6 0x1eb451c87b9033e)))) (q (q (q (w 0x4ae26184d90f6a 0x16fc2a483f719f9 0x25c401a87b30ee6 0x1ee43db86430c8a) (w 0x5d414d819f09ae 0xd2095c4d90256 0x1efc30581758c86 0xa6e14a8778833f)) (q (w 0x149c5ae864316a5 0xdb43cf8a6d0a42 0x144c32786530b7e 0x14ec09587ad0f6a) (w 0x67c09585250ec2 0xd8e095853a833f 0x194c1e6c19713c5 0x1b643b0835f162a))) (q (q (w 0x67c3d486590a4a 0x25c45638744833f 0x248c3d1442f8256 0x23e421784d797aa) (w 0xd429d86410056 0x1efc095819f0c16 0x2d22217cac3033f 0x1ed42178539056e)) (q (w 0x2d2215bc19f0256 0x65c596442f89ae 0x29b43cf812b0a86 0xadc29d88f9085e) (w 0x4ac3d687b5033e 0xade4718426833f 0x124c15b8dc716a5 0x27c215bc53b0972))))) (q (q (q (q (w 0x65c5a5442f8b7e 0x135c21785e289af 0x109c01a8b350f7e 0x29b4526879f0f66) (w 0x150c28982b7078a 0x4ac0cf87b50a76 0x68c2ba419f8f5a 0x1043cf42b78546)) (q (w 0x1b3c15b87790bd6 0x1eec3d687b50a4a 0x10be32187a9033e 0x1eec40689811c8d) (w 0x143a26bc513033e 0x1cbc3dc85278a92 0x2e443db87af101a 0x1ecc21780350e5a))) (q (q (w 0xdb43cf852114da 0x4ac3d687b509ae 0x4ae1b1819f0f76 0x67e220807317c5) (w 0xb1460b82690685 0xd8e162882a8687 0x20e21b0c22f06c1 0x22e2217c7830102)) (q (w 0x12bc22f87b3099a 0x3d409544ad895a 0x14c61d58bac89af 0x1ea229cc5ff0979) (w 0xf94733455581ea 0x14c42b945a78b5e 0x16be22f86be8a63 0xe5c2f0c4d91319)))) (q (q (q (w 0x23408f45ff871a 0x135e26b8d66823f 0x130c26c8bcd003d 0x1c540308bd08c67) (w 0x1c5231acbc30792 0x1906731828b047a 0x1aa61d5882d11b5 0x2f4235fc0d50982)) (q (w 0x1afc38a80610d52 0x190c01a864103ba 0x208231ac63511aa 0x18d44cb464180f2) (w 0x1e45eb84411972 0x4fc1e986710322 0x58c066800d000e 0x28cc3ce46358ace))) (q (q (w 0x65c0cc819b0f7e 0x18d40ccc7e1119a 0x2f04425419b82b2 0x23545e1897f1156) (w 0x34c0ac81990336 0x1c52069c13f019a 0x276a0cdcc33124e 0xa1a31acdc90072)) (q (w 0x1aa61ab8ba1157e 0xd5235fc6b7050d 0x27438a80d305b2 0x1afe35486bf0136) (w 0x2a2c1d585af1155 0xa2c5eb844103ba 0x212c06b80cf1742 0xaf432180350d7e)))))) (q (q (q (q (q (w 0x1aa432288b906aa 0x16bc69c8aea8b5f 0xaf435f884b1112 0x16be31a86a906aa) (w 0x34c59b827d0881 0x2f5c2d780391112 0x2cdc35f827d0336 0x66e44485af01a6)) (q (w 0x66c6e485910515 0x167a0cdc5af01a6 0x237c50c8099051a 0x87c5c682830556) (w 0x29fa2c8c8890506 0x1dcc1d587330cda 0x236c46f8549105a 0x9f410c88d50bca))) (q (q (w 0xd42c881dd03ee 0x113a2c8ca190c86 0x184412381a318ea 0x33b446f879d0c1e) (w 0xb5c5fc80990be6 0xd545068bd7057a 0x204c46588871a7a 0x159c0038591119a)) (q (w 0x34c32180350a92 0x1b443a586590db2 0xa3441d444f91b6 0x39540d187e10a56) (w 0x233403c80990f3a 0x196434786451172 0xb4c4cb459f86ae 0x2f5c2208cb919da)))) (q (q (q (w 0x159c227859f142e 0x191400680070b22 0x664081819a889f 0x33b41e4836f1156) (w 0x167c2c88a170882 0x16441a58d431096 0x6622d7c44f11aa 0x40c0cd81a30bfa)) (q (w 0x2fdc06b8a8b1156 0x16bc69e83551096 0x2224466844f11aa 0x66e069800d000e) (w 0x113e16c82d70669 0xbe4676859f142d 0x16440cd844f06aa 0x18d438a40d381a6))) (q (q (w 0x26c6a088d48337 0x12a46d684fc889f 0xfc41e987070e22 0xf24455845f087e) (w 0x77422784410756 0x236c0cd809b0516 0x191432188b9006a 0x43419d40d381a6)) (q (w 0x267c32488308337 0xfdc3b987330b6e 0xed45dc86a0889f 0x16f411a8c3f0d46) (w 0x8d6368872107ee 0x134297851313ad 0x117c22e88ab046a 0x170c2e2844f08ca))))) (q (q (q (q (w 0x149c2db88df0b7e 0x1dcc2de87110e66 0x152445c83f707a6 0x190c01a88db0c8a) (w 0xcf4465888711aa 0x113e069889b04ce 0x1db2232c3f70869 0x236c45c8189089a)) (q (w 0x25404887148b23 0x233455584d68b3f 0x123c09645af9112 0x1174591899f11aa) (w 0x212c32180350aa6 0x54c32d87fb0b5e 0x2bd41d580250fc2 0x1bc433884351caa))) (q (q (w 0x255c1b3844b088e 0x232c443877307a6 0x236c45c83f71026 0x191444d80790346) (w 0x2b245ef8656825b 0x4b43ce8889119a 0x1b7462d8034888f 0x129c45583bd0ace)) (q (w 0x204c4658887133e 0x1bc421a802501da 0xef644d83f70ee6 0xef420b85150ff5) (w 0x54c32d86690dd6 0x10d40c883d9004a 0xf4c3a186f10ce2 0x204c46588870ee6)))) (q (q (q (w 0x226c46d88b907ee 0x1e742cf8447016e 0x4b603c8645025a 0xc6419483251ab1) (w 0x3dc42587bf05b2 0xc6607688cd0206 0x1b943f081990d01 0x237c06c858b01ba)) (q (w 0x17cc2f384570916 0x15b418385870bee 0x221c03c83ab0ae6 0x27438a88131196) (w 0x3d43df80ed0136 0x212c1a9827b0872 0x1b443a587211cc6 0x16fc1f883d30ce2))) (q (w 0x1dcc39985b9082a 0x235401a85490b7a 0x1c5418c88ab1812 0x9fc11c809b013a) (w 0x89c46d86430aa6 0x34c1a7812d01a6 0x2643ce8c61025a 0xccc079025a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,963884132261617799),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,136903090692231),(15,14362787926),(20,136904701501641),(21,1094496220117393614),(22,109412682498185),(24,8486484114704213336096),(25,121509928083591),(26,1982578),(29,8523328107792261324935),(30,8412647630705620295815),(32,21475319837),(41,584376614251204040031361687691),(49,130305953980587),(50,113813211979915),(52,1121499123834839191),(53,113811735674913),(54,32437740740622),(55,120411020066973),(58,995390085313699978),(59,8486434621845811880075),(71,1582191371073917348503010435743750),(75,5755893105589263540252),(81,8892172917275381571719),(83,6789226010846232313882),(84,65288783350142316842197135),(92,10552798666438186573843),(105,9150517408498885935224),(109,32989040033817),(114,4949432886693967323635782427803794),(116,1597518),(117,329429556983314167756427346892381201023123),(119,1288072925815160849),(120,1859771),(124,73451135912689120964960431),(133,7932973744041330139274),(138,9187573055923462529205),(139,117659959230615),(140,1026919683100868776),(143,10551947481162623344662),(145,10470162465),(146,170435510198327),(148,4178562643453152696391740625788956),(149,14429650968),(150,9150512904899258343544),(153,131953543487632),(156,1504245711217672239),(158,14429659169),(160,15089733908563463725062),(164,6937153602761000305435512970862614),(165,9187573055923462799541),(166,702641815480746017),(168,517963990832963606),(171,175929444007953),(173,72846304045476838572155062),(175,8117553796212875042955),(179,119857237680263),(180,9150666051479267565703),(181,93700606493217123155705906),(182,614090803558139176332473483398),(184,1080966727188471920),(185,968376736571383955),(186,1532018),(196,486447589735653418),(197,14362820694),(198,136904567079064),(199,157232310468630),(200,157232310468622),(201,157232310435854),(202,157231907782670),(204,1116995523670302840),(205,74961333749325252397432983),(207,62569475050789542951002254),(210,10470228001),(211,265738768240222222),(212,3154321425),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,66528171851864),(227,14905419600110310195234),(228,75264524642109967430238414),(229,873793445264703622),(230,873797843311214726),(237,8412526041763293757582),(240,2089335797133173826439968242941962),(241,13208413748962376736809),(242,9150666051479267647654),(246,10551947481162623344672),(247,10847144907794660253719),(248,10847144912192706764806),(249,100616656707630),(250,792729753027223687),(252,1121499123834757255),(257,2454451369135417437959333020500002),(258,8892371075109162901638),(259,1035923583082487942),(260,1035927981128999046),(262,7302553858654636807934968194465862),(263,435608955238972847604703758254831216803850),(266,932356185285288007),(272,463901001343385614),(273,1116978477213294620),(274,9187573047676252905653),(276,8929264587446643253417),(281,277330306866150144393750085666),(282,80076315231497168894443141128726043989931039884722186),(283,10994736881380184383498),(287,102266259734699),(288,95669055742090),(289,102266125508746),(290,102266259726474),(295,2434171436923296868801944423374882),(301,932347389729431687),(302,136905372786861),(303,66497783078335928956305556),(306,91282385720947998554710030),(312,1360149213027319846),(322,792729752825872427),(329,13577348635934796931113),(333,684626311486234648),(335,544998784414605372),(344,8892168412026620747834),(347,7583784977),(348,9187577558973267247304),(357,11289668611578937106450),(358,393245),(359,282270278373146871828672757766),(361,968375087236817043),(365,136904768413849),(367,837769598330101906),(368,1089971177462849682),(369,8154447284910385840270),(373,9187564043226314039467),(374,1794162),(375,1085468127255666827),(377,103916131229862),(378,1026942224968188046),(393,136904701403248),(394,8412647649398928646289),(409,9187523502580377649304),(411,136351858475160),(412,8892357578055518199953),(417,777520040665260331767813251119),(419,1121514516997619865),(420,32438948806682),(424,12618117929805699014681),(432,264949393987797704905381503010),(433,63225878470698),(435,50032745381907),(441,14563614824),(458,33853612676369613555564610),(470,517972787127312463),(475,8597025012095827361942),(476,12027664488512367419398),(477,12027736546106405347334),(481,916150590515426508145647042576),(483,73148535446330701119840422),(486,761889),(487,1040455773166362759),(488,963883583378350214),(489,428),(490,1035945575932575944),(497,85769021268059),(499,136905372786864),(500,8892262988718240293006),(501,977373488317800582),(502,128103306305670),(503,1548320),(505,2028466291749516073564784185065478),(510,1288072927291588630),(511,14497276099),(512,12175328519691929477130),(514,1544785255830536218),(516,119860593524939),(517,126458401448087),(518,119860459298954),(524,79172421369905),(526,1094492920844050579),(529,75264524642111064458494120),(531,1094501717876883671),(533,1040453024588947663),(535,927841588460568591),(536,8892253993060165943328),(538,1504245711217672206),(539,9187564043226314096814),(542,113813011087375),(551,9150620991290315456632),(552,940900323176949429703350386746),(553,69521278372141444151459974),(554,136905372663977),(556,2028466291749516060052333485178886),(557,2332724718724998253256490438705158),(561,119857237147681),(562,12322906976431190360078),(563,12470404365078758055954),(564,12470512451469814947858),(566,65894058065304357844549654),(568,125906296438807),(573,1089990970954121427),(574,981902380739747986),(575,1089988771796639890),(576,1089990970819895442),(577,1089990970954113170),(578,68915634731086982579347628),(588,9187559539076595622088),(589,136355885498585),(590,13893132430),(591,1049465720663236750),(593,1425454),(596,1540279456911474758),(597,1540279456911474710),(598,846825948315481241548315213846),(599,1540278906820018198),(605,10469851169),(616,14496800913),(617,9187505488733838868674),(618,8412692696941886718105),(619,10200997911),(623,1121521664561225873),(626,1282431700738410423162823065898940926821285894),(627,119860392173706),(631,1121529363693281496),(634,75264561576132710787383496),(635,9150566962940341387416),(638,1558296054712647754),(639,616564264862611900152912478359),(640,1558296054712582170),(641,63778922659872),(642,1558295504352788506),(643,199017712181283),(644,8412701705241391390923),(645,133055739748507),(646,8523413693780991533227),(647,13355951674954057736271),(653,113259361976353),(654,483360),(655,175929444237359),(657,8412710713539151020189),(658,413),(659,109412029935226482185691215),(661,4026925088),(662,856757874586225719177231654945),(663,12765628834750780792858),(664,108206498447123605403295782),(665,34760565381070958293868591),(666,21139783712),(667,14429716633),(668,9039877491847176020118),(670,14362001441),(677,194620672491619),(678,194621209362531),(679,224308023345251),(680,32439284269078),(681,1982691),(682,837753097467387927),(698,3959816224),(701,104580127140965141401460814),(711,1288077325875019790),(712,74961444389222656613105681),(714,13282160193960348811304),(715,15053083657681976754216),(717,16175128777),(720,13208954221050171506726),(723,74962293196215708481609896),(724,1121499123901980838),(725,1666464917665529957),(726,13892771975),(728,9150666051479267508390),(734,58830449360938),(740,63144820470472317848695823777978089506),(741,8486470650642897944723),(743,16108069036),(744,15906611372),(752,9187514494833246453960),(757,1026938925560864913),(762,63779392602162),(765,8486322008206566809616),(767,1121522765482541251),(768,58639802126322834567553158),(769,7600900817820719300686),(774,96768433111086),(777,299616854535348407794569404456),(779,824242854582894678),(781,8966158069548157690003),(783,136355885498580),(784,136905372328105),(785,136355885252788),(793,103372345032980684209872918),(800,9596829722),(811,136349643374625),(812,432),(813,14351864145614343323654),(814,120410415939723),(815,14499438098204019736582),(816,14647012050793696149510),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,14942159955973048975366),(820,15089733908562725388294),(821,487304290122605574901487157182466651111458),(823,14698127505),(824,3514655),(825,3547451),(826,9150670554527864258702),(827,837768498281513018),(829,1026941124584145049),(830,3547417),(831,1825580289944514897476308764278790),(833,7158178969948368552070),(834,3383583),(837,72846193337987499277435056),(838,1121530462063755417),(839,3547423),(840,14499591230488700059682),(841,277331515939561726010775109666),(842,3187015),(843,963869287847886934),(844,3186983),(845,7932924192900087103622),(846,3186987),(850,14905446625006609326090),(851,14765711513),(853,157235464585233),(854,8855473083357954695207),(856,3547439),(857,3186995),(858,8855405529915917942896),(859,1450016),(860,3383607),(861,3039543),(862,3449143),(864,3547447),(866,3416379),(867,9187505479386580361361),(868,837748700830187535),(869,74962330121229603585056975),(870,1035908187906162790),(872,420),(873,393248),(874,14765203601),(875,118211594076249),(876,3547457),(877,50031738748942),(879,3318099),(880,8043699262072315584653),(882,15052993570294320398402),(883,1080944184179867760),(888,3481935),(889,3514703),(890,10402136086),(891,1026940025743884441),(892,120410415964299),(894,702641815480746012),(896,3383639),(898,3449175),(899,3514711),(901,15369207841),(902,1292583126337929242),(903,3959767066),(904,3514715),(905,50583642456090),(907,80273610948714),(910,130304208887976),(911,1080957378722119729),(912,3449191),(913,32989308600346),(914,1117025762320228430),(918,73148535509389344387907741),(919,3416427),(920,15975668591229441146902),(921,3481963),(922,532372856547274895651708911754),(924,125903880405126),(925,1884387),(927,113812742455435),(928,571983612963129055019895357466),(929,2147663886),(930,1117025214175740104),(931,26390426730510),(932,3416435),(933,3449203),(934,1121496924475826326),(935,3221487645),(937,247725469443735566),(938,114856882069391935814860860),(939,1040449725315760270),(940,856757880895007686586643202067),(942,1288077325875019802),(943,8121114712),(945,1121528813870416093),(946,8154384220769223819403),(949,1288061931168702486),(951,48384350666807),(952,3691397142),(953,424),(954,616567288468577162365918314690),(955,7896138818633998917771),(959,113813212414112),(960,4888632711090554974888707707117711),(969,1179681),(977,684627416971264024),(978,1121528813870399686),(993,122408203798455938494070850),(994,1080966168439021611),(1009,4243215057748501389391),(1010,972895730300936330),(1012,8121122904),(1014,837749804301860922),(1017,119861264605322),(1019,927821796849270862),(1020,8892375592453222572199),(1021,14315123807345938333762),(1022,981864992377716826),(1024,170435509936150),(1026,8121122920),(1028,1040449725516931207),(1030,416),(1032,4464634531228745654297),(1034,2147696662),(1035,8523229028602338467990),(1036,121510733406406),(1038,136904768463029),(1039,16175136989),(1040,2147696654),(1041,116009685147786),(1042,8523238035801190350995),(1043,972895730905047175),(1044,118210788794518),(1045,3959832618),(1046,517972787932479526),(1048,63779392733266),(1053,68915745429563624255717533),(1065,10551929466763845304337),(1082,12618090910408166268998),(1102,7261716725888061932480330596040783),(1103,11806997197535364636704),(1138,544750442739634438176733528204),(1139,196819561537603),(1140,2629919),(1142,170430141227058),(1143,1288079525166710806),(1144,113813010899089),(1145,19260637216),(1146,3449209),(1147,3088705),(1149,7785513052),(1150,10552519497145680920590),(1152,66528171753532),(1153,69823804902845404135481366),(1154,9187505489833484738763),(1155,32989308665882),(1156,62129588420650),(1157,481935743770918971),(1158,1666430276203339874),(1159,3481959),(1160,481918149437308975),(1161,62126366777376),(1162,8121024600),(1163,931039112868096016611281748041),(1164,226507516444776),(1165,9187573055373639868629),(1166,13893189703),(1168,74962256293719262832951494),(1169,118211393167499),(1170,68916594069877852527411339),(1171,13892804747),(1172,409871000759697425),(1173,11142297321521979711530),(1175,26391433527334),(1176,113813010899083),(1177,1734183115005916004366),(1178,13892698183),(1179,13892116495),(1180,100617260548135),(1181,1288079525166710798),(1182,11142315338119512449038),(1183,8043712770668483002454),(1184,21475270688),(1185,463901001410535438),(1186,21475319856),(1187,3288653839),(1188,1711434386102509621),(1189,188022327369750),(1190,32988503130129),(1191,32438411829274),(1192,16174096433),(1193,1044962122311065775),(1194,1121523864993988761),(1195,43432856961041),(1196,1080992018237939880),(1197,16711418009),(1198,963850593868234838),(1199,50031738871840),(1200,4464630029825859649565),(1201,707150362641645626),(1202,7583686688),(1204,517946946456313882),(1205,3481903),(1206,544998782736498720),(1207,517946396431876118),(1208,1117025214578606280),(1209,1292580927314640918),(1210,3247018808627060539418),(1212,391843407506702362),(1213,190221619183645),(1214,1117025764601888856),(1215,1040432131183337622),(1216,3416445),(1217,14430003350),(1218,3416411),(1221,127008023109774),(1223,12765628834200420999227),(1224,113812742463627),(1225,14315123789751940145186),(1226,932353986194964614),(1227,1035945575462789254),(1228,10552519497145680920598),(1229,86446239720610822038487062),(1230,708171223601909577270332014624),(1231,481935743771099215),(1232,1288061930967343126),(1233,7600896313664087523350),(1234,113813211955339),(1235,188030850195478),(1236,3154378769),(1237,1040432130981970062),(1238,8560329705974532849870),(1239,50031738748950),(1240,14942272563556993163270),(1241,15503745190),(1242,132502896615590),(1243,103371201177185291808202822),(1244,13208413754460270542886),(1245,50029926785038),(1246,596756620213925433949422108848),(1247,932347939015483531),(1248,972895731307700371),(1249,1035930179346415643),(1251,118761685672083),(1253,9187564032778806075537),(1254,2028471242300489109506482273075206),(1255,48384350666774),(1257,16174678121),(1258,11585037195888474431514),(1260,118211392954503),(1262,1695939),(1263,9187564042676088807631),(1264,108861315211279),(1266,15906472108),(1271,1121529363693240532),(1272,66528171884636),(1273,2170465435547780508135207559380998),(1274,3088755),(1276,11142315338119445266446),(1279,113810661818503),(1280,1666398390298755122),(1281,2454431560583041301546289728946210),(1282,102266461053066),(1283,11585073225236054728730),(1284,932341891634348167),(1285,13208332681418425950255),(1286,8486322025807343861928),(1287,616566985831280373339390542018),(1288,118211393175753),(1289,270246217567698966),(1290,8597218666330316988586),(1292,96218677321870),(1293,371),(1294,136905372786737),(1296,131951059410991),(1298,891425033308082321392344514600),(1299,118211393167510),(1300,1745107),(1302,1288072926284922897),(1303,1089990971020664967),(1304,118211594215559),(1305,8412647638952427331729),(1307,75264561576132710451806408),(1308,1026940026482163906),(1309,8929206034605582499975),(1310,1121521666105114818),(1312,1121515066753458342),(1313,1049465171377447046),(1314,136351858401432),(1315,1026941675749605570),(1316,1026942225236975816),(1318,1026942225773822146),(1320,104576326629737570555781146),(1321,8486326530506415587462),(1322,16711868576),(1324,74960263838165128617181336),(1325,132506990739505),(1327,1558304301049831453),(1328,132504171708576),(1329,119310837670039),(1330,8855270421928506237040),(1331,11677589519),(1332,9187523502031762817175),(1333,1288077324331466777),(1334,1026942224498704541),(1337,118761685434451),(1338,2028466290842674116885172300431366),(1339,3375133),(1340,136903627784342),(1341,1288061931168702478),(1342,21475098653),(1343,1630365194696540234),(1344,13873392827809613414432),(1345,277330306866150144393750110242),(1346,96218407903247),(1347,117657945956491),(1348,8523413693780991590574),(1349,1040449725517127830),(1350,932353986195153040),(1351,856720401243530424248489656346),(1352,8523382168583599734931),(1353,29058531360),(1354,34759975017706602023297038),(1355,1085494518957400233),(1356,157240564826126),(1357,287),(1358,1745010702),(1359,63779258589244),(1361,127007485730951),(1362,118761684885527),(1363,131951865233441),(1364,14496768145),(1365,125357345972377),(1366,1080983769819512859),(1367,238050106335270),(1369,13893189767),(1371,1802273),(1372,1802329),(1373,30239925518358),(1376,75264635363109006095343816),(1377,16711909591),(1378,981868287690989591),(1379,15906570445),(1380,136349911810081),(1381,1026939475719635101),(1382,13208413754460270772294),(1383,231453036568614),(1384,7969822186296669536289),(1385,8560329705974331457736),(1386,1040455772629491847),(1387,1121530463808970968),(1388,6641602578039987363855),(1390,157785757507622),(1391,491552),(1393,1558296054712582203),(1394,842273746773524627),(1395,12618505269611430862870),(1396,14905419600110645796898),(1397,62569069307998211073687698),(1398,1310809),(1399,7158178974346951868550),(1400,1040450275608510671),(1401,136905372827879),(1403,856711332602670283501880361034),(1404,119860660633798),(1408,1012721393541574235948188811274),(1409,1842027227269890082),(1410,13892698187),(1411,8929061901822569136274),(1412,819754099772031030),(1413,19260735520),(1414,58639802162356030840946826),(1415,16617114724944771795730637837180223498),(1416,14765236369),(1418,21475319840),(1419,9187564032778806100141),(1421,175929444229161),(1424,1085497260689260576),(1425,1040455772025577647),(1427,1040455770481967273),(1428,517964540790104090),(1429,12765664862997775466522),(1430,262173),(1431,1116958686003912803),(1432,15680250435441118732358),(1433,517946396431958042),(1434,75264561580636860640370904),(1435,7158129430352400441490),(1436,108203104088588605979287631),(1437,981884784526180375),(1439,1288077323928805393),(1441,9187505471138766872729),(1442,15827788350986566361114),(1443,27808651550416138681237526),(1446,981897980947316763),(1447,127558852821031),(1448,14020070494803673833564),(1449,8929206035155875692742),(1450,1085494518957662409),(1451,1052357241145241328294950420550),(1452,1666456668710273139),(1453,100066027610166),(1457,136905372786883),(1458,1630361895557636173),(1459,1288077327485755417),(1460,127008761258150),(1463,27649245216),(1464,175925820260384),(1465,75264524642109967228846280),(1466,1612416766616059942),(1467,247605539200129040543652315146),(1468,107212048482320),(1469,1044962122311327951),(1471,1666398390298886226),(1472,1288055334098911249),(1473,113259563843727),(1474,1035947225669820618),(1475,1040451924875927757),(1476,29059588128),(1477,12765664863547799822362),(1478,1044962120163614886),(1479,1121515068766748853),(1481,1085494515534741673),(1482,15089945614031377539106),(1483,1612416773058781282),(1484,13893156879),(1485,16711385121),(1486,136905573720217),(1487,16175136971),(1488,9596829718),(1489,10551947485560669921312),(1490,981902930159960265),(1491,103367400792108542871592982),(1492,176477455179814),(1493,13208337187768711700553),(1496,1338782651207984607975840436797446),(1497,9187564043226314367183),(1498,1540297598853333017),(1499,343),(1501,1040455772629557383),(1503,1089990971155439762),(1504,47832447057946),(1505,1040449725315375251),(1506,157236001456153),(1507,1085463729074946190),(1508,1121530463137489065),(1510,12618090910408166268950),(1511,9187568539678377894089),(1512,932356186829086859),(1513,981904030141407378),(1515,8486322025257252274310),(1516,837765749099577482),(1517,1080977167783157775),(1518,62567150450249943745183770),(1519,1026927378205712529),(1520,8117409665079062012051),(1522,1932092074401251350),(1523,1040428282691272873),(1524,1288079523354746894),(1525,118211392708743),(1526,113260167282721),(1527,64987511238522682488291475),(1530,12483526717),(1532,8892357563211104788655),(1533,599232500292500697545736077446),(1534,121509928083654),(1535,1040432681274695830),(1536,7158124910807975280774),(1538,8523413684433464967302),(1539,363),(1540,1040455773166624934),(1541,66498484090639526938230929),(1542,599232499111764944048062873743),(1543,968382784086392978),(1545,359),(1546,15053052125886106165314),(1547,1396179110363324454),(1548,125908511481958),(1549,977399330801049742),(1550,29922832695026112912244742),(1551,127008760782983),(1552,1089987120515678387),(1553,132505044328590),(1554,1121528813870399654),(1555,13490135185),(1556,1121517817747382456),(1557,1035947225669755014),(1559,113259361722383),(1560,2312442301262406305528384630046738),(1561,1040445325121503367),(1562,43433863675926),(1563,1540279456911474743),(1564,927843788289327131),(1565,131951865233435),(1566,463919145969901590),(1567,163425616307353245215308726278),(1569,75264118800223498885726402),(1570,2957639),(1571,56826413423925238221193362),(1573,8523413693231168536710),(1574,101716571013289),(1575,127008760193063),(1576,995415378779332754),(1577,65894427117316265315844242),(1578,393233),(1579,111834788989416825252872242),(1580,75263565195218960382132368),(1582,968374537145409671),(1583,8523413676186657964167),(1584,1476534286),(1585,56826413423925238221193367),(1586,1035927977571672118),(1587,842269348727054478),(1588,851283146326794409),(1589,24294293571),(1590,119860257620124),(1591,1040449725315539089),(1592,8707908137971828523062),(1593,60150553536432805996773516),(1594,175924612169745),(1595,1040455770549117063),(1596,14765719585),(1597,75264561576132708304052391),(1599,1769505),(1600,6789226075725338370219),(1601,102266997956777),(1602,13577348635934797389872),(1603,13577348635934797389871),(1604,1121528814205984944),(1605,136905372336297),(1607,10133700622),(1608,8855473096552094556231),(1609,1612416770911297606),(1611,131957033476281),(1612,1121523315976298665),(1613,65894353330339971014918343),(1615,569519219266552934985998286982),(1616,34760011924705551143452694),(1617,9150422813659485626426),(1618,9150548930945954291766),(1620,9150670554526656102568),(1621,596756014607177867081553363110),(1622,916148777569752264777151397938),(1623,886401642377635721902182555727),(1624,96768768655499),(1627,8597218683924583137414),(1628,981898531710288010),(1629,14698152093),(1630,119859250954267),(1631,927841582420713487),(1632,9187568546825404866761),(1633,14496825437),(1634,132506721837201),(1635,13208386729564038815782),(1636,128106460790951),(1637,1067455378080784550),(1638,1121528813870055577),(1639,9150670554525783654568),(1640,13208337187767973437478),(1641,69521204589668203077222534),(1642,1085469776590266534),(1644,13087506465),(1645,7600878292671192629274),(1646,13892935819),(1648,15201202550773159034905),(1650,1121523862846480534),(1651,481918149437284378),(1652,1117019159009247337),(1655,100065222246433),(1656,13355924648408021327914),(1657,981870491076845706),(1658,63777781989405),(1659,14698610891),(1660,119856431841313),(1661,1950190589711351855),(1664,8412710712440646025373),(1665,136355684065397),(1666,9150675030637351862389),(1668,86444911419900391755874318),(1670,74962256293718160435437736),(1671,8412557571359201657000),(1672,1026919682631073959),(1673,1090003059340124272),(1675,247606446115881703097323814922),(1676,66497856824778177679360139),(1677,1116992770998689846),(1680,1121528812863561843),(1681,199018786078797),(1682,483376),(1683,1693419988130340967),(1684,1085463728873414798),(1685,1035930176594927674),(1687,68915671629080378624761991),(1690,1932087675817869326),(1691,8412710713538748031121),(1693,113260167282749),(1695,1085495065290563751),(1698,132506654736553),(1699,66195846802871445708161179),(1700,1121529363692978356),(1701,1396179110363324438),(1702,1121521114201645228),(1703,409871001766641678),(1705,131951059927073),(1706,1558295504352788539),(1707,98967590600810),(1708,1026919682631098536),(1709,927840490828922958),(1710,119857236893723),(1712,1974501),(1713,8486484121854260568154),(1714,126454307012669),(1716,837769589873303595),(1717,1666398390298886194),(1718,963872585039691799),(1719,117659959230487),(1720,810742502202146832),(1721,1035926881885814886),(1722,2028471242602572963435951522136070),(1723,170430141227046),(1726,21475328025),(1727,16711983320),(1728,72541969418522507976229004),(1729,126454038577185),(1730,1067448230181216398),(1733,6863017558368784269427),(1734,108202661326189092844003375),(1736,113652604392411076950990896),(1737,136905372278929),(1738,842269899086766219),(1739,1914089222441812010),(1740,932341891634380939),(1741,8523413693231168536719),(1743,14351864157160289263626),(1745,136905573728409),(1746,1396207697397170198),(1751,1825612478804273427330400673480719),(1752,1711455826915188796),(1753,1121521666239250592),(1754,8412706201692783509657),(1756,10884029392041627942946),(1757,96768768688143),(1758,136905372541104),(1760,1121528813870096557),(1762,891425031574052344718489354278),(1764,932341341542989959),(1765,9187505490931452477597),(1766,1121521664561250461),(1767,14942159963120948363279),(1769,132506990272657),(1775,1010267275345448851108805279782),(1776,1558308699096408093),(1779,842269349196734606),(1781,10551929466763308433433),(1783,1080949682677350433),(1784,1080983767806246939),(1785,3948013102772791779342),(1789,206716307021912),(1790,1121528813870317752),(1791,981902378725490711),(1795,65288783476248604570755222),(1798,13208332681419566997542),(1801,131955220652110),(1802,1080962878159519856),(1804,1026919682966642856),(1805,108203104088588605979025455),(1806,113648177709826069249294394),(1809,981883686357368922),(1811,708163969013839111175342243872),(1813,8892371094903123992752),(1814,113812742217867),(1818,1022435325195247754),(1821,1040450275608486038),(1823,8892312542059848843440),(1828,1040455771018895529),(1832,981886983817895994),(1835,74962293182680717524852908),(1837,8412701692593316241553),(1839,1040432681274704047),(1841,968376736504135827),(1842,120410416210059),(1843,9150670554528602513606),(1844,203417369329699),(1846,1085468127255675049),(1847,8117553796213210980506),(1848,109412029908202684592807978),(1853,113259898847265),(1855,16711983319),(1859,1089990971021189321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3840bc807517c1 0x48c0ea815906de 0x126c1814075832e 0x65c72d41318262) (w 0xc1e0d281230e16 0x52e12e814b0845 0x1fa42c9864b0405 0x1b4447a83751b22)) (q (w 0x1fa218cc5250e7a 0x1b941bb8b950c2a 0x112418c85c90a2a 0x25c29286cf0ec2) (w 0x2a9c3e087cb0faa 0x103c72d8463033a 0x14f45648cd90dee 0x65c63f84c309b6))) (q (q (w 0x2e6c0d281230e16 0xab409484a28633 0x103c21285e3062a 0x1b5463f85130dee) (w 0x19ec29b84630a7a 0x1c2c0cb8cd9033a 0x4a60918319034a 0x1e5218cc08d1041)) (q (w 0x6843bc43298346 0x1e436d43778346 0xf6622f8cf4877b 0x20c220acce911ad) (w 0x112e22f84478c16 0xd160aa835f0689 0x122e28b85c711f5 0x123e0a983f90a09)))) (q (q (q (w 0x57a24dc14f0eb1 0x2aea0afc4070a46 0x129e59982c504de 0xd22c5c08d10cd) (w 0xb5401a447588ea 0x164e303803485ab 0x154a2cfc5e90c3d 0x181401a45538bd2)) (q (w 0x171e2fc80348b5f 0x1202170c5e905c1 0x11cc01a44818bd2 0x11ee2f4847a88e7) (w 0x120a23fc5e908fd 0x11e401a44838bd2 0x17262f4864688f3 0xd22f3c6190069))) (q (q (w 0x17a44f742dd85ba 0x17f62f48b528bf3 0x3302302c5e91669 0x17a45e746078bd2) (w 0x18662f48b068c2b 0x303230fc5e9146d 0x17a427746358bd2 0x142e2f4850a89df)) (q (w 0x344a321c5e91a05 0x17a468246478bd2 0x19b62f48c7a8c93 0x1b2a33dc5e912f9) (w 0x17a43aa46818bd2 0x1aa62f48c568d43 0xd235fc5e91d0d 0x17a451746c39236))))) (q (q (q (q (w 0x1b762f48a3a8d97 0x8a2371c5e917f5 0xac01a42298bd2 0x13d62f484f48057) (w 0x3aa372c5e90e49 0x45401a40eb8bd2 0x1bbe2f48d48822b 0x2efa38ac5e91959)) (q (w 0x89401a47258bd2 0x186e30d8034844b 0xd220ec41d0069 0x17a43ba4427884e) (w 0x16ae2f485aa8e6f 0xf1a3aac5e91841 0x17a439643c78bd2 0x3e607c80348e5b))) (q (q (w 0xd2098c5e90261 0x34dc36a40358296 0x43427085388297 0xd1e196868d068e) (w 0x120229cc6bd0da1 0x2d141e945e99452 0x182c315468d8a32 0xaa4152800e8dab)) (q (w 0x1db616287708eb3 0x20e23bac05f1a31 0x7fc1e3479b8312 0x1dcc2a48d96878f) (w 0x1ef644988950f43 0x1ccc0c48d630b71 0x89c2df87c18ee6 0xd7c2f686508fab)))) (q (q (q (w 0x1ccc2dc8d2b1056 0x191429287730ec2 0x1ef411385bf0faa 0x310a2f6c5bf044e) (w 0x280c31547d590fa 0x194428a836b06d2 0x1f5446d860b13e2 0x201c43d85bf0ac6)) (q (w 0x1b4447a88b3119e 0x17b432285250ec2 0x95c4f2840f073a 0x1f8c2618ac68fab) (w 0x279445987d5114a 0x89c3de82570c8a 0x1f562f688cf0b7e 0x279428883a308fd))) (q (q (w 0x17c00682570ba2 0x95c12185c90fbf 0x182c1af86508fd3 0x217429287610b7e) (w 0x310a407c5ed0faa 0x21f42b189e5073a 0x18c3ea87e904ae 0x17b62f6880f11b6)) (q (w 0x1c742ee8a411a19 0x8a41448619096a 0x154c0ff89531646 0x95c11f805b001a) (w 0x9dc3588658896b 0x7fc39a83c68c33 0x1f560708180878f 0xd8e43183631095)))))) (q (q (q (q (q (w 0x20123f4cd3f0afd 0x1fa42c383630c16 0x173c3ef84b505d6 0x154c03182270b92) (w 0x18e12b823f0bda 0xd8e428818910a9 0x12d666585dd0afd 0x3923efc103061d)) (q (w 0x3962cf86a7066e 0x245444d85910f39 0x394639853b0986 0x16742ee871d0c8a) (w 0x30142bf8c4b0b0e 0x154c1138437040a 0x15400680050bda 0x8f41a7834d00b6))) (q (q (w 0x173c4f283a30ba2 0x24ba072c25700c6 0xa342ee8b8d03ba 0x89c0d984a3015e) (w 0x150411e805b00aa 0x174429d83eb0022 0x17b42a980e5152e 0x95c03180050b9e)) (q (w 0x33340938130840b 0x14ec2a08205064a 0x1c742e8834f069a 0x17b42a980e5152e) (w 0x49e12b80630b9e 0x2bc13b857913c1 0x196414686b10bca 0xc6c25181dd125e)))) (q (q (q (w 0x60407182fb008a 0x39454b871d024e 0x17444f285cf073a 0x18c1a6834f047a) (w 0x1402f805500b6 0x17b42a98257044e 0x2bc0d9854080ab 0x312c36b862e80b7)) (q (w 0x31c02d827f025a 0xcdc02283030196 0xd343ea8c77069e 0x4c42a0405b86a6) (w 0x16c031c0df0a76 0x167c1ce86d111ea 0xd3c1e382eb0746 0x177463b81bf0b0e))) (q (q (w 0x1fa42ce871d0732 0x173c2f685530482 0xd342e889e50852 0x15612b80550486) (w 0x217202dc1891171 0x6243e740e586c6 0xde2093c51907c6 0x19543b486d90252)) (q (w 0xbec3ba8bf5024e 0x320c38e82f90ba2 0x5d412b8243047e 0x49e2df822700aa) (w 0x1f4c1b28d5d0e45 0xbec3ba812710aa 0x89c641871d05f2 0x95c12185d1047e))))) (q (q (q (q (w 0x49e02a817505da 0x1c7466782d51901 0x90c2b182ef01f2 0x95c2e78175047e) (w 0x4c61468e56825b 0x62a102c855128a 0x1f0c26180ed097e 0x332438c862f061a)) (q (w 0x12d42a6858703ba 0x151c10285670fd2 0x1d4436087330b72 0x149432c87730d9e) (w 0x21b445688b3107a 0x173c11f82270b7e 0xbb412b89e5081e 0x154093812d02ea))) (q (q (w 0xb563cd8844840b 0xaf40768c530b25 0x130c16a8309061a 0x18ac31786c10c12) (w 0x15dc00682ed0cb2 0x177465881dd1992 0x8fc11385bf0b0e 0xe8c0ba82430b9e)) (q (w 0x49c096825713ca 0x49e3a8820500aa 0xa34072c94501c9 0x1b3c09385e5025b) (w 0x5d417682270b7e 0x149402a82570b9e 0x1b6409880e4824f 0x89c2df81270cb2)))) (q (q (q (w 0xbb412b85cf047e 0x236a093c05502ea 0x16fc093889b00b6 0x16e02a82ed044e) (w 0x49e08a873b0449 0x394098c5250d9d 0x173c02d83e7051a 0x1540ba82ed04ae)) (q (w 0x4b2072c5bf044e 0x82432c8ccb0db2 0x1411385bf01ca 0x188438e81270486) (w 0x173c02d8175047e 0x15602a82ed04ae 0x22cc49f8b310ee5 0x2fa43ec405b8756))) (q (q (w 0x4b64dd87da81cb 0x243c072856d0a92 0x39632c87730d1e 0x188438e87d500ea) (w 0x1e41d584290ba2 0xd341a981bf0132 0x2acc4cb84a100b6 0x9ec2f28587073a)) (q (w 0x19140ba8241087e 0x108421c8cdd0486 0x15412b89e50732 0x31c1b984bc840b) (w 0x2adc07281810196 0x128402d82050332 0x10a41ce85d1132e 0x6fc03c84390756))))))) (q (q (q (q (q (q (w 0x19141a983991566 0x161c121834d02ea 0x108421f827b0bca 0x1544f28cdd0482) (w 0x25fc684405b84ae 0x2fa40c987d101da 0x81655c887481cb 0x1f4430585190c9d)) (q (w 0x1a244c08705040a 0x3960ba80e50d0e 0x816076897f1bfd 0x1a2438280630959) (w 0x39449f82050326 0x66438e87d500ea 0x159c28682eb1a8a 0xd341a7855300b6))) (q (q (w 0x6fc1a9864502ea 0xeac03c809904f6 0x10fc55982430482 0x10842148cdd0872) (w 0x16fc2e889e50732 0x95c2e7805504ae 0x18e2c48cc680b7 0x217442d8e1b1065)) (q (w 0xf4c3838c3681cb 0xfc4478420588be 0x95e261875e847f 0x16f216ac4d91096) (w 0x13b46b742eb844e 0x19144d08832866f 0x19c43e384ed0f4e 0xf4c3838bcd107a)))) (q (q (q (w 0xcdc16a801f0986 0x16fc63842d585aa 0xb34328828d0baa 0x1d843e3858706da) (w 0x346c29287510c52 0xb5626182d51096 0x3bc09f8e6f1071 0x115c3638783167e)) (q (w 0x1c1c5e684ab107a 0x14a43d383d30ce2 0x13a4276801f1ade 0x95c42584d9147a) (w 0xb5426188371082 0xb560ce87c684af 0xb5441b884117bd 0x5de0bb854485ab))) (q (q (w 0xfc53680731b69 0xb5616a8cee86c7 0x1cc37b8177026d 0xb540d087a680e7) (w 0x29ac0a9820e826f 0x1f9c41f80f7099a 0x1e9c4258137106a 0x19c429286790d9e)) (q (w 0x148441e801f07a6 0x2f7c2f58dcd0a82 0x5de41b8841035e 0x1d0c383807915cd) (w 0x7c6b7813707a6 0x4dc28e42d5994a 0xdce32283659066 0xe6629d825702e9))))) (q (q (q (q (w 0xe6453685291749 0x210416a837306ca 0x95c2a142d5906e 0x6bc0ab878286e7) (w 0x4dc29286cf06e6 0x2e942044157908e 0xfc427e845f003e 0x171411a4373907a)) (q (w 0x284469185b71072 0x117400f884518ca 0x140427e815308be 0x20d441f8ae306ce) (w 0xf4c3888843026e 0x211211ac7730e66 0x2a521ccc83907ee 0xe5400f8079098e))) (q (q (w 0xe642168a11087e 0x1c441b982350822 0x20d441f83d31352 0x1e9c3c185d3026e) (w 0x14a4290883d07ae 0x6b429d851314da 0x5dc12b88371082 0x55e12b854302ae)) (q (w 0x2aac6b7872d0a75 0x21040bb8783145a 0x55c12b8137106e 0x5de1e986711072) (w 0x2b2c0d6802905a9 0x95c41b88410a86 0xaa014c17702ae 0x5d41b241578a42)))) (q (q (q (w 0x267c07441778052 0xb5603f8942846b 0x24ba11dc23b1b31 0xa44335436583ce) (w 0x73c11c8a0c86e7 0xc2c0f78308839f 0xe562538a9c83df 0x2f321bac3750685)) (q (w 0x2eaa1ccc45f080a 0x124423d43c787be 0xe842b08ad287af 0xf7e30588108743) (w 0xe821f5c49308f5 0xbf421143a18abe 0xaac1538dfd15ae 0x10165f283d285fb))) (q (q (w 0x7265b981c91a41 0x1f5a204c5191715 0x150c0cb81ad14fa 0x11760a888ae881f) (w 0x296a253c5c10f41 0x231425ac5630ac2 0x5d442c450d852e 0x1a1438088ef179a)) (q (w 0x216422e81748a53 0x14a4367837906be 0x130c34b81a101ee 0x2e746bf8e7f0f6a) (w 0x75c0e988af0aca 0x1524225445d83b2 0x22bc0ba85299182 0x1a5c6b9845d119a)))))) (q (q (q (q (q (w 0x158e0e981d903ae 0x75c34b85291ae5 0x97a294c1d303b2 0x3543eb8513035a) (w 0x11f4065897b0e26 0x2f142c987b508ae 0x14a44c28671057a 0x55440683d3120e)) (q (w 0x1a5c2b1885906be 0x22bc1d385650abe 0x74c0eb845d119a 0x85439c425f83b2) (w 0x25245018c5d0ada 0x14541f884a31122 0x8b42da85b30a2e 0x1c4c282822f131e))) (q (q (w 0x164c22b84791182 0x1c844c28981057a 0x1b4440689070e46 0x21c43ff85650abe) (w 0x66c191421582aa 0x230403181dd1b16 0x1b443908d61118a 0x233410a8907057a)) (q (w 0x7640e9835f1ae6 0x22bc42c815503ae 0x18ba0cdc25f08ba 0x2b341d585fd0986) (w 0xe9c2c488c10a92 0x23d412f845d119a 0x66c0ba86d10e42 0x7640e981d71ae6)))) (q (q (q (w 0x68429b87b48337 0x12d41be8215832e 0x196436c819b118a 0x2d3c13a419b84be) (w 0x8b62b0855f011a 0x360405781b10059 0xb60eb81d3056a 0x35c401680570819)) (q (w 0x9d403c807f087e 0x22442bf857d03ba 0x35843b9896b045a 0x66c4a984a30a1a) (w 0x74c2b083a50abe 0x1b42016c1d703b2 0x2dec34b8841159e 0xb40eb81d903a6))) (q (q (w 0x157c2b0857f03ba 0x136c661852e8337 0xc3423881870362 0x1b4440686bd130a) (w 0x75c56c88af1182 0xe8442081d303b2 0x15fc0ee819b1122 0x66e2af8561005a)) (q (w 0xc34076882908e1 0x13b46bf422d9082 0x1194448418d831a 0x22bc45e8c190336) (w 0x12d410a86d28337 0x26e40cd88c0842b 0x1c843788215118a 0x8b41d586d10ee6))))) (q (q (q (q (w 0x233429c8d771142 0x66e0168841031a 0x35cc2b586430c55 0x117c25783ab0b02) (w 0x75c0e9855f03b2 0x23d40ee88cd0ac2 0x130c568422d8e0a 0x30dc0658ba30f6a)) (q (w 0x11f40688859176a 0x8b42c9817508ae 0xe9c2b2855f0e0a 0x1a5c08188cd115e) (w 0xaf40e981d903ae 0x1a3c360830b0da2 0x75c34b86590206 0x6340ec81d3066a))) (q (q (w 0x8b60cd802d1082 0x1b3c23884db081d 0x97e016822d0a4a 0xad64a289471539) (w 0x97c0ba885902aa 0x1494367819b115e 0x349c2bf88bc84bf 0x15842af825f0c92)) (q (w 0x7740eb81d903a6 0x233436888f50336 0x8b410a88c5031a 0x147442c402d805a) (w 0x2adc0c6c02d0c8a 0x636385818c8337 0xb40c685210335 0x63608886dc805b)))) (q (q (q (w 0x1ba0cdc29905a9 0x3b454c406f835e 0x191424141d380f2 0x24d425741d782ea) (w 0x248c492843883b3 0x31fc3a14215805a 0x8b603c84b301da 0x10ea12fc28d0e8d)) (q (w 0x554386422d845a 0x1e3c3c2899b0533 0xa6614c88ee85ab 0x6fc04f825f0505) (w 0x110403c805d1046 0x3441c680ed06ee 0x8b408684b3104e 0x8b65d0844080bb))) (q (q (w 0x34407687a30342 0x43608684b3104e 0x1760868e2d00b9 0x8b2086ccbd1029) (w 0xb8c29d422d81da 0x13443378bd284bf 0xa0e06881a506ee 0x4240a68bdf002d)) (q (w 0xe3411681a30506 0x426016805d01a2 0x8b60cb8cbb00d5 0xa0e02b806102f5) (w 0x8b45e98c5118f1 0x11f41cf8776845b 0xb8e08480d100ba 0x22cc42a89d50fa5)))))))) (q (q (q (q (q (q (q (w 0x1a1c36289850a0a 0xb5219ac999197a 0x6040d58357129a 0xb8c25183350506) (w 0x3b41f8805700c2 0x3144543822d08ae 0x4240eb847d092e 0x266a02bc0d100ba)) (q (w 0x1865e884a31536 0x6ac03386f502f5 0x75c02b810d00c2 0x3b4628847d092e) (w 0x1740848a87045a 0x10f43a1405781a2 0x15c203822d01da 0x15e02e80d10212))) (q (q (w 0xeac02ec4570809 0x34407681d70316 0x46a02bc057096e 0x18602b80d10b5a) (w 0xbc04c8c61002d 0x110406880ed00f2 0x10ea084c061096e 0x27a08dc25f0fe6)) (q (w 0x46c01781131552 0x12cc02b80d10212 0x1cfa017c061096e 0x2644030802f096e) (w 0xbe03084b7005e 0x1cec2c940578972 0x27e0168aca80c3 0x2552068c02d0bd5)))) (q (q (q (w 0x173466741098b4a 0xb41d4411b8bc6 0x75e01684d48303 0x2482116c02d1471) (w 0xb4560425f805a 0xb560168a3c8507 0x1d8a171c02d0ded 0xb40094335805a)) (q (w 0x3e016800e8027 0x134a1d0c02d0c09 0xb429143a5805a 0x4660168118874f) (w 0x343a1d4c02d1491 0xb4697440f805a 0x14e0168052887b 0x372a22ec02d17bd))) (q (q (w 0xb46e64465805a 0x11e60168d5888e3 0x142223ec02d1209 0xb45264483805a) (w 0x12ce0168d00892f 0x2d0a25ac02d14d9 0xb40ed44b7805a 0x12e6016883a83b7)) (q (w 0xc52269c02d1555 0xb470c4315805a 0x14260168c4289ab 0x1b1a26fc02d09bd) (w 0xb4242450d805a 0x148e0168d10890b 0x283a294c02d1955 0xb45fc4537805a))))) (q (q (q (q (w 0x157e0168a328a73 0x1cda17ac02d05e9 0xb42114561805a 0xce601683388847) (w 0x36ca01ec02d0079 0xb40a54563805a 0x1596016868a8297 0x3e22bbc02d0e59)) (q (w 0xb401a40f9805a 0x57e016815e806b 0xd8a2c0c02d0eb1 0xb40394363805a) (w 0x16460168a4680e7 0x5e2016c02d05f9 0x23a43b540e381c6 0x5e60ce81030082))) (q (q (w 0x754193843d0b51 0x10f66038a7e85fb 0x16761c2838716fd 0x111e1c28387088d) (w 0xbe578802f1c75 0x1bcc1138dbb0869 0xe0c1c083d30b7a 0x294369459f870e)) (q (w 0xe041e986f3086a 0xa3415687870706 0x1bcc09c40a58b3e 0x167e1c1838107a6) (w 0x29643280a50946 0x134c3268d7d0f55 0x1b643a487cb0be2 0x2d1c38487030a32)))) (q (q (q (w 0xe0c1c081031296 0x5d41c2838706fe 0x18ba2d6c64510da 0x161c443859d13ea) (w 0xbc5bd8bb30986 0x154c05285ad10d2 0xcfc476459d82ea 0x1f2a19fcd7d178a)) (q (w 0x1eac1bf817909a6 0x1b6434786c1067e 0x2134081894b0e12 0x136c01741798b3a) (w 0x21b42418438867f 0x1eac0d080f50532 0x21341c28383067e 0x21a401783c90b3a))) (q (q (w 0x29643d80a502f2 0x5e61c283831aa9 0xa661c283810809 0x1b443b9872116ad) (w 0x21dc1c383830702 0x1eaa052c87b014a 0x1364017411d823a 0xf4c3888178867f)) (q (w 0xdfe50d85f682f3 0xe1c1c1843d10f5 0x21b2052c0a510fe 0x5d442682ed02f2) (w 0xe141c3837e82f3 0x2a140c9437f82f2 0x120e36c868f06fa 0x1e1a2cec0790e8d)))))) (q (q (q (q (q (w 0x2cb44d487cb09a2 0xf4c38384a90986 0x2a0a268c381070a 0x1b4c4b2891505d2) (w 0x1364443837f1062 0x1344434802f0986 0x1fbc1c3859f10ca 0x159c0bc8391070a)) (q (w 0x111c52a888685d3 0xe46174819702f2 0x472223c44702f1 0x1c1c30484a9173a) (w 0x221c1e988310532 0xe141c38381088e 0x21a417480a5106a 0x4760bc881b0722))) (q (q (w 0x31aa14cc4970a75 0x18e2174c5df0b7e 0x21fc566888709b2 0x1c84473858705d2) (w 0x20c4368872f0c12 0xe141c38381101a 0xba608e887702f2 0x189c2c38639110d)) (q (w 0x1c8425488e70986 0x20c436887070c12 0xe141c3838107a6 0x21a408e887702f2) (w 0x111c443411d85d2 0x309421e887e85d3 0xe1c1c1887b0aa6 0x20d408e81ff02f2)))) (q (q (q (w 0x269a08ec2e9014a 0xc8c31c80ed09b2 0x15cc47381dd0b0e 0x1c1c15e86090e42) (w 0xf4c1bf88310da2 0xe1c1c0811d10ee 0x20d41748179070a 0x7e423c40a5814a)) (q (w 0xac29d411d85fa 0x7e62588c9a82f3 0xba604381530321 0x222a0c7cb0b031d) (w 0x315217ec7af178a 0x23cc0c8437f8546 0xe0e12c82ba8703 0x1e43fb8c0114cd))) (q (q (w 0x6940688376870b 0xe460d087ac870f 0x225a21ec10f1521 0x1340c8444792ca) (w 0x2ba46cf8dcf04ee 0xc3405e82e71326 0x1af44b5867102d6 0x1dcc1e98adf0da6)) (q (w 0x230c13386ad0da2 0x5ae05288471016 0xaf427d82eb06a9 0x1d2409f85f30be2) (w 0x13843dd42eb901a 0xc346bb80f5003e 0x211c2b785870c72 0x12a636887210d7a))))) (q (q (q (q (w 0x130c3b784d9003d 0x211c2c3856b0c72 0x81610288a689a3 0x229a27dc4c309b2) (w 0xe7c2fe8af91922 0xeac27d82b9073a 0x237c25484d10ada 0x152442384f30c16)) (q (w 0x1b4439088d111ae 0x163448b42b98c12 0x14140248d74873b 0x131453a8d4f09fa) (w 0x12a6052845f0992 0x6d40dd8e0d1005 0x13ee0528b0e89a3 0x13f6440845d1aa5))) (q (q (w 0x10632c86d90081 0x294a2b5c7dd10be 0x1cac2ca456d84ce 0x16360d087ba8ae7) (w 0x16322cac51d10bd 0x19142b5859509fa 0x15ae2a488d689fb 0x237a039c36300e5)) (q (w 0x13ac25a458d88e2 0xfba275c5410a86 0x136c25e459f8342 0xde4474858e8b5b) (w 0x2cc1b180b08b67 0xbd42a040b3862a 0xd7c07b818e85eb 0x542a084b3114e)))) (q (q (q (w 0x5d4556885f0342 0xd8e3dd854309fa 0xd8e1b1801509d5 0x225c07b841d114d) (w 0x22d41af8929031e 0x5d442f8aad09fa 0x6b43dd819709fa 0x63e1b181af0f32)) (q (w 0x217c556835f01b5 0x63c423817501b7 0xd8c0d687bb09fa 0xd8e27e85c9031f) (w 0x1e6426681af0b19 0x1eec45a89a902a2 0x128c00a80ed020a 0x63c27e836302e2))) (q (q (w 0x3641f5817a899b 0x2ed43dd80dd00e6 0x1e640d7847111be 0x13341e989a90e0e) (w 0x22d400a84a108be 0x56416c81710946 0x5ee0c784fd06c6 0x6b4532837102f9)) (q (w 0xcea06ec15901ba 0x5f600a8be108e2 0x5f40d781a90f31 0x7ec2bb80dd0f76) (w 0x1ad47318a5302e6 0x5c4251817b114e 0x54003836305b2 0x128a06ec18f001a))))))) (q (q (q (q (q (q (w 0x5422e417b9352 0x3740d087bb1aa6 0x130c26d820481bb 0x37442384fd116a) (w 0x5f60d68543031e 0x542a184b30a81 0xf7c23288de8353 0x1eec06e8847002a)) (q (w 0x6a4453845f02fa 0x150427e88b5031e 0x20542cf82ea8353 0xbc46882b90a92) (w 0x36c46b8957112e 0x36e42384fd116a 0x36c26184d90cf5 0x65c3dd81af0f32))) (q (q (w 0x211c0be84d70352 0x83a06dc18f01ba 0x1ec36c868f0cfa 0x2945e68a950e12) (w 0x145c1fa8ca0835b 0x110432d83ab0ff6 0x225c46b807900fa 0x2cfc077858f02a6)) (q (w 0x22d4461880b016e 0x131c54d80a509fa 0x6bc3cc81ad0996 0x211c26b81a9032e) (w 0x13f445a818f01ba 0x5f43dd880b1186 0x205206dc0db114e 0x37627e80db1be2)))) (q (q (q (w 0x130c26d8399114d 0x65c6f785190a86 0x37c43ee88b501ba 0x1c4a06ec4fd01b6) (w 0x3b445a851914e6 0x135c08188a709b6 0x13f406d8df10fba 0x149453b40dd81ba)) (q (w 0x1dfa06dc0db0fba 0x41c25e40ef8756 0x5f605289f2820f 0x19820c7c0a50f85) (w 0x29400141a9814a 0x6b605286668007 0x2c02102c0a50cd1 0x2943fd420f814a))) (q (q (w 0xbae052865e8573 0x30fa1b1c0a51361 0x2940f04399814a 0xf7e0528a0283c3) (w 0x373a0a0c0a50281 0x2946cf43eb814a 0x131e052867e87eb 0x36ba167c0a5059d)) (q (w 0x29460a44cb814a 0x23e052808e899b 0x1392101c0a50405 0x2945d844e5814a) (w 0x296052836089d7 0x14221b0c9d90945 0x3403a45098bfe 0x11b619e846c80eb))))) (q (q (q (q (w 0x6441bd834104e5 0x196433886d90d62 0xf0439f434187a6 0x1e140d1817a8aef) (w 0x5ee20389310df2 0x197403c829504e5 0x196435884a3045e 0x1ee22c6c4071262)) (q (w 0x1f6c0c580f709a6 0xd7c4a68295034e 0x2a2c2358214834f 0x253407681a70792) (w 0x16341af843f00f2 0x101c49884a30022 0x1740af41a782f6 0x1dec01380230316))) (q (q (w 0x5140d68c0916d2 0x24f44fc8ae903ba 0x1df4023801100f2 0x196435886f90f22) (w 0x339c16182c9087e 0x69c3cb835f1222 0x154c49884a30df2 0x19140bd840705da)) (q (w 0x64c0768634804f 0x26c1e986710f26 0x1be4176800d00f2 0x9e322865d004e) (w 0x29a202cc0590cb9 0x69202ecce5064e 0x57e0cb81230abe 0x5ee08189730eb9)))) (q (q (q (w 0x32ea0d3cb1510b9 0x15dc24b4215832e 0x11fa161ce650022 0x1cfc29d84b10922) (w 0x101c006851105da 0x288413242c99cca 0x19641f286b1103e 0x399425186451032)) (q (w 0x4424b809300f2 0x197416482c3004e 0x9962dd88ce804f 0xc3a013c059004d) (w 0x12d42a24059858e 0x16dc12683988587 0x2022126c3f719e2 0x9ca164c73b0b5e))) (q (q (w 0x331a041c2950106 0x17bc18543999826 0x2edc25544078c5a 0x124601683e688ff) (w 0x157e4288b670f51 0x2e9a2bbc0f70ef1 0x2154428885b1ada 0x167e1fa86628b1b)) (q (w 0x354c0d0845d0f75 0x62a2d7c881154e 0x217c16289791316 0x6c26345b7955a) (w 0x6e02481210172 0x622024c3d701b1 0x188c18980b98b82 0x127416f87f70b26)))))) (q (q (q (q (q (w 0x1c5c3fe827f03aa 0xbb460285850486 0xe241c681c3044e 0x62a090c1bf0736) (w 0xc3c07681031306 0x1fb416286d10d7a 0x6fc1c4858503ba 0x2c8c12241d58386)) (q (w 0x70c0ea88370487 0x4820eac1bf0712 0xe240e181d50486 0x146411a4121837e) (w 0x9da0eac7fd0dfa 0x110c2c2807903ba 0x1e2211acb230946 0x20c57b87ad0356))) (q (q (w 0x219a041c3f716ce 0x1c444b58083046a 0x117c1e987730ce2 0xe2459184a30716) (w 0xe4449940838386 0x77403c80ed0c2e 0xe3460487571516 0xe2459184a30716)) (q (w 0x26cc0ee8618846b 0x20c4ae82350b16 0xe2459187170946 0x191443740838386) (w 0x117c0ea40838106 0x260a0eac6450ffa 0x7742c5893301da 0x7544ae89b3046a)))) (q (q (q (w 0x94c38b8083029a 0x4840ba822704aa 0x6fc1c48b230946 0x70c59182410386) (w 0x2ca2041c1bf0712 0x1914090414d8a26 0xffc26d811283ab 0x1fdc1d6895d1306)) (q (w 0x161438b827f0882 0x7543fe8389180a 0x6fc090808302ea 0x178c44040838386) (w 0x75607481be8243 0x21f2090c4a70241 0x89c3b987331ce2 0x20c36681d5037e))) (q (q (w 0x5d442741d58ffa 0x1fb211ac1bf02aa 0x89c11a81750e1e 0x19140eac1d50ffa) (w 0x1c5c5028120846b 0x1b3411382ed00b6 0x6fc04181d5046a 0xec469a83d28107)) (q (w 0x317400a80828243 0x205c5ff41bf8e6a 0x8d603c838083ab 0x13aa120c535140d) (w 0xba43a189af0116 0x128a121c3d30ce2 0xed421a42459cbe 0x146411142538116))))) (q (q (q (q (w 0x1ba212ac6251202 0x88c3ee42df85d6 0xbae1e281808447 0xf4c388852f0e2d) (w 0xe6e4e989148627 0xa24145821b09a9 0x2c410e80448437 0x6743e44045815a)) (q (w 0x2c606e86e6815b 0x1e5a00bc1a3002d 0xa0425140dd8346 0x1862f380608503) (w 0x15e51383bf00ad 0xe1a1dac0990945 0x128a09ec13d0722 0x306c26042ad855a))) (q (q (w 0x87c2c14387897e 0x2a9438942138426 0x1bb4200421f902a 0x16c2f143bf8352) (w 0xf5e08189ae878b 0xae615c86950775 0xeee026804f0b79 0x128a200c36315d1)) (q (w 0x8e42514443854e 0x28e05184a28473 0x6e3ae801b0b1d 0x128a26ac28d06f9) (w 0xeb444d416982d2 0xf1a29ac8b911b6 0xf1e1f982050a9e 0x1af438284070955)))) (q (q (q (w 0xeec0c843f391ea 0x5260a88148880f 0x128a255cbc70945 0x6b434f454f8c42) (w 0xcbe1978e068b07 0x1e52114c2291a19 0x73a2c9c84310a6 0xadc42a41cf854e)) (q (w 0x288454942a78f1e 0x20f215bc6590946 0x1f1a2dcc845075a 0x16f60bb883d1bc2) (w 0x130c0c1814d0a89 0x1c1c0cb8875080a 0x9da0a6c45f07a6 0x1f1a2a2c1b7036a))) (q (q (w 0x1d7454745c582ee 0x174610d8bfe8b9f 0x34922eac51d1065 0x36e40f7424f849e) (w 0x179e56e858e8bbb 0x9d2143c2870945 0x12d22f5c2770f8a 0x37ec46545ed8b46)) (q (w 0x17fe0a984588bdf 0x7560ff81d50ba1 0x7522e8cbf515bd 0x20540c880ed00f2) (w 0x8ca302c3d30ce2 0x1d7c315836b099e 0x1fac3d48adf0da6 0x218c30585250ea2))))))))) (q (q (q (q (q (q (q (q (w 0x134c5fa84508467 0x1b644c089410466 0x213c4318659101a 0x8ce28e85d30ace) (w 0x1c1c28984c30a59 0xf4c2a08543130a 0x4f429e8451901a 0x1d02119c233032e)) (q (w 0x296407c44cf81da 0x22c167452d83fe 0x135c3a188150ee2 0x1b4c146852d1066) (w 0x297c4a087c909a6 0x196436c880d130a 0x213c1e9867105d2 0x3446b6452d90ba))) (q (q (w 0x26a447e878509a6 0x14b4251808d186a 0x8cc1e98671109e 0x40c52f85c48a5b) (w 0x122400186fb08d2 0xfdc4c7852f06ce 0x22c25181d5034e 0x1b6c0f680ed00f2)) (q (w 0xba42968155135e 0x1cbc33886d90a0e 0x20341e98659130a 0x55418940038466) (w 0x2c0088015109e 0x1504289859b096a 0xe00181970252 0x196436c8b1510a9)))) (q (q (q (w 0x68426987b283db 0x7b4119c86f08c6 0xd7c12040038006 0xd7c26789ae8483) (w 0x2c14595431382aa 0x133e03c898b0316 0x1502296c7811315 0x2142215c52d0856)) (q (w 0x1d7c431452d962a 0x18662698ca28c2f 0xc4e4af83130945 0x1ec03e82e7059d) (w 0x2b7c3a188150ee2 0x18865fe8af880fb 0x188e001851d10a1 0x189e12d89910fd9))) (q (q (w 0x18be5f58e2d0fd9 0xc7c1098a450565 0x26545468e350592 0x10ac26d8e2b0e7e) (w 0xf2430d86270c5e 0x84e2e48623005e 0x25fc65882dd0381 0x120c1be80ed051a)) (q (w 0x2f620e0c1ff0db2 0x33543bb828d0b3a 0x26d433b83251ada 0x7fc07c8c830b36) (w 0xc7e67087a88593 0x14944d487850672 0x84c0c582c90946 0xc4c2e4862310c6))))) (q (q (q (q (w 0x10e2109c62313ba 0x130c43185910862 0x1e414683808593 0xb240aa898b1c56) (w 0x172401783c9084e 0x130c59042c98c46 0x10e457c853b0842 0x1c041a843258c42)) (q (w 0x43426987a919c2 0x20cc08183250756 0x84c0c5862310c6 0x1f1c28c890a821b) (w 0xf5c1af884502ee 0xb2408682130316 0x213c1de849c821b 0x18a2086c623021a))) (q (q (w 0xa342c38b7111ee 0x84e30585e30bbe 0x23d45b889510c51 0x19443b487670db2) (w 0x182c1af82130b7e 0x14ec28989008427 0x7b2109c2130986 0x134c5f6410d821a)) (q (w 0x1ea2164ce7b10ce 0x134c27b432589a6 0x13da1a8c13d032e 0x1e4c16489dd0672) (w 0xc0868197027a 0xc6430284a28007 0x12c150859e821b 0x1b6c4d7835b06b2)))) (q (q (q (w 0xb1448383490da6 0x232c409884b11be 0x151c114434982aa 0x30d412184a30be6) (w 0x90e086814f060a 0x128c1148b5912fd 0x250412180ed12ca 0x203436c87490c16)) (q (w 0x2144431885f0cb2 0x90e18980030fd6 0x1d4430585d90c55 0x218c42f86d30a4a) (w 0x554120884687af 0x1086001824307ae 0xd7c4b4802904a9 0xf5c0aa83490842))) (q (q (w 0x90e0f680030486 0x8a212ac37f0f09 0x259425143498aa6 0xc42f834907af) (w 0xef42db43498a3a 0x90c001884710be 0x144c58843bd8692 0x40c0bd8b47197a)) (q (w 0xfc41d5818b08be 0x26447884411316 0x2594251837f0f0a 0x90c1a483bd1066) (w 0x1b6c38884ce82f7 0x90c0bd815507a6 0xef61bf88b482f7 0x2644c58dff12dd)))))) (q (q (q (q (q (w 0x259425183bd0f1e 0x5ec42a88b5107a 0x5ee00182430692 0x90e0bd80030b5d) (w 0x63c0d683b310e9 0x126c247854b0e32 0x182c1d6844b0916 0xf4c34787070e22)) (q (w 0x1fac42888630cb2 0x112a0c7c45f10ae 0xd26102871b0a96 0x123c28a84fb0299) (w 0x1964347889b0936 0x39a41e987110e0e 0x14f422f880d0e92 0x151c22543bd827a))) (q (q (w 0x131415c44218452 0x5440ca83db0042 0x196434783fd080a 0xf4c38885050826) (w 0xd22010cb2908be 0x3f4139893d00a2 0xa5c01081850202 0x104c1de84210946)) (q (w 0x1d2428285ab1cd2 0x203459486b10e22 0x117c001865907a6 0x14f4121818f02aa) (w 0x862b3817b027a 0x54667c845d0f65 0x8415cc86f08c6 0x63a010c17b0342)))) (q (q (q (w 0x4f429e81030eda 0x63c3b68854831f 0x90c01081370206 0x5ec09e853d0ace) (w 0xec04986e68043 0x354c06d87bb0166 0x97a0c7c1971102 0x1cc1d580b5007e)) (q (w 0x112c082814d0a8e 0xec18a80930fda 0x218c3c287a90166 0x4f429e8197109e) (w 0x24740a6403f80d6 0xf4c388850507e2 0x55409e853d08be 0x68c0d08021007e))) (q (q (w 0x2c201fc00302f6 0x1eec059803d0126 0x65c4408d53154e 0x1e1422e87a8807b) (w 0x1aec1e14073909e 0xb1409e853d1a96 0xf0416140b5826e 0x27745ee84410986)) (q (w 0xe5425180b50132 0xf404b807302aa 0x117c01f81370206 0x68c29e81970006) (w 0x5ec09e81a1033a 0x68415c8021085a 0xc2ca402182f6 0x1c6c5ca86d2807b))))) (q (q (q (q (w 0xfdc53f89410a9a 0x141c0aa885710ba 0x196436c8567021a 0xfc1898850807f) (w 0x8401e880d0e5e 0x3fc2c1403f83da 0xd9c618877103de 0x25941fb829d0542)) (q (w 0x20cc42e86d306f2 0xba436086d910ae 0x1cbc28386590d1e 0x153428740b5901a) (w 0xfdc1b382050e36 0x2d436d808b034e 0x1a3c36c82e90a0e 0x14b4406872f0cb2))) (q (q (w 0xfc32c86d903da 0xf60108567007a 0x70201fc31310bd 0xf5c427865904b6) (w 0xc010803d007e 0x15642ad85da816b 0x55430283d682f7 0x7b4001803f016a)) (q (w 0x62c61888ec807f 0x2641f8898b06ce 0xa74150878511e2 0x2b7c1bf84a30d82) (w 0x217c4b286590da6 0xc42b87eb1066 0x147401f803d0042 0x37fc637878e816b)))) (q (q (q (w 0x25942a8837f0946 0x2d442a88b5107a 0xf6001803d007e 0x6840d180730251) (w 0x1e72039c03d007f 0x2d6444865708ba 0x68406e845d0f71 0x2a7a06ec1ff1366)) (q (w 0x143c58d87230c26 0x1b640aa851b06be 0x7b6406872f0cb2 0x19c54382f301c5) (w 0x26ac0ea858100be 0x17e0ff828917b2 0x70c07682dd0645 0x366c0488095032a))) (q (q (w 0x3740f6805f00f2 0x4f40cb856703fe 0x16bc05a86590d1e 0x4a40d1807302aa) (w 0x246001803d0042 0x24425182971289 0x1cc32c86d90b5e 0x542048c03d0006)) (q (w 0x4a4048809590de 0xa12048c03d0342 0xd7c4a28723051a 0x1e40aa86590db2) (w 0x128c14b8d2481bb 0x35dc0ee80dd01c7 0x1cc0aa8a9d0b5e 0x1b0429e81370206))))))) (q (q (q (q (q (q (w 0xf4048813d0cb2 0x68409480950006 0x26402f4073807a 0x41449c827480bf) (w 0x1ac43f6829705ba 0x196403c80930946 0x1ea4059805f0076 0x38a01dc84f0f0a)) (q (w 0x63c01d879300be 0x4a409e81970006 0xf40d081a30042 0x264059403b80e6) (w 0x17e42787850f52 0x33e40aa82b51aed 0x1b6429e81370206 0x24609e86590d82))) (q (q (w 0x67c1e086e10089 0x277455184410166 0x17c04888f10132 0x6840d18129032e) (w 0x17e01e80730076 0xdac54e814f0cc9 0x2cc0ef82e700f2 0x1ea43b88d770a3e)) (q (w 0x213c42b87eb0f0a 0x1b0436c810310aa 0x128c14b89450cb2 0x65c32c86d900be) (w 0x4dc0d081a30252 0xec2d7813d0a7a 0xc010803d00e6 0x7c402682768007)))) (q (q (q (w 0xee081896e8043 0x1f1a01ec10307e5 0xb1c265403b8076 0x1ce59184a280bf) (w 0x6f2048c51d10c5 0x2eec0138c09087a 0x75c2aa8902804f 0x2e1c427802f0792)) (q (w 0x6d4138880a81bb 0xc29085d081c7 0x14ec2618a80829f 0x54629287510d9e) (w 0x217a0c7c091029e 0x344617419592ca 0xf4c33881931346 0x128c58a8194833f))) (q (q (w 0x1494367818f0452 0x63e00182ed0aa6 0x75622282930405 0x63c0efc2150251) (w 0x17c428418f8006 0x1dc43a188150fd6 0x134c26b816f0eda 0xc27985d10052)) (q (w 0x4fc1204029831e 0xe2c42788370a22 0xc0a78029071a 0xa600182ed031e) (w 0x1a243d4867d0035 0xf408184d30eb6 0x62c5fa836d0c5a 0x218c06e896d0c16))))) (q (q (q (q (w 0x130c2a984f30fd6 0x166c24b853b04ae 0xa421680e90006 0x135c509401b831e) (w 0xeac0a28974807b 0x100c0c584390076 0x2fd401e82e309b6 0x95c00d82c50986)) (q (w 0xc2cd84970a76 0x63c014842d01d2 0x134c26b896e8077 0x14ec12b801b0076) (w 0xc074859b092e 0x6e0c78029085a 0x217a01dc18f0ba9 0x104431885d053e))) (q (q (w 0x185a01ec22317ea 0x1a040c5884f0c32 0x6c01e85530052 0x62c01d81030aa2) (w 0xa42a9801b0d02 0xc0ef800305da 0x6e3e087bc8007 0xeac4dc89470da5)) (q (w 0x1e43688721070e 0x1f6426987b68053 0xe6413487a08077 0x17942f185870b7e) (w 0x16fc281403d851a 0x170c5b289f08083 0x18ac1b5848707be 0x1cbc4a08adf0ebe)))) (q (q (q (w 0x203441886cf0ea2 0x216c42e8d2b0a4a 0x84a02fc60b0fd6 0xc048805f06be) (w 0x14942c4891880bf 0x1474305885b10be 0x17e001805f0122 0x24625a84b300ad)) (q (w 0x10fc4cb804709cd 0x99c12d8b99011e 0x1bfa047c079085a 0x128a06ec469040a) (w 0x17c176414f84b6 0x63e338819082df 0xb3a0f6c4d3063d 0x35dc476815303d6))) (q (q (w 0x216c42a88330eba 0x2dda0f7c05f0006 0x32140c4829d0542 0x54455681950b82) (w 0x216c42b842d0056 0x1b3c4a0873d10ba 0x21540a988630a4a 0xa8c06887848057)) (q (w 0x54455685c1190a 0x32f40158b4d0122 0x217442d8863109e 0x372015c5250e7a) (w 0x14bc1b385050a2a 0x74388808707ee 0x20541e986710322 0x19d4014885e803b)))))) (q (q (q (q (q (w 0x1e400e8851144e 0xac40a819101da 0x215442e83d30ce2 0xc3f5886310b6) (w 0x7628e84a100be 0x4840c386191879 0x16ea014c84f07ee 0xa8c5bb8785047e)) (q (w 0x3214251829d0542 0x7b455685c1190e 0x32f40a98029169a 0x215442b884f0e7a) (w 0x149436788631282 0x1a3426987c88053 0xae53587a9109e 0x23a02fcc230ce9))) (q (q (w 0x321c64284a30546 0x214402f885f0b82 0x3f408080790056 0x217401488150322) (w 0x1fac431885b10aa 0x19c4292873d0316 0x2034397851d07a6 0x7ba014c003003a)) (q (w 0x740c58b151282 0x1b4436786710d7a 0x76014852507a6 0x25041f58ae90da5) (w 0x72014c5250d9e 0x13c1df401d82de 0x1942015c4350822 0x12a2027c55d0ab6)))) (q (q (q (w 0xec424d8ba70202 0x1c4438386710fc6 0xec40a6408f87a6 0x14f446a88b91136) (w 0x11746c14091827a 0x536427832481bb 0x8ca0a8ccbd0342 0x54600e815102aa)) (q (w 0x4f429e83cd1651 0x54600e81510466 0x21c61e84c908b1 0x141409081850116) (w 0xfdc20b813d0a7a 0x21e406e41218a5e 0x4a400180dd8652 0x68c05a416f803a))) (q (q (w 0x53205ac01d0252 0x7409481a102aa 0xfe408083c6829b 0x1c442688121187a) (w 0x1184368872107a6 0xb22090c13d0a7a 0x17bc1f88121170a 0x144c26187130a02)) (q (w 0x65c3c98b110a86 0x1c4429287510252 0x2d40a6813d07a6 0xc00e815102de) (w 0x7409481a1012a 0x2d666c8306812b 0x7604a81df0039 0xd204ac0dd0169))))) (q (q (q (q (w 0xa841be403588aa 0x48619382d281bb 0x5362b084dd0741 0xc820a8c4dd1a41) (w 0x83c076872b144a 0x1c841e986710e86 0x104644416f8da2 0x2b5c016835f0c12)) (q (w 0x1384089402d84ae 0x2c00a898307fe 0x6ec48488068083 0x11ac1754113836e) (w 0x6160eb84bd097e 0x97a0c4ce3f0871 0x75e1c783970712 0xee204cc09907d1))) (q (q (w 0x40c07f80fb05be 0x9240d686a483bf 0x61c1108943009a 0x14420f6c0fb01fe) (w 0x51443787cd0a42 0xe2c1c6813f02aa 0xeac5cf843882ab 0x39442d8a0b0b0e)) (q (w 0x11dc08340e59a56 0x14ec2d1881e820f 0x88a0f7c9df0a6e 0x70c0b6420f89a6) (w 0x70e0fe84a282db 0x128a04ec09d0945 0xa2425141fd8402 0x84e15584a28403)))) (q (q (q (w 0x128a10ac2670565 0x8f425142298516 0x7fe0ff84a2847b 0x128a11fc27f0945) (w 0x26c251424184fa 0x90e13d84a28137 0x128a0fbc1f70945 0xa9425142498552)) (q (w 0x9c613c84a284b7 0x81a13cc9bf0945 0x1ddc251420784ce 0x9f650c84a284f7) (w 0x128a13fcbd70945 0x2f9c25142859802 0xa2e63384a28513 0x128a14ecb370945))) (q (q (w 0x3174251429f989a 0xa9647884a28543 0x128a154cc690945 0x26ac25142ab9a52) (w 0xad64a984a28567 0x128a15ccd470945 0x379c25142c39b92 0xb3e68684a28593)) (q (w 0x128a169c2670b95 0xbbc25142df9cda 0xbae133843685c7 0x128a177c6010945) (w 0x335425142f38e62 0xc4e66284a2860f 0x128a18fcc990945 0x6fc2514325879e)))))))) (q (q (q (q (q (q (w 0xd2650a84a2837f 0x128a1b3cb0d0945 0x12e425141db83b6 0xe3e4bf84a2870f) (w 0x128a0b8c1710945 0x2834251439598be 0xef65c984a28743 0x128a1dfcc330945)) (q (w 0x14a425143c7890a 0xf3e1338a88879b 0x128a1ebcd950945 0x14e425143db95d6) (w 0x7d60fa84a287bf 0x128a1f4cb270945 0x1dc25143f398ee 0xfe650484a280ef))) (q (q (w 0x128a1fec8250945 0x66425143ff889e 0x34e06984a28333 0x128a07cc0f90945) (w 0x2b5425144038d06 0x73e0e784a28823 0x128a11dc23b0945 0x57c25144138906)) (q (w 0x108624884a282bf 0x128a133c267056d 0x264251421b8436 0x7060e084a28133) (w 0x128a016c02d0945 0x4f429e42b79ba6 0x10ae1468200884f 0x3872218c1dd0451)))) (q (q (q (w 0x155c2f944378c16 0x134c1bb443d8aba 0x185427a8ac2889f 0x125430f445589b2) (w 0x2b2141ca790506 0x2b60cb884f08e2 0x11660cb8465156d 0x179222ec0f50825)) (q (w 0xab404c44618486 0x6cc2f683328133 0x216c6c6885088cb 0x11ae0a8850888d3) (w 0xd6410581b50bb9 0x2b7c3698c1706b6 0x1d2c21e86590d82 0x25120dac2c50da2))) (q (q (w 0x1b6436086730686 0xa5c2ed420b86be 0xd6622c815e8687 0x541c582a5002d) (w 0x5e1ac800b0022 0x109c32c86c111d9 0xda468b42a5858a 0x129c53f805115be)) (q (w 0x34ac42e885f01ba 0x1494367885710b6 0x2342028c80d0e5e 0x147402840dd8ad6) (w 0x2b421b886280a3 0xd6602885250ea2 0x12ea1adc0170039 0x10de0cb887d08e2))))) (q (q (q (q (w 0x14602882a506b1 0x10cc03c843b10a1 0x29fc2f583ab07e2 0x217442f81e71416) (w 0x1964358885b1a56 0x203439786d10e42 0x8bc41542a580a2 0x82c152422f858a)) (q (w 0xc028c65900a2 0x174426f87848007 0x217c00e884f06fe 0x1442b381b5054b) (w 0x16bc1af8db080a3 0x65c01f8003086e 0xe292876100a2 0x38a028c0a511ad))) (q (q (w 0x244c02840a5836e 0x29415282c5087a 0x1b443a586590d62 0x105c10140518006) (w 0x2b44318b510526 0x217442f82970b82 0x14943b0873d10ae 0x196435880a500a2)) (q (w 0xdd469280ad8006 0x1b043398051015a 0x14fa001c0030cb2 0xfc15240518932) (w 0x1dc2071c51d015b 0x144c15f853f066e 0x17040278655049e 0x16bc089843706be)))) (q (q (q (w 0x20344c0801d0c4a 0x65c0568003060a 0x602001c0e3027a 0x1b3c26a404f8782) (w 0x8ac147892a815b 0x1a3c03d84068227 0xb1c3b8407b8cb2 0x37140f581ad07ea)) (q (w 0x2c0c0e386630e56 0x1b3c1bc836906d6 0x6d636887210a4a 0xa341138c8b0741) (w 0xdca0f5c5751056 0x1b3c1bc86d306d2 0x93e36887210a4a 0x1e1463a807b0369))) (q (q (w 0xde45fa8471035e 0x149436780030ba6 0x217442788570fd6 0x216c695801d0c4a) (w 0xc140f5801c80f7 0x6d603d82c50006 0x158c23141eb807e 0x25a41a2815508e2)) (q (w 0x1964339801d06be 0x7ac16281b5032e 0x1ec11781a6836b 0x1ee0da85250d9e) (w 0xc1469580e508d1 0x6d436887210006 0x6d4105807b084e 0x110c58b407b8cb2)))))) (q (q (q (q (q (w 0x153c1e283a081cb 0x135c03e8784834f 0x2fd423884d3035e 0x1494367807b06f2) (w 0x2e7a03ec01d109e 0x110421f83ab16ea 0x1f628e807c836b 0x40c40082ad060d)) (q (w 0x109c32c86c10f26 0x29820f5c00300fa 0x47c3fe420b855a 0x4400a80e905da) (w 0x7423881030016 0x1a3c03d803f0252 0x1f421381970cb2 0x2c0c2b9403f83d6))) (q (q (w 0x7435b83e680f7 0x179203ec003007e 0xcd42a0411f8d6e 0xfc00e807d032e) (w 0x1fe41f340038006 0x1364210403f8b32 0x22d203ec5530392 0x1e41da86db054e)) (q (w 0x7ae11d83c68253 0x187a117c35d15bd 0x8ee26c86151382 0x33da152c0030ba9) (w 0xa9e2e4843f08fa 0x196436c8b1504a9 0xa9c1da85c909fa 0x33743b24255803a)))) (q (q (q (w 0x15c142853b0302 0x53c26c841d0d86 0x127400e82a504aa 0x114c35b81ea80af) (w 0xbb4112814f00ae 0xa9412a801d0e76 0x1ff436d87ec80af 0xbb40a7841d044b)) (q (w 0x35b2153c09b00f2 0x213c3a188fd09a6 0xa9c09486590d1e 0x954176805700f2) (w 0x2b1202bc35b054a 0x1962094c1931276 0x9540ff89b30382 0xd6c152814f00ae))) (q (q (w 0xe945c7818080af 0x35b43a1414f82a2 0x95653d879e8383 0x742e480e903dd) (w 0x7aa074c057085a 0x15c171800f0886 0x114c20e8284801f 0x11cc03041eb893a)) (q (w 0x3942a7801280c3 0x49c00a82dd00c2 0x7ac03c822505da 0x641768127001e) (w 0xa9402b80e9003a 0x742a98c24801f 0xa9400781ff00ae 0x309412e8d4c80c3))))) (q (q (q (q (w 0x7fc03080f9003a 0xd6c02b82a5001e 0x5146b4894e801f 0xc41981770f8e) (w 0x6540074057801e 0x1104032804e80c3 0x244c007404f8022 0xe42030c59500c2)) (q (w 0x15c035845912b6 0x1860308197003a 0x10fa032c4591735 0x348429b40e5973e) (w 0x2ac10a40e993be 0x154c724843f01f3 0x166412e83e7173e 0x5164ee856301d2))) (q (q (w 0x143401e874f0f91 0x47c4d485a30f0a 0x1844ee885d10b6 0x22ca0cac00f003a) (w 0xc44af8575007a 0x7402b8061028a 0x1502018c195001e 0x154c724843f01f2)) (q (w 0x9741f38b9f103e 0x3c02b80310b32 0x87a018c061003a 0x394465e89bd09c6) (w 0x19dc28682b11396 0x26a42d285a30f0a 0x215402b8127023e 0x2774018801d03de)))) (q (q (q (w 0x3e28e8061001e 0x108c54b85c71791 0xc4007825d022a 0x194030801d00ae) (w 0x2012007c01d13ba 0x243c2c48caf0dca 0x8bc3e340318ee6 0x15e5168796807b)) (q (w 0x1eb2030c0d10f29 0x11c4276815514d6 0x2672037c1af00de 0x21e40c5806f0296) (w 0x23412a406f90b6 0x6c44ad40f99bd6 0x38c032801c823f 0xe444ad801c824f))) (q (q (w 0x38e09380e3032e 0xf6001803d1065 0x7744a38c8f0641 0x2144668885a824f) (w 0x33444e14145801e 0x49c0a280a71872 0x3c3b9852b121e 0xd1c2c38bf50316)) (w 0x134c01e832d05b6 0x3d803a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1523767),(4,963884132261617799),(7,1695930),(9,98967590600851),(11,136903089569825),(12,136903090692231),(13,69521278336062067315662890),(14,2031802),(15,14362787926),(16,50184320121860138040179832348880232454),(19,69823804997472681343860919),(20,3689560502618242039823),(21,55497418982291310709802029134666383366),(22,5050916748230382704389428429045792),(23,127008090284239),(24,614080523629888811676910542935),(25,121509928083591),(26,1121528813870317682),(29,1035934573768441880),(30,1035934579406610464),(31,9187564043225039028391),(32,136903627661494),(34,60452194623461913275760774),(36,4422102624257213091369524367876211),(39,8523350638984000815243),(40,75264487744112722557075616),(41,71333560143779537324466315),(42,15906488491),(43,10552186186787623010326),(44,11437499269896189689875),(45,1941675),(46,9187523502031762809013),(47,1117025214175764622),(48,8486470654489443221520),(49,108203325485551235583762470),(50,16711696417),(52,1121499123834839191),(53,113811735674913),(54,32437740740622),(55,5801385710305257126243860531167264),(57,1040455772025577518),(58,842272645986779169),(59,8486434621845811585070),(61,277330306866276256179238010914),(62,9187564043224971370542),(65,94018043199622),(71,299616249924855636294883729442),(72,74961887300278891743961121),(74,126458534871073),(75,5755893105589263540252),(76,1085481321864765486),(77,113809051181102),(78,113809051148334),(79,118760679162013),(81,8892172917275247042606),(82,166042362306595),(84,65288783350142316842197135),(86,27650301984),(88,8855058725804159402039),(89,62569069222419921407975566),(90,14698119201),(92,508965587872505898),(104,118210520391825),(105,9150517408498549981230),(109,16107331696),(110,1080990362124550243),(113,1966266),(114,132506722099342),(116,75264524637602518840918131),(117,296761785104262134830914751935056557793395),(119,113813212102727),(120,1859771),(124,708148856186404542790066626592),(131,986407080079597715),(132,9187564034427402395801),(133,7932973744041330139274),(134,1040432124538388506),(137,11142315362309238022189),(138,9187564043223428407410),(139,117659959230615),(140,98968060395688),(141,9150670554527729844392),(142,9187320822454533054599),(143,16711360657),(144,1121514516997644435),(145,10470162465),(146,170435510198327),(148,86446239567457099431804942),(149,14429650968),(150,702619822093238286),(152,321),(153,131953543487632),(155,12214255649),(156,1504245711217672239),(158,1761313),(160,1841990941238583302),(164,846820508149536170096974290966),(165,120409543614609),(166,75264524642107218516787315),(167,616566985277769950991608094835),(168,1121528812796452979),(170,13086711835),(171,995413728974577778),(173,72846304045476838572155062),(175,113809922834465),(179,119857237680263),(180,9150666051479267237934),(181,8855473083357954695200),(182,74962256293700565766062214),(183,2051917664898095277671158337223403857632149514),(184,1080966727187955758),(185,968376736571383955),(186,1532018),(187,12215099446),(188,981903480452661362),(189,202317723639856),(190,264949393471234821048244518918),(192,116561924391106),(194,69823546725035202713952406),(196,1085487370856874160),(197,14362820694),(198,8043748803868984664179),(199,235847391854606),(200,157232310468622),(201,157232310435854),(204,1116995521522630702),(205,508963386433069073),(207,64987363736645271921360918),(210,10470228001),(211,9187564042673605443630),(212,1787947744971800582),(214,1823976541990764550),(218,13208954238095219023910),(222,873790146729820294),(223,64986515114352048893673518),(224,7896044216645155291150),(225,100616522227758),(226,66528171851864),(227,14905419600110310195234),(228,75264524642109967228846195),(229,873793445264703622),(230,873797843311214726),(231,8892366574258851520558),(233,157240565883023),(234,7464226349789461129275706177871906),(235,136355549864131),(236,12618505269611363713046),(237,810742502202130478),(239,23576710133417695477161994),(240,255045873156951779398740230154),(241,13208413748962376736809),(242,9150666051479267647654),(246,262474420308425731350481559575),(248,10847144912192706764806),(249,100616656707630),(250,792726452881645614),(251,127004935774254),(252,65894464010804413272228039),(254,127004801294382),(255,127005875298350),(256,96768164479022),(257,299615645646413261468437119010),(258,1841990940500246534),(259,1035920284480225327),(260,1035927981128999046),(261,1085474173562789934),(262,7302553858654636807934968194465862),(263,9150666031133403013148),(265,132503030800430),(269,833264898251276334),(272,463901001343385614),(273,1117024659453141020),(276,93469629595694),(278,119311441690818),(281,14630469665),(282,78618302873626),(283,10994736881380184383498),(284,102815948431406),(285,5050914272049401294739863680213107),(286,102815813951534),(287,94019452526638),(288,97317987409966),(289,97318255845422),(290,1040432681274703918),(292,97318121644078),(294,60149737269758787654810196241998233606),(295,19940691821695221934696822176301203488),(297,1504258905692782599),(299,119309226369078),(301,97318390079534),(302,136905372786861),(303,9150666051479267770566),(306,13356478596660484194346),(307,131951059394592),(312,97318256042030),(316,932347939015188526),(317,7896138818633998622766),(318,93469830922286),(319,8486322022506594091054),(320,792727004046802990),(321,616566683599771424287074992243),(322,7157994304219489812526),(323,96768432914478),(324,1040428282355720238),(325,842264400186425390),(329,13577348635934796931113),(332,120411020394690),(333,684626311486234648),(334,7158129427602614665262),(335,101716235460654),(336,968374537145081902),(340,851283146326745134),(341,1085460978416599086),(342,132503030603822),(345,1040432130646196270),(346,1044962122311065646),(347,132506990026798),(348,66195846802871445372493870),(353,932338592495231022),(356,842268247806033966),(357,11289668611578937106450),(358,393245),(359,74962256293718160435380270),(361,8486470650642897723439),(362,136903761952962),(365,136904768413849),(367,1085468126920122414),(368,819754100241612915),(372,1288079526508888075),(373,9187564043226314096687),(374,1794162),(375,58639802126312938828513326),(377,15975646010008781717526),(378,13892845710),(382,10552501493742019657754),(387,1085469776590192686),(393,132506721591342),(394,932351787373109393),(396,43433863675930),(399,1121523315976249390),(402,1040455773166034990),(404,126453501706273),(407,75263602079690012673384598),(409,9187523502580377649304),(412,1085481322670137489),(415,136904701567183),(416,265738769448304654),(417,1657386792527921199),(420,8597218666330316947502),(424,9150566959091178250273),(432,118211392626734),(433,1824007879146037254),(434,463901001410535466),(435,58639802162356029163126830),(443,10201727009),(447,925713),(448,26390426763278),(449,1080967826297389200),(450,7600932336969656090639),(451,6973711529760827613230),(455,1040432131183132718),(458,8523413676186322133038),(460,517972787999858726),(461,132502963298392),(462,113652235457531251960594505),(467,995415927595483293),(468,121510196502728),(470,517972787127312463),(474,113809185431598),(475,8597025012095827361942),(476,12027664488512367419398),(477,58830448975883),(478,1085494515199189038),(479,1040445324785672238),(481,916150590515426508145647042576),(482,16174678187),(486,72844680538322124657705006),(487,8523413693780991590447),(488,963883583378350214),(489,428),(490,1035945575932575944),(491,842269897073451054),(492,522480784801194013),(493,62569069307995462026018862),(495,1085466478256726062),(497,85769021268059),(499,136905372786864),(500,1040455770146414638),(501,1823983689890152463),(502,128103306305670),(503,1548320),(505,1040455770548789294),(506,1751930493898776586),(508,932341891030114350),(510,8523238035799512604718),(511,9150620991289979502638),(512,247615512838154373681889107974),(513,7158178967747667476526),(514,47834259308566),(516,12765664862997775097882),(517,126458401448087),(518,119860459298954),(519,842273747646120104),(520,1040455772629164078),(521,1950149901203800086),(522,1117024664419123305),(524,79172421369905),(529,9187564043223227007144),(531,704545),(533,91268994965550),(535,927841588460568591),(536,93468018196519),(538,1504245711217672206),(539,16710975521),(542,203417369485362),(545,132503030833198),(547,1080977165501456416),(549,544998783407841367),(551,106663165165601),(552,720639168405495841),(553,69521278372141444151459974),(554,75264487744113822202978419),(557,2332724718724998253256490438705158),(558,15975627995610272235545),(560,1085495065021898798),(561,119857237147681),(562,41377109976754773113256885620902658192),(563,12470404365078758055954),(565,9187564042675820281971),(566,8043708236829399711766),(570,120410953375858),(572,98967590625448),(573,981902380739747955),(575,48384350765078),(576,981901281160478835),(587,121510733349058),(589,104584702257691367991533587),(591,1049465720663236750),(595,517976086736068650),(597,1085462629361762350),(598,846825948315481241548315213846),(599,1540278906820018198),(602,121509458231453),(603,1121498023584948377),(611,222846737750257574251306500102),(614,1837530777085706319),(617,13020405913),(618,21476286496),(619,10200997911),(623,136902218064017),(626,156546838469044241108743050036489664741382),(629,143617366974359995321851920390),(631,1121523865396904051),(637,2028456387322359838346022978994186),(639,616564264862611900152912478359),(642,1558295504352788506),(643,199017712181283),(644,1121522765482541256),(645,121510196109427),(654,483360),(657,98967590600871),(658,413),(659,109412029935226482185691215),(661,4026925088),(662,1441265142939107360),(664,108206498447123605403295782),(665,34760565381070958293868591),(666,9150566958536456036439),(674,166029410197518),(678,194621209362531),(679,136905372278830),(681,1859699),(687,86445796998757453740326959),(690,8892321552007949729968),(694,8486326530504804843567),(699,684626314036174864),(701,104580127140965141401460814),(709,113262784274447),(710,56829162313820535711506753681273577530),(711,1288077325875019790),(713,708171222421128775677394935840),(715,15053083657681976754216),(717,16175128777),(720,13208954221050171506726),(723,74962293196215708481609896),(724,1121499123901980838),(725,1666451723256750181),(726,118211594100886),(727,16107044897),(728,9150666051479267508390),(729,391846156621316110),(732,8043600134497303650358),(734,12766128783789052846134),(738,12214255644),(743,7018421890460007251477009539530778),(752,9187514494833246453960),(755,391843406701395982),(756,119860928594035),(762,63779392602162),(764,1121523865061326963),(765,8486322008206566809616),(766,8043753311868605218931),(767,2028466291749516060052333485318150),(769,7600900817820719300686),(771,9187519000082476769395),(774,96768433111086),(778,9187460451637516640371),(793,103372345032980684209872918),(800,9596829722),(803,1080930438875078768),(811,136349643374625),(812,432),(822,75264487744095128089059443),(824,3514655),(829,1117024656701653080),(832,74962256293718162583183475),(838,481935193209544730),(839,3547423),(840,14499591230488700059682),(841,277331515939561726010775109666),(844,3186983),(845,7932924192900087103622),(846,3186987),(848,114855996346433979003273276),(852,111834788980404120722473010),(853,157235464585233),(854,8855473083357954695207),(856,3547439),(857,3186995),(859,1450016),(860,3383607),(862,3449143),(863,981902930159935603),(864,3547447),(868,837748700830187535),(869,981902925864427635),(872,420),(873,393248),(874,206716307136616),(876,3547457),(879,3318099),(881,569518312461471699435135221875),(882,1117005965138223182),(883,1080944184179867760),(887,1121523862913581171),(889,3514703),(899,3514711),(904,3514715),(906,916145150349553544317935140914),(907,80273610948714),(910,130304208887976),(911,1080957378722119729),(912,3449191),(914,981904029939548275),(919,3416427),(921,3481963),(929,2147663886),(930,1117025214175740104),(931,26390426730510),(933,3449203),(934,1121496924475826326),(937,247725469443735566),(938,950359589014364275),(942,1288077325875019802),(951,48384350666807),(952,3691397142),(953,424),(959,113813212414112),(969,1179681),(976,517973337956999210),(978,1121528813870399686),(990,8486430078658799058986),(1007,1396163716932059174),(1010,972895730300936330),(1017,119861264605322),(1030,416),(1034,2147696662),(1038,136904768463029),(1039,16175136989),(1046,517972787932479526),(1048,63779392733266),(1102,7261716725888061932480330596040783),(1103,11806997197535364636704),(1138,544750442739634438176733528204),(1150,10552519497145680920590),(1152,66528171753532),(1158,1666430276203339874),(1159,3481959),(1171,13892804747),(1179,13892116495),(1184,21475270688),(1185,463901001410535438),(1196,1080992018237939880),(1200,4464630029825859649565),(1201,707150362641645626),(1202,7583686688),(1205,3481903),(1208,1117025214578606280),(1213,190221619183645),(1216,3416445),(1218,3416411),(1221,127008023109774),(1225,14315123789751940145186),(1227,1035945575462789254),(1228,10552519497145680920598),(1231,481935743771099215),(1234,113813211955339),(1236,3154378769),(1238,8560329705974532849870),(1243,103371201177185291808202822),(1245,50029926785038),(1246,596756620213925433949422108848),(1251,118761685672083),(1253,9187564032778806075537),(1254,2028471242300489109506482273075206),(1255,48384350666774),(1272,66528171884636),(1279,113810661818503),(1280,1666398390298755122),(1285,13208332681418425950255),(1294,136905372786737),(1304,118211594215559),(1313,1049465171377447046),(1320,104576326629737570555781146),(1322,16711868576),(1327,1558304301049831453),(1328,132504171708576),(1329,119310837670039),(1340,136903627784342),(1342,21475098653),(1343,1630365194696540234),(1353,29058531360),(1355,1085494518957400233),(1358,1745010702),(1367,238050106335270),(1373,30239925518358),(1377,16711909591),(1379,15906570445),(1391,491552),(1394,842273746773524627),(1396,14905419600110645796898),(1398,1310809),(1399,7158178974346951868550),(1401,136905372827879),(1412,819754099772031030),(1416,14765236369),(1428,517964540790104090),(1429,12765664862997775466522),(1431,1116958686003912803),(1436,108203104088588605979287631),(1437,981884784526180375),(1446,981897980947316763),(1448,14020070494803673833564),(1450,1085494518957662409),(1453,100066027610166),(1457,136905372786883),(1460,127008761258150),(1463,27649245216),(1468,107212048482320),(1469,1044962122311327951),(1472,1288055334098911249),(1473,113259563843727),(1474,1035947225669820618),(1476,29059588128),(1478,1044962120163614886),(1482,15089945614031377539106),(1483,1612416773058781282),(1485,16711385121),(1487,16175136971),(1491,103367400792108542871592982),(1492,176477455179814),(1499,343),(1504,47832447057946),(1505,1040449725315375251),(1506,157236001456153),(1517,1080977167783157775),(1527,64987511238522682488291475),(1540,1040455773166624934),(1541,66498484090639526938230929),(1543,968382784086392978),(1549,977399330801049742),(1550,29922832695026112912244742),(1551,127008760782983),(1553,132505044328590),(1554,1121528813870399654),(1555,13490135185),(1556,1121517817747382456),(1557,1035947225669755014),(1559,113259361722383),(1562,43433863675926),(1565,131951865233435),(1570,2957639),(1571,56826413423925238221193362),(1573,8523413693231168536710),(1575,127008760193063),(1580,75263565195218960382132368),(1585,56826413423925238221193367),(1586,1035927977571672118),(1590,119860257620124),(1599,1769505),(1602,13577348635934797389872),(1605,136905372336297),(1607,10133700622),(1609,1612416770911297606),(1611,131957033476281),(1615,569519219266552934985998286982),(1620,9150670554526656102568),(1627,8597218683924583137414),(1628,981898531710288010),(1629,14698152093),(1631,927841582420713487),(1635,13208386729564038815782),(1639,9150670554525783654568),(1641,69521204589668203077222534),(1645,7600878292671192629274),(1657,981870491076845706),(1661,1950190589711351855),(1677,1116992770998689846),(1680,1121528812863561843),(1693,113260167282749),(1707,98967590600810),(1709,927840490828922958),(1714,126454307012669),(1717,1666398390298886194),(1718,963872585039691799),(1719,117659959230487),(1721,1035926881885814886),(1723,170430141227046),(1730,1067448230181216398),(1737,136905372278929),(1745,136905573728409),(1746,1396207697397170198),(1758,136905372541104),(1760,1121528813870096557),(1762,891425031574052344718489354278),(1775,1010267275345448851108805279782),(1781,10551929466763308433433),(1784,1080983767806246939),(1785,3948013102772791779342),(1791,981902378725490711),(1801,131955220652110),(1802,1080962878159519856),(1805,108203104088588605979025455),(1809,981883686357368922),(1811,708163969013839111175342243872),(1828,1040455771018895529),(1843,9150670554528602513606),(1848,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1494367800f0a59 0x55c2d184ee814f 0x38c0078ac30a12 0x3c235412789b2) (w 0x55e00e814581c6 0x3c0ab82ed02f1 0x7020abc01d09b2 0x65628e81798d92)) (q (w 0x17941d88c93060d 0x243c0ca82ad00de 0x196434780a70ee6 0x1632037c0e30316) (w 0x11b20cac18b001e 0x1542f141c18aee 0x70415582ad00ab 0x65409480790102))) (q (q (w 0x1c1c00780a700de 0x62c32c868f07a6 0x2d3417e406f81c6 0x137c4cc4129801e) (w 0xf400e8d6d02f2 0x1bc17681290a3a 0xf400e86590d1e 0x49c47e406f82ae)) (q (w 0xf4c33880a7011a 0x11d2053c01d00de 0x3b453c80a7028a 0x3c037801d033e) (w 0xd0426f829a814f 0x19c404680f91bd6 0x137c3c540f987a6 0x157c07c8e271352)))) (q (q (q (w 0x7400783d30ce2 0x29c093c18b01f3 0xad201ec03d00de 0xb4419406f8aa6) (w 0x166403780e30006 0x1b43e3402d81c6 0xc4198177197e 0x2b0a036c02d001e)) (q (w 0x7401e80e3029a 0x1b416d802d024e 0x74071803d0b32 0x108c08a8176805b) (w 0xc189854f0366 0x1504276825d0b32 0xd416a8af3084a 0x62c07c801d01c6))) (q (q (w 0xb401a84d909da 0x194071803d003a 0x1c1c0a44003803a 0x47c3d6402d87a6) (w 0x1a3c3558bc50f12 0x5542f086590316 0x213c1c68397003a 0x3e007800310ce)) (q (w 0x38c0078b630039 0x3e19e80038006 0x1b5200ec4a711a9 0x14943a888db082a) (w 0x7600e88de806b 0xa01ec6450005 0xb5c001406d85a2 0x29e1b7800280df))))) (q (q (q (q (w 0xa071c1650005 0x58400140f982c6 0x47e0ae8002822b 0xa093c3530005) (w 0xd54001412982b2 0x5260078236828b 0xa0a6c00f0595 0xd34001415582ea)) (q (w 0x56611c800282af 0xa0aec23d0005 0xb640014161869e 0x5961a5800282c7) (w 0x258a0bac3710005 0x9e40014179801e 0x65614580028317 0xa0cfcc0f0005))) (q (q (w 0x311c00141c198c6 0x7be572800283d7 0xa10acb8d0005 0x103c001421f8552) (w 0x3c60788002844b 0x131a117c2b90005 0xb240014237801e 0x8f616980028473)) (q (w 0xa0b9c1730005 0xbbc00142558c06 0x9e61b3800284bb 0xa145c3870005) (w 0x16a4001417182e2 0x1a603480028537 0xa152c3cd0005 0xedc00142a787ae)))) (q (q (q (w 0x1de03b80028553 0xa158c00f09d5 0x28c00140098012 0xae61fe80028147) (w 0xa15fc3ff0005 0x1d400141998332 0x34e069800280eb 0xa162c4030005)) (q (w 0x2bbc00141cf839e 0xe08e8002858f 0x7b208ec00f0499 0x9f40ed400f801e) (w 0x2fc63285f683db 0x7d2126c0fb017a 0xd8400441f58492 0xcac0f9829a84fb))) (q (q (w 0xb2e336829a8593 0xb466328d1b0be1 0x7b2169cb2f11a9 0xfe20f6c28d046a) (w 0x28c216bc09d13fe 0x80401c87e50e4a 0x210a01cc0070d96 0x210a16cc0630612)) (q (w 0x39c444b42db894e 0x22d216ec8d1116a 0x117c171c88d113a 0x77c393820c85db) (w 0x384c3de420d87ea 0xc1e1a485e485df 0xc4e2208b9701c9 0x8920a0c1410e55)))))) (q (q (q (q (q (w 0x1415080390426 0x32dc40e40058146 0x8940ae8927028a 0xed411c81db08a6) (w 0x8e201cc0190592 0x16c14340a3876a 0x76e15683b5056e 0x148c19389a5029d)) (q (w 0x26c16482290956 0x11e4193829a829f 0x8e61648159047e 0xb12150c5490625) (w 0x472001c1590006 0xba41fb854904a6 0x64c4dd8b3a84a7 0x10fa15bc3d30ce2))) (q (q (w 0xba660d853b0752 0xc8645884a71165 0x117c03c858f05a1 0xf4c338801f08a6) (w 0x18219ac6d10e96 0x243c0318d6506fe 0x10ac36940618ee6 0x741bc806103ba)) (q (w 0x89c01a85250d9e 0x26ec10784d6803b 0xb6c00e80790326 0xc841e98671006a) (w 0x26ea00ec22701b6 0x7419a406180f2 0x89c16280db0642 0x12b200ec03d02ba)))) (q (q (q (w 0xb5a031c01f1ade 0xf1200ec01d0d6e 0x7600e805f0486 0x802107c4d70f8d) (w 0x8662f28ccf0432 0xb7216bc3211169 0x89c01a801b0b82 0x83a16ec7730e66)) (q (w 0xf4c3388193056e 0x1b4c1468054841f 0x7601e801d05ba 0x183202ac9ff0585) (w 0x1aa416c81dd09aa 0xde41ab8145057a 0x149436782bf006a 0x1dcc48786590d82))) (q (q (w 0xade00e86d10e96 0x7415b86b7060d 0x1f1c1b6837a803b 0x135c3b842b782ee) (w 0x37fc0a385c48587 0x7c3a181910b1e 0x20e216cc3d30ce2 0x5dc42287c714be)) (q (w 0x740aa42dd907a 0x211416d8846803b 0x1e5c253879485b7 0x59c66943078f32) (w 0xc8626d80d1184e 0x9fa19ac1270039 0x4fc320805580aa 0x12f213fc335003a))))) (q (q (q (q (w 0x1c7c36943378bd2 0x3b426b80790642 0xb7440a8191003e 0xcd400e813f0b9e) (w 0x9fc1e987110ce2 0x134c0b34321807a 0x10bc10984d70412 0x1e41558229050e)) (q (w 0x19c409f88150322 0xf413f832107a6 0x183200ec01d066a 0x5520b3c21d042e) (w 0x4c415b401d803a 0x19c43ae82dc8263 0x82600f83d30e22 0xed405884a70651))) (q (q (w 0x12bc1d58441013a 0xf4c081845f0e0e 0x4dc213803505ae 0xbd204ec22700ee) (w 0x65c04e8a610486 0x48a04ec01d007a 0x27402a83b5089e 0xb204ec155003a)) (q (w 0x65c081803d15da 0x27400e8137084e 0x65c1058792803b 0x2c608a80b4813b) (w 0xb6200ec01d02a9 0x369414040b580f2 0x1b043a18079085e 0xb7426b81158cb2)))) (q (q (q (w 0x762091c3d30e22 0x117c16c810300f2 0xf4c38382d705b6 0xf41138455003e) (w 0x3b414141d9803a 0xb643a184d90c2a 0x740ec805500f2 0xf942fe41d9807a)) (q (w 0x1424561839f09de 0xeb4467420b89b2 0x84e16b82ef174e 0x40c109822705e5) (w 0xf4c383898505ba 0x764105801f0cb2 0x76601e880d003a 0x58406f82e917dd))) (q (q (w 0x82e1218479058a 0x32c0a282f90275 0x124c24089c70026 0x15403c8c8f097a) (w 0x33cc53c40558416 0x10c0d380550a16 0x29541b08465013e 0xf426c86151586)) (q (w 0x153c04c8077039e 0x1032021c1d9003a 0x14ec64f83d50066 0x24dc3b740339a42) (w 0x95c261801f05b2 0x7403b803d0066 0x15a021c04303b2 0x15ec2c385931672))))))) (q (q (q (q (q (q (w 0x69c04f84ef055a 0xf4c3388d210a76 0x20344c28773121e 0x8240c3802d0986) (w 0x764235801f05b2 0x554021801d007a 0x65c65d8b9a8087 0x15e63f804280ab)) (q (w 0x35bc01680ef139d 0x15426184ed05aa 0x109c0cb801d00ae 0x760aa8043027a) (w 0x355c70a85271ab5 0xf8a016ce231ae6 0x10e5948b2b07ee 0x36202aca7d0fa5))) (q (q (w 0x8fc19d82e901c2 0x5cc08786bf03e6 0x5742698155037e 0x15e00e827d058a) (w 0x8fc0c980ed03dd 0xb1402b845300f2 0x19c401e815d02c2 0x15e00e827d07a6)) (q (w 0x1de16384d50315 0x9f41f78057028a 0x15e00e86590db2 0x7cc06c82fb08f1) (w 0x3b40df817305d2 0x1e440a84531972 0xb1416b89bb028e 0x89c0ac815d02c2)))) (q (q (q (w 0x15c111803d04fa 0x51202bc01d02aa 0x15c03b809987de 0x7413e86590db2) (w 0x8e411d845280af 0x55413e815d058a 0x11540aa4077803a 0xa2c0ba82ba81df)) (q (w 0x3ac2718050821f 0x6cc0de832718da 0x3b43a6832304f2 0x9f422980790326) (w 0x43c0aa83d30ce2 0x3bc01c8077028a 0x7402b82c9007a 0x1441c1818a80a3))) (q (q (w 0xe403b82c9028a 0x7402b803d01de 0xf6c188866c8073 0x15c03b803902c6) (w 0xe601e801d02aa 0xe400b835100d5 0x17a01cc01d007a 0x57416381bf047e)) (q (w 0x1182028c01d04fa 0x57402884531486 0x146733801d04fa 0x14ec120840b0645) (w 0x110c112881f00be 0x14416f85a70bca 0x14600e803d1cce 0x8e423c812108a5))))) (q (q (q (q (w 0x9f40ac815d058a 0x316202bc01d0592 0x53c52a809f058e 0x76c13e84d90c2a) (w 0x740aa80e900ae 0x90431b829a80af 0x13a45c289bd173e 0x3a413e84530066)) (q (w 0x9ea019c01d02aa 0x15c019809b1846 0xce00e803900a2 0xdfc11180d1060d) (w 0x1b6409e817114fa 0x554113801d0cb2 0x112404784e48073 0x60c08085050122))) (q (q (w 0x1c1c213821308be 0x1ccc28383d30e22 0x16ac16b82ef0ee6 0x1e32028c6d10e96) (w 0x126c02840578786 0x19c417782d7084e 0x1461e987110e0e 0x1ae19180ed0825)) (q (w 0x175c28a860f0c9d 0x14943b08b95099a 0x16ac3b987330a0e 0xdf40aa86d10e96) (w 0x1de17286590db2 0xb204fc1c30379 0x56403581f300ee 0x1ccc32c82ef05ae)))) (q (q (q (w 0xe40aa80510ee6 0xcc0b8803d044e 0x7d402b4051803a 0x14415e8225058e) (w 0xbbc368874b089a 0x5640ae803902aa 0x740b88033044e 0xc5c3714039807a)) (q (w 0x1b4c146860d0386 0x55409e809902c6 0xa1c030822280a3 0x14ac0f9828d0516) (w 0xc6a030c35700d6 0x5d401681f3043e 0x1840ce8223014e 0x1dcc3998659028a))) (q (q (w 0x96c112402d82aa 0x70c16340618492 0x18603082a70c1a 0xaf438a844d00ae) (w 0x1d2c02882e3005a 0x5543b986d1121e 0x5c4019803d0072 0x94c451402d803a)) (q (w 0x84c16b8427114a 0x19c437987070e66 0xf4c3b980ed007a 0xc9c090831d05de) (w 0x11e411280b702aa 0xb2411381590006 0xa343064003803a 0x26416583110da6)))))) (q (q (q (q (q (w 0xb4001815500ca 0x333a001c033003a 0xb60ac81f304e2 0x229201cc06b0cb1) (w 0x201c46788b3011e 0x1c542f185bf0036 0x10f410c80050332 0xaf403683df058e)) (q (w 0x57401e802d0072 0x1d2c04e822702b2 0x7400181550da2 0xa3465440058066) (w 0x27c200dc3570a56 0x1d141cf85650a26 0xf7c2f1811b0b7e 0xb7c00d814500da))) (q (q (w 0x55404e8005057e 0x178a002c01d0006 0x16c193829b04e2 0x74164815908f2) (w 0x6c04e80988037 0x14ea016c003000a 0x173416a81811852 0x36f414381cb00a6)) (q (w 0x8940b281c30622 0x1b40b182a507be 0x14164801b005a 0x49c001c01d0006) (w 0xc8c0e98194800b 0x1e426a82868037 0xc09f802d8322 0x1b641e98671000a)))) (q (q (q (w 0x27c00d40338cb2 0x6741118129023e 0xf4c33880030066 0x249c163401b803a) (w 0x7400d800304fa 0x64403c82288073 0x1460e183d30ce2 0x15ec021868d1149)) (q (w 0x47c11186e305c6 0x3b402882c701c6 0x1c44002813f102a 0x58c3b9890f07a6) (w 0x7400d80390006 0xbb45008090803b 0x7409e84270162 0x1d2c00d82bd0072))) (q (q (w 0xc3b986d1121e 0x19c4016401b82aa 0x4fc32c86d907a6 0x6c04e8003003b) (w 0x1940194003800a 0x29f411140038006 0x18c627830c800b 0x140bb84d31ade)) (q (w 0x196438386d90d82 0x154c001868107a6 0x67404b401b807a 0xf41a8815e805b) (w 0xe60aa801b0067 0x154c00181690589 0x1e2c05c878e80a3 0x34400240538832))))) (q (q (q (q (w 0x1b64369837f00a6 0x49462540538cb2 0xb74029801f00af 0x89c00180db007a) (w 0x1b041e987110aa6 0x14400380390cb2 0x109c02b813680a7 0x1440038053027a)) (q (w 0xc2a986590d82 0x148a01cc1550072 0x88a028c175014e 0x16c456f8051033a) (w 0x3c40aa835707d2 0x14e0018039028a 0x258202bc13506ed 0x19641e87830546))) (q (q (w 0xf4c383831500c5 0x13c1cf825f0756 0xb840c5809b0266 0x154c001868102da) (w 0x7c0818aba809f 0x1f1a031c5530d02 0x36c031817700ca 0x13c03780130146)) (q (w 0xf41f485b103ba 0xaf400183bf01a6 0x4e2a9803900a6 0xa9c14683090261) (w 0x48c07685ac809f 0x13c09981150bd2 0x1b0415e816d05c2 0x16c40ee81690cb2)))) (q (q (q (w 0x95a027c5530006 0x35c06784bd0612 0x196436082bd009e 0x154c00185b103ba) (w 0x143ef8176809f 0x16c40ee804f003e 0x154c02982bd0006 0x1b0436c8039007a)) (q (w 0x2e0a002c0130cb2 0xa2417082290492 0x4c00281d103ee 0x1601c80530006) (w 0x1b042d881dd0fbd 0xaf400185530cb2 0x1409b842700a6 0x32406780568027))) (q (q (w 0xa7c0b382e10492 0x65c00981d10512 0xe40298003000a 0x2ea41bc400582aa) (w 0x302411f84408027 0x127c10040398792 0x14e2dc8838809f 0x1402d86b70bc5)) (q (w 0x1f1c0a3868c80af 0x18e4228839107a 0x15e002809d00ad 0x16cc00980790861) (w 0x1f1c68d83d88027 0x4e01e8013107a 0xa032c0570131 0xb0c0bb406b82b6)))))))) (q (q (q (q (q (q (q (w 0x1de03282bd09a6 0xa3418481dd0c19 0x18c32c86d30d82 0xaf42a9806b00ee) (w 0x1402b8065007a 0x7742f3817680d7 0xf7c255860d00f2 0x7c00183bd0232)) (q (w 0xc3c35c8b6e80ef 0x77414681770206 0x1bc0e683db0316 0xefc00f82bd00ee) (w 0x2b414340778006 0x1d4c18580790d72 0x4c5ad808f8206 0x4e00f82bd00ee))) (q (q (w 0x7c009808f00a5 0x19415e803d00d6 0x1404e8057000a 0x2614204400582aa) (w 0x15e09380048027 0x18a032cbc100a5 0x5b2035c65908ba 0x1de0018129023e)) (q (w 0xa3403b82cd0445 0x7c03c8325050e 0x4fc00185cf0322 0xf42a98057000a) (w 0x6c1e987110ce2 0x1de05082848037 0x8bc0e681cb03d9 0xefc09f80f901c6)))) (q (q (q (w 0x4c3e3408f8006 0x6442f38687107a 0x77403c8bc3003e 0x1834143829d04ba) (w 0x23c00183bf027e 0x392009c00500ae 0x8d411484410af2 0x1409f8013051a)) (q (w 0x4e00180570036 0x1dc1928cdb003d 0x3e4071822f055a 0x15c00d8005027e) (w 0x1de00985530006 0x33425e84c30735 0x7a047c29d01aa 0xa1c0cc808f00ca))) (q (q (w 0x6c02b8005027e 0x4e35b80770026 0x294438b401b8066 0x4a408f817904aa) (w 0x38c1c24033827e 0x40c2318a9d01f2 0x4fc01982230812 0x5a41e98711084e)) (q (w 0x14001801b0aa6 0x4c04e8013026e 0x3924122400582aa 0x3c40ff82cf03ca) (w 0x14ea009c003000a 0x10341d1841f09e2 0x16c2f18243087e 0x6fc6258105007a))))) (q (q (q (q (w 0x8941548037039a 0x15fc0398b6908f2 0x5640ae8553152e 0xc002801303fe) (w 0x27407687468037 0xa9403c828d071e 0x7fc00d82b30c1a 0x55400180050026)) (q (w 0x130c5db89b6800b 0xcca009c01f0c7e 0x12dc17d81170092 0x13c22083ab0026) (w 0x56418f847900de 0xc002803d0072 0x187423d40138aa6 0x6e037830301b2))) (q (q (w 0x3b46b784b701be 0xe400980790e86 0xc7c23c8157007a 0x140ac80030aa6) (w 0x18c406583028027 0xde03784bf0982 0x1c1c36c863300a9 0xf4c32c8d6f0c7a)) (q (w 0x6c07080df0602 0xc7c23c857d006e 0x55c01e81590aa6 0x36200dc003000a) (w 0x18fc18089ad0962 0x1bc00d85790c76 0x142a9831f08f2 0xc3200dc1590006)))) (q (q (q (w 0x7c32c80530d82 0xf42be86310bfa 0x11e430e80ed0026 0x5640018553063e) (w 0x298c31f4037800a 0x31c18180370af2 0x11e40ab806f0036 0x5640018553063e)) (q (w 0x6e0ee8013000a 0xde32c8aaf00a5 0xe62be8c97097d 0xe42bc81f90bf1) (w 0xe630380d908de 0x1262be8c970fc9 0xe4024857909fd 0x12dc17d8037003e))) (q (q (w 0x1bc0ae81dd0036 0x154c18f8479007a 0x4c00281590006 0x83c26f80048037) (w 0x18f418080a9006f 0x5642a9831f08f2 0x1e40018005007a 0xe408580368073)) (q (w 0xde03c803d02ba 0xdc25b84df041d 0x312c03c80a112b2 0x4c00d857f0402) (w 0xc7c162815d007a 0x56400180050aa6 0x130c3f9843e8027 0xf41e98707136e)))))) (q (q (q (q (q (w 0x9c42c283ab02ba 0x90c4c5801f0aa6 0xaea00dc0030026 0x6c4095403781a2) (w 0xdc52a813300d6 0x9c400d8c4b007a 0x154c18f84790026 0x4e0ac8003000a)) (q (w 0x22cc45a85c10bb5 0x14c081840508be 0x161c1d585250e7a 0x161401e801f051a) (w 0x104419283f30afe 0x6e2a9800303fa 0xb200bc0170009 0x137c21b8463075a))) (q (q (w 0x109c2d78075007a 0x11e400d82c50026 0xc0028553063e 0x12009c12702b2) (w 0xa1a00dc003067e 0x6c35b802d816a 0x14a00dc03d0026 0x1d5453c40378fbe)) (q (w 0x141f781450382 0x96401640398026 0xe46258523028a 0x154c1f4801b007a) (w 0xda016c0130006 0x7740168049857a 0xe4360801f1896 0xf400185530cb2)))) (q (q (q (w 0x136431e402d8036 0x77401b4039800a 0x1b0401c801f1896 0xaf417b82f10cb2) (w 0xf400180a7028a 0x6c009802d01e2 0x13642c7801e806f 0x14ac146828700f2)) (q (w 0xd5c17c82ff0c7a 0xe61e9867100c6 0x368c6258d6f1b49 0xbdc178863d09b2) (w 0x1b0401c8145057a 0xdc07880630cb2 0x1401e801b005a 0x4c00e80130006))) (q (q (w 0x8a40788c1e8037 0x1240a2401d83fa 0x196436081dd00a2 0xeb421b402d884e) (w 0x1c44016857b08c6 0xf400b8c4b07a6 0x109c09e855307d2 0x14009801d0036)) (q (w 0x10c231402d8006 0xf4c38880330af6 0xb409f803d002e 0x7400d8427027a) (w 0x4e0aa80030026 0x166410a803f00f9 0xc002801302aa 0xf6c19b83d08027))))) (q (q (q (q (w 0x1cc1ca82b90646 0xad401e863716d2 0x86c11c81550aa6 0x140ff829b064e) (w 0x43a00bc0130006 0x5c034814509be 0xc9c10d82390592 0xc00281ff0536)) (q (w 0x29541e840178026 0xc8c03083db0366 0x6943a380ed0572 0xe540398b69002e) (w 0x1e419681550aa6 0x86c11c860d051a 0x7fc002829b064e 0xdda00bc0130006))) (q (q (w 0xa34196823509be 0x5c09f82390c1a 0x1414d83270436 0x6e001801303fe) (w 0x4fc00d81a50701 0xa3403c832d002e 0xc9c10d82390c1a 0x4c0ff80050536)) (q (w 0x110c21140178006 0x86c11c860d002e 0x7fc164829b064e 0xe00180050026) (w 0x1646a819b0f39 0x642009c6ad1aed 0xa007c743001e 0xc0b5801792ca)))) (q (q (q (w 0x195c05980048037 0xc4a18c8500f2 0x145c1014005832e 0x2545a882931162) (w 0x20344c0800511aa 0xc2e0829702f6 0x226a002c5250e7a 0x224a00ec5330062)) (q (w 0x1400e88d503aa 0x67411180350b82 0x4c14b80a502f6 0x1af400d8427026e) (w 0x1dcc368873d12d6 0xc22002c0030a4a 0x44c12740138582 0x1dcc4b580dd11ae))) (q (q (w 0x230c42388d10d5a 0x189400189651016 0x137c3ec401b800a 0x35dc00181e70bf6) (w 0x4dc213819d0346 0x1400d86d10d7a 0x7c1988108800b 0x364c3ca401d8f6e)) (q (w 0x19c42a2800e805b 0x3e3b9896b07a6 0x1b4c4c983f50619 0x1af444787f50026) (w 0xc6042808d0da2 0x18ac31683e100f5 0xce367875106f2 0x6b40f18559038d))))))) (q (q (q (q (q (q (w 0x8c411585491c36 0x884007824d01fe 0x243c4b587430a8a 0x79c009874b0ee6) (w 0x6d2009c6d10d7a 0x377a01ac773121e 0x3fc1088231040a 0x1d0c4a18221049a)) (q (w 0x79c2b786d10e96 0x18aa01bc773121e 0x93401480398ab2 0x1b443a585250ea2) (w 0xc240dc80130c16 0x79c36886bd061a 0x234220889a8027 0x282c01b83ab00f2))) (q (q (w 0x4c40982d311b6 0x4e3b9890f0ba6 0x182c36982910065 0x4c40188bb11aa) (w 0xfe00185250ba6 0x2404328841b1399 0x10e06282b105ce 0x10c0f480251059)) (q (w 0x19c43a181910776 0x1d2c2f9876107a6 0x1dcc487839d0da2 0x32fa021c5250ea2) (w 0x2114021807900be 0xb44632884b1a36 0xfc3f3883f1086 0x1400186d10e96)))) (q (q (q (w 0xf746bb83b88093 0x13e0f38a0b0ade 0x1d0c2c780f50039 0xb200ec3d30ce2) (w 0x152401b402d80fe 0x1dcc4b58545001e 0x1e40f38034801f 0x83418640358006)) (q (w 0x152470d882d07ba 0xd444a888f0fea 0x79c007808d010a 0x1dcc48786250ba6) (w 0xd600186d10d7a 0xd8c0bf83a71161 0x359457481ab00e2 0x1b4c3ca835706d2))) (q (q (w 0x1edc0a889a915be 0x35cc07f80f5003e 0x743a1858f0322 0x200c00183d30ce2) (w 0x103200ec0351176 0xfb40978997020e 0x7ac0578007001a 0x98438e82631b0a)) (q (w 0x110407285e30746 0x308c15789cb087e 0xb444987951ae6 0x7403c808d00fe) (w 0x140248003006a 0x13e401e883c801b 0x17cc41882e70ca6 0x20fc12381e10c22))))) (q (q (q (q (w 0x1b443a585250ec2 0x2c245c48c8a803b 0x8441028596805b 0xe6413a802507ba) (w 0x740164037905a 0x64412683bb006e 0x1f9c31285d30e86 0x25ac1e986710cb2)) (q (w 0x210c368874b0ee6 0x32fa00ec84518ca 0x74016c0790542 0x210c3b9890f108a) (w 0x140018049001a 0x6740d0803a800b 0x40c0f3830c801b 0x1b4435e8427026e))) (q (q (w 0x14006c00d0006 0x761ee81de800b 0xee3b9896b04e5 0xcba024c0fb00b1) (w 0x50c27087d90356 0x3d41fa801f0f6e 0x1d0c2c7819101da 0x14640183d30ce2)) (q (w 0x144136804907d5 0x26a457489930f2a 0x14172803f0da6 0xc36886bd0036) (w 0xdea028c8bb1006 0x13c2a481490496 0x6a410286a30dd6 0x79c0248089011a)))) (q (q (q (w 0xd944a1804b036e 0x1dcc48785250d9e 0xc02886d10d7a 0xa3c60e85a08097) (w 0x3c04480850522 0x243c2e982e50092 0x79c36886bd0ee6 0xfc312804b051a)) (q (w 0xc028801b000a 0x8ac12681e0801f 0xec13a87430462 0x1b443a5877312d6) (w 0x1dcc487802c8077 0xa3c0f0402d908a 0x174c1728625006e 0x10a01fc83f0fce))) (q (q (w 0xfc42582d11a36 0x64401d824d0776 0x19c4172802d0e86 0x1d2c3b9896b07a6) (w 0x210c41f87e70da2 0x6c007884518ca 0x1600680050006 0x15ba006c60b0065)) (q (w 0x202c06e8a0b003a 0x3e0f38773121e 0x227c3ca83390f6d 0xc6429286cf1126) (w 0xf4c33880031702 0x6e09f881501ea 0xc00d80350025 0x25940074013800a)))))) (q (q (q (q (q (w 0x644042801b0026 0x1409f8319102a 0x3e00183d30ce2 0xb6c53f826f0a61) (w 0x1cbc3688721108e 0x21144218c65101a 0x20e403c831300f2 0x319442183190322)) (q (w 0x1b443478721001e 0xc002813f0cb2 0xc413686d2800b 0x1b04136830c801f) (w 0x237a009c6590da6 0xa4405288c3001a 0x149436986b1052e 0xe4006401b8cb2))) (q (q (w 0x29f411b400d8c16 0xeac09c83fb07ee 0x235c3dd84e1097e 0x3b42a286d3052e) (w 0x1bcc07f80f501f6 0x163c00f81910db2 0x1ac43a183d30ce2 0xc22380030cb2)) (q (w 0x744b28bda803b 0x159c00d401d8006 0x1400e801b8006 0x6ac1d38c0a803b) (w 0x2b7c53e83570fc2 0x9da016c6590db2 0xb40c2403182fa 0xda457483631172)))) (q (q (q (w 0x232c3df879d15be 0x3fc07a80ed0a8a 0xf4c3388191027e 0x1ac43a186d3052a) (w 0xa4400680030cb2 0x14943a885670da6 0x196435880030a8a 0x2d5400182eb0ba6)) (q (w 0xf4c338858f003e 0x1400e800f0aa6 0x4c3a1400d8006 0x154c1e7801f0206) (w 0x360018005001a 0xb72007c017108d 0xf4c388859b0532 0x3412b8005001e))) (q (q (w 0x3e006800e8027 0x166c29d84970b79 0x7c00783d30e22 0x3412b8013005e) (w 0x7ec14d4005800a 0x2504200400d8656 0x4344b28101116a 0x29436c86d3186a)) (q (w 0x30ea007c6590d62 0x99c18c801389be 0x19ea00ec8970006 0x3a00fc4bd0986) (w 0x115c00f88a7007a 0x264c359814d1402 0x1d2c07680bb1282 0x1b4c3a183190db2))))) (q (q (q (q (w 0x7446f86590da2 0x202c4618003060a 0x10c418400f912e 0x4c46f8647003b) (w 0x37446882670632 0x2f6c44b88d7001e 0xc1400b88c31016 0x1aba007c003000a)) (q (w 0x51413a813f031e 0xa341578251185e 0x1bbc6e0831107ce 0x7240ee805d0846) (w 0x1664612800d0f4a 0xc00780050aa6 0x7e01e88b0801b 0x264c34c81f10061))) (q (q (w 0x31141dc402d8522 0x20b46638dc507ba 0xc62a4808904da 0x78419186111219) (w 0x2ec1dd803703ba 0xc43a1819101da 0x19c42a4828f0522 0x1c8432c86b107a6)) (q (w 0x5ba018c6d10e96 0x3dc1dd87af065a 0x1fd431287430322 0x7a019c3d30ce2) (w 0x1e5426f87d91be6 0x7e001808d119e 0x40426f812d0055 0x1bcc45287970762)))) (q (q (q (w 0x30d418c80bb07a6 0x23432c86b10a8a 0x192c3d0402b8006 0x17cc01ac26915be) (w 0xdc0ee8323057a 0x11ac01585490776 0x2ec14a8545003e 0x1b4c358874b01da)) (q (w 0x19643688c350632 0xc2e9808d0c4a 0x37140a082fc803f 0x15ec044826d0296) (w 0xc43e784a10066 0x1e2c36984df0522 0x152433887110e42 0x22541e986d11352))) (q (q (w 0x7c449888f0fea 0x140018625001a 0x82006c00f0ba6 0x2ba44c981ad0d32) (w 0x17ca00fc5450522 0x53409c82770b6a 0xb435980250046 0x52413b40219326)) (q (w 0x1a740008023004b 0xa3c05d8993003e 0x26ec06887e08003 0x14d445c879d1156) (w 0x22fc0004023801a 0x1bcc01040018a8a 0x1514368874b07a6 0x8604686590d62))))))))) (q (q (q (q (q (q (w 0x250430580010072 0x1d4405d82950046 0xc6436986d90d62 0xc1432c8525186a) (w 0xf4001808d0ace 0x3045004001800a 0x20543a180290186 0x17d2011c6d10e96)) (q (w 0x1a82015c0bd017e 0x29842df81af1a76 0x1e2c3b086b70bc6 0x226c01e89a90a4a) (w 0x3400780030002 0x122434989f08003 0x53450084670726 0x2ba44c986df0d66))) (q (q (w 0x1514549828f0522 0xce36c89410d62 0x264c0f0869d0049 0x1ac42a28a93051e) (w 0x12942b48628804b 0x9dc0a68a010be6 0x54c02686b30066 0x64454980251326)) (q (w 0x1d4435883d30ce2 0x2504368874b0a4a 0x8c01586590db2 0x7841b48ade804b) (w 0x2a4c1dd828f006e 0x232c46d88d505a6 0x1964358808d0a8a 0xce61a83190176)))) (q (q (q (w 0x22ec46780211525 0x30d418c80bb0cb2 0x942a4801c8043 0x182c32c86b10a8a) (w 0xeec0f482b0803b 0x155c45f843d198e 0x2504010801d0ab2 0x151405d80330c16)) (q (w 0x1b640468c350632 0x1d2c39086590d62 0xac01440218da2 0x1b9400e80258046) (w 0x224c44787f51136 0xc00680010042 0x3c2e98005060a 0x1ca401a8dc48003))) (q (q (w 0x1c8431286110d22 0x1b4c148828f0da2 0x156c1a188c2801b 0x4c67d400f8ab2) (w 0xf4c338819112ca 0x1f72009c0030cb2 0x22d422f84df12f6 0xf400b8799114e)) (q (w 0x26a400980791316 0x4e1e987110006 0x19640098a1d1525 0x3448640138002) (w 0x235c46880dd0ada 0x1d2c3a1896501da 0x196435880a50da2 0x76292873d001e))))) (q (q (q (q (w 0x1e841d785c308b5 0x9ac0188831105a 0x374369800d04da 0x22400b88d711a2) (w 0x294007801d010a 0x64312842d0006 0x149439e86590d62 0x1edc01887b8801b)) (q (w 0x2ba40d6810101e6 0xa6c1968adf06d2 0xb1c103843d008e 0xa342b68c8b057a) (w 0x151454980ed0176 0x189400187430322 0x196435883d30ce2 0x3e2e986d10e96))) (q (q (w 0x178c2b885bf04c9 0x1b4c146826d04d6 0x10fc2c383ab07e2 0x3c03c80e50882) (w 0x1c843978013001a 0x10b400186d1101a 0x3600280010032 0x3e455860b0049)) (q (w 0x112009c00d0035 0x660d780670166 0x3b42b682bd0d51 0x24c00c8df1102a) (w 0x1afc00b87990dce 0x1b443a5823d1352 0x112a00cc03d0006 0x237c45388b501ba)))) (q (q (q (w 0x4c01e8019002e 0x4e0028001001a 0x44400383cb033d 0x1400080130012) (w 0x64400f86d2800f 0x8c07e81010052 0x250435883d30ce2 0x712009c6590db2)) (q (w 0x1dfa00bc02f0986 0x8b43ce81890156 0x161c00b89a91316 0xf24017802716f6) (w 0x2c4200bc5530006 0x25ec3f0859b096a 0x22e44d4845f0f3a 0xf4c38880031156))) (q (q (w 0x6e40dd8d6a8033 0xb407987b08037 0x1e3401586d30672 0x4c01188a5001e) (w 0x6c4d489410c16 0x5c01e85ab0032 0x1b4436c86b10e96 0x159c18280030cb2)) (q (w 0x4003800d000a 0x24c07388e4801f 0x15b434d806d02ca 0x150420584db027e) (w 0x10942148ac70322 0x399c4b880790746 0x63402f86bf0e8a 0x1c001823d007a)))))) (q (q (q (q (w 0x3400783d30ce2 0x14ea001c0050002 0x399c5218c2b103e 0x3c0018009007a) (w 0x340008005000e 0xf422882328003 0x5540008427032e 0x2001c00b0003)) (q (w 0x4400040058712 0x2600a8000800f 0x2005c38b0001 0x21cc000400d8fe2) (w 0xc0048082801f 0x1040eb4011800e 0x14078800100e6 0x5621389648027))) (q (q (w 0x55400a83ad10f9 0xf443786e710ce 0x1c00480010006 0x267c246847e802b) (w 0x11141d984fb0bfe 0x2a7421a81530892 0x126c379810307ee 0xf4c38887070ce2)) (q (w 0x1532007c00f001a 0x474102871b075a 0x126c00780870116 0x19c438387110e5e) (w 0x20dc43583d3101a 0x54039801310fa 0x1b9c433803d10de 0xc00680010ace)))) (q (q (q (w 0x2400380f1000a 0x21bc2938154801b 0x21f4406872f007a 0x3443c86e710ce) (w 0xc00380090002 0x361558b78800f 0x109c3a180ed033d 0x4002800910d6)) (q (w 0x1e4040800c8013 0xc000800710ce 0x162c00440038022 0xeb40aa40078002) (w 0x443e8867001b 0x4003803d10de 0x1c0018008800f 0xf4006886e8007))) (w 0x4433887d0006 0x2800b0872 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h28 h31 h32 h40 h55 h59 h61 h62 h79 h95 h96 h112 h117 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,Z1877,(R u125 Z2955 125)⟩,⟨⟨(R u15 Z309 15),Z4096,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1176 u95 95),Z2115,Z3447⟩,⟨(R u15 Z530 15),(R u82 Z1334 82),(R Z2300 u61 61),Z3716⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3900⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4023,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R Z3016 u126 126)⟩,⟨⟨(R Z348 u79 79),Z4117,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u32 Z1200 32),Z2170,Z3517⟩,⟨(R Z590 u28 28),(R (R Z1392 u95 95) u123 123),(R u112 Z2359 112),Z3787⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1737 98),Z2682,Z3920⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4043,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1072 u117 117),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z423 1),(R Z4144 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1239,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨(R u15 Z619 15),Z1455,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3828⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,(R u62 Z2755 62),Z3941⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),Z2077,Z3321⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,Z1285,Z2259,Z3635⟩,⟨Z654,(R u62 Z1507 62),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z924,(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4008 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R Z1899 u117 117),Z2965⟩,⟨⟨(R u15 Z317 15),Z4100,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3463⟩,⟨Z546,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u125 Z2308 125),Z3724⟩,⟨(R u15 Z737 15),(R u98 (R u65 Z1689 65) 98),Z2652,Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z384,Z4121,Z384,Z384⟩,Z1214,(R Z2191 u59 59),Z3536⟩,⟨Z606,Z1428,(R u112 Z2370 112),Z3794⟩,⟨(R u32 Z794 32),(R u98 (R Z1745 u66 66) 98),Z2693,Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u40 Z2017 40),(R u62 Z3194 62)⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,Z2231,Z3595⟩,⟨Z625,(R (R Z1473 u31 31) u61 61),Z2499,Z3835⟩,⟨(R u82 Z901 82),Z1789,(R u62 Z2768 62),Z3945⟩⟩,⟨⟨⟨Z276,Z4081,Z276,Z276⟩,Z1130,Z2088,Z3327⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),(R u112 Z2266 112),Z3644⟩,⟨(R Z667 u79 79),(R u62 (R u32 Z1513 32) 62),Z2598,Z3879⟩,⟨Z936,(R u98 Z1839 98),Z2912,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4012,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z983 18),(R u40 (R u34 Z1906 34) 40),(R u62 Z2972 62)⟩,⟨⟨Z329,Z4107,Z329,Z329⟩,(R u32 Z1187 32),(R u98 Z2145 98),Z3488⟩,⟨Z558,Z1369,(R Z2324 u111 111),Z3739⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1714 34),Z2664,Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,Z1969,Z3111⟩,⟨⟨(R Z403 u104 104),Z4127,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1227,Z2198,Z3543⟩,⟨Z610,Z1440,(R u63 (R u15 Z2398 15) 63),Z3805⟩,⟨(R u112 Z821 112),Z1763,Z2699,Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4053,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),(R u40 Z2030 40),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,(R u112 Z2250 112),Z3615⟩,⟨(R u15 Z632 15),(R u125 Z1492 125),(R Z2537 u117 117),Z3858⟩,⟨(R u82 Z907 82),Z1794,(R (R Z2804 u117 117) u126 126),Z3950⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),Z2096,Z3337⟩,⟨Z516,(R u82 Z1316 82),Z2273,Z3684⟩,⟨Z694,Z1534,(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨Z941,Z1852,(R (R Z2933 u59 59) u61 61),Z3990⟩⟩⟩,⟨⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u82 Z1000 82),(R u40 (R u34 Z1917 34) 40),Z2994⟩,⟨⟨Z336,Z4111,Z336,Z336⟩,Z1192,(R u98 Z2154 98),Z3495⟩,⟨(R Z563 u79 79),(R Z1388 u95 95),(R u62 Z2339 62),Z3773⟩,⟨(R u15 Z778 15),(R u98 Z1731 98),Z2678,Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4131,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1233 u96 96),(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨Z614,(R Z1445 u96 96),(R u112 Z2474 112),Z3814⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R (R Z2722 u55 55) u61 61),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4058,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2065,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z455,(R Z4159 u117 117),Z455,Z455⟩,Z1273,(R u112 Z2255 112),Z3619⟩,⟨Z650,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1800 34) 40),(R u40 Z2878 40),Z3955⟩⟩,⟨⟨⟨Z300,Z4092,Z300,Z300⟩,Z1156,Z2106,Z3432⟩,⟨Z522,(R u82 Z1325 82),Z2283,Z3697⟩,⟨Z718,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2630,Z3895⟩,⟨Z951,Z1867,(R u125 Z2943 125),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4005,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z963,Z1880,(R u125 Z2957 125)⟩,⟨⟨Z310,Z4097,Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),Z2116,Z3452⟩,⟨(R u15 Z531 15),Z1337,(R Z2301 u61 61),Z3718⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R Z3017 u126 126)⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,(R u32 Z1202 32),Z2172,Z3521⟩,⟨Z597,(R (R Z1393 u95 95) u123 123),Z2362,Z3789⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1739 98),Z2690,Z3921⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4044,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1074 u117 117),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1242,Z2223,Z3589⟩,⟨(R u15 Z620 15),(R (R Z1469 u31 31) u61 61),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,(R u62 Z2761 62),Z3942⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4063,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2080,Z3323⟩,⟨Z497,Z1286,(R u112 Z2261 112),Z3639⟩,⟨Z663,(R u62 Z1509 62),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z926,(R u98 Z1827 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4009,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z971 18),(R Z1901 u117 117),(R u62 Z2966 62)⟩,⟨⟨(R u15 Z318 15),Z4103,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3464⟩,⟨Z547,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2309,Z3733⟩,⟨(R u15 Z739 15),(R u98 (R u65 Z1692 65) 98),Z2653,Z3906⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4029 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,(R Z1955 u104 104),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,Z1215,(R Z2193 u59 59),Z3539⟩,⟨Z607,Z1429,(R Z2380 u126 126),Z3800⟩,⟨Z814,Z1746,Z2694,Z3926⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u40 Z2018 40),(R u62 Z3195 62)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,Z2232,Z3596⟩,⟨Z628,(R u125 Z1480 125),Z2511,Z3837⟩,⟨(R u82 Z902 82),Z1790,Z2776,Z3947⟩⟩,⟨⟨⟨Z277,Z4082,Z277,Z277⟩,Z1132,Z2091,Z3328⟩,⟨(R Z511 u66 66),(R u18 Z1305 18),(R u112 Z2267 112),Z3651⟩,⟨(R Z668 u79 79),(R u62 (R u32 Z1515 32) 62),Z2604,Z3880⟩,⟨Z937,(R u98 Z1840 98),Z2920,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u34 Z1910 34),(R u62 Z2977 62)⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,Z1189,(R u98 Z2148 98),Z3489⟩,⟨(R Z559 u79 79),Z1370,Z2329,Z3741⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1723 34),Z2665,Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,Z1971,Z3112⟩,⟨⟨(R Z404 u104 104),(R Z4128 u117 117),(R Z404 u104 104),(R Z404 u104 104)⟩,(R Z1229 u96 96),Z2200,Z3553⟩,⟨Z611,(R Z1441 u96 96),(R u63 Z2399 63),Z3806⟩,⟨(R (R Z824 u79 79) u96 96),Z1764,Z2710,Z3930⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4054,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),(R (R u40 Z2032 40) u48 48),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1264,Z2252,Z3616⟩,⟨(R u15 Z633 15),(R u125 Z1493 125),(R Z2539 u117 117),Z3859⟩,⟨(R u82 Z909 82),Z1795,Z2859,Z3951⟩⟩,⟨⟨⟨Z288,Z4089,Z288,Z288⟩,(R (R Z1153 u31 31) u55 55),Z2100,Z3339⟩,⟨(R u15 Z517 15),(R u82 Z1319 82),Z2276,Z3686⟩,⟨Z695,(R (R Z1548 u96 96) u126 126),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨Z948,Z1854,(R (R Z2934 u59 59) u61 61),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4020,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1007 82),(R u34 Z1922 34),Z2995⟩,⟨⟨Z342,Z4112,Z342,Z342⟩,(R u32 Z1196 32),(R u98 Z2157 98),Z3496⟩,⟨(R Z564 u79 79),(R (R Z1389 u95 95) u123 123),(R u62 Z2348 62),Z3774⟩,⟨(R u15 Z779 15),(R u98 Z1732 98),Z2679,Z3915⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,Z1052,(R (R Z2006 u104 104) u111 111),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1234 u96 96),(R Z2218 u111 111),Z3574⟩,⟨Z615,(R Z1446 u96 96),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,(R (R Z2724 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4059,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),Z2067,Z3317⟩,⟨⟨Z460,(R Z4160 u117 117),Z460,Z460⟩,Z1274,(R u112 Z2256 112),Z3620⟩,⟨Z651,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3864⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R (R Z2881 u55 55) u64 64),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4093 u117 117),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1158,Z2111,Z3437⟩,⟨(R u15 Z524 15),(R u82 Z1328 82),Z2294,Z3703⟩,⟨Z719,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2636,Z3896⟩,⟨Z952,Z1868,(R u125 Z2944 125),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,Z1882,Z2958⟩,⟨⟨(R u15 Z314 15),Z4098,(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z1178 u119 119),Z2117,Z3460⟩,⟨Z541,Z1341,(R Z2302 u61 61),Z3719⟩,⟨(R u15 Z729 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z3071⟩,⟨⟨(R u40 Z362 40),(R Z4119 u117 117),(R u40 Z362 40),(R u40 Z362 40)⟩,Z1211,Z2174,Z3524⟩,⟨Z598,Z1423,Z2364,Z3792⟩,⟨(R u32 Z789 32),(R u98 Z1740 98),Z2691,Z3922⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4045 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1075 u117 117),(R u40 Z2014 40),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,Z2226,Z3591⟩,⟨(R u15 Z621 15),(R (R Z1470 u31 31) u61 61),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3830⟩,⟨(R u18 Z891 18),Z1780,(R u62 Z2762 62),Z3943⟩⟩,⟨⟨⟨Z244,Z4079,Z244,Z244⟩,Z1126,Z2083,Z3324⟩,⟨(R Z507 u66 66),Z1288,(R u112 Z2262 112),Z3641⟩,⟨Z664,(R u62 Z1510 62),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z934,(R u98 Z1828 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4010,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),(R Z1903 u117 117),Z2968⟩,⟨⟨(R u15 Z320 15),Z4104,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1182,(R u34 Z2128 34),Z3465⟩,⟨Z548,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u125 Z2310 125),Z3735⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 (R u65 Z1694 65) 98),Z2655,Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4030,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z1958,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨(R Z401 u104 104),Z4125,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1218,(R Z2195 u59 59),Z3540⟩,⟨Z608,Z1430,(R u63 Z2394 63),Z3801⟩,⟨(R u112 Z816 112),Z1751,Z2696,Z3927⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u40 Z2021 40),(R u62 Z3196 62)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1259,Z2233,Z3613⟩,⟨(R u15 Z630 15),(R u125 Z1482 125),Z2512,Z3849⟩,⟨(R u82 Z903 82),Z1791,Z2795,Z3948⟩⟩,⟨⟨⟨Z281,Z4083,Z281,Z281⟩,Z1135,Z2093,Z3333⟩,⟨Z512,(R u18 Z1306 18),(R u112 Z2268 112),Z3665⟩,⟨(R Z670 u79 79),(R u62 (R u32 Z1516 32) 62),(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z938,(R u98 Z1841 98),Z2921,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z998 82),(R u34 Z1911 34),(R u62 Z2978 62)⟩,⟨⟨Z332,(R Z4109 u117 117),Z332,Z332⟩,(R u32 Z1190 32),(R u98 Z2151 98),Z3491⟩,⟨(R Z560 u79 79),Z1375,(R u62 Z2335 62),Z3756⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 (R Z1729 u2 2) 34),Z2670,Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,(R Z1984 u55 55),Z3113⟩,⟨⟨(R Z405 u104 104),Z4129,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1230 u96 96),Z2205,Z3559⟩,⟨Z612,(R Z1442 u96 96),(R u63 (R u15 Z2401 15) 63),Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z2719,Z3933⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4055,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R (R u40 Z2033 40) u48 48),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1265,Z2253,Z3617⟩,⟨(R u15 Z634 15),(R Z1494 u95 95),Z2541,Z3860⟩,⟨(R u82 Z910 82),Z1796,Z2872,Z3953⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4090,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2102,Z3341⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2277,Z3690⟩,⟨Z699,(R u32 Z1620 32),Z2623,Z3885⟩,⟨Z949,Z1860,(R (R Z2935 u59 59) u61 61),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4021,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u34 Z1924 34),Z3007⟩,⟨⟨Z345,Z4114,Z345,Z345⟩,(R u32 Z1197 32),(R u98 Z2160 98),Z3498⟩,⟨Z572,(R (R Z1390 u95 95) u123 123),(R u112 Z2356 112),Z3784⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1735 98),Z2680,Z3916⟩⟩,⟨⟨⟨Z172,Z4040,Z172,Z172⟩,Z1063,(R (R Z2007 u104 104) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z617,Z1447,(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),Z1770,(R (R Z2726 u55 55) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4060 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2070,Z3318⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,Z1277,Z2257,Z3632⟩,⟨Z652,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z917,(R u34 Z1802 34),Z2898,Z3957⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4094 u117 117),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1161,Z2112,Z3439⟩,⟨(R u15 Z525 15),(R u82 Z1329 82),(R Z2297 u61 61),Z3704⟩,⟨Z720,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3898⟩,⟨Z960,Z1872,(R u125 Z2945 125),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4007 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,Z1893,(R Z2962 u123 123)⟩,⟨⟨(R u15 Z315 15),Z4099,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3462⟩,⟨Z542,Z1355,Z2307,Z3722⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1669 1) 34),Z2647,Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u98 Z1949 98),Z3085⟩,⟨⟨Z381,Z4120,Z381,Z381⟩,Z1212,Z2185,Z3525⟩,⟨Z604,Z1424,(R u112 Z2368 112),Z3793⟩,⟨(R u32 Z791 32),(R u98 Z1742 98),Z2692,Z3923⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z1076,(R u40 Z2015 40),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1251,Z2227,Z3594⟩,⟨(R u15 Z622 15),(R (R Z1471 u31 31) u61 61),Z2488,Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,(R u62 Z2767 62),Z3944⟩⟩,⟨⟨⟨Z275,Z4080,Z275,Z275⟩,Z1129,Z2086,Z3325⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),Z2265,Z3642⟩,⟨(R Z666 u79 79),(R u32 Z1512 32),Z2594,Z3876⟩,⟨Z935,(R u98 Z1829 98),(R (R Z2911 u104 104) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4011,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),Z1905,(R u62 Z2971 62)⟩,⟨⟨Z323,Z4106,Z323,Z323⟩,(R u32 Z1184 32),(R u34 Z2134 34),Z3467⟩,⟨Z554,(R (R Z1367 u31 31) u59 59),(R u125 Z2319 125),Z3737⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 (R u65 Z1695 65) 98),Z2656,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u40 Z1965 40),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨(R Z402 u104 104),Z4126,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1224,(R Z2196 u59 59),Z3542⟩,⟨Z609,Z1436,(R u63 Z2396 63),Z3803⟩,⟨(R u112 Z818 112),Z1754,Z2697,Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4052,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u40 Z2027 40),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4153 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1260,Z2243,Z3614⟩,⟨(R u15 Z631 15),(R u125 Z1491 125),Z2513,Z3854⟩,⟨(R u82 Z906 82),Z1792,(R (R Z2801 u117 117) u126 126),Z3949⟩⟩,⟨⟨⟨Z282,Z4084,Z282,Z282⟩,Z1141,Z2094,Z3335⟩,⟨(R u15 Z513 15),(R u18 Z1308 18),Z2269,Z3670⟩,⟨Z671,Z1532,(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z940,(R Z1850 u104 104),Z2922,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4017,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z999 82),(R u40 (R u34 Z1916 34) 40),Z2989⟩,⟨⟨Z333,Z4110,Z333,Z333⟩,(R u32 Z1191 32),(R u98 Z2152 98),Z3493⟩,⟨(R Z561 u79 79),Z1381,(R u62 Z2337 62),Z3763⟩,⟨Z777,(R u98 Z1730 98),Z2673,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,Z1997,Z3117⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,(R Z1232 u96 96),Z2211,Z3560⟩,⟨Z613,(R Z1443 u96 96),(R u63 (R u15 Z2402 15) 63),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,(R (R Z2721 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4057,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),Z2064,(R u62 (R Z3202 u61 61) 62)⟩,⟨⟨(R u65 Z452 65),(R Z4158 u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1267,(R u112 Z2254 112),Z3618⟩,⟨Z643,Z1500,(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨(R u82 Z912 82),Z1799,(R u40 Z2875 40),Z3954⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2103,Z3385⟩,⟨(R u15 Z519 15),(R u82 Z1323 82),Z2281,Z3691⟩,⟨Z715,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2624,Z3886⟩,⟨Z950,Z1866,(R (R Z2938 u59 59) u61 61),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R Z3012 u126 126)⟩,⟨⟨(R Z347 u79 79),Z4116,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u32 Z1199 32),(R u98 Z2163 98),Z3505⟩,⟨(R Z588 u28 28),(R Z1391 u123 123),(R u112 Z2357 112),Z3786⟩,⟨(R u15 Z782 15),(R u98 Z1736 98),Z2681,Z3918⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R Z1071 u117 117),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4143 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z618,Z1453,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,Z2753,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4061,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2076,Z3319⟩,⟨⟨Z488,Z4163,Z488,Z488⟩,Z1282,Z2258,Z3633⟩,⟨Z653,(R u62 (R u32 Z1504 32) 62),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z922,(R u40 (R u34 Z1811 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4095,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1167,Z2114,Z3445⟩,⟨(R u15 Z529 15),(R u82 Z1332 82),(R Z2299 u61 61),Z3706⟩,⟨Z721,Z1659,(R (R Z2642 u119 119) u123 123),Z3899⟩,⟨Z961,Z1874,Z2948,Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
