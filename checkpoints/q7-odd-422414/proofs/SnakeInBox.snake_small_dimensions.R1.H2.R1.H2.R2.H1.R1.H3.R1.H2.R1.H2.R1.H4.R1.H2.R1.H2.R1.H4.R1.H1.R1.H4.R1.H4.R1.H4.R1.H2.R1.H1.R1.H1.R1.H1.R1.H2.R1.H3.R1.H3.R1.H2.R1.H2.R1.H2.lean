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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102266795671606) (lf 90119) (lf 90119)) (lf 7046832169) (lf 7315496973) (lf 136905641238745)) (node (node (lf 43433863553039) (lf 14630600794) (lf 43433863553039) (lf 43433863553039)) (lf 1450033) (lf 16443482325) (lf 3162419)) (node (lf 84023517546404981246148614) (lf 100617260679318) (lf 121510733455517) (lf 3391851)) (node (lf 1288081172622163990) (lf 1679555) (lf 9150634525732254580904) (lf 10201374744))) (node (node (node (lf 2617434119) (lf 117660227125306) (lf 2617434119) (lf 2617434119)) (lf 90068884478223274941366282) (lf 13893189774) (lf 208914457788476)) (node (node (lf 26939175854093) (lf 133056342933606) (lf 26939175854093) (lf 26939175854093)) (lf 132503030849681) (lf 972895731106496662) (lf 3440961)) (node (lf 119307817394325) (lf 11511308763640348606488) (lf 14765719712) (lf 3375481)) (node (lf 10805780625) (lf 98530627489893313900199942) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 900812294652502150) (lf 1597541) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 50033618214931) (lf 3244301)) (node (lf 12013707411) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3457359)) (node (lf 3959644179) (lf 1548349) (lf 1892455) (lf 3473791)) (node (lf 1482921) (lf 598087) (lf 63228563054643) (lf 13825064995))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 26941189316623) (lf 8929188018558074372242) (lf 3227941)) (node (lf 954848893111279762) (lf 499765) (lf 12765570287955624935450) (lf 3342685)) (node (lf 981886983751221386) (lf 499761) (lf 66527500755017) (lf 126453501706256)) (node (lf 100617059377319) (lf 58829979607051) (lf 7852679253) (lf 16643981347)))) (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 15906611405) (lf 136905574121688)) (node (node (lf 5301723143) (lf 15435874405) (lf 5301723143) (lf 5301723143)) (lf 7583703087) (lf 48934106587207) (lf 3506487)) (node (lf 118207768879239) (lf 12282282134) (lf 995415378645057692) (lf 3285391)) (node (lf 1318945) (lf 1876169) (lf 58830516477995) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 5302231057) (lf 3187075)) (node (node (lf 792713258540826760) (lf 16643981418) (lf 792713258540826760) (lf 792713258540826760)) (lf 1080961229026328744) (lf 1777753) (lf 3178821)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 417827) (lf 127007486189767) (lf 62129722695729) (lf 10469851164))) (node (node (node (lf 2885804043) (lf 868419) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 102158438002440724053245970) (lf 3244315)) (node (lf 14161207443) (lf 102816485367955) (lf 16711885001) (lf 3277139)) (node (lf 6107389979) (lf 499771) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 1876149) (lf 860233) (lf 1666395090623021106) (lf 14630469667))) (node (node (node (lf 86321394720907) (lf 136353267253326) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 6241820755) (lf 3162407)) (node (lf 1677910035) (lf 12148170901) (lf 121510733439131) (lf 3309923)) (node (lf 121506572181645) (lf 581699) (lf 108807751456828358694338600) (lf 136349106503696)) (node (lf 127005875314855) (lf 113813212455051) (lf 112434528969722038816768052) (lf 11677491246)))) (node (node (node (node (lf 1597579) (lf 126456051843126) (lf 1597579) (lf 1597579)) (lf 1400875) (lf 5302181903) (lf 1794235)) (node (node (lf 113809185431691) (lf 16107044965) (lf 113809185431691) (lf 113809185431691)) (lf 3288670225) (lf 12617996333166656897046) (lf 3391803)) (node (lf 819738705199775878) (lf 450585) (lf 6376054863) (lf 3482023)) (node (lf 2214797329) (lf 1026937276964864194) (lf 1630361895557480490) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 837765199679471754) (lf 7583932433) (lf 3293443)) (node (lf 1204243) (lf 63225610018867) (lf 48934106505241) (lf 3293509)) (node (lf 972865490711117960) (lf 1414163272302936090) (lf 827491) (lf 3416479)) (node (lf 1466531) (lf 127008023109831) (lf 16175169768) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 16241279043) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 133605361361107) (lf 3359007)) (node (lf 7748434236364146507923) (lf 6863008549520194945170) (lf 9150562459341049888920) (lf 3408215)) (node (lf 102814874558603) (lf 4094124061) (lf 127558852821190) (lf 100065222246416)) (node (lf 56628003282983) (lf 15638143177) (lf 134706483585203) (lf 15435874339))) (node (node (node (lf 112710479093899) (lf 126458199326806) (lf 112710479093899) (lf 112710479093899)) (lf 97318524477583) (lf 7852499029) (lf 3309867)) (node (lf 47832447000599) (lf 1098981675319574676) (lf 1810525) (lf 3424615)) (node (lf 8117414157133615939724) (lf 1630403) (lf 132506789404841) (lf 95667712540696)) (node (lf 127005875298439) (lf 981896882577490058) (lf 1117027414004498644) (lf 119858445107246)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 113813078204559) (lf 7315628093)) (node (node (lf 113811198697611) (lf 16643981413) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 119311441748119) (lf 3522875)) (node (lf 963870385950048390) (lf 991285) (lf 1802456) (lf 3506547)) (node (lf 2214830097) (lf 56630687948871) (lf 7315742765) (lf 10469531676))) (node (node (node (lf 84122371432583) (lf 14362894422) (lf 84122371432583) (lf 84122371432583)) (lf 3020251149) (lf 50033618231379) (lf 3482023)) (node (lf 3422773267) (lf 63225610002451) (lf 14564384969) (lf 3293511)) (node (lf 3959660571) (lf 12550824107) (lf 1876195) (lf 3359103)) (node (lf 1384611) (lf 7896134315035445444742) (lf 132506990739632) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 8707709976289488486540) (lf 133605092909203) (lf 3490079)) (node (lf 99516071190675) (lf 1482805) (lf 51133398278171) (lf 3391835)) (node (lf 120409073868939) (lf 103916399665309) (lf 1908841) (lf 117657408552976)) (node (lf 56628540137479) (lf 50033081294923) (lf 1099011914909499570) (lf 16107044899))) (node (node (node (lf 1140973579) (lf 136353804124246) (lf 1140973579) (lf 1140973579)) (lf 792729753094504590) (lf 16443416787) (lf 3457327)) (node (lf 3691175943) (lf 3691307031) (lf 12839352759550854397980) (lf 3211625)) (node (lf 2214780943) (lf 630857) (lf 136905372803241) (lf 13087473688)) (node (lf 1384489) (lf 7315497035) (lf 66528306077785) (lf 11677810734))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 860201) (lf 14832738507) (lf 136905574121688)) (node (node (lf 3154239499) (lf 131956025983066) (lf 3154239499) (lf 3154239499)) (lf 3288719405) (lf 14832803989) (lf 3277107)) (node (lf 100615582834835) (lf 12282380454) (lf 121510733389981) (lf 3457387)) (node (lf 1288081172622163982) (lf 1745091) (lf 9150666052578913616040) (lf 15369175064))) (node (node (node (lf 4764917767) (lf 119859250413626) (lf 4764917767) (lf 4764917767)) (lf 90068884532266470469812234) (lf 13893157006) (lf 1711431637323710524)) (node (node (lf 88520417992841) (lf 136354877866086) (lf 88520417992841) (lf 88520417992841)) (lf 132503030833297) (lf 118761685926038) (lf 3473729)) (node (lf 119307280490633) (lf 1531963) (lf 1859683) (lf 3408249)) (node (lf 88521156264080) (lf 98531217785703672605851654) (lf 131957302001836) (lf 10469810204))) (node (node (node (lf 1138699) (lf 1876163) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 63227757748243) (lf 3244303)) (node (lf 14161191059) (lf 102816619602099) (lf 16711885013) (lf 3490127)) (node (lf 6107127827) (lf 4094124085) (lf 57731273482279) (lf 3506559)) (node (lf 1876137) (lf 5973286983) (lf 1666395641519816786) (lf 13825761358))) (node (node (node (lf 13624500363) (lf 13825294414) (lf 13624500363) (lf 13624500363)) (lf 25841409253391) (lf 8929206032956583854226) (lf 3260709)) (node (lf 954862087250813074) (lf 958517) (lf 12765570287405265141786) (lf 3318163)) (node (lf 1286173) (lf 499745) (lf 66527500754985) (lf 9664544784)) (node (lf 96218610196615) (lf 99739700883462732043010058) (lf 7852679221) (lf 16644333688)))) (node (node (node (node (lf 1597575) (lf 119858981978166) (lf 1597575) (lf 1597575)) (lf 11879653513) (lf 14832738445) (lf 16712007896)) (node (node (lf 5301985295) (lf 15436914790) (lf 5301985295) (lf 5301985295)) (lf 62125695688721) (lf 48934106587159) (lf 3522871)) (node (lf 118209782161559) (lf 100617260679318) (lf 6376087639) (lf 3375473)) (node (lf 2214830105) (lf 1745101) (lf 1630362445917470794) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 12483117114) (lf 10134610055) (lf 10134610055)) (lf 837765199746654370) (lf 7583948873) (lf 3195139)) (node (node (lf 792721505079378060) (lf 133057014022256) (lf 792721505079378060) (lf 792721505079378060)) (lf 1080961228892078224) (lf 66526426882133) (lf 3195205)) (node (lf 972865490711134356) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 811043) (lf 113812943986823) (lf 7584194609) (lf 131951865233436))) (node (node (node (lf 5033287691) (lf 1597546) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 120410953392339) (lf 3375389)) (node (lf 12013756563) (lf 102816619585683) (lf 14564270233) (lf 3293523)) (node (lf 85232590957988797898440714) (lf 33539064504349) (lf 1612345298024710182) (lf 9663963152)) (node (lf 1026919682631073954) (lf 14564270279) (lf 16443662563) (lf 14631067738))) (node (node (node (lf 95117487743115) (lf 119861129461846) (lf 95117487743115) (lf 95117487743115)) (lf 1360112928808026126) (lf 7852433491) (lf 3309863)) (node (lf 1677910023) (lf 16443154611) (lf 14832853195) (lf 3342691)) (node (lf 6936696433977169445004) (lf 614467) (lf 108807751488355205353373736) (lf 85772107743256)) (node (lf 100617059360903) (lf 120410416439435) (lf 136905641320661) (lf 13087653934)))) (node (node (node (node (lf 1335443) (lf 12214681654) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 52232104534087) (lf 16242131130)) (node (node (lf 96216999387271) (lf 16108003440) (lf 96216999387271) (lf 96216999387271)) (lf 7583703081) (lf 12617996333166656798742) (lf 3440955)) (node (lf 963853893275631750) (lf 991287) (lf 778327) (lf 3359091)) (node (lf 270361) (lf 1630279) (lf 1941613) (lf 95667980976156))) (node (node (node (lf 13355901063) (lf 13825065027) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 7583899665) (lf 3326211)) (node (lf 1812127763) (lf 63225878454323) (lf 66526426882073) (lf 3342661)) (node (lf 1269787) (lf 1414162721943142426) (lf 860261) (lf 3441021)) (node (lf 1859747) (lf 118211393151111) (lf 132506990739632) (lf 11678277678))) (node (node (node (lf 9597722763) (lf 16241942642) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 133604958691475) (lf 3408159)) (node (lf 15944596496403) (lf 8929061901273753084066) (lf 1794139) (lf 3424599)) (node (lf 120407060603019) (lf 499765) (lf 127558852821158) (lf 102264245534736)) (node (lf 30239724199943) (lf 14564270217) (lf 16309313747) (lf 15436374118))) (node (node (node (lf 112710479126669) (lf 14362165334) (lf 112710479126669) (lf 112710479126669)) (lf 96218744414351) (lf 7852433429) (lf 3326251)) (node (lf 3691175955) (lf 1499191) (lf 6241869909) (lf 3457383)) (node (lf 8117414155484147122316) (lf 1663171) (lf 136904835915977) (lf 100065759117336)) (node (lf 6715398561535624495238) (lf 1679437) (lf 1103514964915290292) (lf 11677769774)))) (node (node (node (node (lf 1543626759) (lf 12482797626) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 13893189830) (lf 208914994790492)) (node (node (lf 113811198697607) (lf 16644874360) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849709) (lf 119311441649815) (lf 3350935)) (node (lf 1253401) (lf 335897) (lf 14765719712) (lf 3309941)) (node (lf 88521223381137) (lf 47834057990151) (lf 7584194637) (lf 13087506460))) (node (node (node (lf 92919001391241) (lf 14630469699) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 63227757764691) (lf 3514795)) (node (lf 5570256915) (lf 63225878437907) (lf 16711885015) (lf 3342663)) (node (lf 6107144219) (lf 12550824091) (lf 1908965) (lf 3383707)) (node (lf 1417379) (lf 8486430125394151096454) (lf 1990771) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 133605361344659) (lf 3522847)) (node (lf 117108257235091) (lf 434227) (lf 50033349713947) (lf 3440987)) (node (lf 981870491076804746) (lf 103916399599773) (lf 66528037642343) (lf 119856431841296)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 2007157) (lf 16107462768))) (node (node (node (lf 1140973575) (lf 14630559834) (lf 1140973575) (lf 1140973575)) (lf 96768768688270) (lf 14295916693) (lf 3522863)) (node (lf 5838659591) (lf 30239992635415) (lf 14832853205) (lf 3309929)) (node (lf 1812127759) (lf 696397) (lf 136904835670185) (lf 113259898847256)) (node (lf 335911) (lf 761933) (lf 8121131113) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 15906480331) (lf 16712106216)) (node (node (lf 5301723147) (lf 133055537627226) (lf 5301723147) (lf 5301723147)) (lf 3288719401) (lf 16443416725) (lf 3309875)) (node (lf 118207768879251) (lf 12282380438) (lf 14832803997) (lf 3244397)) (node (lf 1288081172622131214) (lf 1679561) (lf 59930565173323) (lf 126454038577176))) (node (node (node (lf 4765048839) (lf 12483076154) (lf 4765048839) (lf 4765048839)) (lf 102816082665643) (lf 113813011087502) (lf 3129438)) (node (node (lf 97317584773263) (lf 16107044970) (lf 97317584773263) (lf 97317584773263)) (lf 132503030800529) (lf 118761685827734) (lf 3522881)) (node (lf 119307817394313) (lf 33539064487979) (lf 63229100089443) (lf 3424633)) (node (lf 319523) (lf 98531217821732469624815622) (lf 130307430383788) (lf 15369207836))) (node (node (node (lf 1006739467) (lf 15435874371) (lf 1006739467) (lf 1006739467)) (lf 11879686315) (lf 63228026183699) (lf 3227925)) (node (lf 10403111059) (lf 100617462112403) (lf 14564368537) (lf 3211601)) (node (lf 3959644171) (lf 4094124077) (lf 1612345848116297798) (lf 3539327)) (node (lf 1482925) (lf 7047028807) (lf 1666395641519816754) (lf 14362001443))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417126) (lf 8929206034056095482002) (lf 3309861)) (node (lf 954862087519248530) (lf 7852171285) (lf 121510733439179) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 401441) (lf 66528037642313) (lf 131951059927056)) (node (lf 127005338443943) (lf 99740291233316286277107722) (lf 8121131093) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 12214640694) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 15906480269) (lf 1990875)) (node (node (lf 81605370723237347941498886) (lf 868453) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288702993) (lf 47834326425623) (lf 3211577)) (node (lf 118209782145171) (lf 450613) (lf 6376087631) (lf 3408241)) (node (lf 2214830097) (lf 1876173) (lf 1630362445917470762) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 783720904639398026) (lf 5302198289) (lf 3227907)) (node (node (lf 792721505079378056) (lf 136355548954736) (lf 792721505079378056) (lf 792721505079378056)) (lf 1466419) (lf 48934106603545) (lf 3227973)) (node (lf 972861642219094152) (lf 1414163272303001642) (lf 1035953273856082082) (lf 3375485)) (node (lf 1368227) (lf 127008023060679) (lf 1657386792527921200) (lf 133051376877596))) (node (node (node (lf 2885902347) (lf 16107044931) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 133605092925651) (lf 3391773)) (node (lf 14161240211) (lf 133603213631667) (lf 16711884953) (lf 3342675)) (node (lf 102814874558611) (lf 4094124085) (lf 128108608643271) (lf 10939924496)) (node (lf 1368103) (lf 15638012103) (lf 16443662547) (lf 1876003))) (node (node (node (lf 112709673787531) (lf 14362124374) (lf 112709673787531) (lf 112709673787531)) (lf 97318524510375) (lf 6241853525) (lf 3162411)) (node (lf 3691192343) (lf 16443220149) (lf 14698569931) (lf 3359079)) (node (lf 8117288054694580748428) (lf 680003) (lf 136905372803303) (lf 10200834072)) (node (lf 127005875364007) (lf 981897982156300482) (lf 136905641320629) (lf 113261375242286)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 58827026571307) (lf 43435743043599) (lf 7852630109)) (node (node (lf 113809185431687) (lf 16241279077) (lf 113809185431687) (lf 113809185431687)) (lf 7583703057) (lf 12617996332616565440534) (lf 3473723)) (node (lf 963870386017198226) (lf 8120623129) (lf 778319) (lf 3391859)) (node (lf 270353) (lf 47834058006599) (lf 7584194667) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 1513271052682756168) (lf 3350935)) (node (lf 3422740499) (lf 32439284424723) (lf 14564384981) (lf 3162439)) (node (lf 1946378259) (lf 12685107379) (lf 893029) (lf 3473789)) (node (lf 368681) (lf 127007486173319) (lf 16175169712) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 16643981379) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 133605361377491) (lf 3440927)) (node (lf 10182981059645284720658) (lf 8929043885775664726162) (lf 52233044189267) (lf 3490135)) (node (lf 120409073885339) (lf 499757) (lf 127558852591782) (lf 13087408144)) (node (lf 56628540203047) (lf 15638012041) (lf 16309182643) (lf 868387))) (node (node (node (lf 918828891648401546) (lf 131955757547606) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 14564368595) (lf 3359023)) (node (lf 5838659603) (lf 3691405351) (lf 6241869901) (lf 3539303)) (node (lf 2214813719) (lf 1728707) (lf 136904835915945) (lf 102264782405656)) (node (lf 8486285992611741450374) (lf 630859) (lf 1117027413064843444) (lf 15369355310)))) (node (node (node (node (lf 2617368583) (lf 13087752250) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 113813011087502) (lf 208914994790460)) (node (node (lf 783705509597364358) (lf 15435907174) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524493969) (lf 118211661586583) (lf 3375425)) (node (lf 5972893719) (lf 991273) (lf 1802400) (lf 3342709)) (node (lf 10805813401) (lf 56630151012359) (lf 7584194605) (lf 113260167282716))) (node (node (node (lf 110511187435657) (lf 14631329882) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 63228026200147) (lf 3547567)) (node (lf 5570453523) (lf 92484965266054652776169490) (lf 14564384921) (lf 3244363)) (node (lf 50029725442067) (lf 12550758555) (lf 1941733) (lf 3408255)) (node (lf 1482915) (lf 8486466154191170060422) (lf 64329148555347) (lf 1597475))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 26941189349415) (lf 8929206034056162730178) (lf 3178789)) (node (lf 99516339626131) (lf 4094074931) (lf 12765570287955625001034) (lf 3490139)) (node (lf 981886983818403986) (lf 103916332548268) (lf 62129454243913) (lf 9664503824)) (node (lf 88859811084653856798556166) (lf 50033081278475) (lf 8121131123) (lf 16241279011))) (node (node (node (lf 3154255887) (lf 15369715802) (lf 3154255887) (lf 3154255887)) (lf 96768768655502) (lf 14832836821) (lf 3178801)) (node (lf 5838921751) (lf 1396146124410372118) (lf 14832853197) (lf 3342697)) (node (lf 6375563279) (lf 11953940565911115726914) (lf 9150666052579048063176) (lf 117657945423896)) (node (lf 7046766631) (lf 893005) (lf 8121131097) (lf 133052584837166))))) (node (node (node (node (node (lf 1204359) (lf 113261912113206) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 13758980237) (lf 16712106200)) (node (node (lf 3154239495) (lf 136354072559706) (lf 3154239495) (lf 3154239495)) (lf 3288719377) (lf 1761367) (lf 3424567)) (node (lf 100615582834823) (lf 100617260679318) (lf 14832738461) (lf 3260781)) (node (lf 1288081172219478030) (lf 1745097) (lf 59930564976683) (lf 10201415704))) (node (node (node (lf 11208302727) (lf 15369453626) (lf 11208302727) (lf 11208302727)) (lf 96218878664843) (lf 7583948877) (lf 3162371)) (node (node (lf 720655664502898824) (lf 16241279082) (lf 720655664502898824) (lf 720655664502898824)) (lf 797232803100295312) (lf 118211594469526) (lf 3547567)) (node (lf 720660063086346376) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 352291) (lf 118211393167559) (lf 1974385) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 15436636262) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 102157552558725185994768402) (lf 3211543)) (node (lf 12013723795) (lf 133602945179827) (lf 136903762026649) (lf 3162451)) (node (lf 6107127819) (lf 4094124061) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 1876141) (lf 729161) (lf 1666395641519685682) (lf 14362632278))) (node (node (node (lf 9887797121270329483274) (lf 133054732320846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899417102) (lf 1744981) (lf 3326245)) (node (lf 1237015) (lf 12685058227) (lf 14832853203) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 175925887369248) (lf 66528037642281) (lf 133050571571216)) (node (lf 100616656707719) (lf 120410416455883) (lf 8121131061) (lf 102266258800686)))) (node (node (node (node (lf 1335435) (lf 15369420854) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 1695823) (lf 1990843)) (node (node (lf 96216999387275) (lf 1876074) (lf 96216999387275) (lf 96216999387275)) (lf 7583703085) (lf 12617996333166656897094) (lf 3359035)) (node (lf 118209782145159) (lf 450601) (lf 778331) (lf 3457393)) (node (lf 270365) (lf 1876181) (lf 1630362445917274154) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 837764100167843978) (lf 7583948817) (lf 3260675)) (node (node (lf 792721505079361672) (lf 136355683172466) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284441139) (lf 66526426882121) (lf 3260741)) (node (lf 972865490711134344) (lf 1414163272303001626) (lf 1089996469384528034) (lf 3391869)) (node (lf 1400995) (lf 118210990497927) (lf 132507057856689) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 16107724912) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 118211795902611) (lf 3522845)) (node (lf 14161436819) (lf 133602945163411) (lf 136903761928345) (lf 3359063)) (node (lf 120407060603027) (lf 4094124077) (lf 128108608413863) (lf 95667175669776)) (node (lf 30239724216359) (lf 13490512009) (lf 16443662515) (lf 1876131))) (node (node (node (lf 95118293049483) (lf 15369683030) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510351) (lf 5973385237) (lf 3244331)) (node (lf 5838675991) (lf 16443154581) (lf 990912328639266970) (lf 3408231)) (node (lf 8117414157133615939732) (lf 811075) (lf 132506789404873) (lf 10939990040)) (node (lf 127005338427527) (lf 927853687049044106) (lf 136905641074869) (lf 117659421818926)))) (node (node (node (node (lf 873787397950750854) (lf 133053121708086) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831877675) (lf 12322848423038629232654) (lf 7852630077)) (node (node (lf 113811198713999) (lf 16242221170) (lf 113811198713999) (lf 113811198713999)) (lf 91882494582086001678942224) (lf 119311441748167) (lf 3506491)) (node (lf 963870386017198214) (lf 434201) (lf 14832836769) (lf 3424627)) (node (lf 2214830105) (lf 56630687899719) (lf 7315742797) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 1728595) (lf 3449251)) (node (lf 5570224147) (lf 63225878470707) (lf 136903762043093) (lf 3211591)) (node (lf 1946378251) (lf 12685107371) (lf 958565) (lf 3539325)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 16175136944) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 16644595832) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 120410953375891) (lf 3473695)) (node (lf 86321931657363) (lf 8929061900174174208146) (lf 51133398278219) (lf 3359067)) (node (lf 120409073868947) (lf 499741) (lf 127008761233574) (lf 113259361976336)) (node (lf 56628003266567) (lf 1663051) (lf 133605898215603) (lf 1335402))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 96768768688294) (lf 14832804051) (lf 3440943)) (node (lf 47832446984211) (lf 3691405335) (lf 6241869853) (lf 3178857)) (node (lf 2214813711) (lf 1859779) (lf 136905372803273) (lf 10201096216)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 2039929) (lf 126455514972206)))) (node (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 90067113590792198824411146) (lf 113813011087502) (lf 208914994659388)) (node (node (lf 927820697673220230) (lf 131956831289446) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030849705) (lf 118761685926086) (lf 3408193)) (node (lf 119307817394327) (lf 991257) (lf 1769632) (lf 3252619)) (node (lf 10805813393) (lf 56630687883271) (lf 110016382146554406048989228) (lf 117658213859356))) (node (node (node (lf 900812294115631238) (lf 1876035) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 63228026216531) (lf 3383707)) (node (lf 10134659219) (lf 92487031301390908245950482) (lf 136903762043081) (lf 3342667)) (node (lf 50031738724379) (lf 846779546229620890) (lf 2007269) (lf 3441023)) (node (lf 1417385) (lf 1646665) (lf 64329148555315) (lf 1597603))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 26941189349391) (lf 8043744303020015894674) (lf 3195173)) (node (lf 99516339658901) (lf 7852171315) (lf 12765570287955625000986) (lf 3539291)) (node (lf 981886983818403978) (lf 103915929829532) (lf 62129454243881) (lf 15369109520)) (node (lf 88859811120682653817520134) (lf 58829174300683) (lf 66528306159701) (lf 16241680498))) (node (node (node (lf 5301739535) (lf 126458467762266) (lf 5301739535) (lf 5301739535)) (lf 96218677297294) (lf 16443449557) (lf 3211569)) (node (lf 47832446984199) (lf 100617327796375) (lf 14832853149) (lf 3359083)) (node (lf 1288047087359016974) (lf 1646787) (lf 8855486620552901755048) (lf 119856968712216)) (node (lf 401449) (lf 7315628109) (lf 1693419988130267224) (lf 136351119769646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3a458c455093d 0x1512459c2950512 0x151a45ac36906de 0x1bb245bc1a50356) (w 0x1cec32848b98e76 0x19da45dc69d0ca3 0x1a7233bc6f10e4e 0x22ec1b348bd8e76)) (q (w 0x23060a48180917f 0x1a92461c0970841 0x1c9c39246a58c7a 0x108a462c6a10e4b) (w 0x1cec33a48c78056 0x232e2ad85fe9193 0x233631f87390c49 0x1c82467c73b0e71))) (q (q (w 0x156c46585451172 0x1a3e39d868e91a3 0x6dc35886e30cc9 0x18e437948d386fa) (w 0x1c8246bc54b11ab 0x233e4658625119e 0x106a33ac8bd0ce9 0xe4c20d48d9893a)) (q (w 0x23761d8841a91b7 0x108a46fc2090b05 0xfa41c848e180ba 0x239602c842091c7) (w 0x108a32dc63d0cb5 0x75413248e7812a 0x23ae3a1862491d3 0x195a476c6590c76)))) (q (q (q (w 0x1092477c6790e22 0xd1c3d548f18726 0x23d61c9842291e7 0x39c18248f780ee) (w 0x23ee0e6830a91f3 0x99a47ec1490305 0xec443f48ff8432 0x1ca4340490190d6)) (q (w 0x6dc15f865d0d03 0xf342a785809207 0x241e1f4841a920b 0x24262f3834d0c39) (w 0x1a72485c0270081 0x1c7c322490d8d1e 0x7b42a946418c82 0xd9c45d81848c8b))) (q (q (w 0x2446265851e921f 0x5a489c4cd0a3d 0x1cb248ac8390f8e 0x1c4436049178c7e) (w 0x1b0e37286c28d83 0x1a7a31bc6370d0d 0xd9c343c72f0e62 0x53c0a980169233)) (q (w 0x1b5e39d86d69237 0x1a4248ec63b0d2d 0x247e32986918e62 0x208a48ec91d0db9) (w 0x246e40e87bb1236 0x1f2e41e87cb002d 0x246c0aa814d02a2 0x248636b872c9237))))) (q (q (q (q (w 0x1eee40e87bb002d 0x21aa39fc73f0c49 0x19e2491c50d0a22 0x340ae49258c72) (w 0x144c42c415d82be 0x1f3c00b415f8a2a 0x1a2631d86888f9f 0x1954369c7270da5)) (q (w 0x1b3a494c493124f 0x1edc00b46cf8e76 0x1c443a047b7900a 0x19e631286791257) (w 0x18f433d492d84d2 0x202418988788cf7 0x24c60f6830a925f 0x1962499c7310e5d))) (q (q (w 0x1304303463b8c76 0x1a34395865e926b 0x1f1c0e5468d836e 0x1aa41be47c790de) (w 0x6dc31a8666926f 0x6b40d8830a8c6b 0xdc41ba84a68ccf 0x24ee39886d89273)) (q (w 0xec421146d18da2 0x24fe3608656927b 0x250643a856d10e1 0x1fba4a1c0990845) (w 0x17404e49458a26 0xef24a3c4230836 0x144c437494986e2 0xdcc20183909297)))) (q (q (q (w 0x6124a6c51d0836 0x1924a7c7ef1252 0x254620184fd02ba 0x21aa4a9c5150fd9) (w 0x10824aac5130a1e 0x7b42aa495787d2 0x256e289883892b3 0x18c4aec1ed04fd)) (q (w 0x2642118421077a 0xd9c45e873892bf 0x22f61ab87398c4a 0x25863d68347105d) (w 0x1ea24b1c3570f25 0xddc2ab496586ae 0x92c13b496786e2 0x221a4b4c29b0b6a))) (q (q (w 0x156c2a4496b8a1e 0x25be28a886892db 0xc8644c868d0641 0x1a363d987eb002d) (w 0x199e49c8667002d 0x1ece41a87c3002d 0x9ea072c2e901c9 0x25c604c87c38452)) (q (w 0x7d24b9c44f0945 0x173c16b41f5835a 0x4e43d345cf85d6 0x1b943a149759052) (w 0x61232cc6590e87 0x14fc302497791da 0xb2c18249798a76 0xf442db497b8206)))))) (q (q (q (q (q (w 0x25fe31c870e92fb 0x1c8437fc73b0dfd 0x260e1da84229303 0xcc24c2c5590b6d) (w 0x1c5a4c3c3510432 0x1cec38947178e4e 0x26262c985b48e77 0x108a4c5c3b30845)) (q (w 0xdd4250498d8136 0xdcc20d498f86e2 0x1bfc396499186e2 0x245c38949938b16) (w 0x16542da88748e27 0x14f42d249178b26 0x265e0198422932b 0x189a4ccc90d065d))) (q (q (w 0xc32e899b8e52 0x85410d899d836e 0x26863988714933f 0x16d24d1c73b0e41) (w 0x86413549a58502 0x26a62c985b0934f 0x1c5638a87310ddd 0x18fc2ac86ed0a8d)) (q (w 0x1bb61e9803e8c7f 0xd9a4d5c3131151 0xd2433ac2670cea 0xab418049ad850e) (w 0x18a431380028603 0x18a61f584208c4f 0x1872386c9330e19 0xd421149af8bb6)))) (q (q (q (w 0x26ce2ee85c69363 0x1e324dac245045d 0xcc24dbc3110626 0x8643ff490d921a) (w 0xc4c3f249b99062 0x18f631e86989377 0x187a34cc5930c41 0xd4430f49bd8bba)) (q (w 0x27060ea854a937f 0x1a8a4e1c68f0e59 0x84413f46398c72 0x18e631c870e938b) (w 0x106a387c31310ad 0x1c4438149c7874e 0x9ea388c6950e07 0x9ea4e4c247049a))) (q (q (w 0xadc19749cb840a 0x1c063988700939b 0x1c4619887110b19 0x16da4e7c63d0659) (w 0x1ca436349d18502 0x1b1e1be84470d52 0x274e3fd82870ec9 0x274a4eac25b0512)) (q (w 0x165431049d39166 0xe9c25a839093af 0x12924ecc4a70946 0x14624edc4b9074e) (w 0xe444eec47508ee 0x1bc24ecc9db13b2 0xec421246f18e4e 0xe4427e85188e4f))))) (q (q (q (q (w 0x278627e839093bf 0x129a4f1c4fb0a31 0xe424f2c031006a 0x71415549e788fa) (w 0x16d4106858093d3 0x12e41c849eb8b62 0xecc25349ed896a 0x27c6264839093df)) (q (w 0x2692250c9ed0941 0x139425049f38b26 0x11dc1c844a18806 0x27de27d89e093eb) (w 0x18824fcc5590c15 0x1c0c2c749939326 0x1de43b7801693f7 0x27f625d851e8edf))) (q (q (w 0xdf4001899b0d51 0xabc15a899c8d53 0x6e60dc80169337 0x27fe3ad842f1105) (w 0xe141c584d10a3d 0x216c28588589403 0xa042dc49239246 0x1fbc28587f09407)) (q (w 0x165427b8620940b 0x14b629c852c940f 0x128a504c3cb0771 0x26641b34a0b88aa) (w 0x283620580a89333 0x11cc200824311a5 0x187c3108319063a 0x192c396816502ce)))) (q (q (q (w 0x144c07781808487 0x28461628304941f 0x1cf2509c7310ca5 0x189426e8a159276) (w 0xf641ee86a8942f 0xd5c09d82429433 0x247c1984243831e 0x287609c8a0f1437)) (q (w 0x169250fc4bb0945 0x16542c545a58812 0xa41e780409443 0xf3e2b685b68053) (w 0x230436cca130db1 0x1aa2509c14909c2 0xe42511c4410872 0x2612512c4cb098a))) (q (q (w 0x130c4f84a278502 0xf6c09d84e093e3 0x16c412885a49453 0x4e40c04a2b8b6e) (w 0x1d1c0c6876a945b 0x28c61d884a6945f 0x251a4e5c9cb04fd 0x2392519c423005a)) (q (w 0x19640c148e580c2 0x1b9438c46598c4a 0x1b5238cc6dd0b86 0x23b40c046898d12) (w 0x28de03f8976946b 0x61220fc077083d 0x60251cc491124e 0x154a494c0fd1252))))))) (q (q (q (q (q (q (w 0x1b5251dc1e90ae2 0x124c3a1c6250e86 0x28fe47688c0947b 0x1cc4520c73d0c49) (w 0x291630d8a438e5e 0x1cbe39787310e79 0x28f2359c6b306f9 0x24ac379473d81fa)) (q (w 0x42c3b846f38c4a 0x28f634386209257 0x1b52523c0910841 0x1cbc31046d58dca) (w 0x120428c472f8c4a 0x68428f4a4988fe 0x293631e87449497 0x1a2a199c6250666))) (q (q (w 0xd443c9468b8d4e 0x29460d0809c949f 0x294e24f80330945 0x2956210802f0835) (w 0x147252bc351065d 0x12a428c4a598312 0x297634582fc94b7 0x127a52fc4a90c15)) (q (w 0x127a530ca530776 0x29541de4a638952 0x12ec30343bd8836 0x299e25d851894cb) (w 0xc0c182803103e9 0x29ae07e818094d3 0x1d3a536c4090a31 0x6843b84a6f885e)))) (q (q (q (w 0x29ce459831f14e3 0x151253ac70b0b5a 0x3241824a778ab6 0x1ab6356837c94f3) (w 0x15442a980350771 0x29f61da855694f7 0x237e2a888df0aad 0x15fa53fc56d0c05)) (q (w 0x41c1824a818412 0x2a160cf874e9507 0x133424980ef0ee1 0x5242704a878952) (w 0x10bc54285209513 0x2a1627884f70f26 0x1dc2358c6b106f9 0x1d043124a8b863e))) (q (q (w 0x152c0fe856a8e83 0x12ec53041fd8a8a 0x15142ac85b0951b 0x1b7637286dc951f) (w 0x1fea372ca4d0c49 0x2982526c7f7119e 0x1b941974a91896a 0x26ec18f892a9527)) (q (w 0x26ee254851e9257 0x28563128a1509bd 0x2a5628e847d0a3d 0x127a54bc5590bfd) (w 0x15b42d84a998762 0x2a760e685469537 0x242a54fc07f0305 0x304072490b840e))))) (q (q (q (q (w 0x14b60d9852c81cb 0x7ca16bc1b105ad 0x14fc2f841f3835a 0x117e1ba845e8be3) (w 0x14ba2f9c53f0be5 0xdc41dc452f8366 0xb560d882d48773 0x8aa231c37508c5)) (q (w 0x6bc117422b835e 0x8b60d7822c845f 0x118222ec37508b9 0xdd4232446186ea) (w 0x7de0d681f688cb 0xeea482c53b1209 0x6c416943bb86e2 0xb460d882d085a7))) (q (q (w 0x8c22fac53f0be9 0xdcc1f84231835e 0xfbe1b983ee87e3 0x15f21f6c37307d9) (w 0x14ec2bf457d8a76 0x160e29d85828aff 0x16022d1c53d0b45 0x6c42e745818a76)) (q (w 0x26d60d789b48b9f 0x882504c3711411 0xda41d24221834e 0xf961b583e4874b) (w 0x88a1f1c36b07c5 0x14cc2b44223834e 0x15ae299856a8ad3 0xb022f4c5370bd1)))) (q (q (q (w 0x6a415f42c18352 0xaf60d482bc857f 0x167a0edc1a503b5 0xdb4223459f8a6a) (w 0x11261b68448888f 0x77a10fc1a7043d 0x6940ee41df834a 0xe8e1b483a283bb)) (q (w 0x14a21d0c3690741 0x6ac29345298356 0x14ae0d5852a8a4f 0x240a460c50f1181) (w 0x1f8419049038352 0x2a8628285188643 0x257a4a8c50712a1 0x69c4cf495f8022))) (q (q (w 0x28661b58a18933f 0x288a250c3730941 0xe144a64a2386da 0x276649c89d89547) (w 0x253a543c513150d 0x18c40014945928a 0x18ce31980028c63 0xa315c62b0005)) (q (w 0x18bc001462d8c5a 0x18be32e81b68007 0x6da32ec65f036d 0x198c0db465f8cc2) (w 0x6de33281b68cc3 0xdf2331c6ab06f9 0x1d14312437d8d5e 0x1936398864c8c4b)))))) (q (q (q (q (q (w 0x1b9a327c6a70c9d 0x1ca435a46658e52 0x19a639486688d4f 0x18aa336c7290cd9) (w 0x1cac32e462b8e56 0x198e39586628cbb 0x197a316c71f0c59 0x1c7c356465f8e3e)) (q (w 0x1ab638487068d57 0x1982001c7090005 0x1c241be46618e12 0x1abe37186b886fb) (w 0x18c235ac6e30d95 0x1b8c35846318dc6 0x19ce34d86728d63 0x5a319c69b0c65))) (q (q (w 0x6f400b41ad835a 0x6ce0d98016837b 0x5a0d7c1af002d 0x6ec00b41b18362) (w 0x1a6e3e980168377 0x5a35cc7df002d 0x1e4400b46cb8fb6 0x1b9e3f180168dc7)) (q (w 0x5a383c7d7002d 0x240e540178e9a 0x3e00781ca8013 0x72a009c0130395) (w 0xdbc29441cb8f7e 0x149e1b785268a53 0x14a2295c36f0a55 0x14c429345298a62)))) (q (q (q (w 0x14ae298852a8a4f 0x14b2384c8430f9d 0x14e4297471f86ee 0x1ca610489048a5f) (w 0x72a0d9c3770365 0x211c34d41cb9086 0x1ae642986b88d37 0x1b8a365c84f0d95)) (q (w 0x215c37346e38f36 0x1c1e42587068dcf 0x29aa00bc755002d 0x143c509472b8a26) (w 0x1d1620589508e63 0x28723a6c00512bd 0x144c39e47918316 0x1efe1c68aa28e7b))) (q (q (w 0x1f3e25784ab0d61 0x105a3e9c4030a31 0x1b04271849502f6 0x1cfc3a0893b0da6) (w 0xd4454947d79482 0xab42828793027e 0x165453a851c8fb7 0x16da3efc7f90ab6)) (q (w 0x265412881bf0b02 0x1fec421c9eb0fc7 0x1ffc3ed88cd0fbe 0x1fc43f587f50722) (w 0x1f6e3fb8a050fce 0x1e4c3efc13f14ad 0x290434885190a0a 0xe4450287db0986))))) (q (q (q (q (w 0xab43f887eb0fea 0x164c4f547db8fce 0x1cb450386210ff6 0x4fc1a8832f0d1e) (w 0x1fd427885050f26 0x181c15687f90a32 0x1fd41c887db096a 0x183c3f385d90fe2)) (q (w 0xe4452487eb0a5a 0x18723edc7eb0fea 0x25fc49985ad06c2 0x1f6a482c7411482) (w 0x1fac3fa839113ba 0x9c0fa47db8c1a 0x3c00481b0804f 0x1dc40a48a0e929f))) (q (q (w 0x14744a8c189033a 0x1a443ef87930a0e 0x28144758a410c76 0x257e3f887df8fde) (w 0x108403b850f12ed 0x31c346818907d2 0x294c530851f01ce 0x2a2a503c7eb0946)) (q (w 0x257c5038a13897a 0x176430782ad0fce 0x1fc43ed87eb0a5a 0x281e278851c92bf) (w 0x1fb250ec50f0fe1 0x1dc1eb83db083a 0x29260a4818309c6 0x141c26f813f0f25)))) (q (q (q (w 0xe4c5244a5789e2 0x12a40c487ef091e 0x29ac24b8a4894d7 0x295c28e85190312) (w 0x23ac31d86d50dba 0x1f9c28784370ff2 0x1f6c3ff895f0c1e 0x12ec3ef495f8fe2)) (q (w 0x183c15687e70c0e 0x1f6c3f5852d0bb2 0x2902296c95f0fe2 0xf6c50b47df9276) (w 0x1f9618287e4942f 0x23ac36a849101e2 0x117c3b880c9019e 0x12ec26687ef140a))) (q (q (w 0x14b421b86070952 0x3c63ed838b12be 0x234a296c4090b69 0x11bc11c81ff078e) (w 0x59c19885ad0bfe 0x18f44bf872502ca 0x1cdc39a87330c9e 0x4fc2ad85950c3e)) (q (w 0x28ac3c987fb06a2 0x1fcc3fa84f10a0e 0x1fe41f987b10fd2 0x70416c85810a32) (w 0x62430785f50fce 0x1f6c1c587f70a3e 0x293211cc7ff0bb6 0xf1e25487f10a1e)))))))) (q (q (q (q (q (q (q (w 0x11be2b0856311a5 0x186c2ff834f09e6 0x233449987210c3a 0x27ac2c9850f1482) (w 0x17d43f382d9078e 0x1ffc11c84a90c1e 0x1ec43f487f30fea 0x1f6c1f9838b0fee)) (q (w 0x8e607885db0fe2 0x187c396850f1199 0x13c4283879306a2 0x176c3ed85190fe2) (w 0xf1e30787e701e2 0x141c2b1ca4f0c3d 0x13dc4df464f89e2 0x193c28e89510f26))) (q (q (w 0x2334475872d0c76 0xf1c25d87ef140a 0x1f6c11c860f0fce 0x3c607885db0fe2) (w 0xd9a11cc8cd0d39 0xca42c743c78d4a 0x13842c386228c9f 0x1a4449d89330662)) (q (w 0x1f6e31886848c47 0x257e3a180ef0921 0xef2078c60d01e1 0x4ec39549bf87ce) (w 0x105c49f81829493 0x293e02e83f0927f 0x1fb252bc4230836 0x9444ca4a6b9532)))) (q (q (q (w 0x1d0253ac5b10b6e 0x1fe43fd8a210e06 0x11442268a049547 0x3ec07a863288a3) (w 0xd5431a4aa5830a 0x2aa61eb8420954f 0x4fc3efc7df09c1 0x1f9c27885050f26)) (q (w 0x24842704aab87b6 0xd4427b813f0c42 0x2abe2f58a7e955b 0x2ac61cd83950d51) (w 0x1dc4559c31f0ffd 0x2ade26289f1156b 0x1fe43f68aab0a32 0x183c3f587f50722))) (q (q (w 0x1cba555c60d0fe2 0xd4455cc7fb0b2a 0xab45494abb8ff2 0x106c53a854d0bb2) (w 0x120427883d71576 0x1e4c09f835108ee 0xa041b34abb8a0a 0x1a9428f85b50312)) (q (w 0x164c2ca86df0ff6 0x4fc55d8aad09c2 0x13c4282879306a2 0x2aac55b85190ff2) (w 0x1fac3fa839101e2 0x18343f8860f0fce 0x143425a8a6a9557 0x1fc45558451140a))))) (q (q (q (q (w 0x1fd41c880f10c1a 0x13dc51444518fd6 0x29ae0cf8a6e940b 0x13c428389630e5d) (w 0x28f651e83668e5f 0x1472537c0c908bd 0x2ade2838aab833e 0x1fb2386c70d0c39)) (q (w 0x2aee1eb83db11ba 0x214044842b1445 0x188c16f82be957b 0x18c41a4832f0d0a) (w 0x3ec26d84d70fce 0x124c247860f01ea 0x23ac39e86910daa 0x16ec3d887e91482))) (q (q (w 0x1fb420d839307c2 0xb7e3f783d707b6 0x135e22486330d99 0x234a26dc3951445) (w 0x4ec5074623842e 0x2b06103803e957f 0xcc255ccab90ff1 0x290439786910b0e)) (q (w 0x4fc283879306a2 0x13c43ef85070f26 0x11442838793027e 0x1cbe30787e70ff2) (w 0x3c43fc8abb05bd 0xb7e39785190952 0x16d436f8281078d 0x2ae427083c78b26)))) (q (q (q (w 0x258c0a484f7155a 0x624268819d0f26 0x146428e82df1426 0x11441c587ff0e5e) (w 0x28aa16fc60f0fce 0xd4455c872f8ada 0x1f7e27885070f26 0x1f7a561c7f50a3a)) (q (w 0xab418247df8fea 0x6240778944958b 0x2b1e3b880770fde 0x16dc2c982811479) (w 0x2b1a51ec56d0b62 0x1f7c28c84a9099a 0x1fb4210841b0726 0x1fe41eb83db1576))) (q (q (w 0x165455647df9586 0x1cbc3c987fb1577 0x2b1e3fc87f50a0e 0x2ab451e85950ff5) (w 0x240a51ec34909ee 0x110418883170636 0xcc419784e3042e 0x194c0a486911276)) (q (w 0xd2451e879312a2 0x299c26687ef0ee2 0x6243ef8ac70a32 0x183c3f382df1586) (w 0x3c43fc85bb0fe6 0x18343f840f188a2 0x129a078c0f105bf 0x183450e445188b2)))))) (q (q (q (q (q (w 0x24cc30f40f181e2 0x187c49084de8fbf 0x290251ec351027e 0x165452247df8fbe) (w 0x186c2ca87f89587 0x1ffc2ee87fb1486 0x143c27880f10ffa 0x1fd41c884fb0fe2)) (q (w 0x6fc2c04ac78fd6 0x1fd44f58a750b4a 0x161430d4ac9958e 0x1cec49984dd0b86) (w 0x177439087230dae 0x4ec36b84de8b0b 0x16142ff84af0486 0x10fc3fc8a750ab2))) (q (q (w 0x1ec43f487f30fde 0x1fc4282879309e2 0x1ff43ff85dd09f6 0x1fac3fa839101e2) (w 0x24ec5024723958e 0x1fb43fc8ac79482 0x11f456487231532 0x1fc4282879308ee)) (q (w 0x1fac3fa839109f6 0xe4427d87f10a1e 0x108a391c7eb0fea 0xfc402e80051292) (w 0x120430387229593 0x1fac3fa839108fa 0x12bc24747238a32 0x3d407d84151432)))) (q (q (q (w 0x1b5431d8a350306 0x290449d84e311d6 0xd5c48c861e9597 0x29cc48cc5dd09ee) (w 0x29ec3fb4a738312 0xb40d64acd8ab2 0x23e615688f8959f 0x12cc07781911471)) (q (w 0x257e254895e95a3 0x6743c9813b1595 0x2b2e0c487b10fe6 0x288232cc07f0cb1) (w 0x177429288cb1302 0x2b4603f8ad09303 0x2a2a569c191141d 0x2a7a565c43f1596))) (q (q (w 0x1b8414b84f90272 0x165c32e86350cfe 0x7fc11f83190b2a 0xd241b3861f0c3a) (w 0x189434e872d0cb6 0x6243d887f3119a 0x13dc51e4ad58bba 0x16742cd88d2947b)) (q (w 0x2b6615685c495af 0x2a2a56dc9330c39 0x1fd41c88723098a 0x25da56ec7ff0fd6) (w 0x10dc2514adf81de 0x2b8e2ed860695c3 0x1c8a572c3990a89 0x1fd41c88add0986))))) (q (q (q (q (w 0x13dc26f47238fd6 0x6745454add8276 0x1d3c568877095cf 0x1e4a568c19f033a) (w 0x2462539ca7315ce 0x16d43c98ae98502 0x1fec28c84090a0e 0x1c8c28f818914e6)) (q (w 0x3c43fe87ff0fe2 0x1b6e38b86da94e7 0x2b3238cc71909b9 0x161438c85ff0a4a) (w 0x10fc3fc852f07b6 0x17743f687eb0fde 0xbc25345858ffa 0x147427885848e33))) (q (q (w 0x1ffc50980f10952 0x154a2c2ca730fe2 0x165430d4acd839a 0x127c064846295d7) (w 0x1c142cf4aed894a 0x2bbe2b785508e0b 0x1712578c5591351 0x14bc2a84af38a46)) (q (w 0x2bde1d6855095eb 0x105a57cc3cd0b61 0x2bee1cd84930036 0xfba57ec10b0949) (w 0xbdc15e4aff880a 0x2bce1568af29603 0x171c15682f70fc9 0x39c0c047e581ce)))) (q (q (q (w 0xffc1fb858a9607 0x1f963f28490960b 0x2baa583c6350df9 0x3940964aeb8bba) (w 0x155c1e685529613 0x2c361db84a49617 0x187a587c3af0721 0x24cc2e384df064e)) (q (w 0x1cfc52087171276 0x10ec3f2432789e2 0x147428c8ad50952 0x1b4c3ff85dd0fde) (w 0x1f96269873f0e2e 0x158e27884ff0ac5 0x1ff256ac3d114e9 0x24cc2b187f90fca))) (q (q (w 0x1ffc3fe85dd1482 0x2b44193851c8ac7 0x1fc421f8a3d0f26 0x1ffc3fe85dd0ac6) (w 0x274a193c7e70fde 0xd241b3831f14e2 0x2a2a2b1c7ff0312 0x1f963ff85190996)) (q (w 0x1ce251ec60d064d 0x2b5428f4a718692 0x1fbc3f2850912a2 0x28f43f883850fce) (w 0x196c19380f1070e 0x193c27043278c4a 0x1fe455c83db0b2a 0x24ec51e87f10fce))))))) (q (q (q (q (q (q (w 0xc9c3fd8a410e02 0x18943528563140e 0x1844193c7e7064e 0x13cc565851c8ac7) (w 0x1fc421f8a1709e2 0x1fbc3ff87f90ac6 0xe6424745638ffa 0x158c30783268c9f)) (q (w 0x90e27b8242864f 0x6843c988b31179 0x2b5a2b1c189033a 0x187c2f385e5063a) (w 0x284c28c47e58c42 0x1f7a4a8c7ff064e 0x254427884ff12c6 0x1f7e3ff87fd0bba))) (q (q (w 0x161451ec4b90a3d 0xe1c1d68aec8b0b 0x2b2e57385089517 0x145c5398385070e) (w 0x1ffc193840f0b0a 0x14622c2c7df12a2 0x28f407847df8972 0x128a51ec3270b0a)) (q (w 0x12e43ff84551256 0xc9e193858501e2 0x15be1c2856f14e9 0x2b2a495c0e715c1) (w 0xe1c1c287ff064e 0x254451e858501e2 0x16165358508864f 0x1f9a4a8c4370b8d)))) (q (q (q (w 0xb341814a3d8c22 0x29ce042818694d7 0x140628185010721 0x2b2e32f866f0441) (w 0x154c2a8803503e5 0x110c07a849495a3 0x2c462bb839095cf 0x12de25f84b70721)) (q (w 0x29ea57bc57315ed 0xe42589c5510796 0x182a263c4cf098e 0x15dc30544cf8ada) (w 0x2c5e1a48366962b 0x188258cc6fb03f9 0x1cb41ab88bd0b56 0x1afa2d5c189119a))) (q (q (w 0x16ac3fd46bf8c66 0x1e4c2788b150a3e 0x146427e872309fe 0x87a2d5c3270fe2) (w 0x170a58dc62f0cda 0x29ca58ec73f0e2e 0x110c49b8627028a 0x12441cd83950876)) (q (w 0x18443f380ef150e 0x12a43d887e90fe6 0x18ec266877107e6 0x1fd44f888eb0daa) (w 0x12ec3f787f10fd6 0x16ae3fe83270b56 0x15223d8c2cb0615 0xbb42f947f38ab2))))) (q (q (q (q (w 0x2c7e278851894e7 0x2c861c3838b0e45 0x17ca591c40314cd 0x186a592c57f0382) (w 0x1cb45428a170b7a 0xf6c3fe88cd1546 0x1fe43fd85950b56 0x2a16193860b0ada)) (q (w 0xe4c1cc8aed0fdd 0x1c042c58593151e 0x1cfc5208aa30de2 0x134c54287f70a4a) (w 0x16ac3fc83db0ffa 0x10fc3274a859642 0x13344af87708c9f 0xc9c25d87ef087e))) (q (q (w 0x16ae2d587fd150a 0x181a327c7430c9d 0x3b40c0495f8bda 0x147c2c28518950b) (w 0x2c8426980f1070a 0xc9c2d580f10992 0x29d216fc5ab05be 0xb7c3fd85858aee)) (q (w 0xc9c2d580f1070a 0x14ac332862e85bf 0x16ae1eb88da864f 0x1372547c3d70835) (w 0x1b3c36b848f0b56 0x2a8e0ba84de8d9f 0xef2593c3b10aa1 0x60a594c41b0796)))) (q (q (q (w 0x14942a24b2b80ee 0x23741c987f7165b 0x17bc3034b2f8836 0xa5c32e867e9663) (w 0xecc46384a48cff 0x15e42b681f4918f 0x2cae0998b2a9667 0x2cd61c383a715d9)) (q (w 0x1ada06dc0db01a1 0xa4c31a4b378cc6 0x3f40c24b39851e 0x2cf616d89029677) (w 0x7ca59fc3930a89 0x1c6c2f44b41805a 0x1dc211471b8d62 0x2d1620189e69687))) (q (q (w 0x128a5a3c3cd0835 0x16c25a4c459021a 0x16141c84b4b880a 0x237452784228b0b) (w 0xe9c52b4a4f8762 0x1f8e20287e2969b 0x29d25a7c14909bd 0x1f8c4f54b4b9696)) (q (w 0x10925a8c3bd0fc7 0xf3453a4b5387ae 0xe143068a5716ab 0x27d620189f496af) (w 0x13ba5acc6830579 0xf242a244198832 0x2d760f88a7c96b7 0x2d7e0f883b50aa9)))))) (q (q (q (q (q (w 0x2a625b0c47508c5 0x2d8e1d884a50192 0x2d9606680c51461 0x2d9e2a883d111bd) (w 0x7ca5b4c5750c15 0x15d43024b6b840a 0x2dbe21f849096db 0x162a5b8c43f091d)) (q (w 0x1fba578c54515e2 0x17745264adf95be 0x1dc0c98ade96e7 0x27b41e587710846) (w 0x147c55b8723144a 0x1fac3fa82df0fda 0x116424f4b75833e 0x1d0c5434b77874e))) (q (q (w 0xe4c55a84bb0fde 0x2a1e16f87ed0846 0x28e6077843f1471 0x1fbc25d8a130ffd) (w 0x2b7a509c4a91472 0x284c3fe80f10972 0x1dc43f88a8700ee 0x3bc1c989449427)) (q (w 0x12ec1f387ef0836 0x12a43fa87eb13e2 0x62428c8ab3128b 0x1dc28e819d0ee2) (w 0x6240ce8a13150e 0xb7c3f685190a3a 0x289456f8770950f 0xf2c211807713da)))) (q (q (q (w 0x2a1c28387230a3e 0x1fac3fa82df0fda 0x147c51287710322 0x2dd43a787eb0fea) (w 0x12523a7ca870a0e 0x1ff2559c4dd0da2 0x1f9c559843f0c1e 0xe9c3f780ef0e62)) (q (w 0x108421183d70726 0x1dc439182df0fda 0xe9c46389468fcf 0x1dc43f3807715be) (w 0x1d3c0c48517033a 0x141c27f87230fe2 0xb7c3f68a8709e2 0x1d0c5b8474f96ea))) (q (q (w 0xe1429788de8e87 0x1ffc4f58b728fcf 0xb7c3f684bb0762 0x1fba543c4a90fea) (w 0x10241c98a870e86 0x12a428483850f7e 0x1fb4590851f0a3a 0x1d0e3a787f105be)) (q (w 0x1fb452683b10fcd 0x1ffc3f587f505be 0x155c0528a328fcf 0x10143f1852f0b6a) (w 0x2912559c4230836 0x1f9c5598a870b26 0x12e44f687ff0bba 0x1fd416f87ed0976))))) (q (q (q (q (w 0x1fc427b85bb0fd6 0x12a43a1874f0f26 0x1ffc2668a128fcf 0x1cb44b1861f0bba) (w 0x1f9c3f7843f0d9e 0x13dc16f87ed0952 0x6243a787930fe2 0x27e43ff46cf8e86)) (q (w 0x24cc3fc8aeb165e 0x1fec39f8a410de2 0x100c3c987f109ee 0x1b3c28c874f0a12) (w 0x1f9e16f87ed1642 0x15643fc86f3165d 0x100c53687e70b62 0x1b3c28c874f0a12))) (q (q (w 0x1bce16f87ed1642 0x2ae23f3c91d0661 0x1e4c3f884f712c6 0x2ba43ff491d8e9e) (w 0xef448e84cf0b6a 0xe1453684030de6 0x62436785190a12 0x1fb459087f10e86)) (q (w 0x1d3c3c987eb05be 0x13bc4768b2a8d9f 0x106c2108189092e 0x27b427e83e70a3a) (w 0x1fac3fa82df0fda 0x1d0e275841a8de7 0x1fb427e87230796 0x25123f8c6cf05be)))) (q (q (q (w 0xf9c3b8842100ee 0xb7c3f689f1099a 0x24760c487eb0fea 0x2c841c2856309a1) (w 0xf2c57a45638ff6 0x29342b1872307a2 0x147448e87ff0bba 0x12a42dd87eb0fe2)) (q (w 0x1c8a2b1c6cf0de6 0x25143b847eb95aa 0x13f428e8189099a 0x1fc61f3842100ee) (w 0x34472846109dd 0x1fc426881a1013a 0xf9c28e8a550842 0x158c3f5838509fa))) (q (q (w 0xb7c3f68b210de6 0x25da2b1c6cf0b76 0x106c250807701ce 0xb7c3f683a70846) (w 0x13f439181890fea 0x2ae41a88a3c8943 0x1464278874f0f26 0x17fa379c6cf0ac6)) (q (w 0x1c942a285c30912 0x149439f86f10e2e 0x15bc51587f70ab2 0x2c543ff85dd0ff2) (w 0x1c8c37984a10fde 0x158c28f851909fa 0x2b7a244c7f50d9e 0x6243b8842300ee))))))))) (q (q (q (q (q (q (q (q (w 0x147425c84cb0796 0x1fb459085090a32 0x3c41c2874f05be 0x1ff430684890ffa) (w 0xe9c24f40f18912 0x12261e58a5685bf 0x16c2250c63d0661 0x155a2b1c3910812)) (q (w 0x1542367c3b11466 0x120453946f38ada 0x1d3e23f85f28e47 0xc0a3f5c2ed0c09) (w 0x3240d647ed866a 0xecc25247f18062 0x201c21787508feb 0x1fe618f88188fef))) (q (q (w 0x2b5a3fdc21104f5 0x10822b2c5650ace 0xb8c30f45678132 0xa1431747ff86a6) (w 0x243458b491d8506 0x18c24a2c349121b 0xe424b1c143028e 0x1464509c5070a0a)) (q (w 0xa0c14281b69467 0x4c00787b6947b 0x9c45b54a4d901e 0x245264a73805a) (w 0x2a1e049827c949b 0x1092559c29b04f5 0x11d422f4ab58132 0x272c0fb827e9573)))) (q (q (q (w 0x2bd605e890295bf 0x9fa4f0c47d13c1 0x154a590c27d136a 0x11d45374b2b83ca) (w 0x138c368848e94df 0x29364078a4c965f 0x5ba5b5cab71449 0x82c0144b73829a)) (q (w 0x2dca5bac0a70156 0x8240fb4b7381ba 0x2dee0f2827696f3 0x2df609d850f0305) (w 0xd444c389c313ad 0x2b5656a87e29387 0x2c963058b250c0d 0x182238ac7150b85))) (q (q (w 0x197c35e46098bb6 0x127c3f884a496ff 0x232c4d185c29703 0x151c12e858c9347) (w 0x25fc46a87030b5a 0x2d8425247358e6a 0x2e1606381b09707 0xeea5c3c5990c39)) (q (w 0x2e2625384a30796 0x8dc4ce4b8b88ae 0x2e3e0f68308971b 0x2e460d781ad04fd) (w 0x10841d8806315bd 0x8240f94b938846 0xd9a5cac5510aae 0x12920ccc3470332))))) (q (q (q (q (w 0x2e5e1d989ef08ea 0x2e525ccc3b10aad 0xb5c1824b9b8762 0x2e7618481f50382) (w 0x26725cfcb83094d 0x170a0e8c1d703a2 0xe9c5924ba18a4a 0x176c38685ac9747)) (q (w 0x1c3630586070ab2 0xe825d2c9791135 0x171a59bc369166e 0x19ec13245c79342) (w 0x14ec593888a974f 0x125c2114ba98a72 0xdbc298899c9757 0x1afe35f83e2975b))) (q (q (w 0x15525d7c3d70b21 0xf3425245558762 0x2b8c30f4bb187a2 0x2e74016830895c7) (w 0xb40178556973b 0x2ed61438b169767 0x108a5dbcaa90b1d 0xd9a5dcca75079a)) (q (w 0x15b42a949f393e6 0xabc1a6832c9777 0x198c3628434855f 0x10d61e68948869b) (w 0x181a12cc259001d 0xf2c4a446638902 0x4f406981648d8b 0x4f629285c481a7)))) (q (q (q (w 0x207c5dec42f0ea5 0x22c03e8756977f 0x254e4a980f09783 0x9aa5e1c4bb02bd) (w 0x22c4bb46798cf2 0x24b60ea892c978b 0x1e725e3c0fd0921 0x1eaa5e4c81f0272)) (q (w 0x18925e5c82d0272 0x2f361a489cf939e 0x2f3e10f86310ce1 0x225c00780090d71) (w 0x3c00487ba97a3 0xf6c55d4bd3904e 0x6bc0d682769577 0x2f560e5800f0012))) (q (q (w 0x9ec13b8059159d 0x2f4e0098bd2959f 0x2f5e19f860f05a9 0x118a5eac01317a9) (w 0xda274c4e908ee 0x2c2c1dc4037876a 0x2f661c985568773 0x20b25edc47708bd)) (q (w 0x1bac2944bdd977e 0x27b428f4bdf8c6a 0x2f8e22c8b8897c3 0x219a5f2c1eb0615) (w 0x17743b34be78bba 0x2fae2ee888497d3 0x2f5a5cfc60f173d 0x20425f6c33f018e)))))) (q (q (q (q (q (w 0xf645114bef8a4a 0xcf413f43d987ba 0x1d6205807497e3 0x2fce1c283870a11) (w 0x2fd642f842f0ebd 0x4425fbc5b31029 0x9f25fcc4a314a6 0x2a1a5fdcbb303de)) (q (w 0x14bc2a941e383c6 0xc413e4a878c1e 0xf445404bfd8056 0x182a5ffc6050c0e) (w 0x17cc23f83871502 0x62428f4c0197fe 0x301613683029807 0xa24603c55b0b59))) (q (q (w 0xb6c05a8b009813 0x302e2bc85b69603 0x1632606c29f0b6d 0x864607ca410e02) (w 0x304e1ed84e09823 0xc2404c809b1709 0x151260ac27d0606 0x1c1dd47158e2a)) (q (w 0x160a60bc46315da 0x8642c64c1987a2 0x30762ba85529837 0x307e26489bf13e1) (w 0xef44a4840314ad 0x149446b87409843 0x308e01a8b8091af 0xb5a612c2550b69)))) (q (q (q (w 0x174617585d1019e 0x2452613c2eb0605 0xf345304c298cce 0x16c13b4c2b893e) (w 0xc0c06382d6985b 0x2645c942d78612 0x30b6616827c9727 0xb5a617ca250a3d)) (q (w 0x82413e47ed8fda 0x10d42114c31841a 0x2ee61c28bb89867 0x30d61c283f10841) (w 0x182a542c18b1509 0x30e624f8c37879a 0x30ba61dc4ff0a39 0x22c4034c3d8a0e))) (q (q (w 0x14be1bb852e987f 0x29ba3f8c3750fe1 0x3342744a6f8932 0x169629e85a489d3) (w 0x2d12540c53b1501 0xdd44fa4b4586e6 0x2a262878a8893eb 0x253a5b9c35916e5)) (q (w 0x144c5e3494f8026 0x2dbe2858b6e978f 0x28a25f2c10f17c9 0x143c56e4a298a1a) (w 0x2a7e28a8a9e95bb 0x23f2502c50d1409 0x144c57348fd8a1e 0x2afe0c58abe95cf))))) (q (q (q (q (w 0x2eb259dc5131675 0x12fc61c4bad8356 0x1efe1c587be9873 0x193a38dc5370e35) (w 0x145c9464f8a1a 0x2f3e0d38bce9727 0x2bea5ffc97917fd 0xe144df4afb8a22)) (q (w 0x2b5e29a8ad6937f 0x1592597c50b165d 0x143c51c45658a66 0x7460d281d09473) (w 0x2a92237c53308dd 0x14543eb4aa58a26 0x45400381168faf 0x45e0e5894e822b))) (q (q (w 0x2cd24a7c50b16e1 0x18445cf4b71897e 0x285e2868a16973f 0x232620c3470e71) (w 0x2f4a046c62d0c86 0xac38c4643904e 0x2f4e0f583088e33 0x2de2621c5250a8d)) (q (w 0x76a622c0350a9e 0x92c11741db804a 0x106a623c277185a 0xe144ca4c49886a) (w 0x31361cc85489897 0x313e03b81cd04f9 0x16ca295c6eb0a55 0x12922d9c53b0a7a)))) (q (q (q (w 0x311c2da4c518776 0x3156015830898a7 0x2ffa625cc4b0b01 0x30d44a44c5783da) (w 0x316e031842098b3 0x160a62ecc570611 0x14722c1c5531616 0x2c1c2b44c5f968a)) (q (w 0x18141758304960f 0x318e0098b9098c3 0x2400780130dcd 0xee42ab4c659136) (w 0x319e2ee88768773 0x56a634c3db0b21 0x248430f4c6b818a 0xf54020492195ba))) (q (q (w 0x31b6275851887ab 0x8b419f4c6f8836 0xc12638c00d018a 0x25f428c4c738216) (w 0x31de21f85c298eb 0x225a63cc50713d9 0x219a63dc89b0bba 0x1ac263ec767085e)) (q (w 0x4c0d944338866 0x31fe29c8009001e 0x45a640c1ed0b05 0x4c0d64c838586) (w 0x321e23c85f2990b 0x2212644c5dd1155 0x2c6a645c7ad09ee 0x69c0288c8d846e))))))) (q (q (q (q (q (q (w 0x38607082f0991f 0x2062648c9f10a31 0x149453b4c938bba 0x325e2408b24992b) (w 0x14945724c9994ce 0x2d1e5a3857e95cb 0x2ca659483710835 0x294a339c6730d65)) (q (w 0x4d43194c9b88aa 0xa8413d4c9d826e 0x32860198308993f 0xc40f38c830609) (w 0x7b44b38a869947 0x329e062833e994b 0x17ca62ac02d18a9 0x9fa654c2cd0586))) (q (q (w 0x16842da4cab83d6 0xc12657c9f1195b 0x32c6165833f018a 0x16da659c26d0b6d) (w 0x4341824c4b9896 0x32de0f68302996b 0x26f262dc05b18b5 0x262430e4a439486)) (q (w 0x32ee2b885b69973 0x182a65ec157159d 0x17fa65fc6050e9e 0x159656b8565095e) (w 0x17742ad87350c39 0x1b0c20b47358b2a 0x139420d4cc191d6 0x143c3bf4cc3893e)))) (q (q (q (w 0x331e28a877a998b 0x4c00780090e0d 0x240d74cc9911e 0x243d94ccb8026) (w 0x333642f8013001e 0xc0a33bc67704d1 0x4e43d04ccf858a 0x334e0c188fd19a3)) (q (w 0x16c2568c56d15a1 0x21fa66ac53b0a7a 0x5246684cd78a4a 0x33661ed873099a3) (w 0x336e07e80ed0ef9 0x337640082191025 0x308a66fc0e70945 0x1e5a611c0050016))) (q (q (w 0x3bc4104ce18276 0x3bc4044ce38eea 0x23f2672ccdb0ee6 0x5a673c26711de) (w 0x2434d4ce9801e 0x33ae445800f0026 0x339a5e8c01317a1 0x2e9c3124ce780fa)) (q (w 0x33b61fd86a8974f 0x33be1e683d11161 0x2e3249fc515127d 0x33c613482650092) (w 0xd9a679c1391509 0xad417e4cf58512 0x7ec17181b6856b 0x4240d74cf78a6e))))) (q (q (q (q (w 0x11fc2f84109820a 0x14fc29d860288ff 0x16c029825899f3 0x204c0ea889c80a7) (w 0xaa212cc26911fe 0x33ee05580a70416 0x248267ec1930f09 0x1382490c35709ee)) (q (w 0x94405547e78fce 0x13c40b84cff84ae 0x52403e81829a03 0x106c5aa83909a07) (w 0x339a5aac86f1072 0x179c1934ce78432 0xd4c55343278bba 0x17a459c871c954f))) (q (q (w 0x41c1844d0585c6 0x16ec16b4d0783e2 0x17742f38bde9a13 0x29f25efc61d0bcf) (w 0x30c42c14a7d83de 0x17ec30e4d0b8aa6 0x11a436345fb8b5a 0xfac52344d589aa)) (q (w 0x291e04a89828d8f 0x2eba686c0771551 0x76c2a34baf8422 0x22e4334855b14ee) (w 0x23c3e141db8c5e 0x3446381858c9a1f 0xee2689c09904f5 0x2b6c34f4d159766)))) (q (q (q (w 0x1fc61f587f095b7 0x181268bc1450c4d 0x16d42bf4d198ada 0x346e30286070992) (w 0x307268ec4cd0c0d 0x197c3824c1d83ca 0x1c164f986208cbf 0x16324f9c595181d)) (q (w 0x18924c4c7031312 0xe1c5aa44a18942 0x32e25aac839077a 0x147a607c72d0502) (w 0x1d643cf8b6b96d6 0x32e60c48195031e 0x19842f086c9088d 0x5040a485c50b92))) (q (q (w 0x2f3454989a1042e 0x161268fc3491482 0x21bc28c89bf09f6 0x1a1c0cc45859072) (w 0x1d643cf89d7052a 0x14640d0819d09e2 0x13342c288750a3e 0x1df468f815f12aa)) (q (w 0x24bc187830d0622 0x1f1443688710a4a 0x202443b82b70692 0x34862548b1e8d0f) (w 0x1c3414a8a4b0eb1 0x133430589410b2a 0x20e44378cb89a47 0x2a4c17b8a349973)))))) (q (q (q (q (q (w 0x524188877d1972 0x2024306886b12aa 0x32e43be4d258692 0x15046914cb98326) (w 0xc443be88730d0e 0xd244048d25125e 0x73417e46879042 0x18842c384e09a47)) (q (w 0xcc403b87fa9a4b 0x23b437287fb8306 0x196c31e87fa8dcb 0x349e50389d691db) (w 0x34a60d084cd0255 0x189a695c0f90c4d 0x34b60a081450112 0x34be328868f0ff5))) (q (q (w 0x2de2698ca250a41 0x176c4a84d33805a 0x34d62bb85b692a3 0x16da69bc2b71525) (w 0x29c269cc8751282 0x164c4d74d3b8512 0x152c1e2856a9a7b 0x10241c84d3f8a8e)) (q (w 0xe424bec5b512fa 0x18344354d418ade 0x5ec17e4d438292 0x50468b4d4584d6) (w 0x73c6a3c62f1a2f 0xabc6a2834f03a6 0x1a2c33d8333065a 0x2a5a6a2c6250c7a)))) (q (q (q (w 0x164c28c85b10952 0x1cb44de861d09e2 0xcb4349868f0e4a 0x2a5e0798d2a8d27) (w 0x147c28e84fd13e1 0x35264f8851e9a57 0x35224e7c219139d 0x352e28e8d498a0e)) (q (w 0x353604380830c61 0x15a26a7c21304c9 0x8f412085ad0792 0x90623e897c847b) (w 0x2a222b4c8ef04cd 0x23b443986df07b6 0x16d26a8c8210292 0x16845884d538542))) (q (q (w 0x16e2588c5b50b6e 0x2cf269ec6051a7a 0x2cf6198832d0172 0xc0c6168bfd1709) (w 0x347a5fec1ed171e 0xcae195861d0bc6 0x300268fc07d0eb1 0xcba6aacbff05d6)) (q (w 0x194434788c111f2 0x23e60a483670d3a 0x9da6abc5250b91 0x24526accc2d045e) (w 0x7342a44d5b8206 0xc743478b3c9abb 0x357e10c83670d3a 0x16426b0c2890e71))))) (q (q (q (q (w 0x358e2928a410e02 0x18d46b2c6fd1a7d 0x21ac0a487fa8c6b 0x359e17383028ff7) (w 0x1fee410860d0ff5 0x1fec63389170c39 0xa04396863b0d22 0x29c446688eb1482)) (q (w 0x21e4410834910e6 0x35a61408bfc8ff7 0x2d5c5a84d6b962e 0x20e4437860d1246) (w 0x15141e185fe9247 0x166423784d516a3 0x11a405e82b3160a 0x2e8409e89bd0c3a))) (q (q (w 0x1bfc39d89330e4a 0x1a7434f86a11172 0x13c44c944d58a4a 0x28945aa851907ae) (w 0x20e443789bf122e 0xc7c3be895502be 0x149426a8b170502 0x20dc491887718ce)) (q (w 0x20841a487c510da 0x21cc43887fb10f2 0x1cb414781da8dff 0x187418c8b17063a) (w 0x21dc633852509aa 0x21d42ca89550c1a 0x20dc43888730dfe 0xd2417987c510da)))) (q (q (q (w 0x1fec34388791042 0x296c2ff41db8fde 0x26f432284f10ab2 0x183443b8c670a5e) (w 0x1a84499872512aa 0x1fec0ed8d6b0d3e 0xd2434388390fde 0x151a0edc8791042)) (q (w 0x2cf410c825d064e 0x164c2ac861d0bba 0x1bc443a85b50b6e 0xa0414482850506) (w 0x29c439f872d0c7a 0x21b443888cd0c4a 0xd2434382f30f8a 0x2082193c8791042))) (q (q (w 0x26946af46a19a86 0xbcc43685930b32 0x1bfe41083490d0e 0x1c0c3968bdf1835) (w 0x1a5434782850506 0x8641a48331128a 0x21d434ac6ff0d42 0x21b42dd88731ac2)) (q (w 0x21e441083490f8a 0xc9e0ed83270a82 0x21d44668c0f14e1 0xd241938c671a76) (w 0xc9e0ed88791042 0x165458b86391811 0x21c449188750512 0xc9c0ed88791042)))))))) (q (q (q (q (q (q (q (w 0x13fc555463990e6 0x1f1443686948dff 0x251234ac8210b76 0x1a5443a82890d42) (w 0x21cc10c86390a82 0x18e60ed88791042 0x147454a897d0a3d 0xc7c3be86958342)) (q (w 0x2ed443a82810eb2 0x149426a8735162e 0x1f14437886d106e 0x1d6226ac3491072) (w 0x108403b8091135a 0x7c4081891507d6 0xab418183050efa 0x20841a48693063e))) (q (q (w 0x184c0af868710ee 0x21cc26a88710432 0xc9c31c887718ce 0xc9e410887903b6) (w 0xa242ca8adb162d 0x319c439832710ea 0xd2443c81db0c72 0x22c47e41db9042)) (q (w 0x13560cf8d4a864f 0x20e44378d030eb2 0x34bc14088f88c73 0x52434383490d3a) (w 0x10141de46939042 0x346c30389f10992 0x305430e81e10bb6 0x1a8641c886f122e)))) (q (q (q (w 0xcbc10b82db15e9 0x2dc26b47358662 0x23f446080850112 0x13cc39a86970c76) (w 0x21641ed8d5109c6 0x23b439686df0d42 0x35ac14081ff1a5e 0x20dc0a48693162e)) (q (w 0xbcc41c87c510da 0x21cc0ed88210692 0x21ac30985bb0d0e 0x16d427b869889af) (w 0x1cb443a86390f3e 0x1a3c14082890c76 0x52419889450d2e 0x135c3f782190692))) (q (q (w 0x21cc0ed882110d6 0x311c2ac8a9c89af 0xa040ed85b51a7a 0x1cfc3788b170692) (w 0x1a1c3f78d6b10e2 0x27ca31cc8211072 0x18e443a85950656 0x21c429288cd0e5a)) (q (w 0x8e458b8d6b03fe 0xd2441c87c510da 0x183443b88731042 0xcae34384d70fde) (w 0x1a7458b82810dc9 0x20841a4832b119a 0x164c608432b8fde 0x21d469c85b50a4a))))) (q (q (q (q (w 0x8e458b82810512 0x21cc0ed882110ee 0x8e626b832b0c1a 0x161443a8b1f13ad) (w 0x20e443789bf13e2 0x16b2195c8730692 0x15644a085951ad2 0x25fc19585410c8a)) (q (w 0x20e434f86a31266 0x183429788731042 0x18fc30544d78d0e 0x14944f8872d039a) (w 0x21c44df832b182a 0x135c58b8d6b0502 0x57c4aa860d10ee 0x21cc410883910de))) (q (q (w 0x135e34381db0472 0x161665789e31621 0x23fc14082891a71 0xcc4195817d0a82) (w 0x1a7c464868f1266 0x8644aa83490d3a 0x26520bec15f10e6 0x16d42c28541137e)) (q (w 0xa0414488751a72 0x21bc0af817d162e 0x135c3f789551072 0x5f641081db0472) (w 0x301a0edcd4d1479 0x78416b423986c2 0x135e686858e8657 0x146a2c2c9bf1921)))) (q (q (q (w 0x68428e463993e2 0x5f665c817c8c7f 0x1e52349c5dd0f59 0x10fc4d946998626) (w 0xb063ed82c08d3f 0x52a350c07f1675 0x9aa0a5c62d0c92 0x1252324c18511de)) (q (w 0x3c2372c36906da 0x1dc0e6826104fa 0x2e416047358502 0x1f448742c18352) (w 0x1fee1ab879c8fb7 0x302a410c3991381 0xa841e748c9854a 0x23be186862e91db))) (q (q (w 0x243e04280890295 0x348a48bc09b04fd 0xa1c3ed49238c6e 0x248e49186548fb7) (w 0xbc24bec43f15b9 0x120465449938242 0x89414c827a934b 0x1fe63fc8772935b)) (q (w 0x22c0c249e3936e 0x332a56dc0ef153b 0x56a57ac1cb001e 0x235a58fc013001e) (w 0x2f425aac1d50732 0x20433a4b57912e 0xc4c3a84675850e 0x18c57f4bb58ed2)))))) (q (q (q (q (q (w 0x2f460d6830295ff 0x1eaa072c48501c9 0x4ec4414bdf86ae 0x196c5be4c0f8f56) (w 0x75433b85489823 0xb5e0f482d68cef 0x128431d825f11f9 0x5241a488eb14e2)) (q (w 0x14dc29985fe9837 0x32460e6830898cf 0x3f44054caf84d2 0x50c3544ccb90d6) (w 0x343631d8b7c9a07 0x346e1bb83710aa1 0xda697c3c30745 0xe4083809503e2))) (q (q (w 0x14003815a806f 0x240098ce882b7 0x396072813099d3 0x4c6002800702c1) (w 0x339a0b0c1491001 0x53c3d94ce7850e 0x6c45e84d3982a6 0x34f6103830897a3)) (q (w 0x4024dcc9b91151 0x37c09541018c8e 0x1c6e1e4871a8c8f 0x350e48e866903bd) (w 0x152a6a8cca90c0d 0x5434d4d5f8732 0x1243184d698022 0x218c2ca88649ad7)))) (q (q (q (w 0x1a6634c87ae9adb 0x35be403831310d1 0x35c6526831318c9 0x3c00480130d95) (w 0x224442688d29ae7 0x81c01348d38fb2 0xd74129816c804f 0xd762f68d1884a7)) (q (w 0x1aa269ecd3d025d 0x2a8c5b7443b8876 0xf842714aa3887e 0x75462143e1828e) (w 0x304660886de9aeb 0x20c43d78139130d 0x20b410c88a49aef 0x30466088a049af3))) (q (q (w 0x2c260858b0918e5 0x1d226bdc08b103d 0x1f2a6bec7530272 0x35fe009800f0012) (w 0x227a6b9c8931ae5 0x21f46bf4d818732 0x33a63af8ce89aff 0x360e3bd8bc9141d)) (q (w 0x5ac0b8848301c5 0x2dbc49388c08907 0x237420285b4924f 0x2442114d85949e) (w 0x36265b384a49b0f 0x1f43ad81490ea5 0x2aa6c5c1850302 0x43c0d94d8d80d2))))) (q (q (q (q (w 0x35dc4544d8f821a 0x54e0a984ee9aef 0x36261d88ba91b11 0x2a6454587f111b9) (w 0xec45d48b6711be 0x36223f8c5830a82 0x70416b4d898a82 0x364629d855085af)) (q (w 0x32126c9c3b10949 0x321600781cb0012 0x36562da840514ad 0x2826019849b1411) (w 0x365e3cb813b1045 0x4f2508c1031421 0x366645588a51912 0x366e51688c10f41))) (q (q (w 0x34026cec9d70f0d 0x8342a94d9f80d2 0x275c44141e983d2 0x4bc69e803e9b43) (w 0xf5610783d49a7b 0xf8267bc1a519ed 0xe044df43e18a1e 0x31c60638c70937f)) (q (w 0x2c6a583c533160d 0x69c6464b1b834e 0x179e0d585e6991b 0x2daa32fc5350cbd) (w 0x144456d4b6b8336 0x24a6289892895b7 0x8f23edc1950fb5 0x6a44cd41b5836a)))) (q (q (q (w 0x266e0e38b10847b 0x2d52588c5151789 0x25e460045118a22 0x2f162868cc096ab) (w 0x1962600c9791aa9 0x142c55146598a2a 0x14362868c128a17 0x9022f3c5370bcd)) (q (w 0xa8c4cd42418b66 0x22b46cc889e8b67 0x16b42ca87629547 0x1c640178b829827) (w 0x2e0e1258af48e33 0x28b2660c2450459 0x269428c4d5581de 0x27462b689d09b33))) (q (q (w 0x368e28f8a9509a1 0x369641184f70f2d 0x2df26d3c1910e91 0x62c3d54da9831a) (w 0x36b60c58a2c9b57 0x36be31f84fd185d 0x28be517818b1b4d 0x124c5b7839910fd)) (q (w 0x23ac31d8cd29b4f 0x147c2448da29b63 0x368e2ca8c068913 0x20da244ca010911) (w 0xb2c0d84a018dca 0x268e29289a29b67 0x1e125acc00316b1 0x283a6dac8710966))))))) (q (q (q (q (q (q (w 0x259c5fe4db78272 0x312c2da4db983da 0x187427b86929897 0x1a4e30e8beb0c42) (w 0x20a43c28d550f4d 0x17943594beb90e2 0x36ae6d587889aab 0x3562612cc251895)) (q (w 0x36ee2db8c4b0412 0x2cde2a38025166d 0x2c6a6dec42f0ec1 0x10c42194dbf80a2) (w 0x36944de4431836e 0xcae0e0832a8867 0x2e646c482090fe1 0x184460747f1964e))) (q (q (w 0xd4409c832e9b13 0x370e611830a9b83 0x350627d84fd1a81 0xafc2cf86ad0d05) (w 0x187c109840105ca 0x59c0b280d30c42 0xd446e084f70662 0x310a069c7a90f0e)) (q (w 0xb2c65a4213839a 0x1084031827a857f 0xb960f08c2c80c7 0x108a200c2cf1969) (w 0x1844441459f98b2 0x316606c812c8d5b 0x356a6e2c5d50615 0xc7c3c54d5b8216)))) (q (q (q (w 0x207c51f885a9b8f 0x372e08687b09b93 0x2cba6e6c19b02d5 0x2cbe21083d711ea) (w 0x1bb609586ed024d 0x35ae0db801b1ad5 0x5ca6e7c0990c51 0xe644334485890a)) (q (w 0xe1c23a8c509ba3 0x6ac2e44dd388c6 0x23c64f4dd58352 0x355e21f8d569baf) (w 0x2dbc2498dd11141 0x374e6e98b889ba3 0x27aa172c29f05c9 0x106c1c2838d080a))) (q (q (w 0x78413b4dd994ae 0x33c53c4ddb853e 0x37761f384ee94f3 0x10ea6efc52518d1) (w 0x2b14197443b8886 0xf9c4f84de18d2e 0x27c46368a549bc7 0x57c4a5800b137e)) (q (w 0x57c306852f16ba 0x112c1d789de9bcb 0x12ec25184a519f2 0xebe0058de5021e) (w 0x145442d49df92aa 0x12941d98de58a1e 0xebc4ef810f0976 0x1844289817c875f))))) (q (q (q (q (w 0x7ac04d8b2093bf 0x37a628a885e9bcf 0x294c252844b161d 0x2182529c00b13da) (w 0x64c3bd4b0f8a2a 0x37b628a88649bd7 0x43c4f784ed14a9 0xc7c4b74def93be)) (q (w 0x12f466383af1be3 0x43c52984fd0a32 0xebe6f789df1bd2 0x2662529c52f0aad) (w 0xebc4aa49998692 0x37ce287887e9bdf 0x37bc0878dc513dd 0x37140168baa9b8b))) (q (q (w 0x43c1d984a513de 0x1c4f784631bde 0x43c1d78de5172e 0x143c43e43af9bde) (w 0x2e5c23189ee9b8b 0x1c38c49ef800e 0x2e642eb83068e33 0x2e5e28a87b28baf)) (q (w 0x220a6f7c50f0f95 0x126c20d4df58a1e 0x208c66889989bef 0x23624ccc2890a1e) (w 0x27b246cc49d11c2 0x37e6008849b120e 0x37ee6f280910345 0xbfc13f89991439)))) (q (q (q (w 0x142424085d9055a 0x6245198dfb0e8a 0x127c28c851f074e 0x440858c5b1bf2) (w 0x37bc6e288d90c1e 0x23666f283af021a 0x23624ccc5eb14c9 0x18344aa8df50e3e)) (q (w 0x37e6071817291b3 0x33126fdc5d50609 0x12ec25e896b063e 0x23646fd84a31bfb) (w 0x298a46cc60d12aa 0x2e842ff8393086e 0x22e439d872514ee 0x156c292872d0e66))) (q (q (w 0x298e28788849173 0x2baa6fdc50f1101 0x31ec44d8aeb9172 0x37fe4498897111e) (w 0x22e430d4e019116 0x165444b8c7b1136 0x381628a88669c07 0x268a703c51510c5)) (q (w 0x12a425d896f0bba 0x2bae2ee8aea9347 0x1c4e30d87131741 0x2992704c4b91669) (w 0xc1264cc4bb1932 0x13bc02c86670196 0x10846fb841b092e 0xebc4f683e71c17)))))) (q (q (q (q (q (w 0x26042d588d09c1b 0x225c4478c7b0a4a 0x31ee4c88e0c8b57 0x1afa707c4a90b56) (w 0x1c040bf8a2101d6 0x87437a86ef0cb6 0xd440e687110a96 0x53c06587af0616)) (q (w 0x4cc02c86e70162 0x1dc1c9849709de 0x6242108df70836 0x149428e83f307ce) (w 0x1e34418859513da 0x1f8442a8857115e 0xebc707889b1152 0x12f4207861109a6))) (q (q (w 0x27842d5889a82ff 0x5fc275841b06e2 0x1b2a0bfc4b90952 0x31ea10ec011002a) (w 0x5fc449821d13c2 0x38320bfc4b9075e 0x35a44f089911116 0xebc25c817f1116)) (q (w 0x127a0bfc9df11b2 0xe4210ec37506e2 0x139c24f83a71bfe 0x87427884fd09f6) (w 0x277c0bf88d90a32 0x139c16f83908b57 0x146427e84fb05bf 0x5fc10e85ab1116)))) (q (q (q (w 0xd443ce417f93be 0x13bc40f8d390b57 0x260421b841307ae 0x149425489a311a2) (w 0x13c430e85190bba 0x177457585951172 0x37b47038e0512de 0xebc4ef817f161e)) (q (w 0x16120bfc61111b2 0x299c0bf895b1296 0x3124305441382fe 0x16164ad894b13e2) (w 0x161425d8ba3093d 0x13f427d84e709d6 0x5fc46c83af0826 0x14642738c2a8827))) (q (q (w 0x57c5e1821d0c16 0x37ba0bfc17f0826 0xebc48384a7021a 0x37ba209cde512aa) (w 0x37ea2c2c011002a 0x37ea35fc4371742 0x104c1c988d10a4a 0x17fc390873b0d7e)) (q (w 0x255425489ed0bba 0xebc2c28a631b8a 0x236428c8df30ab6 0x37ea209c17f1bea) (w 0x298c20984f115d6 0x5fc4aa8df31bea 0x32644b5441391b2 0x25546f28e090826))))) (q (q (q (q (w 0x2ca20bfc8d902fe 0x252c4ad89f115aa 0x10d46378955137e 0xebc4aa89bf14ea) (w 0x14ec5a5441382fe 0x14ec42146bf8fc6 0x27ac204871194ea 0x382a39dcdd9074e)) (q (w 0x12e438886bf09fa 0x104c0bf83af0976 0x271c29d83908fc7 0x13f427d84eb14ea) (w 0x5fc3f18519043a 0x5cc0d147e38826 0x1f8c6fe84129087 0x234633185089173))) (q (q (w 0x146451585771466 0x23666e283af0b0a 0x29401f8b090345 0x2c8c53684210b6a) (w 0x15dc51988d90716 0x104c39d8a2b0af2 0x1f8c1d785851b8a 0x5fc45c85190a3e)) (q (w 0x2e2a0afc15f0827 0x37c4663473b821a 0x57c20987e3897a 0x22e60af8a670a32) (w 0x27b42738c2b1455 0x2e5c00888b909fa 0xebc6f48de50e76 0x57e0af841302fe)))) (q (q (q (w 0x2d9a0bfc9df12a9 0xdcc6f144139b22 0x2e040d98b989173 0x114246cc3b116c6) (w 0x114629781b31b1e 0x7b46c280a50d9d 0x114446f851d1732 0x12e44f68b4507ce)) (q (w 0xdcc02e88d90976 0x2ea446e83b10846 0x5fc0af8541075e 0x4400a8b9688a3) (w 0x5fc3f185188d9f 0x139c24f47e388a2 0x13ec4f68391075a 0x37a436787e309fa))) (q (q (w 0x11440bf815f075e 0x139e2b9860a875f 0x87427e84fb0722 0xebc25d8cf914ce) (w 0x11446f2817f02be 0x57c28a880682bf 0xebe00586ce82ff 0x1dca0bfc31302fd)) (q (w 0x11464db815f063e 0x57c22889b71031 0x1a1a228c4bd0976 0x18440af84510a26) (w 0x29cc2da44518a32 0x2e6449e8a4f080a 0x143c405451391ba 0xc54662451582be)))))))))) (q (q (q (q (q (w 0x14544aa8519097a 0x208a367c45112d6 0xc4c28a450f8a1e 0x255453386ce8fc7) (w 0x2c2c2445188a2 0x293c1f488d88b0b 0x1c4c58746cf91ba 0x10dc2ed85730b2a)) (q (w 0x30e4303860b1bda 0x13c40bf896f162a 0xe447038e0508a2 0xebc6f489ed09f6) (w 0x25320bfc45109fa 0x145c25c89ed06e2 0xebe66a84fb09fa 0x33541d7821d05bd))) (q (q (w 0x24e228bc4fb09fa 0x27b400580150222 0x223c701888a8e27 0x226c42b83909117) (w 0x1fc246cc4bb0972 0x380438949078a5e 0x114427e84f102be 0xebc48384bd0976)) (q (w 0xebe228817f0976 0x222a389c3b11985 0x1c4c16f889319f2 0x13f42788517043a) (w 0x11440bf83af09f6 0x10720bfc9df0c1a 0x100c52742df89ca 0xd244eb43af91ba)))) (q (q (q (w 0x5fc3f1896a89cb 0x9bc6538dee89f7 0x143c1348a1d0132 0x128c09e82b705ea) (w 0x1dc140867b1342 0x16d437a86ef086e 0xbac2a287150842 0x17cc1c984030812)) (q (w 0x1c8c2408aed0722 0x231c28a86070bb6 0x156453185251bca 0x255427d84bb0c16) (w 0x11440bf8dc50b0a 0x68c0828c5889fb 0x16d400982a1007e 0x25a45c985a51bde))) (q (q (w 0x28cc228851f02be 0x379446385851b8a 0x5fc4aa84fb0976 0x13f46f9450f943a) (w 0x12ec46386cf1bf6 0x25546f2858509f6 0x325c30344fd82fe 0x1b3c22884fd0a2f)) (q (w 0x161427d84bb118e 0x13f60bf89551bca 0x1dc14086770a1d 0x106c21085b50726) (w 0x37cc28a84030812 0x28ac5bc85590af2 0x231c36784511b8a 0x37942c284fb0976))))) (q (q (q (q (w 0x143e0af817f12aa 0x13ec25d866308a1 0x9a233bc17f12aa 0x37d428a81d50512) (w 0x4140d1451582fe 0x2646f784590946 0x19ec28a8a1d1186 0x16542ed861b0e6e)) (q (w 0x10846fa860700ee 0x19dc1c884030a1e 0x231c3678df309fa 0x28cc28f8de509e2) (w 0x16144aa84fb0976 0x5fc6fd84511b8a 0x143e0ce8bf289fb 0x276c28788c70221))) (q (q (w 0x147c27e8b3516ee 0x12ec6f2845102be 0x57e0bf895509f6 0x1dea0bfc7f71029) (w 0x6e42c144518966 0xd5c4eb41b9835a 0x13f62b68b1289f7 0x20b2287c5950b1d)) (q (w 0x14563cb882b09f6 0x15b42a982051815 0x1134546458595a2 0x1762226c4bb155e) (w 0x2b7a33bc4770902 0x213c1c846cf8452 0xd243f346ef9126 0x1d6c3a983db0432)))) (q (q (w 0x3c414387570ec6 0x1bd60af828104f6 0x20b45ef8d790941 0xa0413d80f10512) (w 0x57c466471382be 0x22b44e187ae8e2b 0x270c40a47239152 0x22023f1c8130f2a)) (q (w 0x10bc3a347f79b42 0x1fde26f87f69117 0x231e0af89331276 0x27aa466cc451701) (w 0x174c284855714da 0x33545f9849f08ee 0x120f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,126455515504777),(20,109412682498185),(27,8523328107792261324935),(41,584376614251204040031361687691),(49,932341891634151563),(58,995390085313699978),(70,1582191371073917348503010435743750),(105,284378443695651270381430212006221789148420606079008794),(109,64383048328715367900954771),(112,604178819176496170611382616210),(114,74054676251068184176828552),(120,11677712430),(128,118477903405421912725274630),(132,7932973744041330139274),(138,117659959230615),(139,1026919683100868776),(152,119859250946183),(158,13651113095330943262770),(165,1825580289944514897476308764278790),(169,8117553796212875042955),(173,119857237680263),(174,119859250954395),(175,95),(176,837769592356388891),(190,14362820694),(191,1080977172481572918),(204,1441184319573041169),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,111234457600773039487164461),(219,14905419600110310195234),(220,614090803558139176332473483398),(221,873793445264703622),(222,873797843311214726),(229,107214464712872),(232,2089335797133173826439968242941962),(237,247607957051781782249547120655),(238,10847144907794660253702),(239,10847144912192706764806),(241,792729753027223687),(244,1040455771018895529),(249,819750800968704134),(250,1035923583082487942),(251,1035927981128999046),(254,7302553858654636807934968194465862),(265,13208620921142909927527),(270,14497276099),(271,10994520702001000833034),(272,10994736874783114616842),(273,10994736881380184383498),(277,102266259734699),(278,95669055742090),(279,102266125508746),(280,102266259726474),(284,13577348635934797389885),(286,2028404386284037923462673126735878),(288,1085489020795371696),(289,1020099166066955370944262324253),(297,544750745893543643508466991252),(300,91282385702865980080119822),(343,1414162722278776874),(346,11437247068317056942099),(350,11289668611578937106450),(351,118210050842771),(352,282270278373146871828672757766),(360,837769598330101906),(361,1089973376620331187),(362,1089971177462849682),(363,1089998115900416169),(367,8154447284910385840270),(370,1085468127255666827),(384,100616455241779),(400,74957828277907669257617432),(403,10551947481162623344672),(405,1089973376687399081),(409,423370803921633306),(422,33853612676369613555564610),(430,1121529914053157045),(446,14794739153262386675778),(464,12027664488512367419398),(465,12027736546106405347334),(466,12027736550504451858438),(471,1040453024588947663),(476,8523413693231168536710),(477,1035941177416278150),(478,8486466158039662133442),(483,1562881569164066848),(487,136905372786864),(490,128103306305670),(492,2028466291749516073564784185065478),(496,1558304301049856011),(497,12175256455500821782538),(498,12175328519691929477130),(502,119860593524939),(503,113263389532298),(504,119860459298954),(512,133605092679827),(521,9150666051479267909830),(524,66499000698578623949652111),(527,113813011087375),(536,2292159898610373250297334113517585),(537,940900323176949429703350386746),(538,1049465171377447046),(541,19109680895795185690677187267669344262),(547,12470404365078758055954),(548,12470512451469814947858),(550,616567590699960000181830222018),(552,7600743172038122463310),(558,1089990970954121427),(559,981902380739747986),(560,1089988771796639890),(561,1089990970819895442),(562,1089990970954113170),(567,2454431560583041301546289728946210),(575,136355885498585),(577,465519862336850895076083253388),(578,74054823978158554413744268),(580,9150566962940341387416),(592,423371354281426970),(603,9187505488733838868674),(611,9187505488733100589209),(615,136905372786904),(618,1121521664561225873),(619,13356375013869389955087),(621,16617195862012035674647215093927985158),(626,1711429987989159995),(627,136904701575369),(628,133055739748507),(637,1711429987989159965),(638,616566985868164853188513087682),(640,8412710713539151020189),(645,856757874586225719177231654945),(646,12765628834750780792858),(647,1630365194696343594),(648,34760565381070958293868591),(649,72846304045476838572155062),(650,14020606462194879266874),(651,75264561576132710787383496),(659,194620672491619),(660,194621209362531),(661,224308023345251),(662,132505983885488),(663,1982691),(682,1044962121573064870),(689,72846340947973834312057026),(690,511804786775567017320404041085301027045410),(691,113813010899083),(692,1292559484488859662),(693,13282196226605859799080),(695,16175128777),(702,1117024664621465800),(703,1080992019110232232),(704,1117020816129196200),(705,9150666051479267508390),(706,9187564043226314096814),(719,69521278372141444151459974),(721,16108069036),(722,15906611372),(725,927827290380279867),(729,9187564032778806075537),(739,1878064824006098994),(743,134702658117778),(744,134704335896755),(747,601708682491827883464031781014),(755,4464639043075850993704),(756,13724918087124272185396),(760,136355885498580),(761,134706416484532),(762,136355885252788),(765,114861530212025706394124336),(772,136904768684149),(785,145657470096019569166547312004427082432546),(786,3539038),(787,14351864145614343323654),(788,120410415939723),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,487304290122605574901487157182466651111458),(795,3449143),(796,9187505490382368030880),(797,3514655),(798,3547451),(799,14765203601),(800,2269453),(801,837768498281513018),(802,1044962122311065775),(803,7969808679346547925142),(804,28411490944058791521599502),(806,3416349),(807,4243215057748501389391),(808,3383583),(812,43432856993809),(813,3547423),(814,14499591230488700059682),(815,277331515939561726010775109666),(816,14794739135668052885538),(817,136904030486741),(818,3187043),(819,7932924192900087103622),(820,3186983),(822,3186987),(825,11031603362225638146114),(826,2914855805465093472273),(827,1094498969097773234),(828,423364206314962958),(829,3547439),(831,2271877479334687806636249575604240),(832,3186995),(835,117660227911766),(836,2810167),(837,3547447),(838,783706608773414958),(839,3383611),(840,3416379),(841,114856882069391935814860860),(842,8892357570907484659857),(844,136351656935452),(845,1035908187906162790),(847,13651135613328006242354),(848,10551929466763845304337),(850,3547457),(851,3187015),(852,2028448957264014187361744988487686),(853,14647165200672710262850),(854,131953945608282),(855,3318087),(856,14942313105852063088706),(857,15052993570294320398402),(858,3318099),(860,1089951383434608754),(863,1117025214175731912),(864,3481935),(865,3514703),(866,1035947225669755014),(867,120410415964299),(869,1080944184179867760),(871,69520134529876093897367686),(872,2842967),(873,3449175),(874,3514711),(875,3383643),(876,2842911),(877,3039579),(878,3514715),(881,702641815480746012),(882,1540282755446235158),(883,1116972981198831736),(886,50780788071051228687237254),(887,1080980472493310064),(888,3449191),(889,1121528813870399686),(890,4422075381113572882755494932258842),(895,14698127505),(896,3416427),(897,3481963),(898,14020966780397343440928),(899,80273610948714),(900,125903880405126),(902,9187451388356523950128),(903,16644595767),(904,1117025214175740104),(905,72542412131370878525382682),(906,413),(907,3449203),(908,8929206034601757237383),(909,297140974715045566830390820916),(911,1884387),(913,614090800790650127634607235098),(914,3449209),(915,1040449725315760270),(916,136355079839911),(917,1288077325875019802),(919,1121528813870416093),(920,3394610777814538125334),(922,51680335159311),(924,51681073430560),(925,69521315270132644193656966),(926,48384350666807),(927,3440734),(928,3473502),(929,121510733406406),(930,8154384220769223819403),(934,7896138818633998917771),(935,134706416525492),(951,684627416971264024),(968,3210003717241516040217),(984,842273746773524627),(985,927821796849270862),(987,819735405792378934),(989,837749804301860922),(991,113813212414112),(993,842269899086741643),(995,963869287847886934),(997,981864992377716826),(999,122408203798455938494070850),(1001,14497194187),(1003,3357699279667998572614),(1005,423371353475956753),(1007,14765711561),(1009,594266230737573512181344231450),(1010,7707615265032985990425249738883106),(1011,232760536037143348928926007322),(1013,136904768463029),(1014,1089975025954881702),(1016,74962330121229603585056975),(1017,1612416766616059942),(1018,972895730904776839),(1019,7708172376438412624933021540646938),(1020,136351656902710),(1021,113260167282749),(1023,25502122037),(1040,108202661326189092844003375),(1057,544750442739634438176733528204),(1093,684626315781464088),(1112,1094495120471548102),(1113,95667176218673),(1114,196819561537603),(1115,196819561537571),(1116,9187505489833484738763),(1117,2629919),(1118,51680267993117),(1119,157783945510944),(1120,1288079525166710806),(1121,113813010899089),(1122,3088705),(1123,126039372113815773852958746),(1124,136905372278929),(1125,13872496542763753201752),(1126,70427898954372576680665226),(1127,4464634545523806421080),(1128,9187473964086270197916),(1129,594245071879327059109264850984),(1130,3481959),(1131,4243233078744483151910),(1132,977399330868134008),(1133,13893189703),(1134,127008023109834),(1135,74962256293719262832951494),(1136,113813078196363),(1137,68916594069877852527411339),(1138,13892804747),(1139,113812742217863),(1140,11142297321521979711530),(1141,3506270),(1142,1121528813869981841),(1143,14315123791400871985186),(1144,113813010628679),(1145,1080949679992578107),(1146,13892698183),(1147,13892116495),(1148,6751918191533095256096),(1149,100617260548135),(1150,1288079525166710798),(1151,11142315338119512449038),(1152,8043712770668483002454),(1153,282280554095039643588122443794),(1154,522479686430556254),(1155,41210997091619979546771350681699008668),(1156,1711434386102509621),(1157,109962371203209),(1158,2213875027614258954266),(1159,1825612478804273427330400673480719),(1160,13490192537),(1161,16711418009),(1162,963850593868234838),(1163,932341341542989959),(1164,4464630029825859649565),(1165,707150362641645626),(1166,14315123789751940145186),(1167,2580767),(1168,63777781989405),(1169,1292624905967648790),(1170,3481903),(1171,34759975017706603835293718),(1172,3247018808627060539418),(1173,118761684885527),(1174,3800452647788931833870),(1175,136353804632150),(1176,1040432131183337622),(1177,3416445),(1178,136905573982361),(1179,14315123807345938333762),(1180,14430003350),(1181,3416411),(1182,127008023109774),(1183,2914918868503589240846),(1184,9187528005075795230806),(1185,113812742463627),(1186,265738769112760346),(1187,932353986194964614),(1188,1035945575462789254),(1191,12618090910408166268998),(1192,1666466566462398514),(1193,13825851438),(1195,113813211955339),(1196,1044962120432017583),(1198,1040432130981970062),(1199,136905506881717),(1200,1089973374874959933),(1201,14942272563556993163270),(1202,10469851197),(1203,15503745190),(1206,13208413754460270542886),(1208,932347939015483531),(1209,972895731307430035),(1210,1035930179346415643),(1211,51679194169358),(1212,2040037),(1213,102816619372691),(1214,1558308699096408093),(1215,3481969),(1217,127007485706375),(1218,16174678121),(1219,11585037195888474431514),(1220,15680817926927519858730),(1221,118211392684167),(1222,113812742463623),(1223,118761685803158),(1224,1695939),(1225,73752481730196617297141913),(1226,15906472108),(1227,113809588076679),(1228,136905506873557),(1229,9187564032778806100141),(1230,2028404384168011861222355525255174),(1231,2170465435547780508135207559380998),(1232,3416435),(1234,1103503417291497651),(1235,11142315338119445266446),(1236,16175136877),(1237,16643866679),(1238,842269349196734606),(1239,208923651833916),(1240,113810661818503),(1241,1666398390298755122),(1242,102266461053066),(1243,16644243511),(1244,1116994973847191595),(1245,1310809),(1246,1711434386572542012),(1247,1035948325181448397),(1248,13208332681418425950255),(1250,96218408665131),(1251,118211393175753),(1252,103915594293390),(1253,96218677321870),(1254,11585073225236054728730),(1255,3948026603128125538351),(1256,136905372786737),(1257,131953073455153),(1258,131951059410991),(1259,1711429987989159996),(1260,1026938926433665174),(1261,118211393167510),(1262,1745107),(1265,16644489368),(1266,118211594215559),(1267,8412710712439907877058),(1268,1080963428250878096),(1269,9150670557827942875336),(1270,1026940026482163906),(1271,8929206034605582499975),(1272,1121521666105114818),(1273,508965588342390826),(1274,1026942225236975816),(1275,1026942225773822146),(1276,16711876713),(1277,1914089222441615402),(1278,16711868576),(1279,1080983767000760399),(1280,1540348726613663766),(1281,132506990739505),(1282,1558304301049831453),(1283,1310813),(1284,119310837670039),(1285,1094495120471548054),(1286,8154384215269987958920),(1287,1288077324331466777),(1288,100617461899411),(1289,1026942224498704541),(1290,423388948615282714),(1291,481935743771099215),(1292,2028466290842674116885172300431366),(1293,1292566082363932698),(1295,136903627784342),(1296,1630365194696540234),(1297,2028466291749516060052333485178886),(1298,1026940025743884441),(1299,16174096433),(1300,12765628834750780792861),(1301,132506722271453),(1302,10551960980964577091606),(1303,85772108693537),(1304,1040449725517127830),(1305,1026939475719635101),(1306,51679194202134),(1307,423381797829787665),(1308,34759975017706602023297038),(1309,1085494518957400233),(1310,14905419600110645796898),(1311,423388396711575574),(1312,3407966),(1313,544998783139414076),(1314,63778922938460),(1315,127007485730951),(1316,10551947485560401297437),(1317,14496768145),(1318,819754099772031030),(1320,6420192101313167835270),(1321,133056410730662),(1322,13893189767),(1323,119860660633798),(1324,1802273),(1325,1802329),(1326,1950088878576943126),(1327,16712007769),(1328,69521204589670402503540930),(1330,16712106199),(1331,16711909591),(1332,1035928531555958952),(1333,133603213631654),(1334,15906570445),(1335,119861331779735),(1336,51681006321696),(1337,100067437764751),(1338,16175136972),(1339,13208413754460270772294),(1340,14161469587),(1341,70126220951341723301773506),(1342,1040455772629491847),(1343,1121530463808970968),(1344,1080992019110232231),(1345,100617260572807),(1346,10551960978765352484889),(1347,1044962120163614886),(1348,1558296054712582203),(1349,8929264583050610270409),(1351,13893156939),(1352,69521167687175055829696706),(1353,423371354281492506),(1354,1745056),(1355,14351864157160289263626),(1356,1040450275608510671),(1357,136905372827879),(1358,10551960991960700026902),(1359,1288072926284955665),(1360,14497259677),(1361,111834788989416825252872242),(1362,1012721393541574235948188811274),(1363,1842027227269890082),(1364,13892698187),(1365,14765236369),(1366,3984920108318981578781),(1368,16617114724944771795730637837180223498),(1369,1085463729074946190),(1370,932356186829086859),(1371,13758603409),(1372,981904030141407378),(1373,34156102430733446083469341),(1374,2292159900726768337504863288311823),(1375,1288079527045734425),(1376,900811744359817350),(1377,522479686363365468),(1378,12282150963),(1379,481936843282702365),(1380,69521278372141448312742088),(1381,2150183021712667094620374800023562),(1382,127558852821031),(1383,7158129430352400441490),(1385,1288077323928805393),(1387,279807395206457740615961870370),(1388,1666430276203339874),(1389,10551929466763308433433),(1390,190221619183645),(1391,8486322025257252274310),(1392,118761685434451),(1393,1711504762094714940),(1394,108203104088588605979287631),(1395,1540294300318351379),(1396,6530692400876118867997),(1398,8929206035155875692742),(1399,1085494518957547718),(1400,896376796195283413657660768326),(1401,1666456668710273139),(1402,1026919682631098536),(1403,1121523315976626377),(1404,132506990485703),(1405,103375480398456633684475911),(1406,972895730301067417),(1407,130305953980587),(1408,168229171781655),(1409,1288112512864354330),(1410,1630361895557636173),(1411,297137347494716228791800496162),(1412,65289927314005407328051336),(1413,127008761258150),(1414,1040450275608019079),(1416,43433863675926),(1417,70126220951343373106135234),(1418,136905372664009),(1419,175925820260384),(1420,8194979881215310306588647251050566),(1421,247605539200129040543652315146),(1422,522480785271013458),(1423,68916815309192502525001883),(1424,837765749099577482),(1425,136903627743435),(1426,75264561576132710451806408),(1427,1044962122311327951),(1428,1035947225669820618),(1429,1044962122311000233),(1430,13208386729564038815814),(1431,62567150450249943745183770),(1432,136903694917813),(1433,9187564044322335940742),(1434,8929206035155875651785),(1435,487301631484064890391735115939970007236679),(1436,15089945614031377539106),(1437,1288077325875019790),(1438,6368958896100940945218756199923752),(1439,1612398074985767010),(1440,819750800968704143),(1441,13893156879),(1442,1026942225639629000),(1443,8855486620551492485288),(1444,1094493471136735379),(1445,16175136971),(1446,981902930159960265),(1447,12765570287955625001019),(1448,931039112868096016611281748041),(1449,113812742193227),(1450,9187568551774012211367),(1451,1089970077414260850),(1452,1338782651207984607975840436797446),(1453,1612345298024734790),(1454,1040455772629557383),(1455,1044962121035997319),(1456,1089990971155439762),(1458,1040449725315375251),(1460,136904701575337),(1461,1026927378205712529),(1462,136905574113449),(1463,12618090910408166268950),(1464,9187568539678377894089),(1465,8117409665079062012051),(1466,7342524800849396482188),(1469,1040428282691272873),(1470,1288079523354746894),(1471,12212194965348715659298),(1472,7969961822627082592394),(1473,1067478468093370536),(1474,873796744135131270),(1475,1711431637256339501),(1476,8486470663288824971398),(1478,16616688737389691836617105506075492358),(1479,127005875363990),(1480,7158124910807975280774),(1482,8523413684433464967302),(1484,1040455773166624934),(1485,69823804979453883109982342),(1486,599232499111764944048062873743),(1487,968382784086392978),(1490,1876088),(1491,423364756406353958),(1493,977399330801049742),(1494,29922832695026112912244742),(1495,1630414677014831202),(1496,128107534688406),(1497,127008760782983),(1498,136351656837136),(1499,13356375032561155268650),(1500,132505044328590),(1501,1121528813870399654),(1502,837748703112060986),(1503,927843787484307514),(1504,113259361722383),(1506,409871001766641678),(1507,1540279456911474743),(1508,927843788289327131),(1509,1080966175620202523),(1510,51681006338090),(1511,163425616307353245215308726278),(1512,873798942822842502),(1513,100617059221639),(1514,8412526042313250930856),(1515,56826413423925238221193362),(1516,127008760971335),(1517,995415378779332754),(1518,1080977172750008378),(1519,131951865233469),(1520,1026938926232256672),(1521,73450730012249808406995078),(1522,968374537145409671),(1523,1089984367642452046),(1524,1089950282781990928),(1525,5801338663746843256998559864307744),(1526,56826413423925238221193367),(1527,8486321992267675230262),(1528,842269348727054478),(1529,121510666248348),(1530,125907906986097),(1531,8707908137971828523062),(1532,7969961829223346929810),(1533,1040455770549117063),(1534,1040438178832842927),(1535,1121530463741853863),(1536,9187568551774012203175),(1537,1769505),(1538,824256600223375531),(1539,13577348635934797389872),(1540,13577348635934797389871),(1541,136905372336297),(1542,132506721837225),(1543,1080983767806246939),(1544,3948013102772791779342),(1545,13577452218725958025232),(1546,7637825845460590780582),(1547,4908912642396202648349303235002568),(1548,1117024664621359272),(1549,423388396711698464),(1550,1121523315976298665),(1551,616563661211448923318633750722),(1552,569519219266552934985998286982),(1553,118761685573767),(1554,9150670554526656102568),(1555,134702456807590),(1556,6752183951195412414550),(1557,70428415467721786926940354),(1558,96768768655499),(1559,1026932878246936729),(1560,128104850071694),(1561,8597218683924583137414),(1562,981898531710288010),(1563,136903694819527),(1564,136903627784393),(1565,14698152093),(1566,8412710699792571015321),(1567,927841582420713487),(1568,423370803787333661),(1569,13208386729564038815782),(1570,128106460790951),(1571,1067455378080784550),(1573,9150670554525783654568),(1574,13208337187767973437478),(1575,96768767614991),(1576,69521204589668203077222534),(1577,1085469776590266534),(1578,12282093703),(1579,9187577558970112794791),(1581,13892935819),(1582,9187577558970112794774),(1583,1026940025676824736),(1584,1121523862846480534),(1585,4624869764775942602002249773301894),(1586,1116991675178483832),(1587,206716307021912),(1588,13355924648408021327914),(1589,981870491076845706),(1590,14698610891),(1592,6936818040514165268627),(1593,118209782366361),(1594,132505916743856),(1595,13651113095330339184727),(1596,8412710712440646025373),(1598,1089984369185931377),(1599,124806650757288),(1600,74962256293718160435437736),(1601,8412557571359201657000),(1602,1026919682631073959),(1603,134706416476340),(1604,1090003059340124272),(1605,1089990967061004381),(1606,247606446115881703097323814922),(1607,247610677466957843638193053736),(1608,12282150951),(1609,1116992770998689846),(1610,108203325485551235583762502),(1613,1094495120471548039),(1614,15089733908563463725062),(1615,1085463728873414798),(1616,109413689245831),(1617,8412557571358731853959),(1618,1044962119693820079),(1620,1103498469489172659),(1621,824254950485901447),(1622,132504909906093),(1623,11142657661718971670542),(1624,846779546565165203),(1625,1085495065290563751),(1626,118209782366355),(1627,127005875388591),(1628,14362001441),(1629,132506654736553),(1630,66195846802871445708161179),(1631,136905439903924),(1632,97318457401482),(1636,98967590600810),(1637,981902378725490711),(1638,927840490828922958),(1639,100617462005907),(1640,119857236893723),(1641,86446239585475346231984142),(1642,1974501),(1643,8486484121854260568154),(1644,32342160285471893740584982),(1645,117657945169943),(1646,837769589873303595),(1647,118761685925911),(1648,837755298705260571),(1649,963872585039691799),(1650,117659959230487),(1651,3948013091778682159121),(1652,810742502202146832),(1653,1035926881885814886),(1654,2028471242602572963435951522136070),(1655,1094502817254269129),(1656,3367548648892260790728930442054176270729756678),(1657,10551960980966120595481),(1658,1441214007192444960),(1659,222109200908327),(1660,16711983320),(1661,72541969418522507976229004),(1662,126454038577185),(1663,1067448230181216398),(1664,6936696433977169379421),(1665,16617195854582279560451134473835200518),(1666,297140974715081604424039538722),(1667,127005875183751),(1668,837770148085809267),(1669,74962256293718159898493070),(1670,1932094270068727822),(1671,842269899086766219),(1672,1914089222441812010),(1673,932341891634380939),(1674,8523413693231168536719),(1675,14351864159359312551942),(1676,136905574195431),(1677,15571148995),(1678,16712106137),(1679,963849490866233359),(1680,761945),(1681,1396207697397170198),(1682,7708172336237054321208571025776666),(1683,1711455826915188796),(1684,1121480429922320529),(1685,1121521666239250592),(1686,117570950840356346630725647),(1687,12027736552154121953286),(1688,8412706201692783509657),(1689,1049465169229701263),(1690,136905372541104),(1691,4243174508307478405146),(1693,508958438899179552),(1694,534850550014494001255939178630),(1695,891425031574052344718489354278),(1696,8892371100401084883138),(1697,16949685320931284633034605010952142854),(1698,2028473713042005681053955724230690),(1699,2028404386283927211470834052063238),(1700,9187505490931452477597),(1701,1121521664561250461),(1702,14942159963120948363279),(1703,11142099159290017587238),(1704,9187451442787652133043),(1705,132506990272657),(1706,123314898239734150616121410),(1707,111829881547431942942285874),(1708,837766299459616934),(1709,6752197464743073595478),(1710,1612380482799722566),(1711,13208332681419566997542),(1712,508958438966288416),(1713,4243233078744483184682),(1714,1010267275345448851108805279782),(1715,103916131229862),(1717,16616688715104353277841031299877453839),(1718,131955220652110),(1719,136353267761230),(1720,1116992775227015336),(1721,1080962878159519856),(1722,108203104088588605979025455),(1723,11585672273262237646895),(1724,1080966172666880043),(1725,927843781712404495),(1726,837755302261776400),(1727,981883686357368922),(1728,8855473044873370263623),(1729,708163969013839111175342243872),(1730,8892371094903123992752),(1731,113812742217867),(1732,1080966725376016411),(1733,708167595791243879978815979542),(1734,6493974576207536177291),(1735,1022435325195247754),(1737,1040450275608486038),(1738,8892312542059848843440),(1739,981886983817609243),(1740,1103500668512428211),(1741,86446239585475346231984150),(1742,14020210105291201019928),(1743,56825417187140971892138077),(1745,13577348635934730281008),(1746,981886983817895994),(1747,6937153602757642903437406078885910),(1748,1288079523153321998),(1749,1080949682677350433),(1750,10551960980964375732246),(1751,8412701692593316241553),(1752,8043483029360240492558),(1753,7158178974346951868550),(1754,8486466127797655748697),(1755,10551929455767185498137),(1756,127005875372207),(1757,74962293182680717524852908),(1758,1035907086716551247),(1759,247610677356250354299502420008),(1760,172627285393437),(1761,7969961814379671502983),(1763,133051108499570),(1764,65894058065276871328923670),(1765,968376736504135827),(1766,56825306493165181198278796),(1767,120410416210059),(1768,6937183316948720518830955654995990),(1769,599232500292500697545736077446),(1770,203417369329699),(1771,1085463728873414795),(1772,9150670554528602513606),(1773,1085468127255675049),(1774,8117553796213210980506),(1775,109412029908202684592807978),(1776,15791237168294584082458),(1779,7637789816663504404615),(1781,113259898847265),(1788,4462655056206179551408873255616652),(1796,1089990971021189321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f44a5c10513c5 0x19dc24e85d90bea 0x28ac5f983bb0a9a 0x15360198b8519aa) (w 0x19de40083131061 0x28ac466854d120d 0x285c383454d99aa 0x27ac58687b30f96)) (q (w 0x116423b850914da 0x2fcc27884a3086e 0x29c22a6c54d19aa 0x1734303490782be) (w 0x15344a6c72f14c2 0x128a2a6cbf319aa 0x308c0d684591296 0x1c8a4a5c60f1642))) (q (q (w 0x254c66887e30626 0x1c8e2a684f11296 0x207c4158ac70f2d 0x25560af894b9046) (w 0x14dc36481ff0cc1 0x112458b87ff046a 0x2f40d4861f08d6 0x1a74197833112b7)) (q (w 0x19443488933118e 0xd246688cd30ca6 0x183c4aa85bb12d3 0x1c8c03b896b82be) (w 0x183c278848712aa 0x218a391c54d0312 0x8643288881064e 0x25161b389450d3a)))) (q (q (q (w 0x6844aac3110f11 0x1f8c4a289d50512 0x2334590895319a2 0x1f8e1a481890c16) (w 0x1e743d0850d0f51 0x1a4449d833106a2 0x57c6688d9b0ca6 0x1f8e30787e2919b)) (q (w 0xcc4463895b065d 0x1a7449986910692 0x25a2463c6530ca2 0x1f8c03b895b82be) (w 0x1f8e0c485bb090e 0x68432d8a850ee9 0x28a44b4c7530dbe 0x1e5c416813b085e))) (q (q (w 0x2004411881f1056 0x13c42a687230fc6 0x1bd22a6c15f0c1e 0x1a741988b170422) (w 0x1bd632986510d22 0x1bd46b78a9f1769 0xd24668860f09e2 0x1d1428447238312)) (q (w 0x6844f147e38422 0x1c12391c72312df 0x194c32889330d3a 0x1dc0af834919a6) (w 0x1c8e0c484f10e46 0x252a4a6ccd51299 0x183c5f9894d0e46 0x1fc5da472382be))))) (q (q (q (q (w 0x121c4b5896f1ade 0x1cb43fb494b8312 0xcc434b868f0dba 0x13c44a5469782be) (w 0x31144e286968fef 0x39c25184a5086e 0x1bd45e08d9b01e2 0x1bd60af834919a2)) (q (w 0x10dc23b87e30d2d 0x1bd40d08bf90d2f 0x121c1a4895b0c16 0x183c0c485bb09e2) (w 0x1dc66887f7001a 0x16ec278848712b6 0x4ec4b446f58312 0x1e5c416842f140a))) (q (q (w 0x2004411881f1056 0x183c2a687230dea 0x1ca4185454d82be 0x1bd625184a50baa) (w 0x1c1c3d98cd90f95 0x370a391c0e7021e 0x1c8c2518c290baa 0x1c123f1cb49090e)) (q (w 0x1a7432989330692 0x34c44047f78ca2 0x34e66889530432 0x24cc0698dd70345) (w 0x194c108864d0d22 0x39c0858d9b119a 0x1f8c17985bb0dea 0x34e0af85a70312)))) (q (q (q (w 0x12942d9810b0345 0x257c2bc83bb001e 0x28ac002844d0e5e 0x28ac06983bb99aa) (w 0x15343f18bf319aa 0x128a069c4f10312 0x231c6cd80e70d2e 0x121c1a4895b00ee)) (q (w 0x334430785bb09e2 0x13c40c487e302be 0x1bd2069c54d01a6 0x370a226c15f1606) (w 0x29843dd85d5021e 0x28ac226872f0776 0x183c4138b490312 0x1b5c32d872d0a2a))) (q (q (w 0x1e5c09d8a290dbe 0x34c411881f1056 0x2fcc30784f10a9a 0x6540c7874881a7) (w 0x1dec55d877e8777 0x57c0c58dab0f0e 0x34e069851e889b 0xac5908d8b12a5)) (q (w 0x44432d80051846 0x127c07384590c4a 0x28ac50983cd1762 0x6240ce819f19aa) (w 0x147c0af860f01a6 0x217c66c888e8a2b 0x1fc3ad454d90fa 0x17560af8a3f12ee)))))) (q (q (q (q (q (w 0x249412c464d9ade 0x2f046c589d50cae 0x308c0158b2112a6 0x174c0888af7000a) (w 0x193461b849f08b2 0x13c4073854d1426 0x34c0cf819d0c1e 0x174e0af85150312)) (q (w 0x193640780ed0f05 0x284a0bfc9b702fd 0x5fc67c8603079a 0x174c25184a50b9a) (w 0x1454069819d033e 0x57c2ea8dc882ff 0x174e0af8b4e8a2b 0x1dd20bfc17f0a3d))) (q (q (w 0x200428f819d0622 0x5fe069860f02fe 0x175646086d90ba5 0x284c5d880e70a29) (w 0x6240cf8cd51456 0x2fd437746978a3e 0xc7c3bd46ef9466 0xd243f246f590d2)) (q (w 0x1f5444688a9114a 0x194c1b683db1266 0x1cc646085d50e62 0x2a7c3b184e50ec9) (w 0x1b7c36b865b0e5a 0x39c25184370ba6 0x1bd44ff81490e62 0xd2414a88f889cb)))) (q (q (q (w 0x174e432885b0eae 0x175430180e71761 0x27fc61c84370b9a 0x1bbc1df84e50ba6) (w 0x13c40c4819d033e 0x1a5c0bf85070a0a 0x5fe28f860f01a6 0x2ec43a980e7146d)) (q (w 0x147c5158189033e 0x13960af88271426 0x20b428f819f1779 0x34c0bf881f09ca) (w 0x57c47540d38c1e 0x139636e8de082ff 0x173625d84bd0de9 0x1b7c3528281162d))) (q (q (w 0x1d6a2e9c1490a1a 0x251454f80f10542 0xa0466883490fee 0xa843b145d582be) (w 0x1fdc4a28a9f01e2 0x17540a485d30692 0x33541208a130502 0x17340af84f10972)) (q (w 0xc7c3bf45d381a6 0x241a34bc8870bab 0x1f9c03b82110e26 0xf6c0a4834912b6) (w 0xd2427246d782be 0x52454480e70c9a 0x13c436b8a130a9a 0x1e1a272c69707b6))))) (q (q (q (q (w 0x12e427288a9063e 0x16ec24384bb097a 0x17342e980d30c1e 0x65c3ce44e581a6) (w 0x12f425c8a130ef6 0x5243f3419790be 0x1e822a6c15f07b6 0xd242a685cd831e)) (q (w 0x63c3d4454d8432 0xa844a9854d0ba7 0x33541208a13145e 0x65c27884bd0972) (w 0x15360c9876a832f 0x64c3c1444d889a 0x12f425c844d1426 0x65e06984e5032e))) (q (q (w 0x57c09f83510fcd 0xc7c3ba444d87b6 0x12f4326c83109cb 0x183c0cb80d30976) (w 0x440c9872281a7 0xc543db4197802a 0x236425e8779032e 0xe0410e8939103a)) (q (w 0x2c1c18011002a 0x34e278860f01a6 0x19e20cbc5ed14fd 0x147a18ac15f03aa) (w 0x63c2a64679833e 0x1a5e1ed8a208a9b 0x18ba36bc1950ead 0x52419746df8632)))) (q (q (q (w 0x1bd60af87388ddf 0x2a42389c4bd0a3d 0x2b743ce472388ee 0xf6c56e87a88e63) (w 0x1ce60af84dd0e62 0x1ede3b081d50ea1 0x5440a681af159d 0xa8c15286428fc7)) (q (w 0xedc0f78556854b 0x5440a687b2876f 0x1fde11481ae8fcf 0x2052463c195153d) (w 0x1d4a466c89f03aa 0x57c39f48eb80fe 0x23e60c787a48e7f 0xc124a2c15f1429))) (q (q (w 0x1c8c60b494b94de 0x21a2391c0d314c2 0x31e4545494d97ce 0x4340d749539426) (w 0x6024adc30b17ca 0x57c0c2418182be 0x123e0af848e830b 0x61a0c1c15f0305)) (q (w 0x57c270418782be 0x137e0af84de89c3 0x124a26ec15f09b9 0x57c24a449382be) (w 0x12460af8490892b 0x105a271c15f09c5 0x57c4bb441782be 0x22f60af88bc92d3))))))) (q (q (q (q (q (q (w 0x24124b5c15f1459 0x57c312490582be 0x25be0af8a408c4b 0xcca3a0c15f0e81) (w 0x57c51a433382be 0x26060af8aac92ef 0x2f32078c15f01e1 0x57c46b49a382be)) (q (w 0x270e0af8b1c91af 0x233a4e2c15f1881 0x57c52248cf82be 0x27860af8cd293bf) (w 0x2a4a4ffc15f1485 0x57c6794a1582be 0x27ce0af89f2943b 0x273a514c15f1a49))) (q (q (w 0x57c69d49cf82be 0x28be0af8d44945b 0x2e9a51ac15f1ac5 0x57c4964a4182be) (w 0x1cd60af8734925b 0x1b92250c15f0941 0x57c3ed46e582be 0x28de0af8a368fb7)) (q (w 0x3582521c15f1835 0x57c69b4a4582be 0x298e0af8ac2949f 0x36c2324c15f0c91) (w 0x57c6d34a6f82be 0x29fe0af8d9a94e3 0x2faa542c15f1b15 0x57c6d64a8b82be)))) (q (q (q (w 0x28060af8a00951b 0x28fa548c15f1ba1 0x57c54e4a3f82be 0x2a4e0158caa82bf) (w 0x2b2254ecd0d02fd 0x2ab62da83bd080a 0x124a391c9f70e45 0x335445c4aaf8daa)) (q (w 0x176255dc4bb1652 0x108c5e0494b9296 0xdc427e4ac380ee 0xd465044fd8de6) (w 0x3154564c423158f 0x252c16781b115a3 0x2bae10c88e895ab 0x7da57bc9f70a31))) (q (q (w 0x2aec57b4b03805a 0x194c49d84de95ef 0x9dc699827a961f 0x216c21f8730963b) (w 0x2304670473190b2 0x14b42844b4f8302 0x73469f45098a32 0x2d8e03f81848a5b)) (q (w 0x1eb238cc02b0e31 0x13fc4a94b6796d6 0xa045fe80f092a7 0x181a5bbc36719ea) (w 0x14bc1dc4b79984e 0x2e3c5fe82451526 0xed4529424583da 0x22ec0c14b8b83e2))))) (q (q (q (q (w 0x147a0ccc1390332 0x32d245dc51d0482 0x4344b94b93858a 0x1fd608787f492e7) (w 0x182a4fcc9f90b59 0xd5c3d64b978936 0x2e8e5d8857e9743 0x6125d3c1390305)) (q (w 0x3408945698ad2 0x2ec3544ba9800a 0x7ec5c64bb188d2 0x99c059804d0042) (w 0x19ec0c2818304d2 0x28c25c6c2e10cb6 0x9441e74bbd88ae 0x80c58342519536))) (q (q (w 0x1a945c68366960f 0x2f3633d8cae9787 0x18925f3c133030d 0x2fce0c38beb8cb6) (w 0x18845fac7150e59 0x2ff661e851c97f3 0x1d9a60bca4b0ecd 0x63c5b34c1b832a)) (q (w 0x306e60d8853112e 0x1e2a611c2110941 0x102613cc1b0326 0xa0437a4c2987a6) (w 0x30e610c8332986f 0x6c261ec35719e9 0x108a620c9170132 0xb2c0d64c4984e6)))) (q (q (q (w 0x3166184830503d6 0x155a5dbc595176d 0x10fc4a24c6f83da 0x31ee21f84e298f3) (w 0x138a64bc5251151 0x235459646d98db2 0x326613480f0965b 0x26007800918c5)) (q (w 0x14323e9c7d307e1 0x15b468d4c638dba 0x227c5c78814994f 0x32be0c98ada9957) (w 0x20e2661c19f0a35 0x1b6c26f4cc5843a 0x29ee68d8a7a8db7 0x5400b4cc78ada))) (q (q (w 0x1f40c14cd38022 0x20a4496880099b3 0x10fc26f425984b2 0x33ce03b896899c3) (w 0x208a686c43f0929 0x1cfa53fca7f169e 0xe5c2a24b4f8e2e 0x12cc0778490872f)) (q (w 0x34ce36a817e9a4b 0x283a69bc0fd12ed 0x1b5424a4d398326 0x35165fa861c9a77) (w 0x25ba6b0c18f0f39 0xf8468145c78b8e 0x24ec27a84f309c6 0x25bc50b839b072a)))))) (q (q (q (q (q (w 0x270a1cac3db0fae 0x16421f0c5370a62 0xe52681c1a70356 0x10fc3eb83e106d2) (w 0xf6c4b787011a06 0xf860458186872b 0x138c0c384150929 0x27ee4fd87409a07)) (q (w 0x1df4437883916d5 0x7040e282a890df 0x35a638187409ac7 0x176c6c5c5951a89) (w 0x28846df858c9b23 0x9ec58182769b37 0x368646a87409607 0x22f43cf831110dd))) (q (q (w 0xb52437c8091972 0x132c5254da7819e 0x18741b089f89b5b 0x21cc2ca86070bb6) (w 0x1c54396870b125e 0xc443be892f099a 0x7bc48b4db19012 0x2d2c53984209b7f)) (q (w 0x133c58985b71b87 0x21e42b685531072 0x20226e2cdb110ea 0x6745fe4dc98626) (w 0x374638a872097fb 0x34fa6e2cdc91b89 0x2a9c2e286fd05ea 0x1bd446a8717061e)))) (q (q (q (w 0x21cc29287410e7e 0x21c465c87c510da 0x2c0a6f0c28105eb 0x378e6d888751816) (w 0x171439a82fb0309 0x196c46a87170a8e 0x18943a0873f0ab2 0x21cc2db82f50a4a)) (q (w 0x21dc4048cb91bc2 0x37144388db110ea 0x26243a042f59b92 0x378c10888730a4a) (w 0x21e44388db110ea 0x323c2c649898bba 0x1c0c18786170b16 0x21cc29287410dea))) (q (q (w 0xbd42f189890502 0x32e44368dc510e2 0x21dc34383231012 0x133a17ac52f04b6) (w 0x2f0a30bcd190e9e 0xa0443787590102 0x250443c486f8b6e 0x20242ac8dc91aea)) (q (w 0x23543f788771b62 0x189443782f50e82 0x1f14436885910e6 0x36c443a8cb9106e) (w 0x2a1a437c2f50fde 0xe1421083bd14e6 0x20e43438a751696 0x36c443a85b710de))))) (q (q (q (q (w 0x2506539842290df 0x21d4437856d125d 0x36846ba492f9b62 0x24bc438887710e6) (w 0x1fbc404886f0ab2 0xbd6343860f05ea 0x3272343c3db13f5 0x1fbe0c1818501f2)) (q (w 0x2f52404cbeb0305 0x138a437c35b06b2 0x262621f892f87b6 0x27ee40588071026) (w 0x12400d82171339 0x18ec4bb81830662 0x26764b7869102fe 0xe64557caaf02fd))) (q (q (w 0x346614a8906991f 0x277a5fcc34917f1 0xa4436f4db18bba 0x2d1236fc367051a) (w 0xf2e21084230796 0x20526c4cd891795 0x12ec3914dc58616 0x13242734dc994ce)) (q (w 0x378629289c289cf 0xc141568c011545 0x1eaa6f1c73f0e2e 0x183c6f14de5831e) (w 0x5443654de383da 0x378c1844de9829a 0x37b60c789769bc7 0xcfc0998de90f56)))) (q (q (q (w 0x2a4c073827f05fe 0x65451b4de99bc6 0x26404788650eca 0x32c43658de91bdf) (w 0x37a66f18a9301ce 0x21bc3d58c0f1bd9 0x37b66f180e71126 0xd643d584f713fd)) (q (w 0x7846f6824d1ae6 0x37a41a083350606 0x183c30888ab1106 0xc7c3c44ded915a) (w 0xc0c5c281071be3 0x378c4278229115a 0x40c6f84df39bda 0x22b46f981eb0d96))) (q (q (w 0x37b66f68de30452 0x320c1618c31197d 0xc401582250606 0x37b46f188931526) (w 0x270c21f86ac9527 0x315c44f85db0a4a 0x2a4c5c2830303da 0x22ac6f68de3109e)) (q (w 0x1b2a356c8a50c1e 0x21d2549c10d021e 0x1ab66f18a930d5a 0x25a2618c2ed18ad) (w 0x37ce3b28c57832a 0x39c1148def04fd 0x28da6f7c6ad1bc6 0x21bc43287650776)))))))) (q (q (q (q (q (q (q (w 0x9c404c808f067e 0x8a4073889300b2 0x7846f182ff0d5a 0x1f0c3564de39bde) (w 0x30c46b947c39bc6 0x7846f687c3049a 0x1ab41148de91bde 0x1f0e1c98ab48d5b)) (q (w 0x147a618c18f1179 0x147404b83cb8796 0x37a627b87a89bc7 0x124a6f6cd690b21) (w 0x317a6f7c94f1996 0x2e3262fc51f0996 0x9a40d287990f46 0x189437a83570cf6))) (q (q (w 0x306c2858cb8971b 0x24ec36a8b8d0b9a 0x306e278896f02fe 0x63c3cb8a6b0d31) (w 0x19ec13488ff039a 0x63c3d74a6b8c4a 0x29ae53585d29beb 0x306c07884cd171a)) (q (w 0x12a45b58daf0502 0x1dc31f851f097a 0x317c2108de301e2 0x205c6138b3a971b) (w 0x220c0a4882c9837 0x297652e862498bf 0xcca6f1c2111345 0xa241324df7856e)))) (q (q (q (w 0x37f648f8dc09bf7 0xdac1b7858b1091 0x17a623885e89bff 0x1cb41a48bf90c3a) (w 0x351c0c14e018e2a 0x3e4186830f068a 0x18944b486f50cb6 0xcbc1a1862e9c07)) (q (w 0x23ba702c17b152e 0x8f470289771a2e 0x22411ec6250c7a 0x380c1a2830f010a) (w 0x23be38a869d06ce 0x279a6adc1071ab5 0xf4e093812b07a6 0x28e09680a30255))) (q (q (w 0x44a4f3c08b082d 0x30b2701c4bb1a3a 0xb0c1668cbf041a 0x39c4b44e0585fe) (w 0x3542705c0771c0f 0x32fc2bf838707a2 0x45a1e8c2c3059a 0x376c13b8d518536)) (q (w 0x36643034e0d8586 0x45c1e882450976 0x383400882c3059a 0x381417f822912f2) (w 0x34743b742458132 0x39c4b48d998326 0xe0c65480770596 0x32a2702c2cb0362))))) (q (q (q (q (w 0x383e16581b10706 0x10946cc8b110f65 0xdcc1b880e71c1e 0xb2c0d8868d1c0a) (w 0x1a3619c827e8363 0x6c670282ff0362 0x218c4308d5710b1 0x108c6ccc85b10ce)) (q (w 0x155c588873f0e2e 0x67c31c4e058a5e 0x153231cca13156e 0x3432707c1891a96) (w 0x9241164d0d8732 0x383c7024e118152 0xab4308868d01e2 0x315400582ff01ce))) (q (q (w 0x25e4019810f020e 0x44a0d8c2cd0362 0x1482263c4b7098e 0x4f4440468d8312) (w 0x4f43d44e05910a 0x4f6702813b0f5a 0x4f43d3813b10fd 0x1a344b789771342)) (q (w 0xab430385db134a 0xb34161861701ce 0x1d3c701413d8c22 0x14165813d0c2f) (w 0x4f616182cd0362 0x380e0028e030c0d 0x380c4d284851951 0xcec3f6813d00de)))) (q (q (q (w 0xb3465f8579022e 0x6c44bc82c30596 0x29c442d406f85fe 0x22ac52287fc827b) (w 0x11e42314485984e 0x9d410683d08fdb 0xb3465f824512ba 0x8a403782ff0586)) (q (w 0x380e07882458362 0x5c403884c70a41 0x4400281511426 0x347426680e482e3) (w 0x15ec10781710a9a 0x1482072c18912f2 0x153468e84cd134a 0x3941e8857302e2))) (q (q (w 0xb0c16582cd197e 0x62403789790362 0x5c65ef836681cb 0x19444bf869d0b5a) (w 0x1fec38646578cae 0x195e32b815f10ca 0x1e72386c15f1ad9 0x19ca4d2c865187a)) (q (w 0x166c61e82230f32 0x10ac11d85350b2a 0x2694045856902e2 0x195c38686510d3a) (w 0x15a602180e70646 0x219232bc0e71621 0x15a432b86738512 0x1430b8cbf0ab2)))))) (q (q (q (q (q (w 0x119c072806f1c06 0x1430b86071952 0xb3416582c30362 0x185c3038ca91542) (w 0x1416182cb059a 0x392233c3350362 0x14bc5cc40e5866a 0x195e0728e0a8ad3)) (q (w 0x1c3650684c70a2d 0x1c3428c80050c2d 0x185e4bc8011000a 0x25a403e8c130ec9) (w 0x1c54385861713aa 0xf44106857b041e 0x3940d880e70596 0x3c41618cbf0ab2))) (q (q (w 0x195c0378245059a 0x1d9c21f875a80df 0x1b5468f849500fa 0x18fa107c17f12d2) (w 0x131c1c886070902 0x83c035806507d2 0x44c19c833b0726 0x15a43088557022e)) (q (w 0x195c03785750ae6 0xbfc07382cb0a5e 0x119c0d88011000a 0xb3465f80e512f2) (w 0x1ae12280f10586 0x1be03b8beb174d 0x2852072cbeb11f9 0x6c60738305055a)))) (q (q (q (w 0x2c1a107c9911069 0x252c4af42458792 0x182a1e8c2c70bda 0x329c4274467899a) (w 0x131e6a689688903 0xa241e78891036e 0x7fc0d4828101e2 0x25da2b4c0ef05b6)) (q (w 0x1e422bac9691a5a 0x135413c87950422 0x25c402880f0502 0x3bc3728575100e) (w 0x153c52f849284f3 0x25c13c84230726 0xa543a88575100e 0xf3c3418815057a))) (q (q (w 0x36e440686610c5e 0x7fc0d482810ad2 0xc441b086e505b6 0x131c078427981de) (w 0x206444c8db9036e 0x7fc0d4828104f2 0xc7c07786e505b6 0xf3c40a42798622)) (q (w 0xa0c0788db91032 0xc7c1888279051e 0x31142db42798502 0x15a624d86c4898f) (w 0x15d65ea81e11ab1 0x15ee1b883730849 0x25aa30bc54f0845 0xe141f846579bfa))))) (q (q (q (q (w 0x1c365408b470dcb 0x151a0d8c1b112ed 0x1ac1844791930a 0x252e08684a680d7) (w 0x32ea4c2c5791819 0x31d41c849a5853e 0x1ae0358302941b 0x1aa540c4bd0a31)) (q (w 0x14f45c141e783ce 0x116c22a8112960f 0x116e6c3894688ab 0x23624a3c2891af1) (w 0x62c6db44b5896a 0x1cee003873a91b3 0x11325a3c21d1701 0x6845c6444d89ee))) (q (q (w 0x28ae66a8a2a9703 0x29824f5ccd513d5 0x26441de4a61843a 0x2c4e68d8b12877b) (w 0x225c1c21d1855 0x69c56540098396 0x6660c781988397 0x2ec222dc00508b5)) (q (w 0x121c6f74acb86da 0x10ee1b6843a971b 0x1c8a2ebc5d71461 0x264456a4723843a) (w 0x2ec645f818495ab 0x60a2b4c0330ad1 0x22fe03e8287117e 0x2cea5efc19d1875)))) (q (q (q (w 0x3c20a5c14b008e 0x2ecc49e4c0d8116 0x1dc49e4c139736 0xd3e1a78b869857) (w 0x2e1e0e38cad13d9 0x3402622c0ef0efd 0x31d627184dd0266 0x3c2654c1cd00d5)) (q (w 0x81465d4cad83c2 0x1dfc076880a840b 0x94e129816e9a03 0x2dea0f9c20503e5) (w 0x207a102cb2b041a 0x24ba595c85b0292 0x153c305492f8292 0x27846cb81829a37))) (q (q (w 0x1c006809e9a3f 0xbf416d82c09a5b 0x361e18988ac8583 0x5242504db7902a) (w 0x37f618988869bdf 0x342701c08b10c9 0xd5c3cb4e05820a 0xa7c6a84e0b8692)) (q (w 0x3106620827e9aa3 0x1bda709c09b1315 0x1f7c4f54e158d4e 0xbf434484948fbf) (w 0x385e66a8bfc8d13 0x158a6c0cd8110c9 0x15646ae447d88fa 0x35764e986f48ac7))))))) (q (q (q (q (q (q (w 0x18843ff823f0c5d 0x72a70cc36703fe 0xcbc196804d046a 0xe9c47089c69c37) (w 0x18fc6d68b4491c3 0x2f825a2c8c30a3e 0x31cc0d14ab7956e 0x15b423e84ce97c3)) (q (w 0x1cb449d8a2888fb 0x52438a896f1bde 0x624489854c9453 0x32561cc8c949bdf) (w 0x6026cbccd11b2d 0x13342674b0f961e 0x387e0c7879a9c3b 0x18ec4038a9f0ea1))) (q (q (w 0x38864bb817f01fa 0x270a711c2190941 0xfcc1be4e258a4e 0x389e188877e86fb) (w 0x1d6a714c1950ea1 0x5844054e2b832a 0x1d940ca8bc282c3 0x1f64448884d13aa)) (q (w 0x38be67a8db69c5b 0x1e52718c7030b15 0x21fa719cb7d1676 0x221c440886b192a) (w 0x2cde59b854490d7 0x1daa5f1c00717c5 0x353c3174e35863e 0x353e186830f123a)))) (q (q (q (w 0x162a07bc0f70569 0x151a15ac3f507fa 0x20a21fec20303f6 0x204a71bc82b0a4a) (w 0xf0453b4bef97de 0x15ae37e856a9c73 0x88a71dc6c3082d 0x36b44fb4e3d8ce2)) (q (w 0x39060e68a5c9c7f 0x31a4026839d0d51 0xad41e08445087a 0x285c292850d082e) (w 0x1d0438186c107b6 0x235a354c17f0dba 0x6543b24e4391ea 0x1d543af8bfc9c8b))) (q (q (w 0xeec0c981950e8e 0x2bc63818af08ebf 0x2cfa54ac19f1529 0x5242714b3f8ab2) (w 0x392603e8bc29c8f 0x3922725c8510ece 0x33047084e49850e 0x1afe35f84209983)) (q (w 0x1712708c3570f4d 0x183c5c54e4d8bba 0xe141d58a569717 0x79c386806a8757) (w 0xeac2be470d800a 0x31544d843ab8e1a 0x2224724457d80d6 0x1c363b088450fa2))))) (q (q (q (q (w 0x21ec44a8c7710d9 0x2ab2436c5370a62 0x2c61a8581041a 0x145c583ab0afa) (w 0xbc6ec4c558c22 0x2e2c1d5857d18aa 0x1a7c3b4402f8c22 0x368c45343ab8eb6)) (q (w 0x2b222bec8a1115e 0x1f14724469f8136 0x3c43ac8cb9106e 0x25bc4d0886d0c4a) (w 0x1f1630786110d3e 0x31563b08d570ec5 0x2f0a63bce2b032a 0x355c03e88490faa))) (q (q (w 0x1d6a386c70d18aa 0x1c343e4883b1c92 0x274c07887c518ee 0x25bc4d0886d0c4a) (w 0x183c3088b8b0d3e 0x1f746138e4a8e1b 0x18944e980f10e1a 0x1a7c4b789a110da)) (q (w 0xc0a34fc6110c1e 0x1a7c15683050062 0x1c3603e87648d3f 0xfc23e2c02b132d) (w 0x1452a85b1080a 0xbe34f802f0c22 0xba34fc1930f19 0x14ba017cac711ce)))) (q (q (q (w 0x100c52a48e78c1e 0x274e7248624932f 0xc5c48e8d171a71 0x1e2442688910fb2) (w 0x2d7a5c5ca450dea 0x18342974c558ada 0x175c4f74c7796ba 0x2d740f880051b1e)) (q (w 0x5cc1a08d5c8baf 0x317418382c701c6 0x31dc2eb802f0262 0x68c0c489970986) (w 0x34740038c550f7e 0x29542038a470c02 0x14ec1da81f113e2 0x260c015800b16be))) (q (q (w 0x14644cb8a568263 0x14bc63b83b50262 0x173c541413196ba 0x173a0f8c0071a3a) (w 0xb418343b5800e 0xb61da8ac90056 0x14098871f15a9 0xb60168607005a)) (q (w 0x64c07784a9124d 0x1e0c67c887d112e 0x135454243b5904e 0x5fc4bb863b1b2e) (w 0x173e0028de6880f 0x2e2c1408d351559 0x640058349162e 0x1894352817f0c76)))))) (q (q (q (q (q (w 0x3c40f8817d0262 0x338c20345d78b9e 0x5f41da800b0bae 0xb42e780f103e2) (w 0x5f401683b51c1e 0x1fd2016c1f10016 0xb601681f18976 0xbc01684eb14a9)) (q (w 0x25e460f43b583e2 0xb400583b50a32 0xb60f8802f0262 0x1b3a098ca4310fd) (w 0x16da0f8c0050132 0xed663982c31aa2 0xfc69e819d1611 0x375c1da8389071e))) (q (q (w 0xdc43948c590452 0x42c18481e103d6 0x118a1c4c10b094a 0x4b4251847b0c22) (w 0xc2415f8389004e 0x9e63982cd0216 0x7ac112829b04ed 0xe2625e8c02859b)) (q (w 0x36b42a643b58a9a 0x365c36d44eb8776 0x175e15682cb1366 0x153408182cf0609) (w 0x3444bd815c8d9f 0x2bc21f81230bae 0x102c22e8df50b9a 0x289426284cd13ee)))) (q (q (q (w 0x32e40c48c0309d6 0x545c08103076a 0x13c41dd854d11f2 0x153431f86cf184e) (w 0x63c37141238776 0x1b462d806482bb 0xed604888e507d2 0x25401c8b810159)) (q (w 0x1b461740398016 0x440488b810156 0x624091803902ba 0x1b647c83bb0a9a) (w 0x147c31f840b1449 0x279c57d84da812b 0x1ce428683db028e 0x1b0c36a86dd0f52))) (q (q (w 0x1e743c787a302fe 0x48e0c4851f0952 0x1e84205cd3316dd 0x62428f8daf0952) (w 0x1316613879b0f4a 0x2ac144807714d5 0x2d1404a84cd01e2 0xeec5c081890a3e)) (q (w 0x1e743cd854d0f4a 0x1b43ca80fd098a 0x2563ce83bb0a9a 0x2e3a262c1c113d1) (w 0x7bc68544db8216 0x2f3431244eb9766 0x177453187a88baf 0x32943d346cf8f5e))))) (q (q (q (q (w 0x1e5448282390ab2 0x1bd418987970c32 0x392414a8793120e 0x1e8c0c481a10e92) (w 0x1c2c31287990f1e 0x17743678a070e2a 0x8e63d78e350f5e 0x267226fc6d109bd)) (q (w 0x2d417b880d1006 0x25dc14882db034e 0xd2448384a1142a 0x186614a87628523) (w 0x1b3e6428c7f1775 0x1b461d889411731 0x2e645cd8b411315 0xebe1d780d28db7))) (q (q (w 0xee2394c5790c15 0x1ce62978a531942 0x286437485e11c49 0x1e4e1ee83db0c62) (w 0x69c0d58c690fa9 0x2e641d88c48924f 0x262e38e8e009283 0x16344d18b390b7e)) (q (w 0x1d043818595055e 0xd246c586250c7a 0x262e59c898a93d3 0x27346e0814909f1) (w 0x2ce44c586e1056e 0xfec1a486250c7a 0x16b227cc30d17f2 0x268c4f485bf0e36)))) (q (q (q (w 0x1c0c4bf82af0b1a 0x11c4312863d0e82 0x2fe41fd83491b16 0xf2431142af8b2a) (w 0x16b418783fb055e 0x362c238874112fe 0xabe2ca8bf90692 0x226442a87e109f2)) (q (w 0x2fe41a48d8b08e2 0xc3441888a90b2a 0x60403d8d1689f3 0x2643734623830a) (w 0x1c6e0cf8ab68dc3 0x27a634f8b6b0ed1 0x179a529c27701e1 0x225c6a545e7842e))) (q (q (w 0x13cc2864a5790a6 0x14a437486b112c6 0x21443ee839b0732 0x288c3eb4a6b912a) (w 0x2a0e38d88768faf 0x21404484110fae 0x109c1ed88950fba 0x31f444b88530856)) (q (w 0x1b7450287ad081e 0x2a0a208c8ab02fe 0x1eb4208841714d6 0x1b0c4298897140a) (w 0x1a5c1ed817f0dba 0x10ac21387410e06 0x169c455840f18fa 0x1f5e18b8d468823))))))))) (q (q (q (q (q (q (q (q (w 0x21dc45080ef191d 0x146453383cf0952 0x13c418f88af0f16 0x22863c582811156) (w 0x244648889f70a39 0x1d044b4870309ad 0x20bc654826489af 0x1bd43fe8345046e)) (q (w 0x1d0449287fd0506 0x189c18b891c84cb 0x21dc38d87ad026e 0x2f0c0c180e901d6) (w 0x225c0458b11195e 0x39243b3865b10a6 0x18943ee8851112a 0x29ae3fe878b0326))) (q (q (w 0xc2403580e7080d 0x34d41e78b3315ee 0xa04457802d0b6e 0x121437a831f102e) (w 0x219c42988970622 0x1ff43c5819314d6 0x4d426a87ac880f 0x18bc31380e912ee)) (q (w 0x2f0c1328083010e 0xc5c1b08817115e 0x214c44b8311063e 0x225472487670636) (w 0x64c31287dd10a2 0x4d620387fd0f16 0x1d9a132c35716cd 0xa2414388ab0d2a)))) (q (q (q (w 0x1ff442988970502 0x363435c4407826a 0x219c05880391702 0x2f0c03b808b1a9a) (w 0x6dc3d6819d1c96 0x101c37a835506ae 0x1f74457831d0632 0x214c44b889510a2)) (q (w 0x309c31281350ffa 0x214c44b8264880f 0x1f7437a8e4b026a 0x309c31287fd112a) (w 0x9941438c1684cb 0x4d420384cd0ffa 0x147c5c08240826b 0x138a132c1a10c7e))) (q (q (w 0x1b740a18977016e 0x26c4c1440782fe 0xcfc1a08366890b 0x9fc1408031170a) (w 0x1a74099807704f6 0x214c38a897712d2 0x2eea018c0e7026a 0x25da34ac56d1966)) (q (w 0x39c61387fd8266 0x1d9c5b188669307 0x4d41148d0f1a26 0xbfc17e881694d7) (w 0x2a0e0e680e7055a 0x2a0c19f83410de9 0xa044b4807704fe 0x189431d868b14d6))))) (q (q (q (q (w 0x4d411480e702fe 0xc24c1cc271306 0x1342018c983184e 0x47c2b4849b0ada) (w 0xe2c201851d0a32 0x30d421083f11696 0x47c5db88aa823f 0x8444c188a70846)) (q (w 0x1d0438186110062 0xa845b18766823f 0x164c2ca88ab0b6a 0x4d408f88670d0e) (w 0x84445380e7184e 0x18ec30888850062 0x39c6138cf302fe 0x47e0ce8a568063))) (q (q (w 0xa041898db9102d 0x260e4178135120e 0x2e9a52bc0e70309 0x9ea48fcdc1123e) (w 0x4e41a881351846 0x241a541c82f0f5a 0x20bc54181890502 0x20bc3d6818900de)) (q (w 0x9f4263842280df 0x2a0e1a484a0898f 0x2ade22080f51a05 0x1ec13e81cd0581) (w 0x21444b48077008e 0x1ee39f8637026a 0x2ce455382e31b15 0x205c26d878a8583)))) (q (q (q (w 0x136e09a8313063e 0x22bc428c4bb099d 0x306226dc87709b6 0x254c5d04aa78976) (w 0x229c4b7893313ae 0x21dc429889709e2 0x219a564c4db1156 0x364c4538437142e)) (q (w 0x146c03780310946 0x322c4428ac910ee 0x2b54308806e95ab 0x31f256acac90a36) (w 0x14bc53387f11986 0x2b2426d88ab10ee 0x10444334ac995aa 0x22ac29788a70fe2))) (q (q (w 0x21dc56484bb09b6 0x22bc4c18611110a 0x309c43b8ac90976 0x136e1a48b768823) (w 0x22aa43bc311102d 0x22bc70e8d1d1b22 0x205c43b878b0626 0x4d46dc8349114e)) (q (w 0x2216189881690ef 0xc443c580d91a51 0x8940f78b570d72 0x9ec13e8c1d0ece) (w 0x1dc4578a6b00f6 0x306c44280fd0e56 0x189432d8b8f102e 0x309c43b882f0062)))))) (q (q (q (q (q (w 0x1ee2978411026a 0x31c4b0819d0225 0x155c5c78ac70062 0x121c09a81ed0606) (w 0x309c37a852f0822 0x2e82089c07b0502 0x205c188878b033a 0xa0461386f50226)) (q (w 0xc45c7411380f6 0x309c09a8907105e 0x1e2a03dc07b0502 0x221418888af1226) (w 0x1ee089807b102e 0x214c44b8a131741 0x309c27887050227 0x22bc266878a8823))) (q (q (w 0x146435cc3130622 0x1c5434e872d0822 0x1c5439684fa90ef 0x146451984f10f5a) (w 0x22ac4538853112e 0xc443c5487790ee 0x1ae635c8876910b 0x21de35c8dad1109)) (q (w 0x1e2c1ab811f0f59 0x1bd41898311115e 0x309c43b8767052a 0x15dc18988ae823f) (w 0xe1408f88ab14ea 0x28946e3411f8d72 0x22ba35cc853112e 0x225c4f88a251b8e)))) (q (q (q (w 0x18fc3c5487790a6 0x15f414a831f0ece 0x22ac38a870b115e 0x17a46c5488580f6) (w 0xb041b0871d13ae 0x1c5439688950fba 0xc46308cbe8bd3 0x241c2d6882f0ab2)) (q (w 0x309c18b831b0bd2 0x47c40b87150e16 0x13343c585f70b2a 0x17a645588a7110a) (w 0x188459488a110cd 0xd842da8593080a 0x13342d3807b0502 0x27c425d87150e5a))) (q (q (w 0x1c762f48853112e 0x54403882c31bf1 0x31643d68305001a 0x20bc1a083570062) (w 0x133438e89070dea 0x214c44b89f10986 0x47c40b8c27026a 0xd5c30886928063)) (q (w 0x6742c987ad00de 0xc7c1c2878b13d6 0x17a403d872d0d72 0x1c5401888af0a3a) (w 0x1ae41c281128063 0xa0461388af0dea 0x1be42980310482 0x1bc26481130de9))))) (q (q (q (q (w 0x309c42982410502 0x275c453406f8062 0x1c541c2872d0226 0x13c403788ab10ee) (w 0x309c38240318062 0x13c438a872d0d3a 0x22ba037c0310a32 0x2ff43c5831f162a)) (q (w 0x104403783570f5a 0x1c5434e872d0a32 0x1be0188853112e 0x229c2be859513f1) (w 0x22ac38a870b0062 0x1eb2038c07b00de 0x147c278819f09f6 0x1cb401888a70a32))) (q (q (w 0x1c414a87670e2a 0x146a018c06f1156 0x6445b1406f89fe 0x36e41638d5080e3) (w 0x5240c3407b996e 0x47e0a581808227 0x100407885cf0edd 0x25b44f1825d0c1e)) (q (w 0x8d40db86b10782 0x163c17185e503fe 0x156c2ca88cf0b5a 0x12a43c087770eda) (w 0x235438a870b07e6 0x1e343c387410e06 0x1dec1f483d70976 0x4d63c1877913da)))) (q (q (q (w 0x101409a89eb0f11 0x1de44f684b90976 0x1dd209ac7850f06 0x183c3bf818911fa) (w 0x1dc204860d0a3a 0x27b425c842113d6 0x196c3c187790ef6 0x52e09a84bb0c4a)) (q (w 0x25b40e6830913c5 0x12ec3c683930ad2 0x52c3c4841b0f0a 0x1dec3a088d5026a) (w 0x235471c8b36826b 0x156c46787410bbe 0xfcc25484870f02 0x1e343c1877913da))) (q (q (w 0x11ba0a5c0310976 0x18742c682e1046e 0x1c8439687030bfe 0x270c38a874108d2) (w 0x27ac2c985dd1b62 0x1e341f987770eda 0x1e220c8c7850a4a 0xc429281910296)) (q (w 0x12e42548785026a 0x1e0c3bc89ed0976 0x175c07841358f0e 0x29cc138810d0502) (w 0x1fc45cc876f1b0a 0x12ec2dd852f0e32 0xf9c49e807707d2 0x27b43bd813511ba))))))) (q (q (q (q (q (q (w 0x1dd20a5c7830ef2 0xa043078191920e 0x100c6c2851d0312 0x23741f3814b0062) (w 0x1de44f6877b026a 0x148c510414b8f06 0x1c0c0a587890826 0xec43c384bb0e82)) (q (w 0x1dec09a88dd07ae 0x17746e885fe826b 0x3c432289e28297 0x15642a8839313ce) (w 0x1d0439086c10bfe 0x1dfc2ee83db0e2a 0x183c30880310a5e 0x1e1c25d878d0952))) (q (q (w 0x26a43c44241826a 0x17fc6c5861d0ab2 0x104e30680308823 0x1e3425484110bba) (w 0x1c5439687210976 0x9043ba83490f0e 0x146e38d87468823 0x86422686750ed6)) (q (w 0x1e1c09a87790f06 0xf1c270444d8692 0xd2427b8981027e 0x52403d8290827f) (w 0x3c409f876b0a36 0x14740c48613089a 0x1dfc1ed82410eea 0x1de43c381350822)))) (q (q (q (w 0xd444ff413f8f06 0x284c1d7876b0062 0x1de43c1813f09e2 0x1dd425d878d0972) (w 0x222a09fc4110482 0x16544c0876b0e36 0x1dfc1ed813f0f12 0x1e0c12087750822)) (q (w 0x4fe09a87870ef2 0x301a120c5dd1b15 0xb8c2f286b31672 0x1c54467842b0e16) (w 0x1e043bb876d0b2a 0x1de44f683f30952 0x1e3409a87870f06 0x1e2409f87850976))) (q (q (w 0xd24234861e86a3 0xd3c2e282b308de 0x1c8439687170bfe 0x177438a873f1386) (w 0x1ddc3b680310a4a 0xd3e3c6878507e6 0xa040788b871b75 0x14740c48b17089a)) (q (w 0x1a94306877f01a6 0x1dd41a7840f0c4a 0x1e1c09a813f06a2 0x12ec3c1877913da) (w 0xf6c718434f8952 0x1dfc3a085930a4a 0x183c30889eb0062 0x4d425c87870f0a))))) (q (q (q (q (w 0x12ec1a78351027e 0x4fe3078030826b 0x1d1a1a7c78d0bba 0x183c5764351850e) (w 0x284c27f850515f2 0x187c2c983570ed6 0x1de43c184f10c36 0x1c543968519026a)) (q (w 0x14621a7c34f026a 0x62450343c7826a 0x27ac53687108823 0x1fd45a4876f11c2) (w 0xc2226c9e3026a 0xd243c6844d13fe 0x1136278834f0eea 0x34c1408cef0b71))) (q (q (w 0x6242c980310dea 0x1c8c28f8bf913fe 0x4d43c184f1089a 0xd3c3ba83490f1a) (w 0x299c1a7c1350a32 0x113458a8722889b 0x11361a781350f06 0x2c8c21080a50345)) (q (w 0x146225cc3910a12 0x12e409a85058cc6 0x147c58a8af71426 0x1e0c1a7844d0a32) (w 0xeba1a7c1350ef2 0x3504576444d9162 0x146424f8477089a 0x12e62c98db0889b)))) (q (q (q (w 0x16d2284c18915d1 0x133c3c685090972 0x1dac3bf83af0062 0x11341d68a1313ee) (w 0x1e0c28c851f09e2 0xd3e3bc8135069e 0x1daa226c2ad196d 0x1d1c0d8871b0272)) (q (w 0x1de43c18367052a 0x241a25cc34f0f12 0x1dca284c295032a 0x153409c8a4f0972) (w 0x14243a3871b0ed6 0x1e0c1a487150d3a 0xc41a787890ef2 0x65428d44b98eea))) (q (q (w 0x146e3bc87830a9a 0x2c343bf80e7147d 0x27dc1d7457d9936 0x1e0c28c860b0ae6) (w 0xebe09a84b90ef2 0xa042d685950f0d 0x1dbc3518c2d12fe 0x278c5a48b7703da)) (q (w 0x15643c487790692 0xeb44fb80d28b1f 0x278c0f689590aaa 0x15f43bc87830b1e) (w 0x1dd425c851b069e 0xeb61e383af026a 0x57c3bf80e71415 0x23043bf415f864e)))))) (q (q (q (q (q (w 0x364c54c80e708aa 0x1a74328815f0ef6 0xeb43b88289162e 0x12e428d87750afa) (w 0x57e09a834f0f12 0x1e2428d8a2d0ee9 0x18c3b743ad869e 0x1d1c5a487f5012e)) (q (w 0x241c28489e30502 0x1e2425c851b0eea 0xeb40788135069e 0x13c41a48ae280c7) (w 0x1cb40318519075b 0x3552031c775026a 0xc642158d8b1672 0x1e3448384270692))) (q (q (w 0x1e043bb876d14ce 0xd3c3c4851b0eea 0x1e1c38a80630ef6 0x1f942398d04875f) (w 0x2c5c30f813902ca 0xefc27f876b1c16 0xebc278872301a6 0x1a74325872d00c6)) (q (w 0x16ec28d815f0e2a 0x1ddc3b687750972 0x1e2409a87830f02 0x3672031c60f069e) (w 0xd3c3c4896f1266 0x149434b415f89e2 0x25bc3808787075f 0x254c59a87850ef6)))) (q (q (q (w 0x284c3bf80630062 0x57c1ab876b09fe 0x1e2409a87790f06 0x2dd2031c3c7069e) (w 0x268a09ac42300e6 0x864517415f856e 0x1d4403f8806869f 0x1da403f8868878f)) (q (w 0x1dfc259888688ab 0x11ce2498495087e 0x18a249c6f71a7d 0xe4c5a944b981da) (w 0x15562e884a28a37 0x15f62c083cd1bb1 0x1a222c0c51b0a95 0x12ec530458f887e))) (q (q (w 0x175e1ba837f0ba3 0xd2e1a582b3065d 0x44a2efc0fd05e9 0x12e466d41138116) (w 0x12ec5b782f48973 0x18455a45e58952 0x17a65b283b10dce 0x372c13f82290dcd)) (q (w 0xe4c46b88a88c1b 0x19d606684a70cc7 0x1b9c03086631569 0xc430681cd0cea) (w 0x17a62f488a30c1e 0x9fc306c0771011 0x19d603b8ade8cc7 0x108c61a85e91291))))) (q (q (q (q (w 0x18ec0c1807715be 0x34003813302fe 0x17a62a08157018a 0x6343c68b450ed1) (w 0x1ebc44d81890316 0x17a60a685e90317 0x24c443c8d371031 0x62c2f488a316ca)) (q (w 0x4cc06280cb029a 0x36fc47286e6818b 0x245c01a898c8197 0x33cc61b827a8bd3) (w 0x2d4c2c846898682 0x14941c983fd191a 0x1b9c02188a911ae 0xb8446a87031962))) (q (q (w 0x7ac45186f50e82 0x9fc4ae8281039a 0x96c191889904f6 0x1a8e344860f0062) (w 0x1b9c06282cb067d 0x1a2435180990136 0xe4c2c788788d47 0x2b7c21181cd1462)) (q (w 0x33c0638cf304fe 0x183c01886a31032 0x1844443833f055a 0x3904620458f8d12) (w 0x1a8c40c88570b1e 0x17a4344833f055a 0x2b3c13884228b1f 0x163c01a8857018a)))) (q (q (q (w 0x1a8c13880cb15be 0x215c2c780c5159e 0x245c370827e8197 0x32e2c780c50196) (w 0xd542928b1b0b19 0x51c38182e10b2a 0x1d0437a88871152 0xc8c44c86110cc6)) (q (w 0x183c01881f904b6 0x25c3b481950502 0xa7c45688a31396 0x9dc1068a8704ee) (w 0x2a3c51041f990ae 0x235c3a083930e06 0x16dc45488ad0a4a 0x79413882091146))) (q (q (w 0x183c01881f9039a 0xc3c21841f99396 0x1da42f085e30466 0x25c2e28c65115a) (w 0x2b7c15682c91aa2 0x32c419f88191606 0x226c3f0889910aa 0x14942a0800703f2)) (q (w 0x1c5c062860f0062 0x21ba106c8a90e7e 0x6543d786f50502 0x1dc04b87691b52) (w 0x196c30888871136 0x252213bc3410c4a 0x108c61a8c651726 0x83413b89c915be)))))))) (q (q (q (q (q (q (w 0x3400381f90a82 0x3f4065420d8c22 0xec41ac88790316 0x7e44e4842318ca) (w 0xcd465b881904ee 0x7e610688a303f2 0x32c0ca89e90315 0x33c518887901fa)) (q (w 0x32c419f8819170a 0x226c10688a303f2 0x314006800710ae 0x32e2f486e6818b) (w 0x7e604c8e431145 0x1b742478d2109b9 0x10841eb817f0daa 0xe4c1d88879087e))) (q (q (w 0x9fc0e681f90846 0xc445480cb0132 0x314308860f110e 0x285c30a89c2818b) (w 0xf6c3a087030b16 0xe745ad86aa8197 0x37b410f8bcf0cde 0x7e639f86f107b6)) (q (w 0x13428684f10fbd 0x10fc21e887903f2 0x165c2cc80cb088a 0xebc2c588ad0b26) (w 0x1d046f686dd0e06 0x149444383db02fe 0x183c01888a90c22 0xc8c44c88551146)))) (q (q (q (w 0x32e062886904b6 0x836049808f0dcd 0x215c44d8bfd0971 0x228c2388de0843f) (w 0x14bc21e8c6f142e 0x87c40c860f0062 0x1ebc0a38627126e 0x36a454f83930046)) (q (w 0x10a4360863b082e 0x5fc51b8407085a 0x1f8444c88550e82 0x654454888707b6) (w 0x87e308886900ee 0x226c6fa8b6b0d3d 0x9de10f876910ae 0x15043548be30061))) (q (q (w 0x285c2468879074a 0x39c3f0889910aa 0x1d0436084170046 0x24da1d2c86907b6) (w 0x1aec1d283fb09e6 0x8c0a386270c66 0x18ec20b81830782 0x1d040bf89690d82)) (q (w 0xf6c3f0889910aa 0x2c443488a9110e 0x87c3b4820d04ee 0x2062106c0770c22) (w 0x87e07380fd0f62 0x1acc3d7818b0fdd 0x22b4068855d01ae 0x17142dc843708d6))))) (q (q (q (q (w 0x151417d85590b92 0x215403b83930a96 0x26c37387e11132 0x3b43c680e70132) (w 0x206419e826f0836 0x1cfc38b86f11b96 0x164c1eb817f0c76 0x1d04381858d07f2)) (q (w 0x228c01885251bda 0x1b9c10f88791732 0x14bc13980990136 0x31410888a90c1e) (w 0x8340628339041a 0x83404b876918ae 0x1d45b9418b80ee 0x5341ac80dd02d6))) (q (q (w 0x6241dd8075838a 0x87e23f82f0841b 0x20b44798de50de9 0x23e40c48dae84ef) (w 0x1b3a17dc54d0776 0x17ea0cbc251032e 0xd9418c831d15ae 0x10ac1b187e509e6)) (q (w 0x25438a870b0e5a 0x37943c787990f46 0x387c6d785cd031e 0x300c25e8cb91bea) (w 0x15341dd88f90312 0x48c07843a59bde 0x10242da8b810542 0x300c2788a2507e6)))) (q (q (q (w 0x1c4c2e68cb90c7e 0x62470f818f1222 0xeec1d2854d11f2 0x35432080668247) (w 0x10e411f80450142 0x59c0b286210ffe 0xd5c27b8add0dea 0x24ec38a872d0c96)) (q (w 0x18ec55f8b7d12de 0x4ec4bb80f502fe 0x19e0458808808b 0x19c42d8a43103d) (w 0x3560ca87608143 0x5960ca81930e8d 0x270a0b3c43f1241 0xfe621f83a58bba))) (q (q (w 0x10a60a48349065d 0x10c627a859b13bd 0x10e60a383dd09c5 0x386a222c143156d) (w 0x11fe0ff82b7061a 0x54e1f5850102a5 0x37dc15b826314b9 0x163e0458834891b)) (q (w 0xc2163c2c70061 0x176401845b98bda 0x17a62dd85f08bb3 0x14ba2f6c5bb0be5) (w 0x172c018452f8b76 0xb562dd82d48b97 0xc2231c5bb08c5 0x16ec22e445388a6)))))) (q (q (q (q (q (w 0x11862dd846088bb 0xc2232c5bb08c9 0x16ec309445988b2 0xb4e2dd82d28be3) (w 0xc22f5c5eb0061 0x16ec57642cf859e 0x17ee2dd8b708be7 0x2e72307c5bb1649)) (q (w 0x16ec27446138b76 0x18562dd8b5489d3 0x3222310c5bb17d1 0x16ec3a746418b76) (w 0x198e2dd8c008c97 0x1a4a344c5bb0fe1 0x16ec55146938b76 0xcae2dd832a8d47))) (q (q (w 0x2a42354c5bb1c11 0x266401846ab8b76 0x1ae62dd87188d63 0x374a35dc5bb13dd) (w 0x16ec16b46c18b76 0x34e069803085af 0x253228bc5bb0a2d 0x16ec64346e18b76)) (q (w 0xd761ae80308e0b 0x3662389c5bb197d 0x16ec5b047198b76 0x1c8e2dd87ec8e3b) (w 0xc21e8c3d10061 0x16ec43644018802 0x1d9e2dd8da68e9f 0xc239cc5bb0e71)))) (q (q (q (w 0x16ec10f407b80f6 0x65e0cb8030843f 0x3262018c95f0061 0x38fc31f45bb9166) (w 0x1dc6479882c8edf 0x31cc08584c10aa9 0x27742314555926a 0x13dc631817e8f17)) (q (w 0xa7414c800e8f33 0x1f762ed861e8f5b 0x1ce23efc687100d 0x1494688473983da) (w 0x218443187e58e82 0x1a1c66b858c8fdb 0x164c3f7c7410e06 0x16fc30e47f18422))) (q (q (w 0x163471b89a30692 0x1c543a0872d0e06 0x8442c987f10c22 0x16fe2c982110fda) (w 0x18a3f8c84b1b91 0x37a470b87ff863e 0x14f43f888a91b62 0x1844440884b0b26)) (q (w 0x26541c285bf0b46 0x12a453647f18496 0x22043f888730c9e 0x1fb41258611132a) (w 0x16fc44e85930422 0x13bc1c584608fe3 0x3412585a5132a 0x8bc2f8880980be))))) (q (q (q (q (w 0xd2430e48178496 0x1c5439685930bba 0x20be2df87f11056 0x14f44ca83851b91) (w 0x1fc440b824b1096 0x16fc41788a915fe 0x16bc5bc8c808b7f 0x9f4184849b160e)) (q (w 0x7b43228c6f05ae 0x92c115805b0a5e 0x9ac33d86248937 0x7b44ad87388fe3) (w 0x205e06e81728e73 0x57e418815f1031 0x20be33b83491a89 0x20ba429ccb30aa5))) (q (q (w 0x126c34a815f0bba 0x164c2f885a31012 0x16fc2978aff0422 0xbf20afc24b0456) (w 0x202615b849b81fa 0x3862f48a8101c1 0x3840b980df13c5 0x154c1dc8571160e)) (q (w 0x16fc297858503e6 0x15402f800d000a 0x16941148339066e 0x57c2d189950716) (w 0x73452040e18496 0x2a414085af150e 0x15410881a301e2 0x4428e822900b6)))) (q (q (q (w 0x28ec2d285191852 0x168c2df852f01c2 0x7ce125815f000a 0x7cc70e8121043d) (w 0xce419b85190a3a 0x38451d8b070b4a 0x57c2d185bf0a5e 0x153c56141218496)) (q (w 0x19ec2db80a904d6 0x73452086250502 0x37c020830301e2 0x28ec583812102e6) (w 0x26542d1838501c2 0xcdc19c82290b4a 0x17c02a805b02be 0x14bc1258211000a))) (q (q (w 0x87c28c40558b7e 0x1a544f1805b81b2 0x2fec0d783390e72 0x15c458383810b5e) (w 0x16fc297822d10a6 0xcdc2d289950b46 0x1561258055045e 0x3012070c687110d)) (q (w 0x1ec5838c4b058e 0x8ac117853d05ca 0x48612585a3027e 0x164c18987df1025) (w 0x57e02a81210422 0x57c0f9c3131015 0x48602a84130242 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,8412526041763293757582),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,614091105752655567393698275481),(20,109412682498185),(22,136903090692231),(23,963884132261617799),(24,136903694655602),(27,8523328107792261324935),(28,8412647630705620295815),(34,409875399947059229),(41,584376614251204040031361687691),(42,130305953718387),(45,614084757342418442068723654771),(49,14429650968),(51,43433863675930),(53,136901748514982),(54,113811735674913),(55,120411020066973),(56,1288072925815160849),(58,56523960509000858683441290),(61,8892371100398534385778),(70,1582191371073917348503010435743750),(74,5755893105589263540252),(80,8043708259918338588698),(81,7969682573058819367055),(98,9150517408498885935224),(101,9150620991290315456632),(105,995415378846400626),(106,126453501706273),(109,64383048328715367900954771),(112,74961444137014482289942570),(114,50031738748942),(120,1425454),(123,11437373171306787553299),(128,118477903405421912725274630),(132,7932973744041330139274),(137,10551947481162623344662),(138,117659959230615),(139,1026919683100868776),(143,3189129079498663883898924197570814065460264966),(144,1117023013541601401),(145,1277985),(152,8486484114704213336096),(154,62569475050789542951002254),(158,6937153602761000305435512970862614),(159,1532018),(165,66528171851864),(169,564566854351322172346376364171),(173,119857237680263),(174,702641815480746017),(176,981886985562406939),(178,10201727009),(179,522480784801194013),(184,11806997156854105505824),(190,14362820694),(191,428),(192,157232310468630),(193,157232310468622),(194,157232310435854),(195,157231907782670),(197,1116995523670302840),(200,837753096796110872),(203,75264524642111066874380402),(204,265738768240222222),(214,873790146729820294),(215,873792345753075846),(216,824191721117319194),(217,124804368777350),(218,111234457600773039487164461),(219,14905419600110310195234),(220,614090803558139176332473483398),(221,873793445264703622),(222,873797843311214726),(229,262473513392659557448776220682),(232,2089335797133173826439968242941962),(237,247607957051781782249547120655),(238,10847144907794660253702),(239,10847144912192706764806),(241,792729753027223687),(243,1121499123834757255),(244,1040455771018895529),(248,8486434621845811880075),(249,119858982232154),(250,1035923583082487942),(251,1035927981128999046),(252,80076315231497168894443141128726043989931039884722186),(254,7302553858654636807934968194465862),(258,1040455770481967273),(262,6899897515923695812641),(263,1597518),(265,13208620921142909927527),(270,14497276099),(272,10994736874783114616842),(273,10994736881380184383498),(277,102266259734699),(278,95669055742090),(279,102266125508746),(280,102266259726474),(284,1116978477213294620),(286,136123914096138964260731154650879536218118),(288,544998784414605372),(289,1020099166066955370944262324253),(290,4427691511729749327906),(296,136905372786861),(297,66497783078335928956305556),(300,91282385720947998554710030),(306,8892357578055518199953),(315,1080966175620202544),(316,846820805547246032212480696338),(328,6715096760428146147345),(338,8892168412026620747834),(343,19940712114008344720112716849116217378),(346,199018786078797),(350,11289668611578937106450),(351,118210050842771),(352,123616834501696630471065634),(355,100617462112370),(358,8892172917275381571719),(359,100617327632498),(360,837769598330101906),(361,837769598330101875),(362,819754100241612915),(363,1040433780786274419),(367,8154447284910385840270),(370,1085468127255666827),(378,14362787926),(381,120409543639073),(384,100616455241779),(394,463901001343385614),(400,74957828277907669257617432),(403,10551947481162623344672),(405,837770147750289523),(409,32438948806682),(421,11585073224685896048666),(422,33853612676369613555564610),(423,264949393987797704905381503010),(424,684626311486234648),(430,1121528813870030962),(446,14795212040019890470978),(452,14429659169),(458,517972787127312463),(459,13208337187768711700553),(464,12027664488512367419398),(465,12027736546106405347334),(466,66528171802706),(469,916150590515426508145647042576),(470,1711504762431275067),(471,109412029935226482185691215),(474,113813211979915),(475,1040455773166362759),(476,8523413693231168536710),(477,10470162465),(478,1035945575932575944),(483,927841588460568591),(485,1026942224968188046),(487,136905372786864),(488,9187496482082192269426),(489,564567458592812481988309205140),(490,128103306305670),(492,2028466291749516073564784185065478),(496,1288072927291588630),(497,12175256455500821782538),(498,12175328519691929477130),(502,119860593524939),(503,113263389532298),(504,119860459298954),(508,544998783407841367),(510,196819494387753),(512,118209782112370),(515,50032745381907),(517,517963990832963606),(520,761889),(521,1794162),(523,1504245711217672206),(524,66499000698578623949652111),(527,113813011087375),(532,172629432950834),(536,63779258458189),(537,940900323176949429703350386746),(538,1049465171377447046),(540,1558295504352829451),(541,2332724718724998253256490438705158),(546,104584702257691367991533587),(547,12470404365078758055954),(548,12470512451469814947858),(550,127005875363891),(552,7600743172038122463310),(553,117112149532786),(554,1117005966950203407),(556,118211661160562),(557,113812742455435),(558,981902380739747955),(559,981902380739747986),(560,963886882650996851),(561,981901281160478835),(562,981902380672106611),(563,16712007833),(567,2454431560583041301546289728946210),(569,846825948315481241548315213846),(574,75264524642111067210186946),(575,6368961373795883989433495669055534),(576,136904701403248),(577,465519862336850895076083253388),(578,127007485976711),(580,9150566962940341387416),(582,34758794277445106273533967),(583,1540279456911474758),(584,1540279456911474710),(585,960749673774033640112840310822),(586,1540278906820018198),(589,1396163716932059174),(592,32989308600346),(602,119311441690744),(603,9187505488733838868674),(604,10200997911),(610,131953543487632),(611,8892262988718240293006),(615,136905372786904),(618,1121521664561225873),(619,7637438494102201303062),(621,96722588838731328396943392),(622,1558296054712647754),(623,1544785255830536218),(624,1558296054712582170),(625,1558295504352788506),(626,102264782921786),(627,16711999689),(628,121510196109427),(629,9150666051479267565703),(636,1116994970223255607),(637,1711429987989159965),(638,75264524642109967430238414),(640,8412710713539151020189),(642,16711876821),(644,7583784977),(645,856757874586225719177231654945),(646,12765628834750780792858),(647,1630365194696343594),(648,34760565381070958293868591),(649,72846304045476838572155062),(650,65894058065304357844549654),(651,75264487744115471537471603),(653,113808983547975),(659,194620672491619),(660,194621209362531),(661,224308023345251),(662,891425033308082321392344514600),(663,1859699),(678,10470228001),(682,1121514517198987417),(689,1612416770911297606),(690,511804786775567017320404041085301027045410),(691,113813010899083),(692,126458401448087),(693,15053083657681976754216),(695,16175128777),(698,68915634731086982579347628),(701,13893132430),(702,74962293196215708481609896),(703,1080992019110232232),(704,108206498447123605403295782),(705,9150666051479267508390),(706,9187564043226314096814),(711,113262784274447),(719,69521278372141444151459974),(721,16108069036),(722,15906611372),(725,927827290380279867),(729,9187564032778806075537),(732,136905640812658),(733,11142617126028152455182),(739,63779392602162),(741,16443531378),(742,119857237147681),(743,932347389729431687),(744,9187514494833246453960),(745,10469851169),(746,119856968966234),(747,1121522765482541251),(748,1099002567986659442),(751,117659958435863),(754,103372345032980684209872918),(755,299616854535348407794569404456),(756,136355885252723),(757,136905641074802),(758,134704402956403),(760,14631256179),(761,8043753311868605218931),(762,136355885252788),(765,9187460451637516640371),(772,136904768684149),(774,9596829722),(775,75264487744112722489966707),(777,569508639874179046496250486899),(778,9187559539073843781747),(779,1049465720663236750),(780,79172421369905),(784,648584874647511056),(785,963203791195364248659031146513),(786,432),(787,14351864145614343323654),(788,120410415939723),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,487304290122605574901487157182466651111458),(795,3449143),(796,9187505479386580361361),(797,3514655),(798,3547451),(799,14765203601),(800,1080930438875078768),(801,837768498281513018),(802,1044962122311065775),(803,7969808679346547925142),(804,1734183115005916004366),(805,134704738500723),(806,136351925338170),(807,4243215057748501389391),(808,3383583),(811,265739867953274902),(812,43432856993809),(813,3547423),(814,14499591230488700059682),(815,277331515939561726010775109666),(816,14794739135668052885538),(817,9187559539073776672883),(818,3187043),(819,7932924192900087103622),(820,3186983),(822,3186987),(825,1080977165501472815),(826,8486322025257252208655),(827,136351925583930),(828,14496800913),(829,3547439),(831,2271877479334687806636249575604240),(832,3186995),(835,486447589735653418),(836,74962256293718162583183475),(837,3547447),(838,14765719585),(839,3383611),(840,3416379),(841,114855996346433979003273276),(842,9187564043226314039467),(843,13355951674954057736271),(844,136351656935452),(845,1035908187906162790),(847,136349643374625),(848,10551929466763845304337),(849,111834788980404120722473010),(850,3547457),(851,3187015),(852,981902930159935603),(853,846820507706404471567714803734),(854,1080966727188471920),(855,3318087),(856,136903627808882),(857,15052993570294320398402),(858,3318099),(860,981902925864427635),(861,8043748803866770071667),(863,9150670554527864258702),(864,569518312461471699435135221875),(865,3514703),(866,1035947225669755014),(867,120410415964299),(869,1080944184179867760),(871,75264524642111064458494120),(872,8523413693780991590577),(873,3449175),(874,3514711),(875,113259361976353),(876,1292583126337929242),(877,69823804979453883109982376),(878,3514715),(879,960738189015586722443776229393),(880,1117005965138223182),(881,702641815480746012),(882,119860392173706),(883,1116972981198831736),(886,50780788071051228687237254),(887,1414180314800414770),(888,3449191),(889,1121528813870399686),(890,4026925088),(895,14698127505),(896,3416427),(897,3481963),(898,134704335847539),(899,80273610948714),(900,125903880405126),(902,1080943082922696719),(903,16644595767),(904,1117025214175740104),(905,136904768389235),(906,413),(907,3449203),(908,916145150349553544317935140914),(909,1026938925560864913),(910,981904029939548275),(911,1884387),(913,1103501769634365555),(914,3449209),(915,1040449725315760270),(916,136905372663977),(917,1288077325875019802),(919,1121528813870416093),(920,104580127140965141401460814),(922,3288653839),(925,8486488680436113793171),(926,48384350666807),(927,420),(928,424),(929,121510733406406),(930,8154384220769223819403),(934,7896138818633998917771),(935,1666451723256750181),(943,1179681),(947,950359589014364275),(951,1026941124584087697),(952,1080966175620202557),(965,119860928594035),(968,13208954221050171506726),(969,1282431700738410423162823065898940926821285894),(972,481935193209544730),(982,8412526042863006523531),(984,842273746773524627),(985,927821796849270862),(987,8486322008206566809616),(989,837749804301860922),(991,113813212414112),(993,932356185285288007),(994,13892771975),(995,963869287847886934),(997,981864992377716826),(999,122408203798455938494070850),(1001,119861264605322),(1003,2028404386283632045547957185093638),(1005,32988503130129),(1006,208923651702844),(1009,58639802126322834567553158),(1010,517973337956999210),(1011,7600900817820719300686),(1013,136904768463029),(1014,8486430078658799058986),(1015,69521277926230652866912298),(1016,25841342136334),(1017,1612416766616059942),(1018,972895730905047175),(1019,7158178969948368552070),(1020,136351656902710),(1021,113260167282749),(1022,10402136086),(1023,14429651065),(1028,11437499287489785290790),(1035,66497856869814173953056908),(1040,108202661326189092844003375),(1057,544750442739634438176733528204),(1064,136905372786903),(1077,7261716725888061932480330596040783),(1079,68915745429563624255717533),(1114,196819561537603),(1115,196819561537571),(1116,9187505489833484738763),(1117,132504171708576),(1118,3221487645),(1119,270241818313179153),(1120,1288079525166710806),(1121,113813010899089),(1122,3088705),(1123,157235464585233),(1124,136905372278929),(1125,13872496542763753201752),(1126,8855473083357954695207),(1127,544999334170386520),(1128,9187473964086270197916),(1129,594245071879327059109264850984),(1130,3481959),(1131,517972787932479526),(1132,1288077326143430681),(1133,13893189703),(1135,74962256293719262832951494),(1136,118211393167499),(1137,68916594069877852527411339),(1138,13892804747),(1139,1859771),(1140,11142297321521979711530),(1141,837748700830187535),(1142,1121528813869981841),(1143,247611886577249404253492232224),(1144,113813010628679),(1145,1080949679992578107),(1146,13892698183),(1147,13892116495),(1148,15369207841),(1149,100617260548135),(1150,1288079525166710798),(1151,11142315338119512449038),(1152,8043712770668483002454),(1153,282280554095039643588122443794),(1154,63779258597480),(1155,3959816224),(1156,1711434386102509621),(1157,109962371203209),(1158,2213875027614258954266),(1159,1825612478804273427330400673480719),(1161,16711418009),(1162,963850593868234838),(1163,932341341542989959),(1164,4464630029825859649565),(1165,707150362641645626),(1166,14315123789751940145186),(1167,265739867953274894),(1168,63777781989405),(1169,1292624905967648790),(1170,3481903),(1171,199017712181283),(1172,3247018808627060539418),(1173,118761684885527),(1174,463901001410535438),(1175,12765628834200420999227),(1176,1040432131183337622),(1177,3416445),(1178,136905573982361),(1179,14315123807345938333762),(1180,14430003350),(1181,3416411),(1182,127008023109774),(1183,2914918868503589240846),(1184,8523413693780991533227),(1185,113812742463627),(1186,50583642456090),(1187,1080966168439021611),(1188,1035945575462789254),(1189,968389381894627475),(1191,12618090910408166268998),(1192,1666466566462398514),(1194,131951596798007),(1195,113813211955339),(1197,532372856547274895651708911754),(1198,1040432130981970062),(1201,14942272563556993163270),(1202,10469851197),(1203,15503745190),(1204,2147663886),(1205,1288061931168702486),(1206,13208413754460270542886),(1207,416),(1208,932347939015483531),(1209,972895731307700371),(1210,1035930179346415643),(1211,2147696662),(1212,2040037),(1213,102816619372691),(1214,1558308699096408093),(1215,3481969),(1218,136905372328105),(1219,11585037195888474431514),(1220,104576326629737570555781146),(1221,2434171436923296868801944423374882),(1223,118761685803158),(1224,1695939),(1225,73752481730196617297141913),(1226,15906472108),(1227,121509928083591),(1229,9187564032778806100141),(1230,145657469730896578290034604044681839067154),(1231,2170465435547780508135207559380998),(1232,3416435),(1233,3959832618),(1234,132506654728361),(1235,11142315338119445266446),(1237,16643866679),(1238,842269349196734606),(1239,208923651833916),(1240,113810661818503),(1241,1666398390298755122),(1242,102266461053066),(1243,16644243511),(1244,1116994973847191595),(1245,1310809),(1246,1711434386572542012),(1247,1035948325181448397),(1248,13208332681418425950255),(1249,63779392733266),(1250,32438814507037),(1251,118211393175753),(1252,103915594293390),(1253,96218677321870),(1254,11585073225236054728730),(1255,481918149437308975),(1256,136905372786737),(1257,3689646078158121992209),(1258,131951059410991),(1259,1711429987989159996),(1260,1026938926433665174),(1261,118211393167510),(1264,10552519480646496944142),(1265,16644489368),(1266,118211594215559),(1267,1504245711217672239),(1269,1117025214578606280),(1270,1026940026482163906),(1272,1121521666105114818),(1273,62129588420650),(1274,1026942225236975816),(1275,1026942225773822146),(1277,856720401243530424248489656346),(1278,16711868576),(1279,66528171753532),(1280,188030850195478),(1281,132506990739505),(1282,1558304301049831453),(1284,119310837670039),(1286,72846193337987499277435056),(1287,1288077324331466777),(1288,100617461899411),(1289,1026942224498704541),(1290,32989308665882),(1291,481935743771099215),(1292,2028466290842674116885172300431366),(1293,1292566082363932698),(1294,1288061932712206361),(1295,136903627784342),(1296,1630365194696540234),(1297,2028466291749516060052333485178886),(1298,1026940025743884441),(1299,16174096433),(1300,481935743770918971),(1301,16175136989),(1302,62126366777376),(1304,1040449725517127830),(1305,1026939475719635101),(1306,517972787932512298),(1308,34759975017706602023297038),(1309,1085494518957400233),(1310,14905419600110645796898),(1311,50031738748950),(1312,26391433527334),(1313,50031738871840),(1314,62126433886240),(1315,127007485730951),(1316,10551947485560401297437),(1317,14496768145),(1318,819754099772031030),(1319,517946946456313882),(1320,6420192101313167835270),(1321,96768433111086),(1322,13893189767),(1323,157240296472590),(1324,1802273),(1325,1802329),(1326,30239925518358),(1327,16712007769),(1329,63779258589276),(1330,16712106199),(1331,16711909591),(1332,1035928531555958952),(1334,15906570445),(1335,981870484633419790),(1336,846820508149126327687409426454),(1338,16175136972),(1339,13208413754460270772294),(1340,14161469587),(1341,8560329705974331457736),(1342,1040455772629491847),(1343,10552519497145680920598),(1344,14765711513),(1345,3959767066),(1346,86446239720610822038487062),(1347,1044962120163614886),(1348,1558296054712582203),(1349,708171223601909577270332014624),(1350,1288061930967343126),(1353,8855405529915917942896),(1354,14295474321),(1355,14351864157160289263626),(1356,1040450275608510671),(1357,136905372827879),(1358,50029926785038),(1359,1288072926284955665),(1360,14497259677),(1362,1012721393541574235948188811274),(1363,1080992018237939880),(1364,13892698187),(1365,14765236369),(1366,596756620213925433949422108848),(1367,48384350666774),(1368,16617114724944771795730637837180223498),(1369,1085463729074946190),(1370,932356186829086859),(1372,981904030141407378),(1373,9187564042676088807631),(1374,2292159900726768337504863288311823),(1376,900811744359817350),(1378,12282150963),(1381,2028471242300489109506482273075206),(1382,127558852821031),(1383,7158129430352400441490),(1384,13893034119),(1385,1288077323928805393),(1388,1666430276203339874),(1389,10551929466763308433433),(1390,190221619183645),(1391,8486322025257252274310),(1392,118761685434451),(1394,108203104088588605979287631),(1395,1540294300318351379),(1397,91277847448039477437923375),(1399,1085494518957547718),(1400,1052357241145241328294950420550),(1401,1666456668710273139),(1402,1026919682631098536),(1403,616566985831280373339390542018),(1404,132506990485703),(1406,972895730301067417),(1408,168229171781655),(1409,8486322025807343861928),(1410,1630361895557636173),(1411,130304208887976),(1413,127008761258150),(1415,3394610782210772647958),(1416,43433863675926),(1417,8560329705974532849870),(1418,136905372664009),(1419,175925820260384),(1420,8194979881215310306588647251050566),(1421,247605539200129040543652315146),(1422,8597218666330316988586),(1423,68916815309192502525001883),(1424,837765749099577482),(1427,1044962122311327951),(1428,1035947225669820618),(1429,981897980947316763),(1430,15680250435441118732358),(1431,62567150450249943745183770),(1432,136903694917813),(1433,9187564044322335940742),(1436,15089945614031377539106),(1437,1288077325875019790),(1438,6368958896100940945218756199923752),(1439,1612416773058781282),(1441,13893156879),(1442,8412647638952427331729),(1443,972895730300936330),(1445,16175136971),(1446,981902930159960265),(1447,371),(1448,931039112868096016611281748041),(1452,1338782651207984607975840436797446),(1453,1612345298024734790),(1454,1040455772629557383),(1457,1288072926284922897),(1458,1040449725315375251),(1460,136904701575337),(1461,1026927378205712529),(1462,136905574113449),(1463,12618090910408166268950),(1467,96722588838731328396951584),(1469,1040428282691272873),(1470,1288079523354746894),(1471,12212194965348715659298),(1472,8412647649398928646289),(1473,8597218685024632193230),(1474,873796744135131270),(1476,8486470663288824971398),(1478,103371201177185291808202822),(1479,127005875363990),(1480,7158124910807975280774),(1481,118209782390931),(1482,8523413684433464967302),(1483,1121523864994111639),(1484,1040455773166624934),(1487,968382784086392978),(1489,8855486620552029077654),(1490,1876088),(1491,1288061931168702478),(1492,117657945956491),(1493,977399330801049742),(1494,29922832695026112912244742),(1495,1630414677014831202),(1496,270242368068960270),(1497,127008760782983),(1498,136351656837136),(1500,132505044328590),(1501,1121528813870399654),(1502,8523382168583599734931),(1503,927843787484307514),(1504,113259361722383),(1505,1072086299601816100144589045774),(1506,409871001766641678),(1507,1540279456911474743),(1508,927843788289327131),(1509,1080966175620202523),(1510,15975704609030874193934),(1511,163425616307353245215308726278),(1512,873798942822842502),(1513,100617059221639),(1514,8412526042313250930856),(1515,56826413423925238221193362),(1516,127008760971335),(1517,995415378779332754),(1518,1080977172750008378),(1519,14698127513),(1520,7932924208294256672912),(1522,968374537145409671),(1523,157240564826126),(1525,287),(1526,56826413423925238221193367),(1527,1035927977571672118),(1528,842269348727054478),(1529,1745010702),(1530,381),(1531,8707908137971828523062),(1533,1040455770549117063),(1534,125357345972377),(1535,1121530463741853863),(1537,1769505),(1539,13577348635934797389872),(1540,13577348635934797389871),(1541,136905372336297),(1542,11677589519),(1543,1080983767806246939),(1544,3948013102772791779342),(1545,8523413693780991590574),(1546,7637825845460590780582),(1550,1121523315976298665),(1552,569519219266552934985998286982),(1554,9150670554526656102568),(1557,127008023109647),(1560,393245),(1561,8597218683924583137414),(1563,11878760480),(1564,481917599077490714),(1565,14698152093),(1566,1441214006319906845),(1567,927841582420713487),(1568,62569069307998211073687698),(1569,13208386729564038815782),(1570,981868287690989591),(1571,1067455378080784550),(1573,9150670554525783654568),(1574,13208337187767973437478),(1575,96768767614991),(1576,69521204589668203077222534),(1577,1085469776590266534),(1579,1476534286),(1580,7158178974346683531402),(1581,13892935819),(1582,9187577558970112794774),(1583,1080983769819512859),(1584,1121523862846480534),(1587,206716307021912),(1588,13355924648408021327914),(1589,981870491076845706),(1590,14698610891),(1591,1040455772025577647),(1592,6936818040514165268627),(1593,118209782366361),(1594,856711332602670283501880361034),(1596,517964540790104090),(1597,12765664862997775466522),(1600,74962256293718160435437736),(1601,8412557571359201657000),(1602,1026919682631073959),(1606,247606446115881703097323814922),(1607,463919145969901590),(1608,12282150951),(1609,1116992770998689846),(1610,886401642377635721902182555727),(1611,1116958686003912803),(1614,15089733908563463725062),(1615,1085463728873414798),(1617,8412557571358731853959),(1619,136905372786883),(1621,8855225367786263724086),(1622,100616656707630),(1623,1288077327485755417),(1624,846779546565165203),(1626,118209782366355),(1627,127005875388591),(1628,14362001441),(1629,132506654736553),(1630,66195846802871445708161179),(1632,6420237132911327920264),(1634,14497112150),(1635,75264524642109967228846280),(1636,98967590600810),(1637,981902378725490711),(1638,927840490828922958),(1639,100617462005907),(1640,119857236893723),(1641,107212048482320),(1642,1974501),(1644,1288055334098911249),(1646,837769589873303595),(1647,118761685925911),(1648,12765664863547799822362),(1649,963872585039691799),(1650,117659959230487),(1651,3948013091778682159121),(1652,810742502202146832),(1653,1035926881885814886),(1654,2028471242602572963435951522136070),(1656,3367548648892260790728930442054176270729756678),(1657,9596829718),(1658,1441214007192444960),(1659,222109200908327),(1661,72541969418522507976229004),(1662,126454038577185),(1663,1067448230181216398),(1664,981884784526180375),(1666,297140974715081604424039538722),(1667,127005875183751),(1668,837770148085809267),(1670,103367400792108542871592982),(1671,842269899086766219),(1673,932341891634380939),(1674,8523413693231168536719),(1675,14351864159359312551942),(1676,62126366654481),(1677,1121523315305406631),(1678,16712106137),(1679,10552519497145680920590),(1681,1396207697397170198),(1682,1540297598853333017),(1683,1711455826915188796),(1685,1121521666239250592),(1686,113259563843727),(1687,12027736552154121953286),(1688,8412706201692783509657),(1689,343),(1690,136905372541104),(1692,157236001456153),(1693,1932092074401251350),(1695,891425031574052344718489354278),(1697,16949685320931284633034605010952142854),(1700,9187505490931452477597),(1701,1121521664561250461),(1702,14942159963120948363279),(1703,960732748074450555184060088354),(1704,8892357563211104788655),(1705,132506990272657),(1707,111829881547431942942285874),(1708,837766299459616934),(1709,824242854582894678),(1711,13208332681419566997542),(1712,113260167282721),(1713,131953543487662),(1714,1010267275345448851108805279782),(1715,103916131229862),(1716,363),(1717,16616688715104353277841031299877453839),(1718,131955220652110),(1719,136353267761230),(1720,1116992775227015336),(1721,1080962878159519856),(1722,108203104088588605979025455),(1723,11585672273262237646895),(1724,1080966172666880043),(1725,927843781712404495),(1726,837755302261776400),(1727,981883686357368922),(1728,8855473096552094556231),(1729,708163969013839111175342243872),(1731,136355548889143),(1732,131951865233435),(1733,63779258589244),(1737,1040450275608486038),(1738,8892312542059848843440),(1739,119859250954267),(1741,492747644837724543621219988442603598479400),(1743,56825417187140971892138077),(1744,359),(1746,981886983817895994),(1749,1080949682677350433),(1750,13490135185),(1752,66528171884636),(1753,7158178974346951868550),(1754,8486466127797655748697),(1755,136355549462640),(1756,127005875372207),(1758,1035907086716551247),(1759,1040445325121503367),(1760,172627285393437),(1761,8892375592453222572199),(1762,8855238887383789076534),(1764,75264118800223498885726402),(1766,56825306493165181198278796),(1767,120410416210059),(1770,203417369329699),(1772,9150670554528602513606),(1773,1085468127255675049),(1774,8117553796213210980506),(1775,109412029908202684592807978),(1777,11476099122),(1778,131951865233441),(1780,85769021268059),(1781,113259898847265),(1782,58830449360938),(1783,16711385121),(1784,131951596871792),(1785,1080943082922491918),(1789,1360149213027319846),(1790,136354072313911),(1791,24294293571),(1793,1080977167783157775),(1794,64987511238522682488291475),(1795,10133700622),(1797,12483526717),(1798,596756014607177867081553363110),(1800,126454307012669),(1801,118211392954503),(1802,2957639),(1804,960756330244685100811729256480),(1805,52174349017582079009859655311515041832),(1807,13087506465),(1808,7600878292671192629274),(1809,481918149437284378),(1811,119856968712247),(1812,100065222246433),(1813,119856431841313),(1814,15975961310915394396174),(1815,96723216235194864068059168),(1817,86444911419900391755874318),(1819,1035930176594927674),(1821,1932087675817869326),(1822,14905446625006609326090),(1825,7637591620891941068838),(1826,131951059927073),(1827,1558295504352788539),(1828,130869909619361766283935761),(1830,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48443480e11151 0x15420982110b26 0xd7438f83d081c3 0x57e38a869c8243) (w 0x8ac4c2835d160d 0x4fc12585a301c2 0x16bc302421f80aa 0x1410f81f7188e)) (q (w 0x2c1c09085b9045e 0x38409f822b130a 0x154209824b0b46 0x2404596874080ab) (w 0x1e9a070c3931102 0x2a743d4421f96fa 0x87c2a285250457 0x18943a0865b11aa))) (q (q (w 0x2c1c40b820d043f 0xe4c20685a5130a 0xcf40d7809700ee 0x252424380e1066e) (w 0x16dc2ac838514aa 0x4fc116842104de 0x106c62d822f0c22 0x92c4ca8381080a)) (q (w 0x35c4f143d180aa 0xf4452c821f02e6 0x2524243895b01c2 0xe4c20683850b4a) (w 0x6bc13980770836 0x184419e838114aa 0x8bc19c8337027e 0x108413785b70ab2)))) (q (q (q (w 0x265462d822d080a 0x38ca070c24b00aa 0x6143cf80e71262 0x296c4a7421f96fa) (w 0x177427b861a87a3 0x24cc36983d10f3e 0x4fc10f86530caa 0x39c4988cca843f)) (q (w 0x1b4c02d847287a3 0x24041e881850caa 0x2c1c40b820d043e 0x250434a8cbb0316) (w 0xce429780e10a82 0xcf4308813f066e 0x1dc04b826f035e 0x2954117822d0726))) (q (q (w 0x103462d841b0842 0x16944ca8381080a 0x168c02a824b0b26 0x156c621405b8496) (w 0x87e12285ac81c3 0x111c25b837d0d91 0x35d4400424582fa 0x2f1a125c82b1052)) (q (w 0xdf621f817f0daa 0x1e24202c3111029 0x169615b8c388b47 0x12ec2d7c4bd13c5) (w 0x16fe2668ce48b73 0x1dcc3088a8d1001 0x202c31d8795099a 0x12a40bf86d516de))))) (q (q (q (q (w 0x16e42df85b905ea 0x16a42c98bf68b73 0xd5c618861d0502 0x17fc39687950ab2) (w 0x206464987150e42 0x2ff22dcc4a90b72 0x278c2dc8805101e 0x377440345bf8bee)) (q (w 0x1d4456980710266 0x124440584370c72 0x5fc31d86d516de 0xbd467285070ee6) (w 0x12ec4f884c9099a 0x201440785bf1032 0x1e522dcc5b90952 0x203c5b545bf831e))) (q (q (w 0x14822dfc5bf100a 0x1cc698416982d2 0x38a230dc03d1426 0x5a409445bf8b7e) (w 0xc2094c073144a 0x64c3b94031899a 0x352c3fc41698b7e 0x2014407819f16d6)) (q (w 0x19562dc851e8b7f 0x204c5f785951b35 0xc6c18b836706aa 0x1d444e982950a12) (w 0x19540ce819f0ee6 0x1c543a0869d0e06 0x5a440187b5101a 0x2d341f6431b902a)))) (q (q (q (w 0xf5c26e843f05ea 0x16640fc43ed9016 0x271c15a858b100e 0x10f417a881317de) (w 0x138426e8147087e 0x200c4068a89080e 0x5fc36e881102d2 0x204a0fcc7410e06)) (q (w 0x28e215ac80707b6 0xd3417a8077095a 0xad420789c70842 0x1b741f681f907ea) (w 0x1ed4406817f13a6 0x1d442d381691006 0x13fc40583bf0ee6 0x14642788a130a0e))) (q (q (w 0x16e4402880f033a 0x16e428f831b0b7e 0x67427389e283f3 0x2014407851f1466) (w 0x202a0fcc1f90b72 0x204a15ac1490826 0x16fc3a882b50522 0x4fc40081f902d2)) (q (w 0x285c10742b583f2 0xd3657c8aee8637 0x344a1dfc07d1259 0x75452043ed844e) (w 0x6fc1128b02887b 0x12362468bf2895b 0x137e21f84df16dd 0xb4a1cbc3c9072d)))))) (q (q (q (q (q (w 0x1a444b742e785ce 0x139e23b845c8793 0x5fa283c0e71799 0xf6c44345bf9a76) (w 0x331c27e8b148cab 0x1a5627b8ce089fb 0x1f9239ccbf513ad 0x14ec501479f8b2a)) (q (w 0xa24449853d8a7a 0x223c29283f88fbf 0x226c43e813f0ff3 0x71c3e38ceb12f2) (w 0x33aa40bc1c30392 0x7240e387c70ff2 0x67412947f98386 0x251406687a509e2))) (q (q (w 0x10dc22f80c315ba 0xab469c85d90f06 0x28543fc893b0c76 0xd240a4896f02fe) (w 0x14e43e38817104e 0x226c43e838f0a7e 0x7240e181c712f2 0x15143e187088f4b)) (q (w 0x217c484846f17ca 0x13d427983d701e2 0x24bc10b85890b0e 0x223c4a284e30432) (w 0xab42ec843708b2 0x1284378893b1266 0x14e439f896f142a 0x52441f87cd0a7e)))) (q (q (q (w 0x3840e68d0888df 0x1bc466a8893111e 0x33ac44d846f0e7e 0x71c0e481c30692) (w 0x1e944bc887d104e 0x12f418f878288df 0x149453b83930be6 0x25e444d838f111e)) (q (w 0x4fc39f86f10f4a 0x70c0e38ceb08de 0x12f4013438f8392 0xe3c449831f0f06) (w 0x25e444d87a508de 0x22c5668268804f 0xa21c7c53b0a72 0xaa467d80a90342))) (q (q (w 0xfc2014c1c70386 0x33a401482a980ae 0x9a403b807d0842 0x217c2a98551039a) (w 0x33543a08925071e 0x9c32280f10fbe 0x70c29d838d0a72 0x35c2013c1c70392)) (q (w 0x71c0e181c912f2 0xa2013c0270053 0x1844013402985e6 0x2e94070888e871b) (w 0x14f46848893039a 0x33ac39f86f50de2 0x203c29d85390c8a 0x71c41383490052))))) (q (q (q (q (w 0xa61c681c30392 0xa407887df0de9 0x104c1c688270692 0x70e52c8029804e) (w 0x70a014c8f90051 0x9e013802909fe 0x1aea014c10f17a5 0xa2c1df41c3821e)) (q (w 0x1be0cf806e838f 0x72603b80e717cd 0xa2e09f861108c9 0x1b4c1c6c8f50929) (w 0x238c20d438f8e7e 0x25a21dfc02711c2 0x1dc24c80e71806 0x52436c4465883a))) (q (q (w 0x11be3ad8753150a 0xdd4211805d17a1 0x119424c87f50192 0x1196679842280bb) (w 0x119227acd9712ed 0xb7c28c446581ce 0x19e437f8ab885bf 0x14e6064854d02ca)) (q (w 0x41c0ae8b6b002d 0xdd423281950a72 0x1196013805d0192 0x14e60c48c3b00d9) (w 0x14ee02b806102d9 0x14e455c8bdb0d19 0x117c1c3874c8a7b 0x14fe23280c900ba)))) (q (q (q (w 0x220441189870f41 0x194c348893b09c6 0x11ba2c3ca7f1b2e 0x5cc0cd83410fb6) (w 0x14fc07885870a76 0x39c1eb805700c2 0x2f6c5d4853d086e 0x1194145845f08f6)) (q (w 0x2a1202bc0c900ba 0x18655a80f117d6 0x66c03487fd02d9 0xa2c02b84f500c2) (w 0x39c5ed845f08f6 0x1742328ba90a7a 0x107c4b440578192 0x15c1f5853d01ce))) (q (q (w 0x15e02e80c908ca 0xe4c02ec4370b7d 0x324073828b02fa 0x46202bc057093a) (w 0x18602b80c90f8a 0xac04b8c57002d 0x108c06480e700ee 0x10720b9c061093a)) (q (w 0x272145c2df0fa6 0xa2c01581111496 0x126402b80c902e6 0x116a015c061093a) (w 0x250c030802b093a 0xae030849d0056 0x1c7c2ec4057893e 0x2760138a3280c3))))))) (q (q (q (q (q (q (w 0x312a0b9c0270e35 0xe42145c5b50b42 0x9c4ec42df804e 0x107e01389ec8723) (w 0x27c222fc02711bd 0x9c5124465804e 0x11ee013872e88df 0x3a009c0270025)) (q (w 0x9c25b400f804e 0x127601385008933 0x27d208bc027022d 0x9c5ea449f804e) (w 0x13d60138c82896f 0x14a280c0271945 0x9c5b54053804e 0x14f60138d488a77))) (q (q (w 0x2c7a29fc0271a95 0x9c57a4587804e 0x1a3601388b88cf3 0x284a35dc02713ed) (w 0x9c00446d3804e 0x1b66013886e8013 0x2e02384c02717f9 0x9c6e4471b804e)) (q (w 0xf4e01383d28e3f 0x18e226ac02709a9 0x9c2ba4639804e 0x1cbe0138c848aeb) (w 0x2bda3c1c0271c19 0x9c6a847a5804e 0x1f160138b448f87 0x11f21e5c0270795)))) (q (q (q (w 0x9c367447d804e 0x99601382648d9f 0x34aa01cc0270071 0x9c3b747c7804e) (w 0x1f360138a0c8edf 0x65a03dc02700f5 0x9c0a94197804e 0x1eb601387ac82a7)) (q (w 0x186a122c0270489 0x9c094461b804e 0x4a606f816a804f 0x1ce437a84711a09) (w 0x1404035416b9b16 0x35a45104471838a 0xdb41b783a48a03 0x2a640158d92874b))) (q (q (w 0xc4c54d88548057 0x25bc3808dff0b26 0x5fc36189e68fbf 0x5ba3fac36b06d2) (w 0x2c5a0b7c49d029e 0x391a23fc34908fe 0x16fa3fcc36d06d6 0x2bc23fec36d06d2)) (q (w 0xda439f87410de2 0x1f7c422836f06d6 0x12ec01547df9092 0x5fc36e87f8901f) (w 0x205e5a785c88ff3 0xdbc1b585011091 0x299a3efc7df109a 0x1fe441d40d381a6))))) (q (q (q (q (w 0x1fe609f881b0826 0x1fe41b6836f102d 0x215468e8776902f 0x176c24785fd023a) (w 0x1ff40bf89c30daa 0x1fe41b6836f06d2 0x215418f8776823b 0x20dc01584bb097a)) (q (w 0x4763fa8833023a 0x1fa21d2c3a50ff1 0x1aec28c411d823a 0x16c42c98dfe8bfb) (w 0x215425d86028eef 0x15643bb884d14ee 0x1c042ed86f1116a 0xda44b789c30e7e))) (q (q (w 0x21143fc836d06de 0x180c42a4777823a 0x22d425485f90ab2 0x1b542ed86f1091e) (w 0xda40bf89c30e7e 0x21143fc836d06de 0x4763bb8837023a 0x21321d2c3a510a9)) (q (w 0x21242978bbb0a02 0x7b43fc836f06d6 0xe943ef8803023a 0x39c25d8a00823b) (w 0x7342ac830b0c06 0x176c378854b116a 0x270c39f86d5055a 0x474422817f102e)))) (q (q (q (w 0x1fe41b6836f06d2 0x4763ef8803074a 0x79e23881e70cf1 0xda604281470305) (w 0xdae3bd8d3910b1 0xaaa1b6c6ad1059 0x2e44606436f849a 0x5921d2c0770f66)) (q (w 0x36a238c54d02e6 0x286c0c040db889e 0x113e0c987788303 0x38ba247c10d1779) (w 0x2f0a280c7150d3a 0x9a40d282f9101a 0x24943128b110116 0x21d22fcc11d0e82))) (q (q (w 0x15845a8437d86fa 0x138c0238cec8ac3 0x12ac50c8bc509ba 0x137608e843f095e) (w 0x6940d58d5f0fa1 0x1f7e08e8ab08eef 0x5f23f4cccf1a11 0xe7e1c9839f1296)) (q (w 0x189c37c86df1a7d 0x7342a5839f0c56 0x4740588a790fd2 0x213c29d8e44873f) (w 0xac26086888a97 0x7fc18b899c8dbf 0x22443ec877104ee 0x2e9a3fac11d105a)))))) (q (q (q (q (q (w 0x9dc250863b04be 0x1dc43d5882d02fe 0x35ac5d347f99bca 0x18ec159823503fe) (w 0x25dc50a84a104ee 0x20b444887d902fe 0x4746f287710f56 0x4cc058841304ef)) (q (w 0x1d920a7c14f02ae 0x1eac6d5818d0ede 0xd9c0ff8b3c8ffb 0x3732401c6a50c7a) (w 0x2f2c50a407380e6 0x94a3b8c82d0ee2 0xb14060819b09fe 0x6743764817829e))) (q (q (w 0x545c280c1037e 0x9fa40dc007001a 0x206c6b981e11bc6 0xab43b888171a5a) (w 0xf4a40bc2c5105a 0x1eac0cd82530a06 0x18943488e2d1b82 0x205c0788e0312de)) (q (w 0x2e1406082ad029e 0x20b4003800d002a 0x1fc48f4253858a 0x1d94432882d0f56) (w 0x1c376819d0312 0x66c32b87aa858b 0x1ff432b43d38312 0xf40b785038f56)))) (q (q (q (w 0x30415683d3024e 0x1c0068015170a 0xab416280fd02df 0x3400a8b850182) (w 0xb9c40a882d000e 0x94c20982d30382 0xb162d1825390ea 0x2e144de8c5d1159)) (q (w 0xd24003800d002a 0x317426843d3905a 0xfbc1c2838b0a32 0x1cb41e984f109de) (w 0x545c2814f0e2a 0x104c0678007001a 0x32ba162c2c504a6 0xb14078817f0c76))) (q (q (w 0x219443a82530f12 0x35e465580f084a7 0xbcc39d85411346 0x545c2882d055a) (w 0x36da162c007001a 0x2e1412982c5143e 0x33c003800d002a 0x9141c98b5a84a7)) (q (w 0x2c425184a70d46 0x235424384d31122 0x17142e4846b0e82 0x22945de889f0a4a) (w 0x94c4b789a1055a 0x3400a8b85019e 0x91608e8413000e 0xbf467b81d90c61))))) (q (q (q (q (w 0x9da0ecc11d01fa 0xb1605882779796 0x127420c43858826 0x31bc64085731642) (w 0x5416b864503da 0x1e221e9c52f001a 0x317435143ef8326 0x104c1e9896f1342)) (q (w 0xd244e780f1070a 0x2e14156882d114a 0x94c003800d002a 0x356220cc0cf029e) (w 0x39142628b3b1246 0x71407e8077012e 0xc440b7878888d7 0x8bc235827b0556))) (q (q (w 0xb4c07e81c1038a 0x3c420c881505ce 0xab42098349139e 0x94c452882d001a) (w 0xe3a0b7c24510ea 0x115c43a843701fa 0x1dc2768420848b 0x2c840e68e4284a7)) (q (w 0x205449886ad113e 0x104c00688a5048a 0x37ca122c0c9019e 0x3f4122809704a6) (w 0x115c43a8a79102a 0x73407e8dc4848b 0x1dc1c989a7092a 0x10dc27684210836)))) (q (q (q (w 0x269c0ed8a4084a7 0x76e08e8741124a 0x1d0436a892504a5 0x33c06488a502fe) (w 0x914078845710ea 0x76a064c611105a 0x229444887d90162 0x91620989a30566)) (q (w 0xc0a129c4d51c89 0x268c1568245039a 0x9160788d79105a 0x20b444887d9069d) (w 0x91440a82b7023a 0x20b4452841301e2 0x741298968848b 0x345c39f863705fa))) (q (q (w 0x36dc187830d0c5e 0x20b417988910fb2 0x229410b82b7023a 0xf24197832d105a) (w 0x104c15b801501ce 0xb4a129c82d0692 0xb4e209816f05d6 0x94c06880d712a9)) (q (w 0x53c06482f305a6 0xb4e3fa88a484a7 0x19d45d342e79796 0x5fc199863b0422) (w 0x21d407e8656871f 0xbcc297838f0dbe 0x1e243d5882d056e 0x94c3fe8bcb05ce)))))))) (q (q (q (q (q (q (q (w 0x104c0588015000e 0x2ebc2124253848a 0x1d941c9809704f6 0x5140e6839f11ae) (w 0xa040ff81b1182a 0x22443ec80150dea 0x1c5434e85250692 0x2354452889f105a)) (q (w 0xe141e987410e06 0x3241228253102a 0xfba064c413029e 0x18441c280c90a96) (w 0x17b43258aa08193 0xab40b782eb0ee2 0x22920b7c4130c22 0x26842e282458a4a))) (q (q (w 0x3c465b889f12de 0x1e2407781931622 0x2c62129c87510ca 0x2242e082e78c62) (w 0x12c425988d5028a 0x1d044bb89690b7e 0x1f6444f8d81191e 0x47407788651122)) (q (w 0x7b429783b8870b 0x2242de82e6871f 0x12c425988d5028a 0x25dc4b485bf04a6) (w 0x36041c28c8f0e82 0x22443ec80b1113e 0x184441680c910ca 0x21d4077816f0826)))) (q (q (q (w 0xe3c08e87890326 0x3bc0c98b1101e2 0x32443280070f12 0x9da129c8750826) (w 0x184420980b117be 0x9e30d802685cf 0x140a129c2e704a5 0x1844416801517be)) (q (w 0xe1629f88ac85cf 0xadc07e82e70b45 0x18444168253102a 0x32d2129c8750826) (w 0x1d92173c25302de 0x287403887ab02e6 0x5fc31d878901da 0x35c13b4071902a))) (q (q (w 0x5417380711c0a 0x324432814f0162 0x5bc2098611105a 0x1b4a038c25308ae) (w 0x32628e851f0996 0x11640a7c4bd0945 0x2aa0b7c875020a 0x2b638d80ad0c36)) (q (w 0x22b2129c3cb0a39 0x5428e853d063e 0x5406442e78f12 0x132c56040c985ce) (w 0x4ac09383070a76 0x35c1678015000e 0x39c4bb42e78206 0x1c462f8307860a))))) (q (q (q (q (w 0x4fc16780c90312 0x3240ce8789080a 0xe3e03885f10193 0x1d94259819f0709) (w 0x22443ec89d30816 0x40c3c4811d1106 0x1ab4078801501ce 0xe160648071071e)) (q (w 0x9c06884e702d9 0x22b4692878901ae 0x1b543b2819f0a7e 0x10fc1c2817f13a6) (w 0x22443ec8015090e 0xb2c35680f11106 0x324038838f029a 0x2a4c18240d7823a))) (q (q (w 0xe3c16580d710ea 0x274c07840d7801a 0x5429d416d823a 0x35c0c987891c8a) (w 0x12a425e837c81af 0x35c40a80711106 0x168c0ce851f0192 0x303c4bb40c981ae)) (q (w 0x21d206bc0710192 0x147c25484bd09be 0x35c0c48dab09ee 0x32460787ab1106) (w 0x2b844a240d780e2 0x12f4073888309ee 0x1eac25c80fd10ea 0x35c03880c9181e)))) (q (q (q (w 0x205415f82c481af 0x22b2162c0c901ae 0x176c32087891a3a 0x10fc587892101de) (w 0x220c27b82c510ea 0x37940388c0f0f56 0x63402242c58192 0x21d41f9863f0eca)) (q (w 0x5428c84bd08de 0x1c406487ab1106 0x11bc1f98044831b 0x90a1bec7ab1106) (w 0x22b4022871506f2 0x1c444188910fb2 0xb14091816f0f56 0x2342121c11d0192))) (q (q (w 0x1eac441804507e6 0x5bc091824306fa 0x1c406482c5031a 0xe4c3df4045802a) (w 0x2c409f82d282df 0x303c0228dab0f12 0x11606482c500e2 0x267a064c1050945)) (q (w 0x4743e74105823a 0x90e08e862c831b 0x18c2001c11d0005 0x47431942d3823a) (w 0xdf608e8aa486f3 0x1aca1c2c11d126d 0x474313438f823a 0xf2608e862a873f)))))) (q (q (q (q (q (w 0x2f3a1e5c11d12c5 0x4740e843d3823a 0xfbe08e8c9c83a3 0x33c21f9c11d0ac9) (w 0x4746a64405823a 0x116608e8a968833 0x243a235c11d1a2d 0x4745e14495823a)) (q (w 0x12ce08e899c893b 0x23ba11ec11d0479 0x47404644cb823a 0x134e08e89d2811b) (w 0x3922157c11d055d 0x4743eb44df823a 0x13b608e879289cf 0x188a281c11d16b1))) (q (q (w 0x47408f454b823a 0x47608e834e823f 0x1d21a7ce1301e1 0x175c38f4075801a) (w 0x836006820c8acb 0x28c228ac3230a29 0x134a2d1c02b0e3a 0x16f63a487a30f1e)) (q (w 0xd9c194c32904cd 0x1a9433d81830b83 0x17b60bf86250c76 0x5b230dc3a908b5) (w 0x1d4c0ca87b9104a 0x5b61f585670d8e 0x18a403b828704cd 0x189433d80f10432)))) (q (q (q (w 0x1e1a311c3eb0ace 0x1ea40be80ef0e12 0xd243ed82870332 0x28c422583be8333) (w 0x1f6c07381990762 0x188c1a4842100ee 0xfac2b380f10022 0x1740a9419982da)) (q (w 0x1d24012802102fa 0x4e41698b991616 0x23fc4d38a3d039a 0x1d2c021801100ee) (w 0x189433d86c70eba 0x388c15982bb0842 0x6643b18349139e 0x14bc2b380f10d8e))) (q (q (w 0x18440b683eb0826 0x6140738612804b 0x2640bf863b0ebe 0x1b1c209800d00ee) (w 0x963088629004a 0x318202cc0590c51 0x4e4250405d972e 0xeec3e2854c82a7)) (q (w 0x93c032416d8312 0x26ac4094065844e 0x93e0c48c3a8333 0x373c008861b0d75) (w 0x125c23a8460877f 0x13bc209845b0a32 0xfae6e783eb001a 0x19ec51589d504b1))))) (q (q (q (q (w 0x18443a18625079a 0x24403b8dcf01e2 0xefc01280110d76 0x25a2012c62907d6) (w 0x164012425981fa 0x16615c82fc804b 0x182c3f485590425 0xefe03b8a568427)) (q (w 0xf4a1f5c6d30a41 0xf6c634858b0476 0xf4e59080f08477 0x206143808104cd) (w 0x1242225cda11885 0xc74317445b9a66 0x118618c86f506aa 0x11d640f8caf0ee9))) (q (q (w 0x3432248c0ef0e8d 0x208c40f882919c6 0xe6457384948a9b 0x2f2c3fc44959a1a) (w 0x184e22c862e8acf 0xcbe196804d065d 0x39140c9853b0f11 0x25da30dc84f1bca)) (q (w 0x5f2311ca1505ee 0x1240e54627927a 0x18a61cf862e8397 0x17d424085950d0d) (w 0x15ec16887b30bb2 0x1c1c3e58273038a 0x104c5ca8557045e 0xdc41ba81b30422)))) (q (q (q (w 0x5f20e2c1af0706 0xbf407380fd1272 0x1eec15b873f0c6e 0x6bc1b88557039a) (w 0x31bc118422f8366 0x6cc11788050463 0x712117c1af06e2 0xdc40d9822f0462)) (q (w 0x13dc18d41c5835e 0x9aa117c7cb0dc6 0x10942ab8077039a 0x1d52118cc6f01e2) (w 0x20463a87790336 0x20d2040c3db195e 0x1b7449280810462 0x10fc0bf87410c76))) (q (q (w 0xdc463780f106e6 0x113c32440818366 0x73403b80e71ab6 0xdd45cc87271462) (w 0xdc463780f106e6 0x259c0e687f08463 0x20448a82310b1e 0xdc4637870701e2)) (q (w 0x184441e40818366 0x10fc11740818102 0x24e2117c6110f96 0x7342c7864901ce) (w 0x8bc48a89670462 0x91c383808102ba 0x71409f82110492 0x6bc1b88c6f01e2))))))) (q (q (q (q (q (q (w 0x6cc637822d0366 0x31e2040c1af06e2 0x18440e2415d89e2 0x87425e8110845b) (w 0x1ecc1ca89151272 0x155c38382730846 0x8b43e58371172a 0x6bc0e28081027e)) (q (w 0x16d442740818366 0x8b610781ae838b 0x212a0e2c79f0389 0x8443a087031bbe) (w 0x20434d822d035e 0x4fc40e422d8f96 0x1eea117c1af0292 0x844117813f1506))) (q (q (w 0x4ba116c22d0f96 0x1c3c2eb84cd0232 0x8b201dc1f70076 0x26d40e241198c22) (w 0x844209805b0e0e 0x20411681190d36 0x38ec0bf4081835e 0x5404041198732)) (q (w 0x140a097c95b17ca 0xda44b48a3f0112 0x3c20d7c17f0c76 0xa0451e81c59b72) (w 0x2241ce841683ef 0x4061e48100845b 0xda447e88c10112 0x8c603f80e4845f)))) (q (q (q (w 0x8e2123c49d0c49 0x9262fb89ff09ee 0xe0424384b51989 0xc6e20c81b685a3) (w 0x1eaa1c0c3c90d6d 0x143438342398472 0x1021c1c17f0dba 0x10605380ab0416)) (q (w 0x1e5a053ccd1149d 0x35c365439d831e 0xf260ca801681af 0x1d8a1b1c363149d) (w 0x9d40784425832a 0x1862f5806084eb 0x15e4ed83a700ad 0x11c21d3c09701e1))) (q (q (w 0x17fa1c4c389089e 0xa8407844718bba 0x12060ca8bb48543 0x91a055cd630155) (w 0x2eac25344b58512 0x24ac4a245d9894a 0x1af41f245eb92ee 0x16c2da43e58486)) (q (w 0x18ae07e8a3e8beb 0xe161c286a70745 0x235a1d1c14312ed 0x37b2316c01d003e) (w 0x28f2318c04d009e 0xa6c07846338796 0x89611280f08c7f 0x3c2166c2cd01e1))))) (q (q (q (q (w 0x13ac0784649934a 0x22a41ca886889d7 0x14ac1cb464b910e 0x60a1cbc3d906f2) (w 0x102c09e43d98c62 0x14ae55980f0827b 0x19aa32bc98501e1 0x32020eec1dd05a6)) (q (w 0x1c436542d785ae 0x204435087608ceb 0xa6e14d84ac8d0f 0x220c1b682310ec9) (w 0x1d6c28488228463 0x3c44ea849c86db 0x1a7423f44ad8c4a 0x11fe4b786910e2a))) (q (q (w 0x1a6e40983951015 0xad4405897d0f29 0x5d40ae85208d43 0x6244a785bf0952) (w 0x57621f817f0daa 0x14860d381a504d5 0x27ea353c2b50f29 0xd240b546b38e56)) (q (w 0x200440988150d6f 0xaba35ec80d0f6a 0xa545da42af9316 0xa0c40146c786ce) (w 0x241c10c86250dc7 0x1c7e18c891c8ddb 0x9a213dc27b01e1 0x1b4a393c26b128e)))) (q (q (q (w 0x319c44c473b8aee 0x1d260a38a228e87 0x25dc3b8c0e7171d 0x1c2470584328f27) (w 0x20c44b789330c9a 0xd244e64433903a 0xc4c15a47c59032 0x1a6c18f81008f9f)) (q (w 0x1bbc05381a90576 0x21451f87cf1c16 0x25bc34880e50112 0x1a440788b8f0f8a) (w 0x28fc4b7806701ce 0x142a053c4330292 0x24ec36a84f10952 0x25bc0bf851d0a3e))) (q (q (w 0x6241c48cb90203 0x1c2432640a7814e 0x25bc49d8a050f2e 0x1a9a219c82b103a) (w 0x1b2422480fd140a 0x143420384690006 0x2e3c0cc83db125e 0xc9c073808901e2)) (q (w 0x10cc0a48a3f01ca 0x1c0431d892706d2 0x29c4b7817f1276 0x20740a483828007) (w 0x1b4c0058011002a 0x48c28e84f10ade 0x1752001c0030312 0x20f43c98d970e12)))))) (q (q (q (q (q (w 0xa040cf88ba814f 0x134c24e8a6f0eb6 0x1f2405380f10116 0x1894411883d10f6) (w 0x64c384877e814f 0x7ca193c83d0b9a 0xc4438327014e 0x1a4422684288007)) (q (w 0x29e3b888c10ca6 0x24f40be8aa918f5 0x30ac072438380ee 0x29e05380f08867) (w 0x207c6b7844d9486 0x994272450b8006 0x1ec07884d30ea6 0x142c41287b91062))) (q (q (w 0x142c4c8844d0be2 0x142c2d7802a8bab 0x175433b450b8baa 0x1e5427b8a288ca7) (w 0x18ac1a48813056a 0x142c32985d502fa 0x142e387880489ef 0x156458b88c50bfd)) (q (w 0x17742da85b10502 0x2c5c51385fe8b63 0x1cdc39986a50e4a 0xd242d885930c3a) (w 0x13c44ff45b18bba 0x16c62d884a90a32 0x17564118349110e 0x1bb4078462b80f6)))) (q (q (q (w 0xd242ea88810c56 0x13dc411887b05e6 0x13de27b888703e6 0x37ac41a87091ac1) (w 0x18ae38487748bab 0xe240c487090911 0x264413284888ca7 0x6241c4875f0baa)) (q (w 0x3c2001c00309ee 0x13de03384898f26 0xd0c02482930c25 0x132c0728a3f068a) (w 0x22b415b8a150666 0x52444c87e11032 0x171429182d68667 0xbcc58881af01e2))) (q (q (w 0x24c20a1c4f70286 0x12d407882d715e6 0xc640a180e702f6 0x25bc4d084f70bba) (w 0x1ee440f8831105a 0x13da0a1c003104a 0x11340a141af8292 0xd0e18988148287)) (q (w 0x922348c0030286 0x1a441a48a4f03f2 0x50c33b81490666 0x50e0a18d6f0006) (w 0x220c411883d09b5 0x7cc0fcc6250d4a 0x50e0018143110e 0x7b46dc84c51a11))))) (q (q (q (q (w 0x1d4c269824981e2 0xb5a199c7b9104a 0x2b470546918a5e 0x1dc32686c98342) (w 0xccc34880f1096a 0x207431286a516ee 0xc41687b9104a 0x1a9426d46918286)) (q (w 0x113434844db8c4a 0x220c41e84da8ddb 0x136e00186910dda 0x1b741c146918cee) (w 0x1a440a4817f01ca 0x7cc44341438286 0x50e26d814303e7 0xe0e0a180030c35))) (q (q (w 0x634169839b129d 0x111421c85270dd2 0x17741ca83f90862 0x5fc32d86d50dba) (w 0x1ee440f88310c4a 0xfe2218c43f104a 0x136e1bc86eb0a4e 0x10e427987df02b9)) (q (w 0x189432d8869088a 0x37540bf86dd0daa 0x32e421f896f1342 0x148c1fc44398712) (w 0x12ac1c2452785ae 0x102c0c383c3003e 0x189432d83e10b7e 0x5fc36e84e307ee)))) (q (q (q (w 0x136a00fcc79087e 0x3d413388ff00a2 0xa2400f817901f6 0xfdc21c852701e2) (w 0x2684271874f1baa 0x25bc63c867b0dba 0x10fc001862502fe 0x32e41c184310292)) (q (w 0x7e2a081430712 0xe16715853b0efd 0x7c1e1c83d0b9a 0xd8a00fc1430326) (w 0xe2465c84310292 0xe0c00f81691bfa 0x1b2a00fc1430a82 0x1e2405680370122))) (q (q (w 0x6244278e45008a 0x2bc01e845e8707 0x57429180270726 0x2443dd83f90206) (w 0x1dd405680370e36 0x62440e88310ea6 0x9e03683891972 0x138c1eb88db02b9)) (q (w 0x32e421f817f0dba 0x7c01381490712 0xc0a181950326 0xe404880d6804f) (w 0x39146f28789015a 0x1dd201cc189109e 0xf640e87530a76 0x108c25483a907d5))))))))) (q (q (q (q (q (q (q (q (w 0x120404b8991165e 0xf40a4848d01e2 0x5a407e8039012a 0x624001843f004e) (w 0x64c0c781951972 0x7c20781430712 0x7e0a181930786 0x28fc03b80fd0c4d)) (q (w 0x13dc6db402781ca 0xe6001886518be 0x2be43481af1061 0x1bac3328b3908c1) (w 0xf6c51083190a52 0x249c0a488251056 0x207a0a1c54109ee 0x2bc3808143089a))) (q (q (w 0x7e400f803912de 0x14a434b40af8006 0xf6c20383790dd6 0x19dc07280890332) (w 0x189432d8369124e 0x7ca0a1c96f0e02 0x50c6b741af815e 0x150401c80af035e)) (q (w 0x2e3c4dc4039803e 0x1a3c460833101ce 0xd245bb869d0ca2 0x20b2057c14910ae) (w 0x39c26b4143889a 0xc745c78c8d0b2a 0x96c3c981470632 0x1a945bb882b104a)))) (q (q (q (w 0x1d4a0d7c81d0c4a 0x1f432680770d92 0x6bc0788289093a 0x20c431286a516ee) (w 0x50c40e88250f72 0xc6a0d7c0030072 0xc6e4818c390faa 0xcc629985350b59)) (q (w 0x24f40be80f50636 0xc741a280770e16 0x17b438a8a3f0632 0x1e4c0788a450512) (w 0x50c0d78149015e 0xe4179801f0006 0x19dc057c00303f2 0x9e01388188287))) (q (q (w 0x28fc1a380f50965 0x1ed415a88130f2a 0xc4c18c831d101a 0x9c219817d0292) (w 0x7cc05780390286 0xf40914027815e 0x9c01cc193032a 0x1a7c29d8768807b)) (q (w 0x14ec3c340af90ae 0x7b44b38193084a 0x12842f38d8a8287 0x1b5c1a48697063a) (w 0x6be4b787010292 0x1a45d48d670251 0x25745c787ad00be 0x17e0f6827d1642))))) (q (q (q (q (w 0x6cc07382cf0615 0x34540478093030e 0x50c0d7805f00ee 0xe240c4854103da) (w 0x186c05786250cb6 0x48c0ca803d0292 0x23e0018027003e 0xf8413480e71921)) (q (w 0x388a049c8630116 0x3c414480930692 0x19ec32d861b011e 0xc01e81490c4a) (w 0x20f41c2403d804e 0x64c091803d011f 0xc4c27c403d804e 0x4a60b4861b0127))) (q (q (w 0xf60018027007a 0x9a202fc09700bd 0xa24167810311f6 0x244078867b0f76) (w 0x17c01b862500ee 0x20743a98775015a 0x2441738706806f 0x1020a1c787015a)) (q (w 0x4d421083a90552 0x23fc03b8423015a 0xa24312867b0286 0x17c0788991148e) (w 0xc1c180370ebe 0x7c09183890312 0xf40138193032a 0xe00180270252)))) (q (q (q (w 0x1f04235871f120d 0x7e045808710ba 0x9e11082d30ce1 0xde0ef804d04d5) (w 0xa4c04280890479 0xf62658969051e 0x36e407889ff1aed 0x189437a863d0502)) (q (w 0x31bc078405f9c16 0xacc13c83208253 0x36e407889cf0506 0xd24483828103fe) (w 0x123c0be817f0daa 0xbcc5ae86e70162 0x20c400180250a5e 0x2ef437341359152))) (q (q (w 0x1b6c17e8a7d01ce 0x2c9c5cc8571039a 0xcb20a1c819004a 0xc3c11e8345042e) (w 0x1cac59d8145003a 0x18f40a1817d1012 0x189415b863b0c6e 0x4d440c817f0e7e)) (q (w 0x22643f088311152 0x77a09ac52f0006 0x21c20c84050cd6 0x2e6424781ac8287) (w 0x1bd20c3cb5d004a 0x76a0a1c5ed0286 0xc7418c81431a86 0x1fa45e841438432)))))) (q (q (q (q (q (w 0xd1c31141af83da 0x3e40c241f38272 0xa0c10c880283f3 0x6946fd87d88443) (w 0xb4c0758b1084f3 0xa046dc81f701e2 0x1c243c68317120e 0x4e40a281410f5e)) (q (w 0x215c418886909ee 0x17a0fbc8990fc2 0x17e00184f109fe 0x11c2154ca810ffd) (w 0x156438a872114b6 0x15bc02f82a914f6 0x12d202fc52f03ee 0x21a445681f78116))) (q (q (w 0x12d2154c8990fc2 0x20943dc882d1af6 0x61400f897685cf 0x380a00fc17f0c76) (w 0x844d3431b945a 0xa2444888a50286 0x60c2e085210282 0xaa4173801f0636)) (q (w 0x19ec02f82d701e2 0x5fc312869d0c76 0x14bc17985410e2a 0x48a00fc0030826) (w 0xc00f805f849e 0x2d7401281ae803f 0x7c00189910a5e 0x29d42ac84708287)))) (q (q (q (w 0x1082127c7210952 0xe2c1f384d114a2 0x93c09a42a9804a 0x14740a182a90e2a) (w 0x26440c386bb0a32 0x7c2978b5d0ade 0x28b419941358006 0x19d45228e0b0dfe)) (q (w 0x3c4001802516ba 0x4d400f852f05ae 0x104c00f80030a72 0xd24371401f8006) (w 0x20b44488d79120e 0x7cc1e341358c4a 0x278c34c8ba70ede 0xc0bf863b0cee))) (q (q (w 0x1c244f14143803e 0x142c00f8143049f 0x2d42594143803e 0x20343da82a985b6) (w 0x4e40f98dc112d6 0x382c37a869903fe 0x189431e817f0c76 0xb9e00f867685af)) (q (w 0x1a641c981391251 0x12f41f3817d0836 0xb9c25489e308de 0x15bc35d85190b72) (w 0x50c207820f0006 0x103c107824f003e 0x204a0a1c01f0286 0x7c40082b505ae))))) (q (q (q (q (w 0x24e0498db685cf 0x104c00f814305ce 0xe001805f0006 0x54a00fc7ef0fd9) (w 0x32444b64143868e 0x1cfc37885d90726 0xc4c408415380ee 0xcce235862e85cf)) (q (w 0x16321a2cc7302f9 0x76a1c1c2170b32 0x5140a082b303a2 0x3c44dc8e23139e) (w 0x76e45487e11132 0x85e10b823f0b19 0xe163d387090f09 0x139c16980790305))) (q (q (w 0x19fc2a580eb01d2 0x1f921e1c1b70c5e 0x15642c9844b04ba 0xf8614085b70b6a) (w 0x18ec0a181cb174d 0xaec01341cb82fe 0x97c11a80490036 0x25ac5d38dc1034e)) (q (w 0x18f40bf863b0286 0xc5c1e140278c4a 0xd2c190425f83fe 0xb5c3d782f30272) (w 0x96c12f878d0e12 0x18f4380821703b6 0x18944b781ff0c76 0xd24483817f0a4a)))) (q (q (q (w 0x215c45188311152 0x169c00188990fc2 0x18742cc866083b7 0x1c2415e8e0b0d06) (w 0x20743268313063a 0x171405e87b9104a 0x270c39687170632 0x20ac71b87150e7e)) (q (w 0x12f40be42178bba 0x85c1a485b08577 0x15120edc00303b6 0x17841c7855d0782) (w 0x1ce46c582c1160a 0x1c0c0ff88a90a4a 0xd243a0890711aa 0x1f844518831115a))) (q (q (w 0x73418042179132 0xe4c21b896d1366 0x5f40858afd0946 0x166c2ce81b7031a) (w 0xc6433b864d063a 0x12a43788717120a 0x20b4467873f0ab6 0x177441287b91052)) (q (w 0x6dc0c6817c8583 0x1db43c280631196 0x6341a243018f12 0x6dc70d85ff055a) (w 0x227c3e88a2d0b52 0x63611f85350692 0xd12190c7d90cbd 0x22dc23682ad07e6))))))) (q (q (q (q (q (q (w 0x28b42ad88cb1c36 0x8e415a818d0642 0x1cfc3788721004e 0xc4c0ff86250c7a) (w 0x27fc1ff85350632 0x1c54396861d047e 0x241c10b85dd0692 0x158423488d2804f)) (q (w 0x165444f85251386 0xffc11f8301004e 0xc6418f861d0a6a 0x1c8439686f103fe) (w 0x1c5439f890713fe 0x85c16083490bba 0x12ca013c00303b6 0x25dc50a80b50566))) (q (q (w 0x252402186e4831b 0x173c5a1808d0842 0x76e03b840f04b6 0x85e22483790d99) (w 0x104a11fc5cf01e1 0x1c2427242c1804e 0xc066cb8831103a 0x101c27184f3042d)) (q (w 0x1b7404283db0a1a 0x5fc31d81830036 0x54c416421792ee 0x85c40f89db0d7e) (w 0x25dc0c180e700ee 0x20ac0bf863b0602 0x1ee441888291046 0x9e24380270006)))) (q (q (q (w 0x1dfc41e87091b2d 0x6c40a48887063e 0x9e01381538692 0x20743cc87090f2d) (w 0x1afa10bca0f0eea 0xa540ed43219772 0x16546048c0701e2 0x85c40f8321105a)) (q (w 0x60c07a80fb00ee 0x208c415830112ee 0x5f43dc88311052 0x5fc31d87150e16) (w 0x9e001802702a6 0x5246fe41538cee 0x8bc40541db82c2 0x2d4024801b011a))) (q (q (w 0x60c71186230352 0xa444bb8a150942 0xd244f1811b03b6 0x5fc31d848702a6) (w 0xad2046c0270332 0x19dc16b81db0e56 0x18ec0cc808d02fa 0x1182013c02702fe)) (q (w 0x20c20c839f147a 0xb04013408d8632 0xfd402783e4804f 0x14d430e404f882e) (w 0x78408b411b8a6e 0x45e1828309058e 0x13720a9c4f10fb9 0xe642228d0d01f6))))) (q (q (q (q (w 0x1b7436a863b0c9e 0x343444341db82fe 0xe640ae41e19146 0x32e4451888710d2) (w 0x14ec67e415d8712 0x8be40e862a842f 0xc9a160cd970326 0xb0601382c10292)) (q (w 0xe2465c841118f1 0xb0601382c1064e 0x21464784af1445 0x138c08c81790112) (w 0xf6c1fd83891972 0x211c10b41798a1a 0x48c00180d581aa 0x2af408c4217804e))) (q (q (w 0x654057411989c6 0x8ba057c0270246 0x9c09181930292 0xf7407d8396845f) (w 0x1b743bb8179191e 0x110439f86f102fe 0x17520bcc3891972 0x1d0c1eb81791652)) (q (w 0x13c4254894509c2 0x6243af8aab0a3e 0x1b7438a87210246 0x2bc117838902fe) (w 0xc01382c1042e 0x9c0918193011e 0x2be70f82fa811f 0x9e047805f004d)))) (q (q (q (w 0x65a02fc0d5015d 0x148424e408f8e52 0x2240fc40d58cf6 0x11f425f84ce82f3) (w 0x7e625f8b14832f 0x19f210bca1b0305 0x6c40ff829708d6 0x14941a489070706)) (q (w 0x97a117c7d9114a 0x97e48385250706 0x39c37e852d0611 0x5fc31d896906fa) (w 0x124a14bc73f0de2 0xa5c316873508d6 0x14940d883fd028a 0x1f044318349120e))) (q (q (w 0xb062d3873f0de2 0x2e2421b8ac50b91 0x1cfc38b896901ce 0xb5e5c18602858f) (w 0x11fa17dc5b9099d 0x13040884301911a 0x2c00a8939043a 0x6ac4f987d4843b)) (q (w 0x8d41994345834e 0x268c527830f061a 0x1f6444884cb0692 0xadc0bf863b02f2) (w 0x7ec0d281dc82f3 0x50615b814105fa 0x21a20eec41302c1 0x365420d41fb88a2)))))) (q (q (q (q (q (w 0xdfc1b8845e8697 0x5dc194438f86ee 0xca638487a082ef 0xbf204bc097098d) (w 0x1cfc31b8969189e 0x3cc1c083a0872f 0x4121c0c0fd01f2 0xbf404382b90562)) (q (w 0xac639f863712d2 0x13411a82d31c79 0x3e40bd8315125a 0x343440f43c181e6) (w 0x35f21e1c8291046 0x18ec4bb8bc916c6 0x3f415d43dd82fe 0x13fc27742bb8972))) (q (q (w 0x52409c883d0f36 0xf961b983750266 0x39c15d898f02f9 0x5fc31d89770e56) (w 0x106a15dc81d07ca 0x27042ac83931696 0x92e71b824b1052 0x1e92064c4570191)) (q (w 0x6e21f3cabb162a 0x7ac07841b38366 0x26e04d80f08373 0x3c20f5c1ef01e1) (w 0xa7c07841ef84fa 0xa7e12d82a684fb 0x3c213fc27f01e1 0x7b407842298452)))) (q (q (q (w 0x9ce13980f083db 0x3c2138c27101e1 0x9bc07840998132 0x7960f280f084df) (w 0x3c214ec29d01e1 0x9b407842998532 0x89e11380f084db 0x7d2153c97101e1)) (q (w 0x1d3407841f584b6 0xfce4e480f087d7 0x3c21fac9cb01e1 0x2e4407843f795be) (w 0x102e12d8b94880f 0x3c2208cb7b01e1 0x2b3c078442597e2 0x10ce5f280f08863))) (q (q (w 0x3c221cc4b701e1 0x96c59944419186 0x113664f80f08893 0x3c2228c25b18e1) (w 0x1914078446192ba 0x11be12d8a6888d7 0x3c2238ccbd01e1 0x26b4078447d922e)) (q (w 0x120664080f088ff 0x3c2246cddb01e1 0x96c2c242e585ca 0x124e3f180f0891f) (w 0x3c2250cc5301e1 0xedc07844ab983a 0x4be09780f0876f 0x3c2257cb1d01e1))))) (q (q (q (q (w 0x2407844b398b2 0x12de36c80f08013 0x3c225fc6ad01e1 0x36fc07844c79606) (w 0x135e2ba80f08997 0x3c226dccb701e1 0x96c60944dd8f06 0x139668780f089c3)) (q (w 0x3c2273cc4101e1 0x78c07844ef8f86 0x81610280f083c7 0x3c2242c48501e1) (w 0x7c407844f397f6 0x13e612d8cc083e3 0x3c2065c0cb01e1 0x314078418b8316))) (q (q (w 0x1ee03d80f0818b 0x3c227fc25b0b75 0xf44078450b8fee 0x143653e80f087a3) (w 0x3c214dc29b01e1 0xfb4078451f91da 0x5b60b680f087db 0x12b2032c06501e1)) (q (w 0x8c407844ad84b6 0x2ae12d80aa8463 0x3c204bc09701e1 0xe5c078425b971e) (w 0xcae19580f0872f 0x3c208bc11701e1 0xa407841af835e 0x3c66a980f08053)))) (q (q (q (w 0x2e0a291c3891971 0x149e305860712a2 0x3dc0d380ff0809 0xc940ea88e905fa) (w 0x14dc29885c4864b 0x740d283328a6f 0x14e659d88090e56 0x1822293c4bb0a4d)) (q (w 0x10dc2a485c70ab2 0x39c25284a30726 0x1bc4312868b05fa 0x59229dc4c10e7e) (w 0x145c53345498e12 0x183a28bc4bb0bf6 0x11e650f8a6508f2 0x62440e853f0739))) (q (q (w 0x62429e8a58873b 0x3fc197839e8a7b 0x152e6a782fd01ee 0x23a4170830f0649) (w 0x1894345867b0dea 0x157613785b6864b 0x182a04bc2a1012d 0x207a2b8c1a30e76)) (q (w 0x15922bac8291042 0x74c17e458583f2 0xa242d641d381fe 0x166e1c985be8b1b) (w 0x5b2194c3290efd 0x11041e4459d8a7a 0x2c008801506e6 0x14941c143c98b3a)))))))) (q (q (q (q (q (q (w 0x1cac0a28141047a 0x1a2c32d80fd1676 0x14dc4b787010c4a 0x8f639f8717056e) (w 0x6940ec814506c5 0x148c312868b1012 0x25bc3808383056e 0x14942e484430b8a)) (q (w 0x148c15b873f0e2e 0xd8e17388a2834b 0x2c6a2cec3531919 0x167437a830d051e) (w 0xc3c3cf8a2100a2 0x20a471b882b105a 0x1464b78701104a 0xe12122c245113d))) (q (q (w 0x1676423831103e6 0x18c29cc53905e9 0xbcc18883830bc6 0x1c04312868b0cb6) (w 0x1c5c2e2853712de 0x14e22d8c2b70e7e 0x1bd41868935051e 0x1c243b78e0b0d8e)) (q (w 0x1894345865b05e6 0x1cfc38b82b70a6e 0x1c5434e830f0576 0x17142ed830f0b62) (w 0xadc39f87170a4a 0x641998a4e8a73 0xd241c185e303fe 0x14e43ec890701ae)))) (q (q (q (w 0x1c042ce85250b8a 0x1c5c15b853712de 0x14418080250e7e 0xf429385de8033) (w 0x914292886106c6 0xadc29b82f30356 0x8f201ec73f0e2e 0xbd459d8809003a)) (q (w 0xc3c2d884cd05ae 0x1a2c32d82f3068a 0x176c2e484370c4a 0x1c5c180803d0b8a) (w 0x219201ec2b70e7e 0x144013803d02f2 0x34643b040198032 0x176c53282f4807b))) (q (q (w 0x1e8206bc5c51aae 0x220c1b681f309aa 0x1674292802701ae 0xc0439f87170576) (w 0x1441798019056e 0xbcc1ce86768033 0x9a06bc01900a3 0x14fc2e941798792)) (q (w 0x17a11ec1891096 0x35c013823d034a 0x69443f405f8032 0x9c291823d072a) (w 0x1c5c0bc82b70e32 0x17c1c480d70e7e 0xd8457540198032 0x207a02fc2b7139e))))) (q (q (q (q (w 0xf5c20a8077083a 0x270451087270726 0x38dc415882d03aa 0x1bc4312867b1052) (w 0x644b787010e7e 0x6451688a481af 0x8644d141a581ae 0x152c2914219856e)) (q (w 0x22740d2834903aa 0xadc29b82190faa 0x18f438b801901ae 0x189439f867b0d16) (w 0x50206bc0030033 0x1cac00ec145003a 0xbd440480fd1676 0x347470589ae8283))) (q (q (w 0x207418887750e12 0x20ac2ca87150e5a 0x25da0d2c82d004e 0xadc17e8969003a) (w 0x287c07386250d16 0x34742ed85c7086e 0x50418882b700c6 0x150417981a50006)) (q (w 0x1894345865b0032 0x186c1a48d268007 0x62401c80d7047a 0xe38a872d0006) (w 0x9e200cc11d1149 0x28b400c401d834e 0x740d282b70a6e 0x1cfc38b86250cf6)))) (q (q (q (w 0xd5410f40198006 0x14400c40d78b2a 0xbcc11e809280a3 0x5dc4e740938032) (w 0x19ec00c80930b4a 0xc02882b70c4a 0x87a001c01906ca 0x1c5418683550e16)) (q (w 0x661898289148a 0x1eac3d1878f0d6d 0xaec0f987090f52 0x9c2fb81a50006) (w 0x1e243b686b680a3 0xd24188811b0f0e 0x17dc38a872d00a2 0x14600181a5004e))) (q (q (w 0x46c6c582e3055d 0xd1411e83490b2a 0x24cc01385f70c36 0x1440d2800312de) (w 0x1461d482de8007 0x24e10a828311d1 0xc941cf8361065d 0x14ec17a80ff01ee)) (q (w 0xbf43ea87871a9e 0x19ec17981d500be 0x14dc312863d0d16 0xc4439f8717056e) (w 0x196c03c83d880bf 0xa3445e40798c4a 0x110c316811f03b2 0xbd46ab80fd1676)))))) (q (q (q (q (q (w 0x17142e485db126a 0x1894345865b05e6 0x3fe03c873f0e2e 0xa041088c0b098d) (w 0x18d208ec9071346 0x17c44e411f861e 0x365c6d285ea80bf 0x13341f38823155a)) (q (w 0x382c37a82811a6a 0x207418887750e12 0x3fa0a0c003004e 0x1dbc3a983dd05ee) (w 0x50440f8a051046 0xc443ba87090f2e 0x1ee40bf86dd004e 0x20a471b882b103a))) (q (q (w 0xbcc08e802681ff 0x47607f82b70006 0x1f1c2e641418072 0x293c21483e50a7e) (w 0x189431e80270692 0x50415b811d0312 0x86402f8198823b 0x17e08e82f301fe)) (q (w 0xbcc71b824b0ae9 0x47439f86f10006 0xe7a07fc05f0a46 0x7546a7832f01ee) (w 0x8643ea889d0692 0x3fc15b853703a6 0x1c5c08e805f0a46 0x1cfc33d868b0c7a)))) (q (q (q (w 0xeb4533405f8c4a 0x3fe31f899a81ef 0x47632b85f5098d 0x347470581530a31) (w 0xc443ba8709099a 0x207438a872d004e 0xe4c3f98b4a8283 0x104a0a9c4230842)) (q (w 0x188c0a4832900be 0xaec0f983490622 0xa8425041418282 0x54227875f0076) (w 0x9c29f83c90016 0x5040c482f30246 0xa8445d403b8006 0x104c08987ca82ef))) (q (q (w 0x2c0088015041e 0x48c013853f01fa 0x189432d805f0072 0xec0a085230312) (w 0x133418881908073 0x9c1e78281099e 0x147201dc0030072 0x9c01d818908f6)) (q (w 0xf3a001c0030072 0x13f201cc56d1b86 0xf4a01dc52f10a2 0x220a02fc46118b6) (w 0x1dc1d380e506da 0x48e1fe818c8227 0x135a0a0c619120d 0x7b402f419187da))))) (q (q (q (q (w 0xa4c16d81ca80bf 0x50c37a8a15046a 0x182a0d2c139068e 0x183a0e5c4651866) (w 0x74e25d85fb12e6 0xe4c2c585a90a89 0x11041d3842307ae 0x1bc438082950ea2)) (q (w 0x149439f896f138a 0x76615a87951022 0x76401385f70d79 0xc40088151026) (w 0x43422b8a1e83b3 0x10843468c6c821b 0x142400b41f38be2 0x5e04c83a70f76))) (q (q (w 0x1bc441582131051 0x84c0a042198e7e 0x11943788219007a 0x5408689bf0e7e) (w 0x2642f88675002e 0x8fc01381f3074e 0x316c3a2401783b2 0x15c203851905be)) (q (w 0x8fc25d84010d62 0x15ec01381d9002e 0x167c1f481ca807b 0x8fc2bd803d0842) (w 0x76400b80270826 0xb442008bd0807b 0x15e04c85f7047e 0x25a468f870919c5)))) (w 0x44c312865b103a 0x104c01e807700ae 0x5e40ec8017004e 0x2f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1523767),(4,810742502202130478),(7,98967590600843),(9,98967590600851),(11,1080990368299171886),(12,34156139360230597164548128),(14,166042362306595),(15,69521278336062067315662890),(18,14698537099),(19,2031802),(20,118209782013998),(21,127008090284239),(22,136903090692231),(23,963884132261617799),(24,136901345615986),(27,50184320121860138040179832348880232454),(28,9187564043225039028391),(29,1121528813870235763),(32,60452194623461913275760774),(34,16107331696),(39,55497418982291310709802029134666383366),(40,8523350638987960705218),(41,71333560143779537324466315),(42,15906488491),(44,11437499269896189689875),(45,1941675),(46,9187523502031762809013),(47,8523328109443542007854),(48,9187514493733734596722),(49,14429650968),(50,61057284817148273964965934),(51,43433863675930),(53,136901748514982),(54,113811735674913),(55,120411020042385),(56,131956093378672),(57,61964384938171274156474513),(58,6899897523071393882256),(60,481939038346027019),(61,1085494516071153710),(64,94018043199622),(70,299611714386699475164378292230),(71,1121528813870317682),(73,11142315362309238022189),(74,5755893105589263540252),(75,1085481321864765486),(76,113809051181102),(77,113809051148334),(78,118760679162013),(80,8043708259918338588698),(81,7969682573058819367055),(83,8523219970817360511008),(85,72542227618888097842954287),(86,62569069222419921407975566),(87,14698119201),(98,9150517408498549981230),(100,986407080079597715),(101,9150620991289979502638),(105,1121516168412774514),(106,15975330754186642194446),(107,7464223873909345674024312879054882),(109,64987621918987124745617555),(112,108203325485551235583762470),(114,50031738748942),(120,132506990026798),(123,1711504762095722555),(127,9187564032778806075438),(128,720639168405495841),(130,264949393471234821048244518918),(132,7932973744041330139274),(138,117659959230615),(139,824253299876053038),(140,470969573253355100060266838209636528832538),(141,25502195772),(142,9187564042673605443630),(143,487304290122605574901487170697663848169506),(144,9187564036076602826866),(145,487303459253696161310808276220360672935962),(148,1040455772025577518),(151,64986515114352048893673518),(152,8486484114704213336096),(154,72542411879145104231227424),(158,846820508149536170096974290966),(159,1532018),(160,648580475862343712),(161,3959767069),(165,66528171851864),(167,118211594100886),(169,13208954238095219023910),(173,119857237680263),(174,74961887300278891743961121),(175,321),(176,981886985562406939),(178,10201727009),(179,522480784801194013),(180,12214255649),(181,297140067983796383705364447264),(182,113809922834465),(183,113813212102727),(184,11806997156854105505824),(185,118210520391825),(187,1085474173562789934),(188,113811936100385),(190,14362820694),(191,428),(192,2213875024315052933142),(193,157232310468622),(194,157232310435854),(195,69823804997472681343860919),(197,1116995521522630702),(198,2332742053813708535521707353702426),(200,62568774178110179411845166),(203,9187564043225978822850),(204,16644489322),(210,34156065564249302027730973),(214,873790146729820294),(215,571986937915110026545426489390),(216,824191721117319194),(217,74962256293700565766062214),(218,111234457600773039487164461),(219,14905419600110310195234),(220,100616522227758),(221,873793445264703622),(222,873797843311214726),(225,8043748803868984664179),(226,127005875372078),(227,508963386433069073),(228,157240565883023),(232,255045873156951779398740230154),(233,5050914272049401294739863680213107),(237,299616249924855636294883729442),(238,837769593899892763),(239,10847144912192706764806),(240,6937198172229634782358807857717270),(241,792726452881645614),(242,127004935774254),(243,9187320822454533054599),(244,1040455771018895529),(245,127004801294382),(246,127005875298350),(247,96768164479022),(248,8486434621845811585070),(250,1035920284480225327),(251,4169414564054959407136),(252,136905372655817),(253,9150512885652033036366),(254,7302553858654636807934968194465862),(258,1040455770146414638),(262,842272645986779169),(263,1597518),(267,2213875024315052933134),(270,136903627661494),(271,7464223873909382567507512227364898),(272,71946777731502781677783662595364216864),(273,10994736881380184383498),(274,102815948431406),(275,95119232557102),(276,102815813951534),(277,702619822093238286),(278,1504258905692782599),(279,492768747853358160102168115045052553756678),(280,594277112066308440143591489568),(284,1117024659453141020),(285,60149737269758787654810196241998233606),(286,16710975521),(287,932347389729103918),(288,544998784414605372),(289,1787947744971800582),(290,1080990362124550243),(291,3689565013364829323278),(292,72544072410409949964689454),(295,136352462454941),(296,136905372786861),(297,13892845710),(300,47832447057934),(301,127005875159086),(303,4036824183071724676454243704520971899726200857),(306,1085481322670137489),(310,97318256042030),(311,97318255845422),(312,97317987409966),(313,94019452526638),(314,792727004046802990),(315,8855274910680901091346),(317,96768432914478),(318,132503030800430),(319,93469629595694),(325,9150670554527729844392),(328,6715096760428146147345),(331,249106633277948649872256139754599081951242),(332,97318390079534),(333,8892366574258851520558),(334,97318121644078),(335,797231703320035375),(336,132503030603822),(338,8892168412026620747834),(339,932347939015188526),(340,17780452833154253218963821121914486807),(344,19109822904840388723010964683852349462),(346,12215099446),(350,11289668611578937106450),(351,118210050842771),(352,40047172002521269311587195861837766688),(354,131951261278320),(355,4665486585323208733056033175633934),(358,8892172917275247042606),(359,100617327632498),(361,1823976541990764550),(362,819754100241612915),(367,116561924391106),(370,1085468126852767790),(371,126456051998822),(378,14362787926),(381,9187564043223360757814),(387,100617259581466),(394,463901001343385614),(397,8855364929342570496015),(400,1117025214175764622),(403,14630469665),(405,837770147347193902),(408,202317723639856),(417,131953610137712),(418,925731),(421,1085487370856874160),(422,1085497268072366281),(423,118211392626734),(424,684626311486234648),(430,1121528813870030962),(436,1288079526508888075),(437,10552501493742019657754),(438,981886983012753498),(439,1080967826297389200),(444,1841990940500246534),(446,123623216985037856403734538),(448,23576710133417695477161994),(449,1630361895557357613),(450,1035934573768441880),(452,1761313),(454,12618505269611363713046),(455,136355549864131),(456,118211393192086),(458,517972787127312463),(459,6493501639416145510422),(463,1751918947952836614),(464,12027664488512367419398),(465,50029926727699),(466,7600932336969656090639),(467,113809185431598),(469,916150590515426508145647042576),(471,109412029935226482185691215),(474,113813211979915),(475,1040455773166034990),(476,8523413693231168536710),(477,10470162465),(478,1035945575932575944),(479,157240297381920),(480,262474420308425731350481559575),(481,6937153602761000625204830342168598),(483,927841588460568591),(484,136903089569825),(485,1824007879146037254),(487,136905372786864),(488,69823509827029155036119063),(489,837760799686606894),(490,128103306305670),(496,8891848616315936186415),(497,12175256455500821782538),(498,13086711835),(499,9187564042676088725698),(501,7896138818633998622766),(503,1841990941238583302),(504,119860459298954),(505,103915459821614),(506,93469830922286),(507,8486322022506594091054),(508,544998783407841367),(510,196819494387753),(512,118209782112370),(514,411077715827796721407849408258558233034758),(515,7157994304219489812526),(517,8523413684433464639535),(520,1040428282355720238),(521,1794162),(523,1504245711217672206),(524,1823983689890152463),(527,119311441690818),(530,842264400186425390),(536,7158129427602614665262),(537,968374537145081902),(538,1049465171377447046),(540,810744701494034478),(541,2332724718724998253256490438705158),(542,463901001410535466),(546,104584702257691367991533587),(547,12470404365078758055954),(548,9187564044321865908271),(549,517972787999858726),(550,1085460978416599086),(551,13087473697),(552,6936818039413244321839),(553,117112149532786),(554,1117005966950203407),(556,1751930493898776586),(557,48384350765078),(558,981902380739747955),(559,9150666051479267770566),(560,1040432130646196270),(561,981901281160478835),(562,136903761952962),(563,16712007833),(565,1044962122311065646),(567,1035928531555909679),(568,66195846802871445372493870),(569,846825948315481241548315213846),(570,86445796998757453740326959),(572,616566683599771424287074992243),(573,136905372786909),(574,932338592495231022),(575,842268247806033966),(576,74962256293718160435380270),(577,465519862336850895076083253388),(578,127007485648942),(580,1040432122323795994),(582,1085468126920122414),(583,9187564043226314096687),(584,684626314036174864),(585,58639802126312938828513326),(586,465525387689586840804952077866808587239439),(588,1121515618656944322),(589,1396163716932059174),(590,130869909538296972991266830),(591,121510196502728),(592,1085469776590192686),(597,1121523315976249390),(598,72540862289556782375501838),(599,8597218666330316947502),(601,7158178974345005711406),(602,4169414546461900931086),(603,6973711529760827613230),(604,10200997911),(607,1080966727187955758),(610,131953543487632),(611,8486322025807008301102),(613,1040445324785672238),(617,450385803542265873),(618,136902218064017),(621,127005875388462),(622,72844680538322124657705006),(623,15975330753636013965329),(624,8523413693780991590447),(625,1558295504352788506),(626,842269897073451054),(627,62569069307995462026018862),(628,121510196109427),(629,9150666051479267237934),(630,156546838469044241108743050036489664741382),(631,1085466478256726062),(633,1040455770548789294),(634,842273747646120104),(635,1040432124538388506),(636,6309439573229223084079),(637,1711429987989159965),(638,9187564043226314358990),(639,11142482000992471924750),(640,9150666024530091565088),(641,143617366974359995321851920390),(642,16711876821),(643,15975704552955713871886),(644,7583784977),(645,7158178967747667476526),(646,1040455772629164078),(647,1630365194696343594),(648,34760565381070958293868591),(649,72846304045476838572155062),(650,8043708236829399711766),(651,75264487744113822202978419),(653,113808983547975),(655,1121528813869735982),(656,166029410197518),(657,704545),(660,194621209362531),(661,1085462629361762350),(662,891425033308082321392344514600),(663,1859699),(667,203417369485362),(670,136902218063905),(671,136902218088605),(676,106663165165601),(678,56829162313820535711506753681273577530),(682,1121514517198987417),(686,1085495065021898798),(688,113652235457531251960594505),(689,1612416770911297606),(690,1121522765482541256),(691,1080966175620202543),(692,126458401448087),(693,15053083657681976754216),(695,16175128777),(696,616566985499184923070107418768),(701,13893132430),(702,74962293196215708481609896),(703,1080992019110232232),(704,108206498447123605403295782),(705,9150666051479267508390),(706,1121528813803200718),(707,8043591158639566749851),(710,1657386792527921199),(711,113262784274447),(717,109407246106646),(719,69521278372141444151459974),(721,69823509831548701609443443),(725,927827290380279867),(727,136354006229174),(729,9187564032778806075537),(732,119309226369078),(734,702640709861376028),(735,47834259308566),(739,63779392602162),(741,16443531378),(742,119857237147681),(744,9187514494833246453960),(746,13825064993),(747,1121522765482541251),(754,103372345032980684209872918),(756,136355885252723),(757,7969961764346053001242),(758,265738769448304654),(760,14631256179),(761,8043753311868605218931),(762,16174678187),(764,819698566112337952),(765,9187460451637516640371),(766,120411020394690),(774,9596829722),(777,247604632505755320172889169930),(778,9187559539073843781747),(779,1049465720663236750),(781,16107044897),(784,648584874647511056),(786,432),(788,247603725516224686323537100806),(790,517972787932028935),(791,14315123789751604543522),(792,58830448975883),(793,247615512838154373681889107974),(795,3449143),(796,1121506271398437009),(797,3514655),(798,3547451),(799,132503030833198),(800,1080930438875078768),(801,837768498281513018),(803,7969808679346547925142),(804,132506654679086),(805,9150566958536456036439),(809,9150566959091178250273),(810,9150566911256583331915),(811,136905372278830),(812,43432856993809),(813,3547423),(814,14499591230488700059682),(815,277331515939561726010775109666),(817,9187559539073776672883),(819,7932924192900087103622),(820,3186983),(822,3186987),(825,1080977165501472815),(828,98967590625448),(829,3547439),(831,2271877479334687806636249575604240),(832,3186995),(835,708171222421128775677394935840),(836,74962256293718162583183475),(837,3547447),(841,114855996346433979003273276),(842,12765664862997775097882),(844,136351656935452),(845,8043600134497303650358),(847,136349643374625),(848,12766128783789052846134),(849,111834788980404120722473010),(850,3547457),(851,12214255644),(852,981902930159935603),(853,846820507706404471567714803734),(855,3318087),(857,7018421890460007251477009539530778),(858,3318099),(859,297140067983796383705297338400),(860,981902925864427635),(861,121510733349058),(862,72542412185394280965521440),(864,569518312461471699435135221875),(865,3514703),(866,1035947225669755014),(869,1080944184179867760),(871,9187564043223227007144),(872,8523413693780991590577),(873,121509458231453),(874,3514711),(878,3514715),(879,72544072590571531473723507),(880,1117005965138223182),(888,3449191),(889,1121528813870399686),(890,4026925088),(896,3416427),(897,3481963),(898,134704335847539),(899,80273610948714),(900,13020405913),(902,1080943082922696719),(904,1117025214175740104),(905,136904768389235),(906,413),(907,3449203),(908,916145150349553544317935140914),(909,932351787373109393),(910,981904029939548275),(913,1103501769634365555),(917,1288077325875019802),(919,98967590600871),(920,104580127140965141401460814),(922,3288653839),(926,48384350666807),(927,420),(928,424),(929,206724829847640),(932,2028466291749516060052333485318150),(935,1666451723256750181),(943,1179681),(947,950359589014364275),(951,120409543614609),(955,1612415116274950179),(965,119860928594035),(968,13208954221050171506726),(972,481935193209544730),(975,517976086736068650),(984,842273746773524627),(985,927821796849270862),(987,8486322008206566809616),(989,837749804301860922),(991,113813212414112),(995,136903896088736),(997,981864992377716826),(998,8892321552007949729968),(1001,119861264605322),(1007,2028456387322359838346022978994186),(1010,517973337956999210),(1011,7600900817820719300686),(1013,136904768463029),(1014,8486430078658799058986),(1021,113260167282749),(1031,136904701567183),(1057,544750442739634438176733528204),(1077,7261716725888061932480330596040783),(1117,132504171708576),(1118,3221487645),(1119,270241818313179153),(1123,157235464585233),(1124,136905372278929),(1126,8855473083357954695207),(1130,3481959),(1131,517972787932479526),(1132,1288077326143430681),(1138,13892804747),(1139,1859771),(1140,11142297321521979711530),(1141,837748700830187535),(1144,113813010628679),(1145,1080949679992578107),(1147,13892116495),(1150,1288079525166710798),(1154,63779258597480),(1155,3959816224),(1157,109962371203209),(1158,2213875027614258954266),(1161,16711418009),(1164,4464630029825859649565),(1165,707150362641645626),(1166,14315123789751940145186),(1170,3481903),(1171,199017712181283),(1174,463901001410535438),(1178,136905573982361),(1181,3416411),(1182,127008023109774),(1183,2914918868503589240846),(1188,1035945575462789254),(1195,113813211955339),(1202,10469851197),(1203,15503745190),(1204,2147663886),(1207,416),(1210,1035930179346415643),(1211,2147696662),(1213,102816619372691),(1215,3481969),(1220,104576326629737570555781146),(1224,1695939),(1225,73752481730196617297141913),(1227,121509928083591),(1232,3416435),(1240,113810661818503),(1241,1666398390298755122),(1243,16644243511),(1245,1310809),(1248,13208332681418425950255),(1249,63779392733266),(1250,32438814507037),(1256,136905372786737),(1258,131951059410991),(1264,10552519480646496944142),(1265,16644489368),(1266,118211594215559),(1267,1504245711217672239),(1269,1117025214578606280),(1278,16711868576),(1279,66528171753532),(1282,1558304301049831453),(1284,119310837670039),(1287,1288077324331466777),(1288,100617461899411),(1290,32989308665882),(1291,481935743771099215),(1295,136903627784342),(1296,1630365194696540234),(1301,16175136989),(1302,62126366777376),(1306,517972787932512298),(1309,1085494518957400233),(1310,14905419600110645796898),(1313,50031738871840),(1314,62126433886240),(1315,127007485730951),(1316,10551947485560401297437),(1318,819754099772031030),(1321,96768433111086),(1323,157240296472590),(1326,30239925518358),(1327,16712007769),(1329,63779258589276),(1330,16712106199),(1331,16711909591),(1334,15906570445),(1336,846820508149126327687409426454),(1343,10552519497145680920598),(1347,1044962120163614886),(1349,708171223601909577270332014624),(1354,14295474321),(1358,50029926785038),(1359,1288072926284955665),(1363,1080992018237939880),(1365,14765236369),(1366,596756620213925433949422108848),(1367,48384350666774),(1381,2028471242300489109506482273075206),(1384,13893034119),(1388,1666430276203339874),(1389,10551929466763308433433),(1390,190221619183645),(1394,108203104088588605979287631),(1395,1540294300318351379),(1408,168229171781655),(1411,130304208887976),(1413,127008761258150),(1416,43433863675926),(1417,8560329705974532849870),(1418,136905372664009),(1419,175925820260384),(1421,247605539200129040543652315146),(1427,1044962122311327951),(1428,1035947225669820618),(1429,981897980947316763),(1432,136903694917813),(1437,1288077325875019790),(1439,1612416773058781282),(1443,972895730300936330),(1445,16175136971),(1454,1040455772629557383),(1457,1288072926284922897),(1458,1040449725315375251),(1460,136904701575337),(1462,136905574113449),(1467,96722588838731328396951584),(1471,12212194965348715659298),(1478,103371201177185291808202822),(1481,118209782390931),(1484,1040455773166624934),(1487,968382784086392978),(1489,8855486620552029077654),(1491,1288061931168702478),(1492,117657945956491),(1493,977399330801049742),(1494,29922832695026112912244742),(1496,270242368068960270),(1497,127008760782983),(1500,132505044328590),(1503,927843787484307514),(1504,113259361722383),(1507,1540279456911474743),(1508,927843788289327131),(1509,1080966175620202523),(1510,15975704609030874193934),(1512,873798942822842502),(1515,56826413423925238221193362),(1516,127008760971335),(1518,1080977172750008378),(1520,7932924208294256672912),(1526,56826413423925238221193367),(1527,1035927977571672118),(1529,1745010702),(1535,1121530463741853863),(1537,1769505),(1539,13577348635934797389872),(1540,13577348635934797389871),(1541,136905372336297),(1543,1080983767806246939),(1544,3948013102772791779342),(1552,569519219266552934985998286982),(1554,9150670554526656102568),(1560,393245),(1561,8597218683924583137414),(1563,11878760480),(1565,14698152093),(1566,1441214006319906845),(1567,927841582420713487),(1569,13208386729564038815782),(1570,981868287690989591),(1573,9150670554525783654568),(1574,13208337187767973437478),(1576,69521204589668203077222534),(1583,1080983769819512859),(1589,981870491076845706),(1593,118209782366361),(1596,517964540790104090),(1597,12765664862997775466522),(1606,247606446115881703097323814922),(1607,463919145969901590),(1608,12282150951),(1609,1116992770998689846),(1610,886401642377635721902182555727),(1611,1116958686003912803),(1619,136905372786883),(1622,100616656707630),(1624,846779546565165203),(1636,98967590600810),(1637,981902378725490711),(1638,927840490828922958),(1640,119857236893723),(1641,107212048482320),(1644,1288055334098911249),(1646,837769589873303595),(1647,118761685925911),(1649,963872585039691799),(1650,117659959230487),(1651,3948013091778682159121),(1653,1035926881885814886),(1658,1441214007192444960),(1663,1067448230181216398),(1664,981884784526180375),(1667,127005875183751),(1670,103367400792108542871592982),(1677,1121523315305406631),(1678,16712106137),(1679,10552519497145680920590),(1681,1396207697397170198),(1686,113259563843727),(1687,12027736552154121953286),(1689,343),(1690,136905372541104),(1692,157236001456153),(1695,891425031574052344718489354278),(1707,111829881547431942942285874),(1714,1010267275345448851108805279782),(1718,131955220652110),(1719,136353267761230),(1721,1080962878159519856),(1722,108203104088588605979025455),(1725,927843781712404495),(1727,981883686357368922),(1728,8855473096552094556231),(1729,708163969013839111175342243872),(1731,136355548889143),(1732,131951865233435),(1739,119859250954267),(1743,56825417187140971892138077),(1746,981886983817895994),(1750,13490135185),(1752,66528171884636),(1753,7158178974346951868550),(1754,8486466127797655748697),(1755,136355549462640),(1758,1035907086716551247),(1772,9150670554528602513606),(1775,109412029908202684592807978),(1780,85769021268059),(1782,58830449360938),(1783,16711385121),(1784,131951596871792),(1789,1360149213027319846),(1790,136354072313911),(1793,1080977167783157775),(1794,64987511238522682488291475),(1795,10133700622),(1797,12483526717),(1800,126454307012669),(1802,2957639),(1804,960756330244685100811729256480),(1808,7600878292671192629274),(1811,119856968712247),(1814,15975961310915394396174),(1830,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200437a82930319 0x1af4001880d0f6a 0x205401381390bee 0x200415a8795068e) (w 0x311201ec0031026 0x6ba02bc18511fa 0x7b44b3805f0132 0x5c01e805f847e)) (q (w 0xd4c1b0821e821b 0x16540b5870b06aa 0x2094415882d0e2a 0x22089c5410f72) (w 0x89c01884cd16d2 0x96c23083d31752 0xf445d8403183da 0x1f2c3ad82cf052a))) (q (q (w 0x26405383491106 0x44c0188077074e 0x17dc407810d0826 0xf411f8017004e) (w 0xacc5bf401782f2 0x1644196859707c6 0x131a018c3830fca 0x52460580310422)) (q (w 0xd2414881ff0502 0x1a7431e8701162e 0x1c54312896f00f2 0x20343da880117de) (w 0x9c00188111026 0xc40ee82908063 0x5c20780970ea2 0xc600188131002)))) (q (q (q (w 0xc00b82fb004d 0x13340d1403d8062 0xad423d808f0a3a 0xc00b80270a3e) (w 0xb7a018c03d0062 0xf60fc84991662 0x1daa03ccce312d1 0x83c1f340a7974e)) (q (w 0x5c20780270be2 0x3c31f8190821b 0x101a007c01705ca 0x44e2bd859f0802) (w 0x4a030c45300c1 0xb3c03080ff0cae 0x1862098121002a 0x1843dd80e50f95))) (q (q (w 0x484007811300ee 0x434013802d0826 0x17c007c031002e 0xc4007807b0062) (w 0x2912007c179002e 0x205415a8795068e 0x3c00181691002 0x3a418b8628802f)) (q (w 0xa0c14280870106 0x337448682170302 0x22fc3a882650ee6 0xad43ca83470272) (w 0x20344028169002e 0x3c00188010f6a 0xc626a8e0a802f 0x189426f86f50ea6))))) (q (q (q (q (w 0x209440e882d0512 0x3c02fc0270f72 0x1ee17080d680c3 0x4421183b500a1) (w 0x1d9426a856680a3 0x1b2c012888319ce 0x213c41682c5114a 0x3c0138017005a)) (q (w 0x184516800e81af 0x4d206bc0d700c3 0x35c007800300c2 0x14f4489844e80c3) (w 0x624013801700da 0x14f46f7406180c2 0x108403b80d481af 0x18942db8b4b0502))) (q (q (w 0x1082072c00f104a 0x29414f40e99696 0x14bc0f4842101ff 0x15b412883cf1696) (w 0x4364c887c707ce 0x1e5a07bc4bb01ed 0x1d4c31c83e1117a 0x20a407284d30aee)) (q (w 0x26443dc88251056 0x44e007802700c2 0x290c48383e11101 0x5c030810d0262) (w 0x436089800f004e 0x7a421080ff0a39 0xf3c5a58a2b0a5e 0x5c086856d04a2)))) (q (q (q (w 0x3fe0308027001e 0x365c55684c30bd5 0x18e415285b31b4a 0x15e42bb87530c86) (w 0x5c09080e509a6 0xf9c41188250f72 0x3c4c880ff004e 0x21ec11040e580c2)) (q (w 0x290c1a489071102 0x39400780030c4a 0x184013899107ce 0x172c5b6400f81fe) (w 0x9441ae86cf1476 0x9c00b80ff001e 0x9c4c880d700c2 0x1b846b68904801f))) (q (q (w 0x1d0446a855b192a 0x1860078bbe802f 0x39642d81fb0d55 0xe640f08db514e1) (w 0x48a072c47301ca 0x4e41a388d50a4a 0x20443ca8741034a 0x20043da880d056a)) (q (w 0x2e8c30540ff8006 0x13c427d410d8976 0x20ac0b9879714ce 0x175c40f8b630ea6) (w 0x1c5439686250cb6 0x3fc195810d01ce 0x1ea2086c00f004e 0x3da089c88d034a)))))) (q (q (q (q (q (w 0x1d8a07bc7150e5a 0x3dc086412196c6 0x382c70c40f7804e 0x10ec0b1839f07f6) (w 0x125402380890962 0x25dc4b48c8f0b7e 0x2b9c3b78ce30eea 0x207c21783990ea6)) (q (w 0x3c3dc8825103a 0x1cb431286a502fa 0x4360bf86d50e2a 0x13341f28a0f0ef1) (w 0x1be0cf806f0a7e 0x3c41a876f1b05 0x39c52f8c8e8247 0x7342ac83090263))) (q (q (w 0x48c1cc88d70a8a 0x235403781130a4a 0x3fc312865b0e82 0x48e28487568227) (w 0x10bc3b18c9111ad 0x4c400781230732 0x1d8c29285450ab2 0xe643a088d5085e)) (q (w 0x434089800f0246 0x9c07f80f702fa 0x1bc3b78a8a821b 0x44e414884702fa) (w 0x196c08688611b7a 0x3c01380f70c4a 0xc143318308821b 0x1b540be83c301ce)))) (q (q (q (w 0x1de2091c00f02fe 0xf942bf8a0f08ce 0x382c0d8413186fe 0x196c09884d519a2) (w 0x3fc19581318c4a 0x43401380f702fa 0x5241a481b0826b 0x3fc091813506da)) (q (w 0x3de086802701ee 0xb1c044807f045d 0x227c432882d0052 0x91400787410e06) (w 0xa607b8003102a 0xc243b280e716c5 0x235c13b81cd00de 0xa40be8d8115ce))) (q (q (w 0x227c432882d114a 0x189432d8003102a 0x3c07b817f0daa 0x13544794029804e) (w 0xa462f82310362 0x2054427882d10ca 0x9c007800301ee 0x692037c4130053)) (q (w 0x202c0b087950f32 0x203440a82b5100e 0x1bc00780031002 0xa400780d281ef) (w 0x109c08c40ff80de 0x20ac26a83db1b2e 0x209440e881f1046 0x5fc36e800f0f72))))) (q (q (q (q (w 0x13542d581b0821b 0x46600788351656 0x29fc0df80e7022d 0x3dc03780290262) (w 0x212a08bc6250cb6 0x45c26a88410d6e 0x17dc08681190eee 0x3fc0be874111aa)) (q (w 0xa4037802701ee 0x14243ae86b681ff 0x3fc5ee8141068a 0xa401385f7001e) (w 0x8c426a811681ff 0x20b443280d302fa 0x3c01380ff109e 0x1be07b806f0052))) (q (q (w 0x9c2fb86b71139 0x227c41487d11112 0x17a014c02900de 0x13544ea8bc10bda) (w 0x1be00780270052 0x291419881f70b55 0x159c00e805f0512 0x1d044bf892500de)) (q (w 0x20d2037c029001e 0x1ef4420884f03ee 0xa6014800f00de 0x25dc50a82930551) (w 0x69409c8347138a 0x203440a82b50f2a 0x1be00188010f6a 0x182069c0290492)))) (q (q (q (w 0x1a745bb80310692 0xa4013806f0e2a 0x104c26a80d28063 0xa42448c5f1796) (w 0xc6018802700de 0x74198831b0969 0x24944bf828900be 0x17e00780310e82)) (q (w 0x380c2b384d51c59 0x9c02f800f0c4a 0x22c05340318062 0x684489405f95b6) (w 0xdc4516812880c3 0x201440e884f06ee 0xa600180290062 0xc608381b90611))) (q (q (w 0x1be01480d7004d 0x6242278913004d 0x19fa014c06f0052 0x8d40ff82db153e) (w 0x50c37a8a150cb6 0x1e5409c83470c4a 0x20043da880d100e 0xa42d3800f0006)) (q (w 0x1cd4703830880df 0x313441440a7839a 0x25d2069c00f103e 0x34c0d88bc9189a) (w 0x1d0437a88d5014e 0x1564705817d001e 0x1c2403784670aaa 0x1dbc68f406f804e))))))) (q (q (q (q (q (q (w 0x1c240078d7b0ea6 0x1d5c3b780a0814f 0x286384800f1792 0x2e9c4f0876f0b79) (w 0xa1c05380a10116 0x382c31286f50cb6 0x1592037c06f0e12 0x12ec014800f162a)) (q (w 0x23643b940a1804e 0xc40082b50f2a 0x207c1608860814f 0x34e0be8029001e) (w 0x1d8a03cc8eb00f1 0x1d1c3b0875d04be 0x7f207bc6250cb6 0xe6437e8525085a))) (q (q (w 0x1e141be87810f0e 0x231c5b1814501de 0x169c03c80f700fe 0x1c04312865b0052) (w 0x1d0446a877712de 0x158c25040ef82fa 0xa8408985b70732 0x34c3a088d501de)) (q (w 0x5f4312865b014e 0x1532077c5f70052 0x145207bc17d001e 0x1542da40ff8922) (w 0x3fc22682a100ab 0x3dc02b807700fe 0x17dc00780d301de 0x196c053817f0daa)))) (q (q (q (w 0x34e014817d0c4a 0x3be0078b2b06d5 0x338c03c84d514fd 0x365a03cc06f004e) (w 0x1fc0d880ff09aa 0x3bc03c80570692 0x196c05380d30826 0x1bc013800f0c4a)) (q (w 0xd4202bc0a102fa 0x17c56d85ed09aa 0x17e0bf863b0116 0x360c26984d50ead) (w 0x11d402f87c110ba 0x9c007817f0c76 0x28403cc17d00bf 0x11aa02bc06f00ae))) (q (q (w 0xc17d406f8a5e 0xa42b6806f0052 0xa40cb8a668007 0xc03c802700ae) (w 0xa402b856d08ce 0xd743674003804e 0x9c01482510cae 0x12ec266817d00be)) (q (w 0x15c0138003011e 0xe01380d70052 0x15e0bf86d50279 0x34e43aa80610ef1) (w 0x18940be865b118e 0xdfc01383e50ba2 0xc41a881d06ea 0x329c013400f801e))))) (q (q (q (q (w 0xe0018029001e 0x1e7c451400f8646 0x18440014027915a 0x17e16180028053) (w 0xa030c2c90005 0xcec001406f86b2 0x23e0ac800280f3 0xa050c1570005)) (q (w 0x54400140a782aa 0x3be19e800281a7 0xa07bc14d0005 0x3c11140ff867e) (w 0x43600782bc820f 0xa089c13f0005 0x8940014117866e 0x48e11480028233))) (q (q (w 0xa098c3390005 0xcd400141358596 0x4f61ad80028273 0xa09fc00f1235) (w 0xa9c001414192f6 0x51621280028287 0xa0a4cb9f0005 0x2f5c001414d97da)) (q (w 0x5560078b0082a3 0xa0abc7b10005 0x13d40014159950e 0x58e228800282c3) (w 0x32320b5c00f1635 0x32c40014179801e 0x606473800282fb 0xa0c6c4710005)))) (q (q (q (w 0xafc001419188fe 0x68e3f38002832f 0xa0d2c4930005 0x12dc00141af8966) (w 0x72e25f80028363 0xa035c06b0005 0x139400141d989ba 0x7860f8800283bb)) (q (w 0xa0f8c00f0a05 0xb34001402f805e 0x1d603a800283e7 0xa065c0cb0005) (w 0x834001418b8316 0x316062800283f3 0xa0fdc50b0005 0x36cc00141ff8536))) (q (q (w 0xe0f38002841b 0xf020f3c00f0475 0xfd4004400f801e 0x2dc5f785c8841f) (w 0x22a2109c0f3016a 0xa740f142178a1e 0x8661a7802e83c7 0x1aa110ccad00d5)) (q (w 0x324c2e142238cc6 0x325c451422597de 0x9f41898a4c844f 0x2d1c38e89e48453) (w 0x1c35c81ef006a 0x8be1208342806b 0x2042070c0e105cd 0x195445442318f3e)))))) (q (q (q (q (q (w 0x219210bc21710d2 0x8d644f88831bbe 0x8ee42d886b1105 0x1bdc0fe423f887e) (w 0x1fb20fec4590702 0x12bc2db42499ada 0x108c59f80e88497 0x96e1f786fc84a3)) (q (w 0x10cc01a827d02c1 0x6f2002c1f3000a 0x1faa01ac0d301ee 0x48c47280ff1866) (w 0x644004859f02c2 0x260168221074e 0x9ea0f9c3a70321 0xa841d380f100b6))) (q (q (w 0x1cbc4ab803c81e3 0x264110827f0a56 0x9de139806a84bf 0x7ea13cc52504a1) (w 0x79a001c1190006 0x8b61ed8525045a 0x2a74680428d86d2 0xa460bf863b030a)) (q (w 0x2eac28c849f0841 0x21fc3cf88808527 0x8c418980268537 0xa7e02282110332) (w 0x7ea152c0771539 0x3394239429f853e 0xc4c35042a785ea 0xecc17a8199004e)))) (q (q (q (w 0x1b7414f809b0846 0x26e108802902fe 0x26c190826f0be9 0xa7e25c87948137) (w 0x16dc625820903dd 0xbc406d85e88413 0x42406c834100c2 0x9f44f186f50cf2)) (q (w 0x36e09181190502 0x8d214dc29b1105 0x8440cc801f0b2a 0xa7a11ac7410e06) (w 0x5fc31d81850522 0x1c2445e86988523 0xa0402a429f93c6 0xa404d8235053e))) (q (q (w 0x8d64d8847c80ab 0x7345298281053d 0x3fc15686a301c2 0x32c0cc822f0682) (w 0x1cfc38b874111aa 0x16bc59440e180aa 0x15f45158b4b0a32 0x1e541e38a9c845f)) (q (w 0x8bc189880b056a 0x38412582a104fa 0x15601480550196 0xad43ca835706cd) (w 0x332c09d86a681c3 0xbd44b481831676 0x201a117c17f0c76 0xad44098795140a))))) (q (q (q (q (w 0x154089424b9016 0x204c118881480ab 0x33606687228463 0x5cc6d6815b18a1) (w 0x3bc02a415b897a 0x204c120881484fb 0x8d41fb42419032 0x154099860d046b)) (q (w 0xc4c22a427d84fa 0xbd407384b902b6 0x1acc12589770306 0x1b7431d80550266) (w 0x156014827d02fe 0x56e105820714a5 0x38202ac0550225 0x1cac12540e182be))) (q (q (w 0xbd40bf86dd0c76 0xe9c2a483ba82bf 0x44c02a809b046a 0xa44dd80568137) (w 0x5a4291818901fa 0x1d7a02ac09b00aa 0x2ba04dc18902ee 0x15408940a7814e)) (q (w 0x2be03b822e80ab 0x1dc1e38d2304e9 0x5de312868b12d2 0x5fc36e824b0972) (w 0x3f403b838c840f 0xa6c118843f045e 0x145c17a817f0daa 0x82e02a80290422)))) (q (q (q (w 0x12ec2fd80e708f1 0x8d403b822f12d2 0x82e01480550416 0xe1c30583cd0be5) (w 0x227213ac4bb0aca 0xa6c1248d0d072a 0xc3c0bc836684fb 0x84413d8281061a)) (q (w 0x3f4023807704fa 0x24ec125815f045e 0x1894352817f0daa 0x82c13a874f05ea) (w 0xa44b789a100aa 0x3641498e0482f3 0x9bc33c81fb0262 0x118c061812c8263))) (q (q (w 0x1dc70384a308ee 0x287a096c131046a 0x47409684e918d6 0xd3c2b8809d007e) (w 0x12ec2fd8a6713fa 0x25c0f081ff0052 0xfe0bc80550cae 0x30841de899707e1)) (q (w 0x1cf204bcb150a32 0x12a417a822f11ee 0x78401480970b72 0xfe01f817900aa) (w 0x15643438ae50241 0x27430582a10e62 0x5fc31d8b15023a 0x25bc49d874111aa)))))))) (q (q (q (q (q (q (q (w 0x57c0bd80570952 0x5e42c282f5045e 0x44c01f80550052 0x62461d8dee807f) (w 0x486601803e823b 0x339402b816f155d 0x47425484cd08ca 0x148c0c480550242)) (q (w 0xfe089803f0712 0x33246b983af1999 0x37a202acd7f19d6 0x15e63c8c7b07b6) (w 0x50c656820d0605 0x4f437a82810872 0x47610c834100de 0x864090c19703f5))) (q (q (w 0x39c0ab412d807e 0x167c03b8273030a 0xa409181fb025a 0xfc10c817f0c76) (w 0x1e146ab8786825b 0xc7c031877d0efe 0x4b406280ff055a 0x1c5c014811d0e12)) (q (w 0x47601f81130e7e 0x2a7403b81970b3d 0x84409181fb0536 0x47411c80290432) (w 0x18a096c03f0226 0xe42098c31f18e6 0xbfc107806507d2 0x83427381430132)))) (q (q (q (w 0x864098805f026a 0x9ea032c0c5007e 0x1bd41408305077e 0x5fc31d80ff0682) (w 0xc740b58a3482af 0xf5c17089651c22 0x83c21086f50466 0x10c0a180990502)) (q (w 0x1d3c0ab805f041a 0x47409680c500ca 0x44c10c873f0e2e 0x167a021c029007e) (w 0x48c0fd827703a6 0x19601f81130432 0x6ba08ec5170225 0x167c03b818501ce))) (q (q (w 0x4740bf863b0432 0x4b601f80430052 0x3fc096836f0285 0x47400480650442) (w 0x2601f80430052 0x2409a866309cd 0xfc089804300ca 0x194c03640098052)) (q (w 0xfc01480090792 0x4bc13983208013 0xfc10c8123041a 0x167c21a855c8087) (w 0xfc10c81230086 0x15a418540439bb2 0x28ac190851904e2 0x15f42db863f02c2))))) (q (q (q (q (w 0xa46ec8043091a 0x2e4c2cf4043807e 0x48c0fd82770cf2 0xfc11082190232) (w 0x2741068be080cb 0x12ec2fd825f13fa 0xf9c03280f10432 0x1aa032c03f0226)) (q (w 0x25c2648aad04e2 0xfc1f382190b3e 0x2645dc83ea80db 0x24021806500da) (w 0x43c0d74009807e 0xfc0918121007e 0x10ac0ed84ec8087 0x5d407d84e302ba))) (q (q (w 0x1b54291827d087e 0x1c0c493817f0dba 0x1d3c14d82490e82 0x1d62032c73f0e2e) (w 0x1114032406d8756 0x18ec124829b0a46 0x1960bf86dd0daa 0x394439822d10e1)) (q (w 0x2c450881af01ce 0x1d0438186d50d86 0x44c0bf863b06d2 0x6e40d64097807e) (w 0x32b402a8097013b 0xa6c09181190606 0x1943a087030492 0xa410880430226)))) (q (q (q (w 0x19601f80090396 0x58410681e300d9 0x1c5c2178065055a 0x10c08982490e7e) (w 0x2410881190246 0x10e014803f0396 0x18c018810b0d81 0x32c0988135063e)) (q (w 0xa9411c40318226 0x32b414081b104f6 0x1961a083030dea 0x4f402a8cad0605) (w 0x1940c7823900de 0x44c3a0870301fe 0xa7414c816080ab 0x294c0dc820c80cb))) (q (q (w 0x10bc036806503ba 0x8ec02a82ad0e32 0x1cfc46a87170062 0xa402181130e82) (w 0xc601f81cb0012 0x148c439828d10e1 0x1b54381827d0536 0x39c014863b0d86)) (q (w 0xc14124817f0e82 0x58405881131726 0x84408c80030cf2 0x1852001c03f0442) (w 0x3fc1818bff05da 0xc08982230226 0xe004803f0062 0x464656826d1895)))))) (q (q (q (q (q (w 0x22040ed88728063 0x164c00f87d5113a 0x140c587190b6a 0x13bc10685370412) (w 0xc418182ad00be 0x84408c81230052 0xc089873f0e2e 0x3092002c009007e)) (q (w 0x261a086f50502 0xe1c3e684f11b61 0x16d414585930e22 0x2407f805f09de) (w 0x26c00280cb091a 0x1601f80030226 0x16c035826d0b69 0x26c0ab4009807e))) (q (q (w 0xc0028009007e 0x119428282de803f 0x9ec0dd80530b42 0x58409c81b91a6a) (w 0x17c09a81d909de 0x141108009003e 0x25da001c03f0006 0x5fc31d81830036)) (q (w 0x260778002800b 0x6e18581c90289 0x7e0018133060d 0x27400d4031807e) (w 0x63c11c80f701a6 0x5fc31d80030062 0x2394106401b807e 0xfc00d80030432)))) (q (q (q (w 0x60c03b827e8087 0x14e0dc817f0c76 0x1cc402b879910e5 0x34c11c86c10476) (w 0x39c029820d011e 0x1b74004813312ee 0x4d43a088d502fe 0xfc00d80430006)) (q (w 0x8fc4d9815c80a7 0x14c1c48523014e 0x1c5c00d82ad0086 0xc3a0873f11aa) (w 0x26c00f401b8226 0x10c200fc03f0036 0x7c02f813509de 0xc01f80090036))) (q (q (w 0x2406b80308013 0x37f2001c00300f2 0x8e41ab82411492 0x5fc31d824f0013) (w 0x14bc001868905ea 0x63c04a401b8052 0xa4329816c803f 0xfe089801b0063)) (q (w 0x14bc00184eb03f5 0x92c18982168087 0x1b7410880450052 0xfc3a0870302fe) (w 0x9ea01fc1130086 0x1bd418982810316 0x4f4037872e8087 0x14c0c7823880a7))))) (q (q (q (q (w 0x81412085830086 0x3fc0c081130682 0x592021c003007e 0xa5448c4055824e) (w 0xa9a032c80b0ea2 0xe4c0bf86d50e36 0x1314028838708be 0x6cc16a81430132)) (q (w 0x1e629780030d12 0x1a2417a80fd14b9 0x1943ca40958a5e 0x7cc0228095056a) (w 0x73403c80610026 0x31401482050b06 0x10c15680030996 0x4aa022c52f007e))) (q (q (w 0x278c07381a1097a 0x77414080e105fa 0x81c073814e80cb 0x19426281770f16) (w 0xab40d982d505d2 0x73427586250d16 0x19629780030b06 0x33c06385af0945)) (q (w 0x126c15a406580ca 0x73403282f50012 0x10c15680030b06 0x18ec01f80290a5e) (w 0x114312868b02fe 0x9fc14e8d2c8013 0x7040f2841105aa 0x10c00180450012)))) (q (q (q (w 0x73424d4009807e 0x14bc312868b0b06 0x148c02182ad0006 0x152022c00902d2) (w 0xb5414e80c1018e 0x1140e0841102b6 0x10c00180090312 0x108a004c113007e)) (q (w 0xfe1d88b9904e6 0x1342021c61703dd 0x17a412985191326 0x10841f8838b0806) (w 0xd3401f85b504de 0x48c014805b022e 0x14bc08c86490cf2 0x7ec03080030012))) (q (q (w 0xc3248679090a 0x201a022c1190012 0x36c2da40558d36 0x14bc1db81fb00b6) (w 0x1e62032c0030012 0x202c3ca80798276 0x1eba04ac813100e 0x22a4434888700f2)) (q (w 0x25e189809480f3 0x19417a864b049e 0x2404d80450052 0x1e546498166808b) (w 0x19601483131016 0x1e204cc5130005 0x26412780950626 0x2600480290a5e))))))) (q (q (q (q (q (q (w 0xbd4062824f00c9 0x266189805480f3 0x2417a80790c96 0x2608980450052) (w 0xc4404a404581de 0x3dc06981b280f3 0x30c411c409d8006 0xedc13d8281013a)) (q (w 0x1acc0c182f500ee 0x11400481330006 0x1b7431d80290a5e 0x101a00dc01b02fe) (w 0x194062409d813e 0x6945b2806585ea 0x11400184cb0862 0xd403240a78012))) (q (q (w 0x29c31f82290da2 0x6c00484cb018a 0x1962978003008a 0x2741db8e2105e9) (w 0x284047818d0542 0x11400d80090266 0x29e032852f0006 0x10c40c580f7012d)) (q (w 0x194022800904f6 0x1e643d74097814e 0xc4c454888710d2 0x2640c540c1812a) (w 0x7ac1db827f05ea 0x30407b80d3013a 0x19405380970542 0x4cc001801b0a5e)))) (q (q (q (w 0xc400dc0450012 0x68c4c487068063 0x4cc07b80d3027e 0x28404783a4808b) (w 0x1a5407e85cd17e6 0x148c09980450472 0x14bc275817f0dba 0x5a400480030062)) (q (w 0x44c00d809b0036 0x12040f481c48013 0x6e00180090302 0xe2c20184d10a31) (w 0x16d4137842107e2 0xee4081802900b6 0xc2401981bd025e 0x4a4585867902c2))) (q (q (w 0x464091852f1476 0xc004801b03da 0xc40ec84da8063 0xc004801b03da) (w 0x34cc5c640098226 0xbd400dc60b0952 0xfc02184230726 0x14bc00180090052)) (q (w 0x3442f7845c8063 0x364019c06105e2 0x1dc4b480e719ca 0x45c014803f0062) (w 0xc29784ab0cf2 0xbc2018c0090232 0x129425386010186 0x1794713403f80c2))))) (q (q (q (q (w 0x25467286070daa 0x37406c82ef02fe 0x19e42a8803f0066 0xa408c852f0956) (w 0xce0018009022e 0xbbc589849701a1 0xcc2a786050c16 0x14bc255867900c2)) (q (w 0xce08c80030012 0xfe039819d00e9 0x6dc0da828f0de9 0x2241bc82d30dfa) (w 0xc3c01f8c0f0e62 0x1c5c0d480470e9e 0x25dc4b486dd0e16 0x1c5439f8055072e))) (q (q (w 0x17cc17a811502fe 0x15442b9860105be 0x2c416c85f70a82 0x39c01881170052) (w 0x12ac33c85ef017e 0x2408c80030a5e 0x153c504860a807f 0xcc05f82f1007e)) (q (w 0x12ac33c811700c2 0x2408c80030a5e 0x135400440338062 0xbbc051803f8522) (w 0x14bc25586790c0e 0xc00480290232 0x42401f404380ee 0x1dc01481230086)))) (q (q (q (w 0x7bc1dc809f154e 0x48c01880330aa6 0x2429784ab03f6 0x1f4c21040318006) (w 0x5fc36a8b8d0952 0x155c1c981230052 0x24f417a852f04da 0xce001803104de)) (q (w 0x18a01fc1730555 0x27f426280790342 0xcc1dc8029007e 0x12ac33c803104da) (w 0x46400180090a5e 0x220c2ca85ac8063 0x3f42df843f1102 0xe4c38a870b00aa))) (q (q (w 0xa417a82810ab2 0xedc27985530aae 0x14bc00181eb0a1a 0xfe1e480088067) (w 0x8f42e68395003d 0x186c0fc802909aa 0xcc0fd80310a46 0x2429784ab0cf2)) (q (w 0x7e07781190006 0xc62d186df0221 0xce001880f0011 0x108c1c9854f0035) (w 0x2bc13d401b84fe 0xbd4057801a8087 0x7c00180090066 0x30dc0d8401b8052)))))) (q (q (q (q (q (w 0x22019c1510682 0x126c02a4047943e 0x734312868b00ab 0x1d9c02382f50772) (w 0x4f407f814d055a 0x14bc10280330026 0x6c014801f0006 0x1e2c66f89688067)) (q (w 0x12ec1af83f300ee 0x346c5a340478012 0x34009824d14a6 0xc2978205008e) (w 0x287a009c0090976 0x4c07f814d0ece 0xcc014801f0012 0x3fc12680428027))) (q (q (w 0xa400983b90e5e 0xc29782050036 0xab402a4033803e 0xee40e680330087) (w 0x1894009868b05ea 0x6c01480030a5e 0xce53280088027 0xbd41dc81cd00a9)) (q (w 0xbac312868b0066 0xc03780ff055a 0x7c00981810052 0x2cec17a40338036) (w 0xa0413d80770976 0xd0417686070dea 0x11e0bf863b012a 0x34741dc8ce51a45)))) (q (q (q (w 0xab417586070976 0x1894345804701fe 0x4c0198181012a 0xc00480290036) (w 0x2d940184013803e 0x1b7439586a08037 0x6c17a817f0c76 0x4cc001852f0052)) (q (w 0x2f6449f401b8026 0x6b438383a507b6 0x3dc069813f0346 0x87a018c1330006) (w 0xc3432c85950e96 0x5c437a87fb12ca 0x1dc13d81910502 0x5fc31d82330306))) (q (q (w 0x1c5438586250d4a 0x8140188587012a 0xc2fb85410a5e 0x4c014801b0266) (w 0x24d2018c009003e 0x3b450f8063019a 0xbd4099897701ce 0x2540bf863b0e56)) (q (w 0xa401880350266 0x4e00480130036 0x7ac13f81811765 0x14c02180fe8037) (w 0x148c312868b039a 0x17341ca823c8063 0x5fc36e80310e62 0x814014803f0772))))) (q (q (q (q (w 0x4c29183890a5e 0xc004801f0036 0x1cc402b85cc8063 0xfc0bf86dd008a) (w 0xe2401881330052 0x7c00d80130a46 0xea009c1130006 0x44c2b681590072)) (q (w 0x4e00180090026 0x2400981ed00d5 0x71c3b440038006 0xc4c11840099146) (w 0x844009c199004e 0x25a400781828037 0x414101858c801f 0x2c40cc80130b2a))) (q (q (w 0xcc424e8151010e 0xa2400e834105c2 0x189438589250a02 0x6c00187150e82) (w 0x2b4004401b9b6e 0x24b460380770d3e 0x228a004c1890006 0xa24004801f8626)) (q (w 0x1c5438580030b2a 0x144400b88688013 0x8e40cc8009003e 0x148c0b48db7031e) (w 0x41a004c0030036 0x1ec44e40178cda 0x84405881508037 0x6c0ea88e9080a)))) (q (q (q (w 0x12741a0830d010e 0x291400e830f0662 0x1c5438586250512 0x30fa013c741124a) (w 0x98c46b80770a36 0x8c440984b51442 0x1ed4406881117de 0x17dc4b78701004e)) (q (w 0x2294049811e804f 0x23541868031848a 0x227c4668741124a 0x9c3ec8891102a) (w 0x9e00485f70006 0x7543db84d50f4d 0x41411e40338006 0x9a418782b9010e))) (q (q (w 0xcc1868dfb05fa 0xa240c781950662 0x5a4291800301fa 0x1d0449287150e16) (w 0x9c30d873f0c6e 0x14cc08240098012 0x84c07c82850896 0x18ec4b4892d001e)) (q (w 0x1cfc186871702fe 0x97406a4027834e 0x23243b0403384c6 0x18ec290800e806b) (w 0x3e3a0892502fe 0x54a01cc08b1add 0x359201dc74111aa 0x3e4100821b06f2))))))))) (q (q (q (q (q (q (q (q (w 0x25a449683150426 0x7542a3873f0e2e 0x21a201fc74111aa 0xe4c03b808b0846) (w 0x89c45489c1007e 0x23542d383130fc2 0xc00f80438e82 0x16640258628803f)) (q (w 0xc543f28ded0c5a 0x18741ff8aca808b 0x2f40f882dd13fe 0x75c01188d6808f) (w 0x25a40c18631008e 0x1714396817f0c76 0x23542b0873f0e2e 0x11e38a87210e82))) (q (q (w 0x11c03b8321187d 0x2fbc40c8c931026 0x1ed44068811044a 0xc39f8717003e) (w 0x80c69f404b8012 0xd2029c1d50a8e 0x149401f403580fa 0x1d044928521001e)) (q (w 0x1dc0ea803a801f 0x414022403b8006 0xbf405c82db07fa 0x235c1e281fd12ee) (w 0x21743e085251aea 0x22c041803b10c6 0x169c0ea800f010e 0x18dc3a088d50bee)))) (q (q (q (w 0x181a01fc0030e7e 0x1e1426084a30e0a 0x2cec07380ed05ea 0xfc0bf863b12d2) (w 0x252406483f0808b 0x1c00683d5024a 0x95c67f81510152 0x16d41c58255160e)) (q (w 0x16cc210842301d2 0x1d846758bb90546 0x22c03e803510c2 0xc01f804500ee) (w 0x202a003c0090096 0xb7430f84d90052 0x7442f185c51386 0x1c54396880d0466))) (q (q (w 0x127201ac73f0e2e 0x1ed45268c0b0502 0xde42b54045901a 0x9a401183c50402) (w 0x11202ac8d70896 0x84c3188055006a 0x17dc2d389690306 0x5fc31d86250f6a)) (q (w 0x1cfc38b8741124a 0xd64098bef1022 0x11603b8279187d 0x1d0446a8813006a) (w 0xc02580071022 0xd9449640078012 0x63c0c98384806b 0x22c01d85d48097))))) (q (q (q (q (w 0x12c0018169006a 0x18ba003c0070012 0xf141c04009802e 0x7dc1c082b0802f) (w 0x14cc10d81a70abe 0x1d0446a8d75078a 0x36dc01ac1d511ae 0x22009c1990026)) (q (w 0xcc411b80350106 0x741878dfb004e 0x1c543858289148a 0x260ea8741124a) (w 0x243ec88910061 0xb640ea80130bee 0x4e3a088d5124a 0xa2452283130035))) (q (q (w 0x1c2c00987d1113e 0x23c446b40138e2a 0x8c4510803307ae 0x204c25a8077187e) (w 0x2034408881517de 0x189438180130f6a 0x4e00380030e82 0x6e3a0892504cd)) (q (w 0x162013c03d05e9 0x73c309403181e6 0x9a44b482150436 0xce3a089250036) (w 0x10640398ae7004d 0xd543c281b701be 0xc4418787a70682 0x108c1c988bd0dea)))) (q (q (q (w 0x22c03e88610ec2 0xb64001803300ee 0x22243e8817f0daa 0x1e9c0cd8646804f) (w 0xbd43c281370982 0x60c07380ed08b2 0x5fc31d89691676 0xc420c40338fa2)) (q (w 0x24743b0803304c2 0x7c01384d3147a 0x18dc009800705b2 0x22243e880030e7e) (w 0x8dc1b34027913a 0x1bf40298525020e 0x21c12183790cde 0x17dc0ea85a70062))) (q (q (w 0x10f44968049034e 0x1d0446a87150d3a 0xc013873f0c6e 0x1e42019c013003e) (w 0x20c1428283175a 0xb64018800f010e 0x18dc3a088d50b4e 0xcc14081d50e7e)) (q (w 0x4c003801f0bee 0x742007c003004e 0x25a410d82150426 0x1d04492801b04d2) (w 0x11200dc73f0e2e 0x7e409874111aa 0x17dc02a828303a1 0x20343da85a705b2)))))) (q (q (q (q (q (w 0x8946498046804f 0x84c31880271032 0x7c4b481830036 0x24940bf863b05b2) (w 0x1ed439f87170e82 0x204c5f78811101a 0x1c0018013001e 0x1dc12985d4800f)) (q (w 0x12c193892d1a1a 0x1b54291818901fa 0x5a4014800302fe 0x1e0038365000e) (w 0x1d2c3ae808d0ed1 0xbe4202400f80fa 0xa24009c30f061a 0x1f44444889f19ea))) (q (q (w 0x270400b85468037 0x1d0446a87d9048a 0x9943c2401783aa 0x1a74430801b0ec2) (w 0x19c3a089250e2a 0x18ec0018cd9000a 0x4cc4bb80ed02fe 0x1401f8042800b)) (q (w 0x1c5c09989770426 0x6e00380030e7e 0x6c00b830d0011 0x60c1098083000a) (w 0x1c099806712ee 0x1cfc38b817f0c76 0x98c2c040058006 0x1bc440a82311442)))) (q (q (q (w 0x2fbc4b787010e7e 0x94403b88131022 0x19c0c1880700ee 0x1bc40028bef1022) (w 0x4cc312873f0cb6 0x2912002c003000e 0x217443286730026 0x1cac07982f5127a)) (q (w 0x22c043807712ee 0x189433d801d0cb6 0x1bec0da81b6800f 0x4e27080028013) (w 0xbd200bc2f904d1 0x34bc5e3401b84b2 0x1abc20c844315ce 0x1c2c00e83310012))) (q (q (w 0xc3c18686d50cf6 0x29140bf86250e2a 0x2618980870512 0x35bc2fc82891b0d) (w 0x1164186891c803f 0x12941c989e707be 0x224445287890982 0x39c29080170512)) (q (w 0x2cec17a86c301da 0x19ec4b4817f0c76 0x2192013c0030c4a 0x1484013885d096a) (w 0x9e00186250cf6 0x380c3e08d6d0031 0x142a080270116 0x7c00140198006))))) (q (q (q (q (w 0x41413540198032 0x226418682f9003f 0xa1407c80f31152 0x189433d8969002e) (w 0xc24783130006 0x6424780390a5e 0x5e001852f000a 0x6629780130035)) (q (w 0x26001840f0011 0x940388a470d95 0x102c21f859a8037 0x1c3400d8a471106) (w 0x1c17a817b0012 0xc00c852f0026 0x1e00280170a82 0x6843ad83a3001d))) (q (q (w 0x1f40148253136e 0x123c4b48077010e 0x138417a80fd000e 0xc00280170a5e) (w 0x1ed425a8002800f 0x92a004c815101a 0x5fc36e856f0bfa 0x140018c3f0012)) (q (w 0x1e52004c0070b72 0x189435282b5187a 0x4e0038003102a 0x15bc28c86bb0d41) (w 0xbd4009817f0dba 0x1c2dc80090056 0x141c5884005800a 0x18ca003c08b0c4a)))) (q (q (q (w 0x3ec45688830632 0x1c58884f703ee 0x26312867b003a 0x1c2c144833103ed) (w 0x2f0427f40138e2a 0xc03584d5039a 0x661448006802f 0x1c54522870b00f5)) (q (w 0x6e3e0867310c6 0x9632d8a571799 0x6c00180190009 0x6e2fb80030a82) (w 0x19ec00380170e61 0x5fc31282890dba 0x1400d802904ea 0x68c6cf40178006))) (q (q (w 0x17743fd87b314c6 0x1dec0a081a11a0e 0x29143ab831f0682 0x1f04434886309a6) (w 0xc002801910ba 0x35b46044019802e 0x74009886110d2 0x189438a867b0e16)) (q (w 0x4e00180170032 0x19c00bc4d51b11 0x1f644488003095a 0x12f46f8401990ca) (w 0x2200dc8ad0946 0x10dc00d88750052 0x2474340810d1366 0x1c5c07380b30632))))))) (q (q (q (q (q (q (w 0x1cfc123896900ce 0xc1798019115a 0x2643287d91122 0x190400cc0471385) (w 0x12b40338017115a 0x22940048245113e 0x22443ec8e0310ca 0xc00282f30026)) (q (w 0x13f402e87128013 0x14297856d0de6 0xa443f40138012 0x19a40ef801e8037) (w 0xe8200fc285123a 0x310c69f83c51c2a 0x1494043826111ae 0xc2c2f18ad8804f))) (q (q (w 0x18c402a81cd03a2 0x25a40c180e70166 0x14941418285004e 0x189433d817f0c76) (w 0x9e39f87170de2 0x197403586f90a59 0x1bd41aa835307fa 0xc639f86f10bee)) (q (w 0x17dc0c18631052d 0xce0bf863b0f82 0x13543d38c110035 0xc045889d0ec2) (w 0x1354115804e8037 0x21cc3b1839901f6 0x19c059817f0d86 0x189433d85211622)))) (q (q (q (w 0x1aa01ac0030116 0x14943188055039a 0x148400d8585006a 0x1c33d80b3050e) (w 0x17dc3128b1100ce 0x6e00185a70116 0x1dbc69f825b06d5 0xcc398808704c2)) (q (w 0xa14013879d090e 0x1bc43ab803109aa 0x134c292863b0dba 0x1f04431817f0e7e) (w 0x4c00d886110ba 0x169c00280030bee 0x19a401b40138012 0xa1451e891d05a6))) (q (q (w 0x16242e2401b8a42 0x8408689e704d6 0x247400f86810046 0x9e083826a8047) (w 0x6c33680010042 0x614180b3123a 0x21e454e81730f5d 0x4c32588870ed2)) (q (w 0x148444680008043 0x5fc36180228003 0x19ec290873f0e2e 0x46a011c08b0c4a) (w 0x1774000802306c2 0x2cc14380210632 0x19c003867b0e5a 0xbcc31287151622))))) (q (q (q (q (w 0xa4001808b0a82 0x2e44d94001800a 0x25a4043808d0176 0x1e39f871712ee) (w 0x8605a80b70b8d 0x91c018c0870119 0x67c3fd86928067 0xd62da88bb0b26)) (q (w 0x8401a82810065 0x1c5400387570e5a 0x21a42ee802909a6 0xc000885d0f82) (w 0x36c2000c0130012 0x111c1bd84690cbe 0x1ad4340810d1366 0xa0c1428a3d123a))) (q (q (w 0xc6433d8521093a 0x74433680268067 0x148424e8283123a 0x150c2ff40278cf6) (w 0x4344d985c50916 0x134340803304d6 0x1274013891d028e 0x19ec0bf863b0306)) (q (w 0x1cfc38b87150e42 0x1c01086250632 0x1a140aa85c4804f 0x75c0e882d30bc6) (w 0x1274318828300aa 0x226445488a3044e 0x22c290873f0e2e 0x19c05986250cf6)))) (q (q (q (w 0x8c24e40339622 0x22c2908889113a 0x19c05986250cf6 0x149400c40239622) (w 0x189433d8521004e 0x75c0f840198bba 0x223429b8c430c62 0x8c00c85330a62)) (q (w 0x2cc01985dd0632 0x22c58880670a42 0x1c5c37886250cf6 0x8401840238e7e) (w 0x21a43708019000e 0x8c430885d0f82 0xbcc00180130002 0x600485a7000a))) (q (q (w 0x14cc29a858d1121 0x12d400b8e2c8013 0x740bf863b0306 0x1c2c00486250cf6) (w 0xe8a009c0030e2a 0x13543b1401781ea 0x2914144807b12ca 0xc38a870b0bee)) (q (w 0x135456e87aa8033 0x1d9443a8883087e 0x1dc49e80290032 0x7400484d30026) (w 0x19ec0bf86dd0006 0x150438a870b0c4a 0x664e880248027 0x15b400c807701d1)))))) (q (q (q (q (q (w 0x431280030026 0x70430a4013800a 0xb4001806b03ea 0x302c0fa806a8033) (w 0x189400180250502 0x3a4224806a8047 0x4c00c802300ee 0x14000802d0006)) (q (w 0xf2c18c81b68027 0x220c141828501f6 0x12d412388ad10ea 0x25a40c180290e9e) (w 0x1cfc38b817f0c76 0xc312867b003a 0x1c010808c8033 0x8e04388790bba))) (q (q (w 0x5f4181890b09f1 0xc0d9820d0282 0x2a5461e8238804b 0x7c4036802500a2) (w 0xbcc52282e10682 0xea404380830d4a 0x1dc211839315ce 0x1f4011817f0daa)) (q (w 0x1cfc38b80290e9e 0x19ec00e8b5d0032 0xc29786890c4a 0x9404688ac804b) (w 0x8c211839315ce 0x1dc04380290e9e 0x19ec38b801d0032 0x5fc312873f0daa)))) (q (q (q (w 0x4001852f0d12 0x10200cc013000a 0x960cf8069015a 0x1d6c31080210745) (w 0x8e4012800f0ed2 0x1dc0438bd1187a 0x134c0cb86a5096a 0x1aa438a870b0012)) (q (w 0x19ec0148003003a 0xab435140278c4a 0x303c4bb80e7060a 0x1d943658091004a) (w 0x2426986a9004e 0x1c5c38a870b032e 0xa4001801d0e7e 0x58a004c6250cf6))) (q (q (w 0x2f44182846f037e 0x120a012c003041a 0x67c03480ad0156 0x36069800d0006) (w 0x21c00780170eb5 0x3c0068024801f 0x8c1a08c3d0472 0x1a9425a8a4500ee)) (q (w 0x243a7801d09a6 0x19ec014873f0e2e 0xfe2006c0030c4a 0x22b443a8883048a) (w 0x640148009001a 0x2b4400280010026 0x91a004c0050002 0x3ec04681830036))))) (q (q (q (q (w 0x5fc31d800701ea 0x3631283190cf6 0x3e01584a90295 0x1da41a580a50f7d) (w 0x1f84269893d083e 0x12a42ac8743001e 0xec40158187164e 0x1c54390852f0006)) (q (w 0x15bc3698aaa801f 0x10fc3b48add0f5e 0x1f8443c888709a6 0x1d3c0bf86dd0006) (w 0x393200bc73f0e2e 0x1df200cc1a90356 0x91c132801f01d6 0x21cc01187590042))) (q (q (w 0xc642ee800d000e 0x1d3c00b801909a6 0x19ec38b800f0052 0xbcc00186250e7e) (w 0x2400980050a82 0x38c42140038002 0x199c02f81390122 0x15a425e8133060a)) (q (w 0x103453681830a3a 0x27ac03b838b0812 0xc8435487111bb2 0x240cb80290386) (w 0x4c001817f0c76 0x1462003c0050002 0x376421a86c51456 0xc003802f0052)))) (q (q (q (w 0x4c00080050012 0xa408083268003 0x44c00085230312 0x2001c00b0003) (w 0x44000400586e2 0x2600a8000800f 0x2005c3730001 0x2104000400d8f7a)) (q (w 0xc0048080801f 0x8741c74011800e 0x140c080010252 0x3c29184b48027) (w 0xe544254015801a 0x20d42c78113002a 0xc014883d0d96 0x5600380090002))) (q (q (w 0x1d2450b846d08b5 0x10ac213839b0fbe 0xf6c5f98417028e 0x18ec22286c301fa) (w 0x340bf86dd0daa 0xe54294400f801e 0x2240f383790dd6 0x1c04222800f010a)) (q (w 0x25bc31d86d50dba 0x212c402883902fe 0x20f400a81290026 0x150436588350052) (w 0x14001800d0002 0x3600480070302 0xa441e83af0225 0x20d4425896f0e02)))))))) (q (q (w 0x400688470d96 0x1e00180070012 0x522006c44d19a5 0x20e4291896901ce) (w 0x2600080050012 0x20d403b807f0019 0x440018001000e 0x42c780088007)) (q (w 0x361ca8112800f 0x20f4000884b106a 0x1e00080070052 0xe00380030011) (w 0xc014800d1079 0x106c00088351096 0x50016 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u92 := (R u28 Z1394 28)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4034,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),(R u34 Z1924 34),Z3111⟩,⟨⟨Z310,(R Z4128 u117 117),Z310,Z310⟩,Z1182,(R u98 Z2160 98),Z3553⟩,⟨Z536,(R (R Z1388 u92 92) u95 95),Z2362,Z3803⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1731 98),Z2697,Z3932⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1046,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z356,Z4155,Z356,Z356⟩,Z1218,(R Z2218 u111 111),Z3616⟩,⟨Z604,(R u28 Z1418 28),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3858⟩,⟨(R u112 Z821 112),Z1768,Z2795,Z3951⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4089,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z2077,Z3375⟩,⟨(R u65 Z440 65),Z1260,Z2259,Z3684⟩,⟨(R u15 Z630 15),Z1500,Z2594,Z3884⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1800 34) 40),Z2932,Z3993⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1135,Z2114,Z3491⟩,⟨(R Z507 u66 66),(R u28 (R u18 Z1299 18) 28),(R Z2300 u61 61),Z3749⟩,⟨(R Z670 u79 79),(R u32 (R u28 Z1617 28) 32),Z2655,Z3912⟩,⟨Z948,Z1872,(R u62 Z2971 62),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R u15 Z318 15),Z4141,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1191 32),Z2172,Z3578⟩,⟨Z547,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2380 u126 126),Z3823⟩,⟨Z777,(R u98 Z1737 98),Z2719,Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,(R u40 Z2015 40),Z3318⟩,⟨⟨(R Z402 u104 104),(R Z4160 u117 117),(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1230 u96 96),Z2223,Z3632⟩,⟨Z613,Z1455,Z2512,Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),Z1778,Z2872,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4093 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z2088,Z3445⟩,⟨(R u65 Z447 65),Z1267,(R u112 Z2266 112),Z3703⟩,⟨(R u15 Z634 15),(R u62 (R u32 Z1504 32) 62),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2938 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨Z275,Z4112,Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3498⟩,⟨(R u15 Z513 15),(R u82 Z1322 82),Z2309,Z3773⟩,⟨Z715,(R u34 (R u1 Z1663 1) 34),Z2671,Z3916⟩,⟨Z952,Z1882,Z2989,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1023,(R u40 Z1965 40),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z330,Z4145,Z330,Z330⟩,(R u32 Z1199 32),(R Z2193 u59 59),Z3591⟩,⟨(R Z559 u79 79),(R u32 (R u28 Z1400 28) 32),(R u63 Z2399 63),Z3830⟩,⟨(R u15 Z782 15),(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1075 u117 117),(R u40 Z2027 40),Z3325⟩,⟨Z406,Z1239,Z2232,Z3639⟩,⟨(R Z617 u92 92),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4097,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z2096,Z3460⟩,⟨Z455,Z1282,Z2273,Z3718⟩,⟨Z652,(R u62 Z1510 62),(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨Z924,(R u98 Z1839 98),Z2948,Z4005⟩⟩,⟨⟨⟨Z282,Z4118,Z282,Z282⟩,Z1161,(R u34 Z2134 34),Z3524⟩,⟨Z522,(R Z1337 u92 92),Z2329,Z3787⟩,⟨Z721,(R u98 (R u65 Z1689 65) 98),Z2680,Z3922⟩,⟨Z963,(R Z1903 u117 117),(R Z3012 u126 126),Z4024⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1038,Z1997,(R u62 Z3197 62)⟩,⟨⟨Z342,Z4149,Z342,Z342⟩,Z1211,Z2200,Z3596⟩,⟨(R Z564 u79 79),(R u32 (R u28 Z1407 28) 32),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3840⟩,⟨(R u32 Z791 32),Z1763,(R u62 Z2762 62),Z3947⟩⟩,⟨⟨⟨Z172,Z4082,Z172,Z172⟩,(R u18 Z1082 18),Z2065,Z3335⟩,⟨(R u1 Z423 1),Z1251,(R u112 Z2254 112),Z3649⟩,⟨(R u15 Z621 15),(R u125 Z1491 125),(R u98 (R u82 Z2577 82) 98),Z3880⟩,⟨(R u82 Z901 82),Z1794,(R (R Z2911 u104 104) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1126,Z2106,Z3465⟩,⟨Z488,Z1288,Z2283,Z3735⟩,⟨Z664,Z1532,Z2647,Z3907⟩,⟨Z937,Z1854,(R Z2962 u123 123),Z4009⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4122,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1178 u119 119),(R u98 Z2151 98),Z3540⟩,⟨(R u15 Z529 15),(R u28 Z1349 28),(R Z2351 u48 48),Z3794⟩,⟨(R u15 Z729 15),(R u34 Z1719 34),Z2691,Z3927⟩,⟨Z970,(R u34 Z1911 34),Z3085,(R Z4029 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u28 (R u18 Z985 18) 28),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z314 15),Z4129,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1184 32),(R u98 Z2161 98),Z3559⟩,⟨Z541,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2364,Z3806⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1732 98),Z2699,Z3933⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1048,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u62 (R Z3202 u61 61) 62)⟩,⟨⟨Z384,Z4156,Z384,Z384⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z606,Z1447,Z2488,Z3859⟩,⟨(R (R Z824 u79 79) u96 96),Z1769,(R (R Z2801 u117 117) u126 126),Z3953⟩⟩,⟨⟨⟨Z194,Z4090,Z194,Z194⟩,(R u18 Z1095 18),Z2080,Z3385⟩,⟨(R u65 Z441 65),Z1262,(R u112 Z2261 112),Z3686⟩,⟨(R u15 Z631 15),(R u32 Z1501 32),Z2598,Z3885⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4109 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1141,Z2115,Z3493⟩,⟨(R Z509 u66 66),(R u28 (R u18 Z1303 18) 28),(R Z2302 u61 61),Z3756⟩,⟨Z671,(R u32 (R u28 Z1618 28) 32),Z2656,(R Z3913 u117 117)⟩,⟨Z949,Z1874,(R u62 Z2972 62),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1008 82),(R u98 Z1949 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1192,Z2174,Z3579⟩,⟨Z548,(R (R Z1393 u95 95) u123 123),(R u63 Z2394 63),Z3826⟩,⟨(R u15 Z778 15),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4060 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1071 u117 117),(R u40 Z2017 40),Z3319⟩,⟨⟨(R Z403 u104 104),Z4162,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1234 u96 96),Z2226,Z3633⟩,⟨(R Z614 u92 92),Z1464,Z2513,Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),Z1779,(R u40 Z2875 40),Z3957⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4094 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2091,Z3451⟩,⟨(R u65 Z449 65),Z1273,(R u112 Z2267 112),Z3704⟩,⟨Z643,Z1506,(R (R Z2620 u55 55) u59 59),Z3898⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R u125 Z2943 125),Z3998⟩⟩,⟨⟨⟨Z276,Z4114,Z276,Z276⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3505⟩,⟨(R u15 Z517 15),(R u82 Z1323 82),(R u125 Z2310 125),Z3774⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2673,Z3918⟩,⟨Z960,Z1893,Z2994,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4045 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,Z1969,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,(R u32 Z1200 32),(R Z2195 u59 59),Z3593⟩,⟨(R Z560 u79 79),(R u32 (R u28 Z1401 28) 32),(R u63 (R u15 Z2401 15) 63),Z3833⟩,⟨(R u32 (R u15 Z783 15) 32),Z1746,Z2753,Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u40 Z2030 40),Z3327⟩,⟨(R u1 Z417 1),Z1242,Z2233,Z3641⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3876⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,(R (R Z2907 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4098,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),Z2100,Z3462⟩,⟨Z460,Z1283,Z2276,Z3719⟩,⟨Z653,(R u62 (R u32 Z1513 32) 62),(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨Z934,(R u98 Z1840 98),(R u125 Z2955 125),Z4006⟩⟩,⟨⟨⟨Z288,(R Z4119 u117 117),Z288,Z288⟩,Z1167,(R u34 Z2137 34),Z3525⟩,⟨(R u15 Z524 15),Z1341,(R u62 Z2335 62),Z3789⟩,⟨Z722,(R u98 (R u65 Z1692 65) 98),Z2681,Z3923⟩,⟨Z964,Z1905,(R Z3016 u126 126),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z345,Z4150,Z345,Z345⟩,Z1212,Z2205,Z3613⟩,⟨Z565,(R u32 (R u28 Z1411 28) 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3848⟩,⟨Z814,Z1764,(R u62 Z2767 62),Z3948⟩⟩,⟨⟨⟨Z184,Z4083,Z184,Z184⟩,(R u18 Z1083 18),Z2067,Z3337⟩,⟨(R u1 Z424 1),Z1254,(R u112 Z2255 112),Z3651⟩,⟨(R u15 Z622 15),(R u125 Z1492 125),(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R u82 Z902 82),Z1795,Z2912,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,Z2109,Z3467⟩,⟨Z489,(R u28 (R u18 Z1290 18) 28),Z2294,Z3737⟩,⟨(R Z666 u79 79),Z1534,Z2652,Z3908⟩,⟨Z938,Z1866,Z2965,Z4010⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4125,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3543⟩,⟨(R u15 Z530 15),Z1355,(R u112 Z2356 112),Z3799⟩,⟨(R u15 Z735 15),(R u34 Z1723 34),Z2693,Z3928⟩,⟨(R u28 (R u18 Z972 18) 28),(R u40 (R u34 Z1916 34) 40),(R u28 Z3086 28),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R u98 Z1937 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u15 Z315 15),Z4130,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1187 32),(R u98 Z2163 98),Z3560⟩,⟨Z542,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u112 Z2368 112),Z3813⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1735 98),Z2706,Z3934⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1051,(R (R Z2010 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z387,(R Z4158 u117 117),Z387,Z387⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z609,Z1452,Z2499,Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,(R (R Z2804 u117 117) u126 126),Z3954⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4091,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1103 82),Z2083,Z3415⟩,⟨(R u65 Z443 65),Z1264,(R u112 Z2262 112),Z3690⟩,⟨(R u15 Z632 15),(R u32 Z1502 32),(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,(R (R Z1151 u31 31) u55 55),Z2116,Z3495⟩,⟨(R Z510 u66 66),(R u18 Z1308 18),Z2307,Z3763⟩,⟨Z694,(R u32 (R u28 Z1623 28) 32),Z2664,Z3914⟩,⟨Z950,Z1877,(R u62 Z2977 62),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z323,(R Z4143 u117 117),Z323,Z323⟩,(R u32 Z1196 32),Z2185,Z3582⟩,⟨Z554,(R u32 (R u28 Z1395 28) 32),(R u63 Z2396 63),Z3827⟩,⟨(R u15 Z779 15),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1072 u117 117),(R u40 Z2018 40),Z3321⟩,⟨⟨(R Z404 u104 104),Z4163,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1235,Z2227,Z3635⟩,⟨(R Z615 u92 92),(R (R Z1469 u31 31) u61 61),(R Z2537 u117 117),Z3873⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R (R Z2881 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4095,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2093,Z3452⟩,⟨(R u65 Z450 65),Z1274,(R u112 Z2268 112),Z3706⟩,⟨Z650,(R u62 Z1507 62),Z2623,Z3899⟩,⟨Z917,(R u98 Z1828 98),(R u125 Z2944 125),Z4002⟩⟩,⟨⟨⟨Z277,Z4116,Z277,Z277⟩,Z1156,(R u34 Z2128 34),Z3517⟩,⟨(R u15 Z518 15),(R u82 Z1332 82),(R u125 Z2319 125),Z3784⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),Z2678,Z3920⟩,⟨Z961,(R Z1899 u117 117),Z2995,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,Z1971,(R u62 Z3194 62)⟩,⟨⟨Z333,Z4147,Z333,Z333⟩,(R u32 Z1202 32),(R Z2196 u59 59),Z3594⟩,⟨(R Z561 u79 79),(R u28 Z1404 28),(R u63 (R u15 Z2402 15) 63),Z3835⟩,⟨(R u32 (R u15 Z785 15) 32),Z1751,(R u62 Z2755 62),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R (R u40 Z2032 40) u48 48),Z3328⟩,⟨(R u1 Z420 1),Z1247,(R u112 Z2250 112),Z3642⟩,⟨(R u15 Z619 15),(R u125 Z1480 125),(R u34 (R u18 Z2560 18) 34),Z3877⟩,⟨(R u18 Z890 18),Z1791,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4099,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),Z2102,Z3463⟩,⟨(R Z483 u2 2),Z1285,Z2277,Z3722⟩,⟨Z654,(R u62 (R u32 Z1515 32) 62),(R (R Z2645 u119 119) u123 123),Z3905⟩,⟨Z935,(R u98 Z1841 98),(R u125 Z2957 125),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4120,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1176 u95 95),(R u98 Z2145 98),Z3536⟩,⟨(R u15 Z525 15),(R u28 Z1343 28),(R u62 Z2337 62),Z3792⟩,⟨(R u15 Z725 15),(R u98 (R u65 Z1694 65) 98),Z2682,Z3924⟩,⟨Z966,(R u40 (R u34 Z1906 34) 40),(R Z3017 u126 126),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R (R Z2006 u104 104) u111 111),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z347 u79 79),(R Z4153 u117 117),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1214,Z2211,Z3614⟩,⟨(R u28 Z575 28),(R u32 (R u28 Z1412 28) 32),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3849⟩,⟨(R u112 Z816 112),Z1765,(R u62 Z2768 62),Z3949⟩⟩,⟨⟨⟨Z185,Z4084,Z185,Z185⟩,(R u18 Z1087 18),Z2070,Z3339⟩,⟨(R u1 Z426 1),Z1256,(R u112 Z2256 112),Z3665⟩,⟨Z625,(R u125 Z1493 125),(R u98 (R u82 Z2586 82) 98),Z3882⟩,⟨(R u82 Z903 82),Z1796,Z2920,Z3990⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1130,Z2111,Z3488⟩,⟨Z491,(R u18 Z1293 18),(R Z2297 u61 61),Z3739⟩,⟨(R Z667 u79 79),(R (R Z1548 u96 96) u126 126),Z2653,Z3910⟩,⟨Z940,Z1867,(R u62 Z2966 62),Z4011⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3545⟩,⟨(R u15 Z531 15),(R (R Z1367 u31 31) u59 59),(R u112 Z2357 112),Z3800⟩,⟨(R u15 Z739 15),(R u34 (R Z1729 u2 2) 34),Z2694,Z3929⟩,⟨(R u18 Z974 18),(R u40 (R u34 Z1917 34) 40),(R u28 Z3087 28),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1938 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u15 Z317 15),Z4131,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1190 32),Z2170,Z3575⟩,⟨Z546,(R (R Z1391 u92 92) u123 123),(R u112 Z2370 112),Z3814⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1736 98),Z2710,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1052,(R u40 Z2014 40),Z3317⟩,⟨⟨(R Z401 u104 104),(R Z4159 u117 117),(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1229 u96 96),(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨(R Z612 u92 92),Z1453,Z2511,Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),Z1777,Z2859,Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4092,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2086,Z3424⟩,⟨(R u65 Z446 65),Z1265,Z2265,Z3697⟩,⟨(R u15 Z633 15),(R u32 Z1503 32),(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2935 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4111,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1153 u31 31) u55 55),Z2117,Z3496⟩,⟨Z512,(R u82 Z1319 82),(R u125 Z2308 125),Z3765⟩,⟨Z695,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2665,Z3915⟩,⟨Z951,Z1880,(R u62 Z2978 62),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4043,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),Z1958,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z329,(R Z4144 u117 117),Z329,Z329⟩,(R u32 Z1197 32),(R Z2191 u59 59),Z3589⟩,⟨Z558,(R u32 (R u28 Z1399 28) 32),(R u63 (R u15 Z2398 15) 63),Z3829⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1074 u117 117),(R u40 Z2021 40),Z3323⟩,⟨⟨(R Z405 u104 104),Z4165,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1236,Z2231,Z3637⟩,⟨(R Z616 u92 92),(R (R Z1470 u31 31) u61 61),(R Z2539 u117 117),Z3874⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2898,Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4096,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z2094,Z3458⟩,⟨(R u65 Z452 65),Z1277,Z2269,Z3716⟩,⟨Z651,(R u62 Z1509 62),Z2630,Z3900⟩,⟨Z922,(R u98 Z1829 98),(R u125 Z2945 125),Z4004⟩⟩,⟨⟨⟨Z281,Z4117,Z281,Z281⟩,Z1158,(R u34 Z2132 34),Z3521⟩,⟨(R u15 Z519 15),(R u82 Z1334 82),(R Z2324 u111 111),Z3786⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),Z2679,Z3921⟩,⟨Z962,(R Z1901 u117 117),Z3007,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4047,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1032,(R Z1984 u55 55),(R u62 Z3195 62)⟩,⟨⟨Z336,Z4148,Z336,Z336⟩,Z1205,Z2198,Z3595⟩,⟨(R Z563 u79 79),(R u32 (R u28 Z1406 28) 32),(R u112 Z2474 112),Z3837⟩,⟨(R u32 Z789 32),Z1754,(R u62 Z2761 62),Z3945⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R u18 Z1081 18),Z2064,Z3333⟩,⟨(R u1 Z421 1),Z1248,Z2252,Z3644⟩,⟨(R u15 Z620 15),(R u125 Z1482 125),(R u34 (R u18 Z2561 18) 34),Z3879⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4100,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),Z2103,Z3464⟩,⟨Z486,Z1286,Z2281,Z3733⟩,⟨Z663,(R u62 (R u32 Z1516 32) 62),(R (R Z2646 u119 119) u123 123),Z3906⟩,⟨Z936,Z1852,Z2958,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3539⟩,⟨Z528,(R u28 Z1344 28),(R u62 Z2339 62),Z3793⟩,⟨(R u15 Z726 15),(R u98 (R u65 Z1695 65) 98),Z2690,Z3926⟩,⟨Z967,(R u34 Z1910 34),Z3071,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1044,(R (R Z2007 u104 104) u119 119),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R Z348 u79 79),Z4154,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1215,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z598,(R u32 (R u28 Z1413 28) 32),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3854⟩,⟨(R u112 Z818 112),Z1766,Z2776,Z3950⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4088,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),Z2076,Z3341⟩,⟨(R u65 Z434 65),Z1259,Z2257,Z3670⟩,⟨Z628,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3883⟩,⟨(R u82 Z906 82),Z1799,Z2921,Z3992⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1132,Z2112,Z3489⟩,⟨Z497,(R u18 Z1297 18),(R Z2299 u61 61),Z3741⟩,⟨(R Z668 u79 79),(R (R Z1552 u96 96) u126 126),Z2654,Z3911⟩,⟨Z941,Z1868,Z2968,Z4012⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4127,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3546⟩,⟨Z532,Z1381,(R u112 Z2359 112),Z3801⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1730 98),Z2696,Z3930⟩,⟨(R u28 (R u18 Z981 18) 28),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
