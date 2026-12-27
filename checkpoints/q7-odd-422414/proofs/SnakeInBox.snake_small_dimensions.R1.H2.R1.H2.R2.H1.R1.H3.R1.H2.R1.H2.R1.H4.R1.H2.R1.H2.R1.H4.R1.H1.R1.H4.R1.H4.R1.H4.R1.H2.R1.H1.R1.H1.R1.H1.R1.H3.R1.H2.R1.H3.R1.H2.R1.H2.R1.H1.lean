import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825064995) (lf 90119) (lf 90119)) (lf 8633913991695816810658) (lf 15906480331) (lf 2007157)) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (lf 63225878437907) (lf 14832804051) (lf 3522841)) (node (node (lf 7896026202252887867526) (lf 131956831289446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297257) (lf 53332555817037) (lf 3359063)) (node (lf 1482921) (lf 1630279) (lf 132506789404841) (lf 3473791))) (node (node (node (lf 4765048839) (lf 16241279011) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 113813011087502) (lf 66528305946681)) (node (node (lf 1187857) (lf 16241942642) (lf 1187857) (lf 1187857)) (lf 4094074931) (lf 12617996332616565440534) (lf 3309867)) (node (lf 50031738707979) (lf 12685107379) (lf 121510666272924) (lf 3514795)) (node (lf 88859811120682653817520134) (lf 127008023060679) (lf 15906726115) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 131953073193006) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 1728595) (lf 1990843)) (node (node (lf 14161207443) (lf 15369683030) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3359035)) (node (lf 8043618171440365453450) (lf 4094009373) (lf 8929278099347788546210) (lf 3457387)) (node (lf 3825606697) (lf 15638012103) (lf 132507057873069) (lf 119856968712216))) (node (node (node (lf 112709673787531) (lf 136351656640566) (lf 112709673787531) (lf 112709673787531)) (lf 132503030849709) (lf 133605092909203) (lf 3195139)) (node (node (lf 47832446984199) (lf 15435874400) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135830) (lf 1117012018962432152) (lf 3227973)) (node (lf 10470228112) (lf 1630403) (lf 128108608413863) (lf 3252619)) (node (lf 32438747488267) (lf 129207314784459) (lf 16175136944) (lf 119857237147676)))) (node (node (node (node (lf 1335431) (lf 14630469667) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1062970472097464460) (lf 7852679221)) (node (node (lf 113809185431687) (lf 786499) (lf 113809185431687) (lf 113809185431687)) (lf 102816619602099) (lf 16443449557) (lf 3375389)) (node (node (lf 12416393367) (lf 133056611369066) (lf 12416393367) (lf 12416393367)) (lf 833265998702641304) (lf 6241869901) (lf 3539287)) (node (lf 1876149) (lf 56630687899719) (lf 136905372803241) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 100067235512366) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 6510207049) (lf 1693419988130136120)) (node (node (lf 1204243) (lf 119860592590926) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 118211661586583) (lf 3440943)) (node (lf 12550643867) (lf 12550824091) (lf 6376087639) (lf 3342691)) (node (lf 127005875314855) (lf 127008023044231) (lf 130307900137643) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 63228026216531) (lf 133056612221114)) (node (node (lf 7748434236364146507923) (lf 133055269191766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 53332287234073) (lf 3506491)) (node (lf 10478164998020038606860) (lf 103916399599773) (lf 893029) (lf 3285391)) (node (lf 12416524455) (lf 1663051) (lf 1067481769849749676) (lf 128653061865496))) (node (node (node (lf 918828891648401546) (lf 117660227125306) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030833297) (lf 8929206032956583854226) (lf 3326211)) (node (node (lf 118207768879251) (lf 16643981408) (lf 118207768879251) (lf 118207768879251)) (lf 3825655861) (lf 12765570287955625001034) (lf 3162439)) (node (lf 417827) (lf 630857) (lf 127008761233574) (lf 3539321)) (node (lf 90067113590792198824411146) (lf 129206509461643) (lf 64329148555315) (lf 131951865233436)))) (node (node (node (node (lf 1597579) (lf 1876003) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 52232104534087) (lf 134706483601589)) (node (node (lf 11745222795) (lf 1876163) (lf 11745222795) (lf 11745222795)) (lf 102816619585683) (lf 9003002018649834406036) (lf 3227941)) (node (node (lf 14564139161) (lf 136355683172466) (lf 14564139161) (lf 14564139161)) (lf 1116994424494424216) (lf 6510321741) (lf 3391835)) (node (lf 30239321546759) (lf 56630151012359) (lf 9150666052578913616040) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 113261375242286) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417126) (lf 6510206993) (lf 136904835801273)) (node (node (lf 3422773267) (lf 126457662455886) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 118211594469526) (lf 3277107)) (node (lf 102814874558603) (lf 4094124085) (lf 1585320401457348696) (lf 3457383)) (node (lf 127005875298439) (lf 1646665) (lf 1941613) (lf 10939990040))) (node (node (node (lf 13624270987) (lf 119858981978166) (lf 13624270987) (lf 13624270987)) (lf 7583703087) (lf 102157552558725185994768402) (lf 7315628093)) (node (node (lf 99516339658901) (lf 15369715802) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 136903762043093) (lf 3408193)) (node (lf 1269903) (lf 21475328056) (lf 1941733) (lf 3359091)) (node (lf 15637815465) (lf 58829979639883) (lf 62129722695729) (lf 10940022812))) (node (node (node (lf 43431850270731) (lf 15369453626) (lf 43431850270731) (lf 43431850270731)) (lf 1080961229026295952) (lf 6241820755) (lf 3482023)) (node (node (lf 118209782161559) (lf 15705350250) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 14832853195) (lf 3342667)) (node (lf 1466531) (lf 1745091) (lf 66527500755017) (lf 3391869)) (node (lf 96218878664843) (lf 1679437) (lf 1666395641519685682) (lf 11678277678)))) (node (node (node (node (lf 2617319431) (lf 15704342563) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 13893189830) (lf 1103514964915290292)) (node (node (lf 13892706439) (lf 15705071722) (lf 13892706439) (lf 13892706439)) (lf 8929043885775664726162) (lf 12617996333166656897094) (lf 3162407)) (node (lf 32437539397643) (lf 1414163272303001642) (lf 121510733455517) (lf 3375457)) (node (lf 56628003266567) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 117657408552976))) (node (node (node (lf 900812294652502150) (lf 11677769774) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510375) (lf 7584096329) (lf 136904768684216)) (node (node (lf 12013707411) (lf 136353267253326) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 53332287348809) (lf 3424567)) (node (lf 14698111123) (lf 4094124085) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 8486322024707295297670) (lf 729161) (lf 7584194637) (lf 10201096216))) (node (node (node (lf 7453250302387237781643) (lf 126456051843126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670225) (lf 133605092925651) (lf 208914457788476)) (node (node (lf 1237015) (lf 133055537627226) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 136903762026649) (lf 3522881)) (node (lf 1286297) (lf 581699) (lf 1612345848116297766) (lf 3539315)) (node (lf 1400875) (lf 99740291179273090748661770) (lf 132507057856689) (lf 10469531676))) (node (node (node (lf 43433863536651) (lf 133053390143546) (lf 43433863536651) (lf 43433863536651)) (lf 63225878454323) (lf 5973385237) (lf 3326221)) (node (node (lf 12282159239) (lf 16242221170) (lf 12282159239) (lf 12282159239)) (lf 8120639529) (lf 14698504347) (lf 3162451)) (node (lf 1384611) (lf 1745101) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 102816082649227) (lf 893005) (lf 16309313747) (lf 12483584058))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825761358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633859947400709554314) (lf 13758980237) (lf 8121131123)) (node (node (lf 113809185431691) (lf 14362894422) (lf 113809185431691) (lf 113809185431691)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3162395)) (node (node (lf 1253401) (lf 133056342933606) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 6510321755) (lf 3408215)) (node (lf 1876137) (lf 47834058006599) (lf 136904835915977) (lf 3506559))) (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 6510207053) (lf 66527500640313)) (node (node (lf 10035244958226898321416) (lf 16643981379) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7852171315) (lf 119311441748167) (lf 3326251)) (node (lf 10404368996933625331722) (lf 12685107371) (lf 6510338139) (lf 3539297)) (node (lf 100617059377319) (lf 127008023109831) (lf 130307900334251) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 133052584837166) (lf 5033385995) (lf 5033385995)) (lf 96768768688270) (lf 50033618231379) (lf 1925339)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 66526963769429) (lf 3391803)) (node (lf 1286173) (lf 499757) (lf 1876069) (lf 3506539)) (node (lf 7046832169) (lf 13490512009) (lf 132507057627309) (lf 10201333784))) (node (node (node (lf 95118293049483) (lf 12482797626) (lf 95118293049483) (lf 95118293049483)) (lf 97318524493969) (lf 8929206034056162730178) (lf 3260675)) (node (node (lf 10256632912558071889926) (lf 15704342624) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101167352037526) (lf 1117012018828214424) (lf 3260741)) (node (lf 1335331) (lf 1663171) (lf 127558852821190) (lf 3375481)) (node (lf 58827831894059) (lf 120410282221707) (lf 132506990739632) (lf 10469769244)))) (node (node (node (node (lf 1597575) (lf 14631067738) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 1695823) (lf 112434528969722038816768052)) (node (node (lf 11745239183) (lf 1597536) (lf 11745239183) (lf 11745239183)) (lf 100617462112403) (lf 14564368533) (lf 3490077)) (node (node (lf 14563877015) (lf 136355146301546) (lf 14563877015) (lf 14563877015)) (lf 1116994424628740264) (lf 6241869853) (lf 3178841)) (node (lf 1026919682631073954) (lf 56629748359175) (lf 9150666052579048063176) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 102266258800686) (lf 13355835527) (lf 13355835527)) (lf 26941189349415) (lf 7583948873) (lf 1693419987324829752)) (node (node (lf 1812127763) (lf 13825212494) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 118761685926086) (lf 3457327)) (node (lf 14698127515) (lf 12550758555) (lf 6376087631) (lf 3359079)) (node (lf 100617059360903) (lf 7896134315035445444742) (lf 15772442795) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (lf 3288719405) (lf 50033618214931) (lf 7852630109)) (node (node (lf 99516071190675) (lf 136353804124246) (lf 99516071190675) (lf 99516071190675)) (lf 30239992635415) (lf 66526963769369) (lf 3522875)) (node (lf 12684861589) (lf 103916332548268) (lf 958565) (lf 3375473)) (node (lf 11342766217) (lf 50033081294923) (lf 1080994217999302828) (lf 131951596797976))) (node (node (node (lf 918828892453707914) (lf 119859250413626) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 8929206034056095482002) (lf 3350935)) (node (node (lf 10268893319) (lf 15435874405) (lf 10268893319) (lf 10268893319)) (lf 3825655849) (lf 12765570287955625000986) (lf 3211591)) (node (lf 811043) (lf 11953940565911115726914) (lf 1908841) (lf 3187075)) (node (lf 90068884478223274941366282) (lf 8043708269824413548682) (lf 64329148424243) (lf 133051376877596)))) (node (node (node (node (lf 1335443) (lf 1335397) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 43435743043599) (lf 136905641074869)) (node (node (lf 13892706443) (lf 15435874371) (lf 13892706443) (lf 13892706443)) (lf 133603213631667) (lf 1761367) (lf 3260709)) (node (lf 7969822186296669536392) (lf 1531963) (lf 53332555702301) (lf 3490139)) (node (lf 56628540153895) (lf 56630687883271) (lf 1925227) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 117659421818926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417102) (lf 7583948817) (lf 136905574121688)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 1777753) (lf 3326259)) (node (lf 120407060603019) (lf 4094124077) (lf 1859683) (lf 3506535)) (node (lf 6715398561535624495238) (lf 598087) (lf 7584194667) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 12214599734) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 208914994790492)) (node (node (lf 954848893111279762) (lf 126458467762266) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146124410372118) (lf 119311441764505) (lf 3440961)) (node (lf 1237135) (lf 21475328048) (lf 2007269) (lf 3391859)) (node (lf 12416524425) (lf 50033081278475) (lf 7584194609) (lf 95667980976156))) (node (node (node (lf 25839664226311) (lf 126456320278586) (lf 25839664226311) (lf 25839664226311)) (lf 1080961228892078224) (lf 7852433491) (lf 3514795)) (node (node (lf 12282159251) (lf 16107044965) (lf 12282159251) (lf 12282159251)) (lf 3825639449) (lf 14698569931) (lf 3457359)) (node (lf 1859747) (lf 1679561) (lf 66527500754985) (lf 3416479)) (node (lf 129204361732267) (lf 630859) (lf 1666395090623021106) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 15704809578) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 113813011087502) (lf 1117027413064843444)) (node (node (lf 113811198697607) (lf 16107044931) (lf 113811198697607) (lf 113811198697607)) (lf 8929061900174174208146) (lf 103366625961301253300994070) (lf 3326247)) (node (lf 50029725442059) (lf 1414163272303001626) (lf 121510733389981) (lf 3408225)) (node (lf 56628540137479) (lf 118211393167559) (lf 1630362445917470762) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 15369355310) (lf 1138699) (lf 1138699)) (lf 97318524510351) (lf 6510157841) (lf 1121530463204868280)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 66526963769431) (lf 3473719)) (node (lf 12550627467) (lf 4094124061) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 3288670247) (lf 860233) (lf 7584194605) (lf 13087473688))) (node (node (node (lf 9887797121271134789642) (lf 128655075131446) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7583703081) (lf 118211795902611) (lf 3129438)) (node (node (lf 30238247673863) (lf 136354072559706) (lf 30238247673863) (lf 30238247673863)) (lf 100617327796375) (lf 136903761928345) (lf 3547567)) (node (lf 1286289) (lf 614467) (lf 1612345848116068390) (lf 3277173)) (node (lf 32438747504683) (lf 120410416455883) (lf 16175169768) (lf 13087506460))) (node (node (node (lf 43433863536647) (lf 136351925076026) (lf 43433863536647) (lf 43433863536647)) (lf 32439284424723) (lf 7852499029) (lf 3211535)) (node (node (lf 14429642887) (lf 16643981413) (lf 14429642887) (lf 14429642887)) (lf 8120639513) (lf 990912328639266970) (lf 3277139)) (node (lf 1417379) (lf 1876173) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 129205167055019) (lf 630797) (lf 16309313715) (lf 1597475))))) (node (node (node (node (node (lf 1138823) (lf 14362001443) (lf 1138823) (lf 1138823)) (lf 8633913990596238000266) (lf 15906611405) (lf 66528306159669)) (node (node (lf 9731956871) (lf 14630469699) (lf 9731956871) (lf 9731956871)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3277083)) (node (node (lf 31337759301653) (lf 136354877866086) (lf 31337759301653) (lf 31337759301653)) (lf 136901614280857) (lf 53332555816989) (lf 3424599)) (node (lf 1482925) (lf 56630151028807) (lf 136904835915945) (lf 3539327))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 7583948877) (lf 1693419988130267224)) (node (node (lf 11879456911) (lf 16644595832) (lf 11879456911) (lf 11879456911)) (lf 4094107701) (lf 119311441748119) (lf 3359023)) (node (lf 10537361555) (lf 102816351084699) (lf 6510338135) (lf 3162467)) (node (lf 127005338443943) (lf 118211393151111) (lf 15906726091) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 136351119769646) (lf 5033517067) (lf 5033517067)) (lf 96768768655502) (lf 63227757764691) (lf 1925307)) (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (lf 31339772796967) (lf 53332287332377) (lf 3440955)) (node (lf 51131384569877) (lf 499741) (lf 827491) (lf 3244397)) (node (lf 7046897705) (lf 15638143177) (lf 1080994218402152652) (lf 10201374744))) (node (node (node (lf 95118293082253) (lf 13087752250) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 8043744303020015894674) (lf 3285391)) (node (node (lf 10268893331) (lf 16107044960) (lf 10268893331) (lf 10268893331)) (lf 100617260679318) (lf 1794139) (lf 3293509)) (node (lf 319523) (lf 1728707) (lf 127558852821158) (lf 3424633)) (node (lf 58827026554891) (lf 129207314800843) (lf 1990771) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 786467) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 5302214727) (lf 136905641320661)) (node (node (lf 13892722831) (lf 1876035) (lf 13892722831) (lf 13892722831)) (lf 133602945179827) (lf 16443482325) (lf 3178789)) (node (node (lf 14563877013) (lf 133057014022256) (lf 14563877013) (lf 14563877013)) (lf 1116994424628740248) (lf 6510321749) (lf 3211609)) (node (lf 1368103) (lf 56630687948871) (lf 8855486620552901755048) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 11677491246) (lf 11208417415) (lf 11208417415)) (lf 26941189349391) (lf 5302198289) (lf 136905641238745)) (node (node (lf 3422740499) (lf 13825253454) (lf 3422740499) (lf 3422740499)) (lf 7852171285) (lf 118761685926038) (lf 3522863)) (node (lf 102814874558611) (lf 846779546229620890) (lf 6376054863) (lf 3408231)) (node (lf 127005875364007) (lf 8486430125394151096454) (lf 15772246187) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 113261912113206) (lf 10403045515) (lf 10403045515)) (lf 3288719401) (lf 63227757748243) (lf 7852630077)) (node (node (lf 99516339626131) (lf 14630518874) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 8117414155484147122316) (lf 4094107697) (lf 1876195) (lf 3457393)) (node (lf 15637749927) (lf 58829174317131) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 12483035194) (lf 1171471) (lf 1171471)) (lf 797232803100295312) (lf 1744981) (lf 3416479)) (node (node (lf 12282175639) (lf 15436914790) (lf 12282175639) (lf 12282175639)) (lf 3825655833) (lf 12765570287955624935450) (lf 3342663)) (node (lf 1368227) (lf 1646787) (lf 66528037642343) (lf 3219847)) (node (lf 90068884532266470469812234) (lf 8634004080183119200394) (lf 1666395641519816786) (lf 136349911810076)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 12322848423038629232654) (lf 1117027414004498644)) (node (node (lf 113811198697611) (lf 15436636262) (lf 113811198697611) (lf 113811198697611)) (lf 133602945163411) (lf 48934106587207) (lf 3309861)) (node (lf 1269787) (lf 33539064487979) (lf 6510321693) (lf 3539291)) (node (lf 30239724199943) (lf 98530627489893313900199942) (lf 59930565173323) (lf 13087408144))) (node (node (node (lf 84122371432583) (lf 119858445107246) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899384334) (lf 7584096333) (lf 136905574121656)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 53332287348821) (lf 3359031)) (node (lf 120409073885339) (lf 4094124061) (lf 63229100089443) (lf 3539303)) (node (lf 8486285992611741450374) (lf 5973286983) (lf 7315742797) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 12214640694) (lf 13624369291) (lf 13624369291)) (lf 3288702993) (lf 102158438020455122562727954) (lf 208914994790460)) (node (node (lf 954862087250813074) (lf 128657491050586) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107957927) (lf 136903762043081) (lf 3473729)) (node (lf 10403111055) (lf 21475295280) (lf 1892455) (lf 3424627)) (node (lf 15637881001) (lf 58829174300683) (lf 7584161841) (lf 100066027552796))) (node (node (node (lf 43431850270727) (lf 128655343566906) (lf 43431850270727) (lf 43431850270727)) (lf 1466419) (lf 6241853525) (lf 3547567)) (node (node (lf 14429642899) (lf 16108003440) (lf 14429642899) (lf 14429642899)) (lf 8120639541) (lf 120410684874907) (lf 3490127)) (node (lf 434221) (lf 1745097) (lf 66528037642281) (lf 3441021)) (node (lf 102815948431499) (lf 6241755211) (lf 16443662563) (lf 12215148598)))) (node (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 13893189774) (lf 2039929)) (node (node (lf 13892968591) (lf 16107724912) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 12617996333166656897046) (lf 3162411)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 121510666338508) (lf 3440993)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 1630362445917274154) (lf 9664462864))) (node (node (node (lf 1812062219) (lf 126455514972206) (lf 1812062219) (lf 1812062219)) (lf 97318524477583) (lf 7584096273) (lf 1990891)) (node (node (lf 10403111059) (lf 14362083414) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 53332287348761) (lf 3506487)) (node (lf 14698111115) (lf 4094074909) (lf 8634112179769926238370) (lf 3359083)) (node (lf 3825541159) (lf 7047159881) (lf 110016382146554406048989228) (lf 113259898847256))) (node (node (node (lf 86321394720907) (lf 131953610063926) (lf 86321394720907) (lf 86321394720907)) (lf 7583703057) (lf 133605361377491) (lf 3162371)) (node (node (lf 47832447000599) (lf 827488) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 1117012018962530504) (lf 3178821)) (node (lf 1253521) (lf 680003) (lf 1612345298024710182) (lf 3309941)) (node (lf 58827026571307) (lf 129206509478091) (lf 132506990739632) (lf 113260167282716))) (node (node (node (lf 9961593089371192508422) (lf 13825065027) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878470707) (lf 7852433429) (lf 3375377)) (node (node (lf 14429905047) (lf 16644874360) (lf 14429905047) (lf 14429905047)) (lf 101717107974297) (lf 1810525) (lf 3293523)) (node (lf 1482915) (lf 1876181) (lf 136905372803303) (lf 3408255)) (node (lf 129204361715851) (lf 7315628109) (lf 16309182643) (lf 1335363))))) (node (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 8633913991695749628042) (lf 15906480269) (lf 7852679253)) (node (node (lf 96216999387271) (lf 14631329882) (lf 96216999387271) (lf 96216999387271)) (lf 92487031319405306755432466) (lf 14832836821) (lf 3293467)) (node (node (lf 10330573028832560988180) (lf 131957099724906) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614182553) (lf 6241869909) (lf 3490135)) (node (lf 1876141) (lf 43435608825863) (lf 136905372803273) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488486540) (lf 5302231057) (lf 1693419988130267192)) (node (node (lf 792713258540826760) (lf 117661569302606) (lf 792713258540826760) (lf 792713258540826760)) (lf 3825639445) (lf 119311441649815) (lf 3408175)) (node (lf 10537361547) (lf 12550824107) (lf 6510338127) (lf 3309923)) (node (lf 100616656707719) (lf 127007486173319) (lf 15906726059) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 96218677297294) (lf 63228026200147) (lf 1794235)) (node (node (lf 14161436819) (lf 131955757547606) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 66526963769417) (lf 3473723)) (node (lf 10478164998020038606868) (lf 103916399665309) (lf 860261) (lf 3309933)) (node (lf 11879653543) (lf 15638012041) (lf 1080994218402152620) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 113262180548666) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 8929188018558074372242) (lf 3293443)) (node (node (lf 100615582834835) (lf 16241279072) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 52233044189211) (lf 3342661)) (node (lf 352291) (lf 1859779) (lf 127558852591782) (lf 3449251)) (node (lf 58827831861259) (lf 120410416439435) (lf 64329148555347) (lf 128653330300956)))) (node (node (node (node (lf 1335435) (lf 1335392) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 5302214671) (lf 136905641320629)) (node (node (lf 113811198713999) (lf 1597541) (lf 113811198713999) (lf 113811198713999)) (lf 102816485367955) (lf 16443416725) (lf 3195173)) (node (node (lf 119309428007061) (lf 136355548954736) (lf 119309428007061) (lf 119309428007061)) (lf 1116994424628641944) (lf 53332555767837) (lf 3359067)) (node (lf 56628003282983) (lf 47834057990151) (lf 9150634525732254580904) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 13087653934) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 7584096335) (lf 136905641107641)) (node (node (lf 5570224147) (lf 15369617486) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 118761685827734) (lf 3162419)) (node (lf 120407060603027) (lf 1548349) (lf 6510321753) (lf 3424615)) (node (lf 127005338427527) (lf 8486466154191170060422) (lf 1062978719843958954) (lf 10200834072))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (lf 3288719377) (lf 63228026183699) (lf 7852499005)) (node (node (lf 117108525670547) (lf 14630559834) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501828630) (lf 103972048137830297449857048) (lf 3375425)) (node (lf 1269911) (lf 175925887434800) (lf 1908965) (lf 3482023)) (node (lf 12416589993) (lf 58829979623499) (lf 7584194665) (lf 136349643374616))) (node (node (node (lf 25839664226315) (lf 12483076154) (lf 25839664226315) (lf 25839664226315)) (lf 1080961229026328720) (lf 5973385299) (lf 3449251)) (node (node (lf 14429659287) (lf 15704342629) (lf 14429659287) (lf 14429659287)) (lf 8120639543) (lf 12765570287405265141786) (lf 3162443)) (node (lf 1400995) (lf 1679555) (lf 62129454243881) (lf 3375485)) (node (lf 102816082665643) (lf 8634058123378647646346) (lf 1666395641519816754) (lf 11677319203)))) (node (node (node (node (lf 873787397950750854) (lf 15436374118) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315365933) (lf 113813078204559) (lf 1117027414004498612)) (node (node (lf 11745222791) (lf 15704342595) (lf 11745222791) (lf 11745222791)) (lf 6863008549520194945170) (lf 52232641470535) (lf 3326245)) (node (lf 50029725442067) (lf 33539064422427) (lf 6241755165) (lf 3318163)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 59930564976683) (lf 113259361976336))) (node (node (node (lf 900812294115631238) (lf 11677728814) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360112928808026126) (lf 6510190609) (lf 136905573990584)) (node (node (lf 10134659219) (lf 133054732320846) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 66526426882133) (lf 3408183)) (node (lf 12550627475) (lf 499771) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 8486322021408760414342) (lf 7047028807) (lf 7315742765) (lf 102264782405656))) (node (node (node (lf 13624500363) (lf 15369420854) (lf 13624500363) (lf 13624500363)) (lf 7583703085) (lf 120410953392339) (lf 208914994659388)) (node (node (lf 954862087519273109) (lf 131956025983066) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107957911) (lf 136903762043033) (lf 3506497)) (node (lf 10335993998) (lf 1597507) (lf 1612345848116297798) (lf 3506547)) (node (lf 15637749897) (lf 99739700883462732043010058) (lf 1657386792527921200) (lf 102265050841116))) (node (node (node (lf 43433863553039) (lf 131953878499386) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 7852466261) (lf 3383707)) (node (node (lf 118209782145171) (lf 16241279077) (lf 118209782145171) (lf 118209782145171)) (lf 3825541145) (lf 14698569883) (lf 3244369)) (node (lf 10773348927599370633250) (lf 1876169) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 129205167038635) (lf 761933) (lf 134706483716307) (lf 12482723875)))) (node (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 13893157006) (lf 66528306077785)) (node (node (lf 7600842263877932630150) (lf 16241279043) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825639475) (lf 12617996333166656798742) (lf 3244331)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 121510666338460) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 1630361895557480490) (lf 9664503824))) (node (node (node (lf 2885804043) (lf 128654538260526) (lf 2885804043) (lf 2885804043)) (lf 96218744414351) (lf 12396716463577138528272) (lf 1990875)) (node (node (lf 12013723795) (lf 14362124374) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 66526426882121) (lf 3522871)) (node (lf 14698373275) (lf 499765) (lf 8929260084949279064226) (lf 3391851)) (node (lf 7046766631) (lf 14564270279) (lf 132507057873101) (lf 117657945423896))) (node (node (node (lf 95117487743115) (lf 133053121708086) (lf 95117487743115) (lf 95117487743115)) (lf 97318524526737) (lf 120410953375891) (lf 3187075)) (node (node (lf 47832446984211) (lf 1876064) (lf 47832446984211) (lf 47832446984211)) (lf 101167352135846) (lf 977398781112287384) (lf 3195205)) (node (lf 10537345169) (lf 811075) (lf 128108608643239) (lf 3342709)) (node (lf 58827831877675) (lf 113813212455051) (lf 16175169712) (lf 117658213859356))) (node (node (node (lf 9731956875) (lf 13826023502) (lf 9731956875) (lf 9731956875)) (lf 63225610002451) (lf 14564368595) (lf 3162391)) (node (node (lf 118209782145159) (lf 128658296356966) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297269) (lf 53332555817045) (lf 3342675)) (node (lf 1417385) (lf 1026937276964864194) (lf 132506789404873) (lf 3441023)) (node (lf 6862972516324592599178) (lf 14832738507) (lf 1099011914909499570) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244e12e82510f19 0x23a448ac42f1171 0xd7c2ab4917921e 0x5ac2ac491986b2) (w 0xe04255491b82ca 0x1dec395491d8aae 0x247e027841c8e57 0x2486470856d11d1)) (q (w 0x1b3a491c4cb0f8d 0x132c3e549258ef6 0x1072493c90f11ca 0x19d436c4929811e) (w 0x241449188e08db3 0x1d963b387649247 0x9c20f46d38da6 0x24b63bd86a49257))) (q (q (w 0x1892497c7670e39 0x1de432d49318ada 0x1b420e49338cee 0x24de3bd8778926b) (w 0x1d8a49cc65b0e32 0x1dec360472b8e56 0x240421e87a28d83 0x1b9438b86949277)) (q (w 0x24fe1b5893d82ee 0x1574398c6710e61 0x250e0e482e09283 0x196c49bc9370ec5) (w 0x189a4a3c931128b 0x249435249498ec6 0x252e17382e08d4b 0x16424a6c3a30831)))) (q (q (q (w 0xa54170494f839a 0x13420e495181ce 0x25560fd824692a7 0x1eaa4abc1970461) (w 0x9441aa4959887a 0x235c28287e892b7 0x257e3c1865a92bb 0x1fa24b0c3810841)) (q (w 0xe0420f4963866a 0x259e04e824492cb 0x25a629185251175 0x25a445e85291199) (w 0x25ae0f1823292d3 0xa14346876b0d5d 0x3f40ab428582ee 0x25b617782cc8d5f))) (q (q (w 0x25be1e085610b1d 0x186a4b8c337069d 0x8c01c49738572 0x25d615782968047) (w 0x15924bbc6c10d9d 0x135c31c4979835a 0x1dc43b9871a92f7 0x25fe04e88a692fb)) (q (w 0x26064418807002d 0x260e414809d1099 0x1c7a33bc6770edd 0x261636b871f8e42) (w 0x1bd2379c74f0de5 0x19bc35c46f58e42 0x1dc43b986d08d73 0x4bc0998016930f))))) (q (q (q (q (w 0x1c3e3bd870e9313 0x19cc364498b8e32 0x26363b986c28ce7 0x21aa339c6730e25) (w 0x262643287f91312 0x202e443880b002d 0x262409a812d0262 0x2626387876e826b)) (q (w 0x263e407888b002d 0x1fe643287f9002d 0x22a23bfc77f0cb5 0x1aaa4c8c80b0126) (w 0x1b5411a89938ce2 0x263c04988aa8dab 0x149c29688bc932b 0x22ac04e8836932f))) (q (q (w 0x229c04e88329333 0x20da4cdc9990a4a 0x5a4cec8330a4a 0x23424cfc139027a) (w 0x1ad24d0c8df0a46 0x1b4c31446b58ef6 0x269635a86ce9347 0x1d9c38249a785a2)) (q (w 0x1c063bd87009353 0x1fd642587f5002d 0x196c355874f0f01 0x1ab24d5c2350d57) (w 0xbbc46546ad8cea 0x6b417249ad909e 0x213c25d8860935f 0x1dcc3b849b190a6)))) (q (q (q (w 0x26d626b86369367 0x23a24dbc1cd0315 0x26ee42989b985de 0x90a4dec09d02ad) (w 0x199435849bf813a 0x62a143c693050e 0xdaa332c8c1100e 0x19ac34b46b18dba)) (q (w 0xa9c49e466b82ee 0x183c4db42a786d6 0x5b431b86390aa6 0x201e25484208d2f) (w 0x24f64c785231015 0x21a24c2c98506a5 0x263a4dbc86d0a4a 0x12b24e0c83703f2))) (q (q (w 0x5c417249c388be 0x4dc40549c582da 0x55a4e3c13f0276 0x272e09d89c98122) (w 0x27361b083650961 0x273e09d8137002d 0xb4c18d898d0d6d 0x274e36a835293a3)) (q (w 0x1c424eac139002d 0x275e38187118ee6 0x230a4ecc3a3083d 0xeba4edc8c70afa) (w 0xf7c20e49dd86c2 0x27860d6824693bf 0x107c20e83af00ae 0x112446949e3812a)))))) (q (q (q (q (q (w 0x24943bc49e59206 0xd143bcc65b06a6 0x27a60fc824693cf 0x1f9a4f5c3450fa5) (w 0xd9c2b449ed868a 0x15b42ad49ef86c2 0x1fc4417801693e3 0x27344e2801693e7)) (q (w 0x21fc4018016938b 0x27d629a88e29007 0x2544fbc1f90485 0x27ee22d84ac93f3) (w 0x5b40da44d389a6 0x1e0e3908782836b 0x27f62a785530c69 0x17824ffc29105c1))) (q (q (w 0x19c43a64a01878a 0x20cc25d88448ce3 0x1f8c28588cc8e9b 0x281630186289407) (w 0x107a503c77b0e79 0x15ac2f04a09874e 0xcec0f1831c9417 0xc3c0c0830c941b)) (q (w 0xc3e1278354861b 0x1b5612786d506a9 0x1d423aac7670ea9 0x16c42ef477b8ef6) (w 0x28462d885dc941f 0x1cf2509c3a5083d 0x73c136473d924a 0x285621e879a924b)))) (q (q (q (w 0xd8c20c4a1791ae 0x261c1a84a1986c2 0x14541a28a1b8cae 0x21440cb88d2943b) (w 0x195c33b8750943f 0x19de13e833b0bde 0x241a3a8c7630c55 0x15442e44a218bbe)) (q (w 0x2896017841e9447 0xd424b0c3c912c1 0x125c2ae4a278d9e 0x14ac46644978be6) (w 0x1dac32e4a299156 0x5dc001868d1457 0x219c0468790945b 0x28c63b98752945f))) (q (q (w 0x177a3bdc77b0ec5 0x78c11b4a338492 0x28de2d885da946b 0x1a9611986a506a5) (w 0xb7251cc24f066e 0x19740014a3b84ea 0xf9c20e465d8cbe 0x28f64c6872c8cbf)) (q (w 0x17c251fc031083d 0x4e44c74a418c06 0x291632f898e9487 0x1a9a523c21b0409) (w 0x1f3a361c6c30ee6 0xc72524c2ed05de 0x292e1a8897792ee 0x78c4224a4d866e))))) (q (q (q (q (w 0xbbc50e4a4f90f6 0x287630185270fba 0x29464738527116d 0x294e42985271099) (w 0x295647485271171 0x28a429185271151 0x295e13e831e9453 0x1b2a52cc197046d)) (q (w 0x180c32b46758cea 0x145419d86568d97 0x297617687be94b7 0x55a52fc0991425) (w 0x27420e4a6181b2 0x299604c841c94c7 0x14fa533c1970ab9 0x1dba29fc1730a9a))) (q (q (w 0x195c18d8a698d82 0x49450187e30676 0x273c436827d131e 0x203e08a880f1116) (w 0x10724e7c1d90639 0x10cc4724a6b87ca 0x22ac29288a694db 0x265c4b483e514df)) (q (w 0x29ce177835494e3 0x1d4253ac43d1169 0xbbc45247518ada 0x29e613e85f294ef) (w 0x29ee445852710fd 0xb3a537c99714dd 0x1d0253ec351134a 0x88412147418e9e)))) (q (q (q (w 0x71c121421d843a 0x157451e8a568e9f 0x295e29a819703c6 0x1cfa53fc27d0635) (w 0x1ade35b8a818ee6 0x2a0e4c785271005 0x21b2542c6750631 0x2642543c8670a4e)) (q (w 0x102c04c89950a46 0x148c4364a899452 0x4e409b8a8b90d6 0x2a3e21e890c951b) (w 0x234a548c2490bc1 0x2352549c8e10a46 0x22c254ac8e30a46 0x295254bc8e10a4e))) (q (q (w 0x1dac37c4a9985de 0x114454dc6dd0df3 0x1cbc24b4a9d86d6 0x1aa4336866f0ea6) (w 0x1bba24bc2370d4e 0xf5c36e86ef8ed6 0x22944ea43d786d6 0x2744f9475391b6)) (q (w 0x93c3d349d58132 0x8a41288a9f9082 0x2a7e4898a9e9543 0x1962551c18d05a1) (w 0xb40ab4aa58b66 0x10442ae4aa78132 0x19bc39f872f0b3e 0x8dc35386a90cda))))))) (q (q (q (q (q (q (w 0x1cba208c53503c6 0x250c0da466d8ece 0x1cbe1d184208cdf 0x1cfe01680310961) (w 0x106a3b3c48706fd 0x55a4a1c0290062 0x6141394aa98272 0x177c0e8858e9557)) (q (w 0xe942584aad8bb6 0x2ac62d88a32955f 0xc42559c27505c9 0xae430c4ab582fe) (w 0x9ba55bc6330c72 0x13ea137c27102fe 0x15ac31c4271900e 0x2ae60fe8246900f))) (q (q (w 0x167255dc153083d 0xd8420c4abd8e82 0x2b0604e8420957f 0x5a561c66f05c9) (w 0x1b723d8c7bb0f62 0x1b761b580031456 0x28ae13b827b1459 0x2ada0bcc179002d)) (q (w 0xb92562c6330aa6 0x15ac31a4ac78526 0xbb43d94ac985ce 0x153429e4acb9052) (w 0x22cc29388e28a7b 0x20c42938836959b 0x2b461df83aa959f 0x14824c2c9850a61)))) (q (q (q (w 0x106228fc51f06f2 0x75431b452187ca 0x26941aa4ad38c66 0xa1c0bb49a5859e) (w 0x2b5614582e0850f 0x24de32d89370c51 0x24e42984ad78c06 0x2b66388877c9273)) (q (w 0x140c56dc65b09d2 0xf4c36e4add8a46 0xd141a843cb8796 0x268e4d1835087a7) (w 0x16622e4c4050b91 0xf0c01c4adf8b66 0xf0e0e98025804a 0x1b72570c57d0bc1))) (q (q (w 0x282a221c44b0886 0xd543158ae38492 0x88c2e44ae585f6 0x12c2573c5e10bb6) (w 0x140c2764ae98746 0x1d3e3a7824695d7 0x14c24a9c05512a5 0x1bc24c5c4eb1316)) (q (w 0xc1ec86690d9a 0x2bb621e878c8de3 0x1c16382892f0a61 0x24be0d485810ac9) (w 0x2bbe373842906d5 0x1e0e32d87830e0d 0x24e2578c77d0cb5 0x1dcc5784af38a2a))))) (q (q (q (q (w 0x2bde3298af58ee2 0x1df257cc5031271 0xdaa3bec7710ee6 0x1c6c29846e78dce) (w 0x107238dc7710ee6 0x24c0ab47718126 0x2bee4c386588ee7 0x2bfe19b8afd86a2)) (q (w 0x1962383c7210e0d 0x1e123bec65b0efa 0x196c18f8b018cea 0x1afe36d86be863f) (w 0x2c0e32d82cf0f0a 0x1fc641787f1133d 0x267e255802f0959 0xc6a582c3030c6d))) (q (q (w 0x1afc1694b078676 0x267c1d684aa9613 0x106453283ae9617 0xb8401681b4875f) (w 0x15b42ab4b0d85be 0x2c4606082e0961f 0x16142b281c90c71 0x2c560d485649627)) (q (w 0x1b841b54b178b0a 0x159401883aa8dc3 0xe9c2b44b198ac6 0x158c4a785689637) (w 0x2c762be8632929f 0x163258fc3dd075d 0x180432b4b21839a 0x12c407884e29647)))) (q (q (q (w 0x1b941b54b258956 0x2c9e17d83508dcb 0x15ea3c0c7810cb5 0x2ca62ab855d037e) (w 0x132c25680e90f65 0x2a6c1b54b2b8966 0x2cb626c86369537 0x196a389c7210e25)) (q (w 0x251c4204b019602 0x2c0418d4b2f907a 0x196c56c84ea9603 0x2cc62b5862495b3) (w 0x195a599c3a30955 0x15f42ed4a6994d2 0x2cde17d89a2966b 0x2ce6170802d05bd))) (q (q (w 0x8a29fc3670a7d 0x5cc29e40238396 0xa6e0b8829a8397 0x6e20d9c16d0365) (w 0x154c30a41b982da 0x11961b284648a7b 0x150230ac5530c31 0xd841d5454182e6)) (q (w 0xa660b882988757 0x7fa234c36508d1 0x5bc10041ff82de 0x8160b782048403) (w 0xfaa101c16f0405 0xd9423143eb86c6 0x119e1b2846688c7 0x6da235c36508d5)))))) (q (q (q (q (q (w 0x153c4b741b782da 0xeb61b083ac8c33 0xa5a30bc5530c2d 0x154c4b9429782e2) (w 0x186e2a9861a92df 0xfba103c16f040d 0xd8c1f643ef86c6 0x162e2a7858a87db)) (q (w 0x16422c6c54f0b19 0x15442e545918a9e 0x17162a885c48b97 0x163a2e3c5510b8d) (w 0x5c44ba458f8a9e 0x25d604989d492e7 0x2b424eac16f148d 0x59c0f54a4786c2))) (q (q (w 0x15de2a3857683d7 0xf621ccc3590731 0x59c0f643d986b6 0x15e62a3857883db) (w 0x182a2bdc5470af5 0x5a4141460b8a96 0x6760b2819c8507 0x11522dec5490b79)) (q (w 0xd74228445586ba 0x114e1ae845288a3 0x6820f4c16703d1 0x5940cf41a182ca) (w 0xe5e1ac8396833f 0x14e21cac3590729 0x5ac29b453982d6 0x14ee0b5853a8a6f)))) (q (q (q (w 0x2ae2074c0e909a5 0x148c57544d38122 0x1d4e41387529573 0x1bc2142c1690509) (w 0x444f146f186b6 0xf2e1ad83ca93c7 0x110a568c52315f1 0x148c4c5444386ba)) (q (w 0x199e33380029317 0xa334c6690005 0x198c00146618cc2 0x198e34681768007) (w 0x5da346c68f02ed 0x1a4c0bb468f8d22 0x5de34a81768d23 0xdaa349c6df06d5))) (q (q (w 0x1e1432d436b8dc6 0x1a2e390868a8cb7 0x1c92340c6db0d01 0x1dac37446958ed6) (w 0x19fe3b5867e8db7 0x1a62341c76b0d05 0x1dac34e46998ed6 0x19863b686608d3b)) (q (w 0x1a4a346c76d0d19 0x1d8434746938eda 0x1b7e3b086e08d1f 0x1a42001c7490005) (w 0x1d241b546918e92 0x1a1e38b868686d7 0x199a370c7170df9 0x1c5c37246678e2e))))) (q (q (q (q (w 0x19e636686788dc7 0x1a8a34dc6cd0d35 0x1b3435946a38d9a 0x19a636686688d67) (w 0x5a0b6c16d002d 0x5cc00b417d82fa 0x58e0b1801682e7 0x5a0b7c16f002d)) (q (w 0x5ec00b417182e2 0x1b363fe801682f7 0x5a372c813002d 0x208c00b46e9902e) (w 0x1c5e40f80168dfb 0x5a390c7d1002d 0x206c00b4725904e 0x5e3c580168e93))) (q (q (w 0x62a004c0090315 0x4c0c5400f801e 0x62e3ff818a8027 0x14da29cc35f0a71) (w 0xd7c29d453786be 0x14e62a285388a77 0x14ea29bc5450a6d 0xd9c0e5453b8a8a)) (q (w 0x15062a685408ec3 0x5ca30cc1cd0c31 0x1fec0b1417386ce 0x1b361ab86cc82c7) (w 0x62a372c88f0dc9 0x265c4cd418b9122 0x1ba644a86e88ed7 0x1c5a37ec8a10df9)))) (q (q (q (w 0x1f6c3904717913a 0x1c9645287248e43 0x5a3a4c8990e91 0x144f140178f2a) (w 0x12fc25b86e28edb 0x5fc2c785e0896f 0x2ab425fca230446 0x1e2e08e8b068f0b)) (q (w 0x175c32a834d0c4d 0x24cc33889b30ec6 0x5c23e8c78115e2 0xd4a3fec00f0012) (w 0xcd41a847ff953e 0x205e3888af09027 0x24fa40dc3d115b5 0x15cc49f481f8772))) (q (q (w 0x30456148238ae2 0x24cc3674827800e 0x266e18b859c9123 0xeba4f1c18d05c5) (w 0x1441f74adb87b6 0x288a575c41f0832 0x2c1e2ed85e10446 0x210456f87410f01)) (q (w 0xd0c3354b3b907e 0x2cfe1e4841c967b 0x47432c898909d9 0x1b725a0c33b0a16) (w 0x2b925a1c38f0706 0x1df25a2c6cf0ec6 0xd4a3bec8410b66 0x2d1e36c85df0492)))))))) (q (q (q (q (q (q (q (w 0xd4a5a4c337164d 0x3042324b4b95f6 0x2d3e3348728969b 0xd525a8c04f0405) (w 0x1b4c3154b539122 0x9242b58b5586aa 0x1bfa5abc5df0bb6 0x244f946ff8cd2)) (q (w 0x5025acc00f0026 0x77c49f4b5b800e 0x1df63be883e96bb 0x2d7e14a80f305c1) (w 0x252a5b0c57d15cd 0x9245a5494b84ea 0x15f42ed85e10b62 0x2d8e2d988409697))) (q (q (w 0xf2a5b2c9b30cad 0x16c43294b67889e 0x26264c484ea96d3 0xd42399c7130e65) (w 0x283c32c4b6b9122 0x4744c4865696db 0x2d9457849898676 0x17b42ca865296cb)) (q (w 0x107a5b7c9b309d2 0x1440028b7193ba 0x13aa5bac3ef16e7 0x2dde32b878b0bd6) (w 0x2bc43b7898d0e22 0x2de608e833b1266 0x12725bdc5c10bbd 0xa40b64b7d81ba)))) (q (q (q (w 0xe0e1c183ca96ff 0x1d1a5c0c6e30e71 0x15da5c1c5bd0dc6 0x14da346c68d0e6e) (w 0x24c5b84537969e 0x1444f94b4f800a 0x2626285898880a3 0x16ee2dd85b9127d)) (q (w 0x12b25c2c9b30ca9 0x17042ee4b878882 0xb9c30086369713 0x142c08e8b769717) (w 0x209e063882696ef 0xe6634986eb0731 0x114a5acc83b16b1 0x7142bb44539536))) (q (q (w 0x2a6e49b86250aef 0x2e3625680ef0f65 0x11045c7c0ef0959 0x2e4e2d986529723) (w 0x12bc25580c108d1 0x16f25cbc3a1172b 0x2e663298657042e 0x2e6e218815d0f19)) (q (w 0x1eca2dec7450b79 0x1d1642284cb1736 0x24e251bc56b146d 0x2e6e29787458e8a) (w 0x1e340af8ae50f65 0x1b643b288450862 0x14143e9865b0efe 0x2e6c21788410e8a))))) (q (q (q (q (w 0x2e6e1d085628e8b 0x11520cec2c90339 0x2be24c849f015e 0x2a6a22ac40107d9) (w 0x1a4c39b877f0eca 0x18942bb86289537 0x1cde34987370aef 0x17bc2f680b508a1)) (q (w 0x195410a835288a3 0x20e417a81770686 0x15cc2b886e30fde 0x20e456b86030c4a) (w 0x1d9432d86d9105a 0x144457889b30efe 0x10a42178a9b0a1a 0x1434288882d1072))) (q (q (w 0x211431f88430c06 0x27ca54dc745106a 0xe042574b9d88be 0xff41fa8598973f) (w 0x2a6e2978a9a9743 0x19ac39d4ba39272 0x191c19b882a974b 0x20d457889b30cae)) (q (w 0x2e625d3c8430c06 0x2e323a3c6e30e8e 0x2e9c22e84b30996 0x1d1441a874d1536) (w 0x1bfa3a2c8451746 0x17b42f78451016a 0x157401d861f0336 0xe044f988290aae)))) (q (q (q (w 0x12b4255899f01e2 0x12cc3f7882d1656 0x132c3d984c30976 0x1bfe3018b92816b) (w 0x2a6e2b483c10ac9 0xd52595c3351309 0x30c1704b8d8d9e 0x96c17c89709733)) (q (w 0x2e9e19b87789747 0x12624cdc99b09d9 0x188432b4ba9871a 0x2da65b485da9757) (w 0x28425cbc375172d 0x15fc5834a118ad6 0x1d1441b457f86e6 0x2eb622085f08e8b))) (q (q (w 0x146628d851906fd 0x7ae347869f03d5 0x16625d7c6431069 0x2e2c32b4bb18c96) (w 0x26cc4f583d31717 0x1f4c32d86d915e2 0x2ece49c84b302b6 0x14545dac15b0fa5)) (q (w 0x1d145d984310f1a 0x1d1641b84310f1a 0x15942b180310365 0xb8c157829a9767) (w 0x3e40d88bb785ca 0xe8426a84ae9773 0x2eee25986368743 0xd4449c8bbd85ce)))))) (q (q (q (q (q (w 0x2f061738354977f 0x267c25680f513e5 0x2f1617386349787 0xdfa5e3c58706fd) (w 0x17b2268c4d509a2 0x160c2b14bc9892a 0x2e6e2c18b9a9797 0x2f362b183bf1631)) (q (w 0x136e26d84d906fd 0x2f3e17082b30c29 0x2f461ba8587156d 0xd425cecb9d0955) (w 0x15841714bd3866e 0xcdc1a94bd5895e 0x10345d8845097af 0x28ea228cb29071a))) (q (q (w 0x1a740f44a3b85ce 0x1d542f64bb18cc6 0x2f6e29a8bd98efe 0xb925eec1cf0bc1) (w 0x15ac2ad4bdf8522 0x2f8e17f863697c3 0x18e25f2c2bd0c29 0x86c1364be78602)) (q (w 0x2d9e2238b6697d3 0x26125f5c4b315a1 0x11245d44bed866e 0x1c6429888369753) (w 0x2fc62598bef9266 0x2f8a3c1c7831751 0x2c4c5d94ba98c1e 0x170c13485e297c7)))) (q (q (q (w 0x2fd619b8b4a97e7 0x2da25acc5c316b1 0x16ea5b4c5030ede 0xcfc1a8456f8ade) (w 0x2fe61ee841897ef 0x2ed25bbc33b16ed 0xe8c2b14bb5823a 0x10043f884fa97f7)) (q (w 0x20ec2ed8ae7160e 0xeba5fec4990882 0xe5a5ffc419077e 0x19a437886ed06d2) (w 0x13ac00f80430156 0xda624e849909d2 0x13a4376c4411785 0x20f429a85568de3))) (q (q (w 0x10644a68bc38702 0x2ccc5e184aa9803 0xf2456e8bc38882 0x2b2c5e94c039802) (w 0x12b4063815905ca 0x156c0c6897501ea 0x10744a68381107a 0x30163a288310832)) (q (w 0xf241f486ed15b9 0x20ac5bc87d3180a 0x1b3c3a288310c8a 0x1bb63bf866d1266) (w 0x1d144188c03107e 0x210c3bf866d0ad6 0x300e309863696f3 0x24ae1d2892b095d))))) (q (q (q (q (w 0x1bb419c83bd0add 0x20e43228ad11056 0x16cc41f87ef105a 0x20f423685db1082) (w 0x120c3a288311666 0x16c432b883b156e 0x210c499876f0ca6 0x15be5bc86330c02)) (q (w 0x30041e48bc309d1 0x22404189f296f3 0x2fc42b788369787 0x1ac437783d88adf) (w 0x20e42c983f307b3 0x6d2377c043105a 0xb8c603c5890afa 0x10f418188410c72))) (q (q (w 0x234070878d1052 0x128406c80ab0cba 0x106420e8a650702 0x1d1441887ef105a) (w 0x1bbc41f83cf0d62 0x12e43a2882d1072 0x12f43d98707096a 0x13ac02183c91272)) (q (w 0x11244af871309d2 0x20dc2b788331086 0x148441843cf97e2 0xf6c60045218e8a) (w 0x1dfc1bf856b0cda 0x20fc2a08b9b17f6 0x2ccc1d184570a42 0x210c41d882f1066)))) (q (q (q (w 0x2df2290c7451062 0xf3c5d7456f897a 0x18e41818be28ddf 0x2e6e12d866a96fb) (w 0x194c37382110c12 0x1df42d984350bae 0x2df42b5857d1082 0x12e425a84bd0f66)) (q (w 0x1dbc3f7882d1072 0x24e441f89330e96 0x20bc29086ef0a82 0x20d45f88843106e) (w 0x2c1c5b14521879e 0x2adc30083790ca6 0x1bbe41f883b0c66 0x155c1f383811739))) (q (q (w 0x1df649585351802 0x20fc3be856b0ddd 0x1dfc3b7866d1086 0x20c441986431266) (w 0x2f225b1c8350e8a 0x9241a989390c9a 0x2cec2cc85b10bbe 0x155c1c084190792)) (q (w 0x1d1441886ef0ad6 0x24cc3b786cf0a6a 0x2a043bf87550cda 0x190c421883f15e2) (w 0x148441a883d16c6 0xf3e5f88837079e 0x25344958051083d 0x180431d40518746))))))) (q (q (q (q (q (q (w 0x126400f83968a43 0x3042574397893a 0x14659983a300a2 0x14431dc74d1271) (w 0x20c41e7883717e2 0x11241b446ef8e8a 0x12cc3018b2e86d3 0x1bb44214b2f9086)) (q (w 0x20f42b68b2f0c76 0x211441b88410dde 0x2da2376c835079e 0x1dfc49987651662) (w 0x194c1fc8746965f 0x26cc26384c30e8f 0x20b441c8af1165e 0x2cbe30185cd0b26))) (q (q (w 0x2cc61ba839b1729 0x20d44218b2f1089 0x190c1e788370dda 0x2cbe49589f28ddb) (w 0x2de430f8b910bd9 0x24e425984cb0f66 0x14d43a28831106a 0x1d54336895f0e26)) (q (w 0x210c422883d0efe 0x17b430f877c9677 0x24e425980b50882 0x1d144188b3b09ca) (w 0x1dfc3aa866d0a6a 0x18ec4218845107a 0x1a4c37540b5907e 0x1bb437780b48dd7)))) (q (q (q (w 0x2e6a05ac3cf106e 0x64c2ac43cf84ae 0xa7c14245738ae6 0x173c1c08556850b) (w 0x1bb601481b28b9f 0x1bbe371875d0c15 0x10d43aec2ab08ee 0x1df621c86590ca6)) (q (w 0x107259dc3c10831 0x3dc2564b6387d2 0x1d743294b6988c2 0x18f405a475d8cb2) (w 0x24cc3b7877c96f3 0x20e45bc883f0b66 0x2d42f28837105a 0x55a3becbef1082))) (q (q (w 0x4541e4841b0952 0x118427584e91786 0x10f43c68b8f0882 0x1ecc4af87131082) (w 0x12cc30e874d0996 0x18fc41a87451062 0x2d441b8bef0efa 0x1df620085da8e9b)) (q (w 0x1dc25bcc57d129a 0x17dc5fd477187be 0x17de2be8b1d1666 0x12b431b82d70bfd) (w 0x2cba5bec4590c1a 0x161c5834b2f8ee2 0x11842564b9186fe 0x2c7e1b98b1e9737))))) (q (q (q (q (w 0x2c1c30781cf16b1 0x2c7431c85db0bc2 0x18fc1f74b598afa 0x2e441ba83af16e6) (w 0x27cc3b88b9096e7 0x72c41d8b6916fa 0x211431e85f7105e 0x1d1441884b31256)) (q (w 0x11842ca891c96fb 0x20d43b88b2f0de2 0x16c42ed856b0c7e 0x20b441c83b90eba) (w 0x1c4c499876f0bca 0x20f43bf866d12be 0x12cc31e883f0bee 0xfc43a28831108a))) (q (q (w 0x190405f89728de3 0x183425686370bfe 0x2df43788b9108b2 0x20bc31e81cb1076) (w 0x20c442284b30bee 0x6405144598e8a 0x1e34334805b0036 0x20ac5da8121023a)) (q (w 0x19e43f7882d0c82 0x12542b582490ab6 0x13b42ed85df0896 0xf2420085b709d2) (w 0xebc373875d106a 0x20bc1b983f115b6 0x12e42f2882d1072 0x2dcc41e8833096a)))) (q (q (q (w 0x19f43b787130cda 0x2d64499895f0efe 0x20ec417863d107e 0x20c442284b308b2) (w 0x2d441b8bef0e8a 0xde426e40198e9a 0xf24602405b86e6 0x187c19d899b0fa6)) (q (w 0x2ab42d886530cb2 0x19b430e883b0a62 0x2bc454087110efe 0xdcc1cd8aea8147) (w 0x1c643b780a30897 0x20d441f89330d9e 0x190431f863d1056 0x1463a2883100a2))) (q (q (w 0x18ea051c401097d 0x1df458344598c3a 0x28e0518aac892b 0x2c1a25fc0ed05c1) (w 0x18fc31e8aeb0782 0x14422c44dd86e6 0x1d3405a883717e2 0x251431540198032)) (q (w 0x1c04387836880a3 0x2fea05ac5310e32 0x15ac58343698afa 0xe041ed855708b3) (w 0x13ea2fbc41f083a 0x155a31dc4b1082e 0xeec39b46798776 0x1bc63b1867d8c4a)))))) (q (q (q (q (q (w 0x25d407a845f0c75 0xcdc13e8a7c8e6f 0x3f44148acb0e9b 0x1cdc0ab815901b2) (w 0x1cde323882b0256 0x2ff23b8c43d1081 0xe9c2be895f0e0e 0x15042be85630702)) (q (w 0x56c3c68771105e 0x14543e987371066 0x190c3a2883109fa 0x642818843106a) (w 0x105c0ab491d906e 0x251622080d909f6 0xa2c27086170921 0x3cc06780c902b2))) (q (q (w 0xf6c4ba81b306fe 0x107c2c0802909e6 0x20ec2b185690832 0x15fc41785410256) (w 0x251424c40cf8c86 0x1c040678381093e 0x247442286030de2 0x173441688390aaa)) (q (w 0x4ac0ad878d0ee2 0x14543e987371066 0x20d43a2883109fa 0x140c28685111086) (w 0x167a067c8370032 0x106433483c903ce 0x2b5a0f3c3810726 0x2ca400e81bf033a)))) (q (q (q (w 0x79c2ae8557093e 0x25d434d87390152 0x10ec2fb86e70dc6 0x1dfc3838a810cda) (w 0x20f429a895f15e2 0x1fbc4168839019e 0x173441f86471056 0x20cc0ad878d0ee2)) (q (w 0x13f428a87d30e6e 0x20d432187451062 0x140c28685111086 0x1eca067c8370032) (w 0x20cc06784bd02b2 0x1d1441884fd0e6e 0x1f4c28188351086 0x18fc41b80190a2a))) (q (q (w 0x20dc00c8503106a 0x33e046841e8033 0x2cca0cec47f08d1 0x6fe1d184af0182) (w 0x79e06280bd15d1 0x13862b183c5129d 0x18e2279c7070ead 0x2f2a2bfc585060e)) (q (w 0x71c0d9439d873a 0x1a6e20084188c2f 0x1b3c31585d506a9 0x1bc63bf89330eca) (w 0x127239bc39f083d 0x112424c47458892 0x155c51b85988ee3 0x20be30189a28fdf))))) (q (q (q (q (w 0x12823a8c9330ea1 0xc72418c4e913ae 0x191c415491d8ce6 0xa0c35986e6928b) (w 0x1ace33a831c8507 0x2ada4b9c57d0ac5 0x122430a499b8c7e 0x275e15e86349347)) (q (w 0xb7c17180f30535 0x2ade21a86e6946f 0x5b2565c11d09d5 0x2132594c02d0182) (w 0xe942574b2f8862 0x198c34e81ec96b3 0x2dce21e878e8d3b 0x2fb25bec15b0f1d))) (q (q (w 0x10bc4264b918a06 0xfec23c82a6973b 0x5240a381c10426 0xa9e09287f48427) (w 0x11e642684330f1d 0x1e3a5d7c43110a5 0x260c0458bb58862 0xbec4304bc39052)) (q (w 0xbe415281769793 0x3bc3da4217842e 0x2f2e43089b10996 0x10825f1c33b0cb1) (w 0x2e7442e4bed89ea 0xa9e09382a6973b 0x217257dcafb17ad 0x2ed25f7c85316e6)))) (q (q (q (w 0xbd45fb4bb582b6 0xd44154865697e3 0x9343314bf7867e 0x25dc5eb4bfd8496) (w 0x14145954c05866e 0xcc417983509657 0x92c12681769813 0x24a61ee89289817)) (q (w 0x941e181d70c71 0x4c00787f4981b 0x180c2f64c0f90ae 0x20a40478b729823) (w 0xa411e861696e7 0x262e282898a8c2f 0x90a607c009181d 0x3940ab4c1384c2))) (q (q (w 0x6dc1234c158272 0x27541234c178e9e 0x8141204c19848a 0x30760d285649837) (w 0x107a60fc5a70bbd 0x2ebc3c74c21813a 0x2d3623f8b4c975f 0x308e09d81370fe9)) (q (w 0x2d52607c857181d 0x156a5aac2510ada 0xbec2b6862b0e56 0x30960e681b68e57) (w 0x2832613c1a50481 0x135c3e14c29823a 0x296a615c2ed1376 0xa62616c6c10ede))))))))) (q (q (q (q (q (q (q (q (w 0x2ca42574c2f8566 0x191c4364c318956 0x30d613085de9867 0x266261bc6ad0465) (w 0x8a4045879d0866 0x2d5c17189ba9873 0x158452a84e30222 0x30e447285db16c2)) (q (w 0x190c243837f080a 0x222c09c84b309f6 0x12b41df83ad11be 0x2a0c22f80f50962) (w 0x1dac04e8a290122 0x30ca5abc0970452 0x1da436c8351066e 0x15f452a89b90c56))) (q (q (w 0xefc1d684b30ad6 0x117c07a84ad0962 0x1dac04b80911506 0x1da604e8a290452) (w 0xb8a61cc64307d9 0x1da42718a530222 0xeb43be8b350ac2 0xefc61c840106f2)) (q (w 0x117c07a84ad0962 0x8a43b580971506 0x2d5c048809d1452 0x2664045879d14da) (w 0x3d455447698452 0x306427a873e8ed7 0x2a0c07d8157027e 0x29bc3b583e307c2)))) (q (q (q (w 0x190c60c43e39452 0x2a0c09f873f0efb 0x29bc514876b027a 0x29b651484f70ed2) (w 0x36453ec2ed14f9 0x294413e80ef0f86 0x3f45298a290c7e 0x29b40ab833714de)) (q (w 0x29b65148c330ed2 0x263c554c3e714c5 0x269617689a496af 0x12ba619c9a706a9) (w 0xe945578c3b833a 0x27044ec8c16987b 0x8a407e80fb01ea 0x25a43b4886d14da))) (q (q (w 0x263c3208c3c987f 0x30fc0ab8a8d0276 0x21b4536876912d2 0x310605f8170987f) (w 0x30fe4368647187d 0x30625abcb5714d9 0xbc0168ac114e2 0x812621c00501f6)) (q (w 0x306460b81b702fe 0x1da420f8a6c988b 0x90c1248bd6988f 0x23942d9859d03b2) (w 0x1ad43a086cf160e 0x239c13e82d30d76 0x311462385610c7e 0xf6c4718c19031a))))) (q (q (q (q (w 0x3406c83c914e2 0x2d5c079885301ea 0x29b461f83131886 0x2d5e5368a630ed2) (w 0x2b023bec3130ef9 0x311e3be803109f2 0x55c09e8139131e 0x30fc536876916ae)) (q (w 0x305c0298c4496af 0x312e4a981569893 0x29a626c76914da 0xbfc0b0801304be) (w 0xfbc1bc840309c6 0x12b40888025083a 0x30c06281a305c2 0xe6c0b68c49024a))) (q (q (w 0x237c20f83a50746 0x30fc1898a6d1116 0x1da40ab8b5712d2 0x1da40ab8a6d12a6) (w 0x91c0298c189893 0x30fc1898c49189f 0x23a2624c76902ae 0x24a447284d10e56)) (q (w 0x4443e1816104ce 0x12c425683810966 0x3145498c1705c2 0x5b40f381250186) (w 0x25a4536888b11be 0x3134624815716ae 0x24a63b48243031a 0x312449485ad0839)))) (q (q (q (w 0x29b45ab89691426 0x76460249298ed2 0x9141238c498492 0x1da40ab81151252) (w 0x15c5314929987e 0x25a407a898f048e 0xc4c4948c4316ae 0x1da63b48a6d187e)) (q (w 0xb4435a86cf17a5 0x3bc3e180d905da 0x2d5c4b480fd10a6 0x1da40c68c3f1252) (w 0xbb44d383508ed3 0xefc1d64929866a 0x29b625884ad134f 0x10cc3ce4b5788be))) (q (q (w 0x31361068a2c987f 0x143be84f70e7d 0x3ec0ab813f10ce 0x28a404b8525114e) (w 0x1ef23bec7690a4e 0x55c06c80ef134a 0x91c401824900a6 0x149c453876b048a)) (q (w 0x1df451487690a4a 0x287426b8a54934b 0x149429388a702c2 0x295459a8a74943b) (w 0x190c1f68401105e 0x14643de84fb05da 0x294419b8a1d02b2 0x28a453d84b30f2e)))))) (q (q (q (q (q (w 0xefc1d68527115e 0x2a0c22f84b1095a 0x244045815102a6 0x149c453827d134a) (w 0x1df451487690a4a 0x191c43349a594a2 0x28a43b48527134a 0x2a0a4d2ca290c7e)) (q (w 0x2876514813d0272 0x158421e85e11169 0x8f41df8797075a 0x1dac25884ad0116) (w 0x229c0b680f508be 0x28a43b485250a4e 0x31463be89a514f6 0x281652a8a991409))) (q (q (w 0x10145b08c250bb5 0x281426883e309f6 0x9f416986b50ec6 0x28a4457863f14a2) (w 0x26940c682c314f6 0x229c25284b301b2 0x55c3b485250a4e 0x1df450e8c510122)) (q (w 0x29542658a0487c7 0x12ac2b08b0a940b 0x28a41bf8457160e 0x15f4612445794f6) (w 0x2f4422b83791336 0xb4c35a8763140a 0xf8c31f8a5104fa 0x6341618a29115e)))) (q (q (q (w 0x3bc3de80d9134a 0x2874628809102ae 0x219c29288a70efa 0x1e5c53a87690a4e) (w 0x1f721f1c7690a4e 0x219c1f1815b1252 0x149445380ef0f7a 0x3144048815701b2)) (q (w 0x1df450e89a5031a 0x28a432187690a4e 0x13ea1f1ca290c8e 0x138c1bc848707da) (w 0x6b417185650c62 0x12c425683bf075a 0x24404b89c508be 0xf8c52980fd02ae))) (q (q (w 0x1da42928527114e 0x28a4321863f0a82 0x6ac60c43ed94f6 0x294c09e8151143a) (w 0x28a4321864707c6 0x1df60d682e288af 0x12b41df8111075a 0x25c4e2845f0962)) (q (w 0x115c0ab83ed0122 0x28a41f18a5301fa 0x1da42938525114e 0x3e4554898087c7) (w 0x1da429280fd01e6 0xfb61f1809d02ae 0x21a222bcaa907c5 0x24a619b88af8c8e))))) (q (q (q (q (w 0x24a453e827d115d 0x1efc1f6884f01b2 0x55c22b898101ca 0x149446483e3013a) (w 0x91a1f6c63f0ed2 0x2b02494c16f02da 0x24a24cdc36106c6 0x27422b83ed0ed6)) (q (w 0x55c51283e31336 0x26da1f6c3e3013a 0x266c09c8929188e 0x2741f6813f027a) (w 0x13d4560445787c6 0x310c22b83a5155e 0x4fc09e81391252 0xf8c4cd809d07da))) (q (q (w 0x115e04e8a1287db 0x4441e180a702c1 0xfbc4ea82e10806 0x1d4a1e1c5ad188a) (w 0x235c009872b05fe 0x5843e0826704be 0x90c0c682e10222 0xf0c123874f182e)) (q (w 0x12c425683810966 0x49406180c51526 0x271c02a880b03ce 0x22ec22b809d02ae) (w 0x148c1f688d10a4a 0xf8c53183e30ed2 0xe8c02b8c1680ab 0x202c1e1c41f083a)))) (q (q (q (w 0x115c02a80fd01ea 0xf8c04e85251176 0x1563b4852307da 0x6ca1f1c2ed1865) (w 0xfb62b18569039a 0x238a27ac4010839 0xcd41a9472b83c6 0x15045fc837e8ed3)) (q (w 0x28166158852934b 0x290a4efc9df06fd 0x25dc3b44a43827a 0x4ac43687e3066a) (w 0x21b23b4c115027e 0x1cae32386430e56 0x15a254cc5330b3d 0x6340cb88e10752))) (q (q (w 0x9f41728a52955f 0x1b0c18c4ac184ea 0x15a25b0c2330d87 0x163431a4c2b8746) (w 0x31161d183ec9887 0x157429a86430e91 0xcec18d86c70e62 0x28f651e855c988f)) (q (w 0x311e0cb827d188d 0x1ba25f6cbed0961 0x2fb41c083a3188e 0x27143fa863f0dfa) (w 0x4e43f887210ff2 0x45409f812b027a 0x72414d82e08fe3 0x2fb65db81b50302))))))) (q (q (q (q (q (q (w 0x24f261dcc3b0961 0x1540a787f112a6 0x1541288836988f 0x6640c78a2c98a3) (w 0x30a419d8a68945b 0x239c2ff8a030c02 0x2a4c2c98a570396 0x1f8c4668055106e)) (q (w 0x51c08282cc94d3 0x135c34586b90f86 0x274447486c90d8a 0x203c13e86030f16) (w 0x142c19d863d11ce 0x23340a784ad022a 0x238c02a8837032e 0x4543f1885314d2))) (q (q (w 0x1545618a93139a 0x4160a784b10702 0x8641dd81c5127d 0x1964156847d07f6) (w 0x51c0a482cd0cae 0x1a2c35c876f0ab6 0x1b2436286c10e62 0x236413e831b0d8e)) (q (w 0x235428a833b0c7a 0x221440488cf022a 0x1542918835032e 0x18046168a0c828f) (w 0x295c0e588d90bfe 0x1f8442881470b26 0xe040828523106a 0x3145498ac30962)))) (q (q (q (w 0x79c54681250186 0x1543f88c47001a 0x284c0a789cd022a 0x51e1298790820b) (w 0x30ca0a4c10502ad 0x1abc429819718a2 0x36402a8837020a 0x214c07787c305da)) (q (w 0x4140ab81050d5e 0x3bc1f187c0829f 0x65c29180d904a2 0x53c2918055106a) (w 0xf8a0e5c10502ae 0x25120f3c19704a2 0x18fc53e884304fa 0x79c3c6815b13d6))) (q (q (w 0x86606c8055087a 0x26cc55286430f91 0xab612883530da2 0xab419b86470f6d) (w 0x3bc02a82190f66 0x1ec40f389f28433 0x86427e827107ce 0x3d406c814f00aa)) (q (w 0x4140ab80fb01de 0x197c3fa41cb8396 0x148c42880f501f6 0x41435781cb029e) (w 0x17c20a7c10502ae 0x1ab411841cb9462 0x1e74291879a83cf 0x1f0c29187c08433))))) (q (q (q (q (w 0x20dc291883484e3 0xf8e13e82cc855b 0x15342a78bfb11d9 0xfb41f3817287f7) (w 0x1ba223ec3a30e5e 0x154357847d0cbe 0x53c0ab876b01f6 0x148c428472f820a)) (q (w 0x15415647b390a6 0x1cbc4ec8a92855b 0x128c20f414f829e 0x239429188d68e5f) (w 0x239c29188d88fe3 0x107c1cd89de901f 0x2ac42ce48ed8022 0xfa454a81e30462))) (q (q (w 0x2a04156841d0792 0x156c39a872d0d5a 0xe041d18a93032e 0xab408286af0f66) (w 0x3d449e814f0fe2 0x107c2b5814901f6 0x274617682d0928b 0x14d42ac87310d76)) (q (w 0x203c6228a93032e 0x19143208a950a82 0x1542b589451516 0xab408286af0f66) (w 0x44077827101b2 0x52407d80f5127a 0x236c29188e88d77 0xde45b18b06928b)))) (q (q (q (w 0x1fc407a893d11da 0x3ec35d89a1029e 0x180c40741498292 0xf242cf414f8c7a) (w 0x28f418c46bb8842 0x293c19d853504fa 0xb4a476c90b1222 0x14d413e859f0d6e)) (q (w 0x1fe437e81e3032e 0x27cc3fa87490dd2 0x18fc20e83c907ce 0x3ec23e86430c8e) (w 0x52435780d901ea 0x4140ab8055020a 0xf141e084ae820b 0xea42088a968293))) (q (q (w 0x29442a084b1155e 0x190c31f84f7159a 0x1545678a7b00ee 0x28a409f886d143a) (w 0xbb452544119156 0x1e740ae87c3066a 0x4fc43681150822 0x1cac514812b0fc6)) (q (w 0x28a40ab8055159e 0x1cfc5db4411820a 0x294c23ec63f09ee 0x55c09f8a1d0822) (w 0x2872208c1051452 0x28a40ab813f08fa 0x295c54b447d820a 0x294425883810752)))))) (q (q (q (q (q (w 0x190c31f84f7159a 0x45402a8acf1452 0x219c23e8a53143a 0x55c09f84110a4e) (w 0x28a43b581051452 0x149c3e14411820a 0xad4184447d8f7a 0x29f235bc63715a6)) (q (w 0x149c45a476b866e 0x9f43b5493d91ca 0x191c543863f14a2 0x294c077847d1452) (w 0x41420880d901fa 0x295431885e2820b 0x180c171893d095a 0x6342d885b30882))) (q (q (w 0x166c2f985ef0492 0x1d043aa8233046e 0xc6436386c51326 0x78c082815300da) (w 0x104619b8055159e 0x9d456080291585 0x4140a980550822 0x1b0a208ca970a6a)) (q (w 0x10445298a5904fa 0x41403681e3066e 0x104654b8055159e 0x12c4256802b134d) (w 0x1dae3238a868d87 0x10465148a510822 0x117420886431599 0x28a408281530d86)))) (q (q (q (w 0x269e1d9855a8823 0x277e5f68029176d 0x15a24f5c4b3173d 0x189a4f9c0290056) (w 0x149c3cb4a0d8c06 0x2f5c3b545278f3a 0x1fc293824f1452 0x1daa50ec055159e)) (q (w 0x1b3c496823303c6 0x1fc293824f143a 0x28a402a8acf00da 0x1502293cacd020a) (w 0xac4f984b108ba 0xbec417476b939a 0x15f419b8a55143b 0x191c52885e1150e))) (q (q (w 0x117c25684b30c7e 0x574052847d1506 0x154293876b013e 0x414514841102a6) (w 0x1a92208ca290c86 0x2b3419b81e304a2 0x1b43238643150e 0x1545678a29020a)) (q (w 0x1cd2208c411127a 0x78c51c447d986e 0x191c3a487f90a4f 0x2a2400b89750c86) (w 0x264046809300da 0x2a3a3b5c1050822 0x23e447387a915ce 0x15742ad85350ad6))))) (q (q (q (q (w 0x78c52c86a90cda 0x414208808d00da 0x2b24476493d832e 0x1b2c166855b0c02) (w 0x26cc35c866d14b6 0xcec13e86a70d52 0x9241298a2091db 0x10143f388ed046a)) (q (w 0x238c3d2837f0a32 0x15449e88f11212 0x2340a989cd00da 0x18fc32381050822) (w 0x21da476c19709fa 0x8d412482530bbe 0x10142ae87350d5a 0x28bc43c837f0a6a))) (q (q (w 0x65c476887110ea 0x4140a989cd00da 0x18fc32384110816 0x17cc21d8a9c91db) (w 0x15ac600872d1462 0x181c21e884115ce 0x9f41f887d30cee 0x1e341bf85190a6a)) (q (w 0x20ec415883f1086 0x23b441c882d106e 0x54c4e6849300aa 0x13940828411011a) (w 0x13c427e863f0c8e 0x2d84519890089e3 0x10143f2833b087a 0xdfc28c81e304fa)))) (q (q (q (w 0x21cc3d188ff1206 0x13c41fd88e1107a 0x2344e6806d00aa 0x121c31f86470152) (w 0xe6c1c081510c76 0x117c25684110962 0x13c608281530ed6 0x15ac124847d0aad)) (q (w 0x10f442e8ae70bbe 0xdfc0f18535080a 0x216c423885f10a6 0x215c414878f10b2) (w 0x2344e6806d00aa 0x18ec243863f0c8e 0x12c41cd838102a2 0x1dac22f84ad0822))) (q (q (w 0x1016278810502a6 0x1e84478852710e1 0x4440b085191076 0x12b41cd840505c6) (w 0x117c323863b0962 0x27340a8806d00aa 0x414208808d02a6 0x138c25641518ed6)) (q (w 0x11f614a8ac2880b 0x864156806d0a4d 0x2a540828411011a 0x93c11a44f182a2) (w 0x157439a86ad0c77 0x12c40cb86778702 0x1b414880c70f66 0x23410c82ad02a6)))))))) (q (q (q (q (q (q (q (w 0x19da396c1050822 0x1044046821900da 0x19de1568197020a 0x94c3f8869b0bbd) (w 0xb4234dc2ad0492 0x9c4173839501b6 0x1ac426b86350db6 0xd642b583b7128a)) (q (w 0x152c30086030c0e 0x19b42f6855d0ab2 0x1a9c3548a310d72 0xdfc1f8869b046a) (w 0x12c4257844108fe 0x2b0c3d981970cee 0x190440785350e5a 0x2a5422584f11516))) (q (q (w 0x268415682191526 0x1b4249805502a2 0x2342058153139a 0x1dac08284110132) (w 0x1fc4500837e81b7 0x273412482530d36 0x23410c82ad1342 0x12bc258847f0822)) (q (w 0x13420a8c10502a6 0x17c40a7894517f2 0x54411a86a71462 0x2b0c3d9819704fa) (w 0x12c42578441018e 0x54c4e6806d00aa 0xab44d0876b0132 0x203c54981050822)))) (q (q (q (w 0x190c3228a8b0c7a 0x9c61278bd6829f 0xab449683958d9e 0x1914545808d0432) (w 0x104408280db0c86 0x139c44286668897 0x152c304831b02ee 0x2b0c32a865904ea)) (q (w 0x1b044d987b30b62 0x65c0cc818f0b5e 0x7840ed86cf0da2 0x9c411a816703b2) (w 0x112c1278a39066e 0x203c545814f082e 0xab410c8a930a7e 0x36c321863d0c8a))) (q (q (w 0x1b402a876b0152 0x104404c808d02a6 0x5244d240db820a 0xfec257847f0bf2) (w 0xe8c57485690ace 0x54c4e680db0aaa 0x54206dc1050822 0x2a2a0a7c4110746)) (q (w 0x15042f9827d0c8a 0x15416183ed0a66 0x118440784410746 0x264049816d15d2) (w 0x28c40a989cd0822 0x6340a782350d4e 0x41403682ad01b6 0xb8417386d4829f))))) (q (q (q (q (w 0x2ba4063814f0f66 0x36c0b6818d00da 0x54c4e680990126 0x10440468219055a) (w 0x185431a414f820a 0x172c2b68379128a 0x2a542d785e10fe2 0x6342ae855b0a6a)) (q (w 0x7340e4828b1526 0x5fc14881ff038e 0xa54407853f036a 0x31c25884170702) (w 0x1540a781b91586 0x26404980db02da 0x4142088153139a 0x94c2f087f082a3))) (q (q (w 0x54439a86ad046a 0x53c0da81cd038e 0x1b402a82ad0432 0x26406d818d011a) (w 0x241a0a7c1050822 0x21dc3d388410a4e 0x21b421e8a2e82a3 0x24b43678353066e)) (q (w 0x17840a88a9f0816 0x2ba40da81cd038e 0x53c323864308be 0x26404980db02da) (w 0x10440468153139a 0x63e02a810500da 0x63c11a8aed106d 0x71c2f08a9f02a2)))) (q (q (q (w 0x190c57481b5039a 0x5b40a7845f0c8e 0x23404c80db031a 0x54c4e684110126) (w 0x36e02a810500da 0x15606d80551339 0x41607c80f31301 0x10720a7c1d900b1)) (q (w 0x78c462815194e2 0x36c53783350d4a 0x29ba0c7c05504a2 0x22ba0a8c0db02a2) (w 0x2340ad87df031e 0x25a4537843d0f32 0x4020c7c52501b6 0x25a20ccc005001a))) (q (q (w 0x55a0ffc0db0c8e 0x17a432a4219820a 0x26cc18c859b055b 0x1b3c36886c1140e) (w 0x23242d98bd7066e 0x50c0b044118c7e 0x1f409180a1082f 0xc076867b0d0a)) (q (w 0x2c4427807d8cc2 0xc6400d8197007a 0x24b43608231063a 0x13944cb83530d9e) (w 0x2204402805512d2 0x78c208444b81b6 0x7fc4db8151118a 0x14940c7806d04a2)))))) (q (q (q (q (q (w 0x54602a80db12d2 0x63e06d863f12d1 0x1b1c3a08b3f0b39 0x29bc5b0831900da) (w 0xcdc0a88c5101b6 0x7fe2d9805503c6 0x7fc13e818f11cd 0x36c4b4864311c6)) (q (w 0x63e0a8885302a2 0x454058807d02ad 0xc74036803d0036 0x265c11983190462) (w 0x15406d896909ca 0x24b40c7880d1112 0x31441a986cf0d82 0x310203ec33702a2))) (q (q (w 0x63e17182df01f2 0x36c4b4872b00f9 0x26da03ec15100aa 0x36c4b4807d0c8e) (w 0x231c29288e480fb 0x238203ec07d01b6 0xf0420f4151832e 0xcdc4db41ff960e)) (q (w 0x104606d89690c8e 0x2384273c57d0ac9 0xb3c0c681971372 0x22f403e80dd05a6) (w 0x18fc321888b0a82 0x104418c86c50d72 0x1543958647136e 0x137a278c0db12d2)))) (q (q (q (w 0xe7431a86390912 0x1f406d8a6f0afa 0x3e40798a448a4f 0x2f3a2fcc1530b97) (w 0x18d431c80ed09b2 0x18fc03e857d0a4e 0x55a26cc0db12d2 0x93c51c876900da)) (q (w 0x26dc0ae80ed0f3a 0x25a402a872b0c8e 0x1cc42fb452781b6 0xc6424b86c700da) (w 0xb841718275031a 0x191c4db8a6f00fa 0x104402a872b117a 0x239c32188e30a6a))) (q (q (w 0x17e406d89690c7e 0x150453784d911c2 0x25a431f86431116 0x9c43ce407d81b6) (w 0x1b043e186cf02ba 0x26dc13e831909e2 0x239c02a872b0c8e 0x104406d89690c7e)) (q (w 0xc3428122892f 0x28e403780730286 0x2224272879d02c2 0x125c4298527101a) (w 0x1b0418c8281149a 0x1cac20883510d9e 0x239c32389b700aa 0x50e06d89690c7e))))) (q (q (q (q (w 0x50c04685cb02ad 0x26dc5378a4d022a 0x25a402a872b0c8e 0x50e24b885301b6) (w 0xb9c17d807d11d1 0x214c29387c30286 0xf9c10c407d892e 0x50e046841d09f2)) (q (w 0x584095844b02ad 0xbec46584d91186 0x18fc44185410f7e 0x28e4036824f066e) (w 0x78c53781430f32 0x190c03e8525118a 0x36c4b48647136e 0x3b40ab421980aa))) (q (q (w 0x30140368219022a 0x50c3cc824f1472 0x149446281e314de 0x26dc02a864300fa) (w 0x86606d89690c8e 0x57436083950f31 0x213c13e8a5d0632 0x78c31f88c90432)) (q (w 0xcdc02a8643118a 0x1f42928647136e 0x8c210cc0db12d2 0xb7c3cc818d049e) (w 0x9d413e884f0286 0x1b3c49686c10632 0x2324537821906a2 0x190c46281e30c7e)))) (q (q (q (w 0x191c4db833700aa 0x36c4b4807d0a4a 0x3b420b81228433 0x1b400181570d0a) (w 0x1e6451c806f00e6 0x9f4140884f0286 0x1b3c08a86c10632 0x8641738351149a)) (q (w 0x20142728a6f066e 0x78c31f88c91102 0x190c03e8525118a 0x25a432389b700aa) (w 0xce418c400381b6 0x264504405584ee 0x36e0c68ab280fb 0x27720a1c3c113b9))) (q (q (w 0x14d42f74219877e 0xa062c385da84ef 0xe5647284310f4d 0x26aa208c6ab046d) (w 0x5444294417832e 0x112e5d7884c82a3 0x240224bc3450fc5 0x145429844d9885e)) (q (w 0x149e0c08c4289e3 0xcdc2e5ca850cb5 0x7a433386a08bf3 0x3c00486fc8c0f) (w 0x243fc466191f2 0x90233bc871001e 0x3c004816f02da 0x1345bf467b8316))))))) (q (q (q (q (q (q (w 0x1e42342c2430482 0x1a86433869b8862 0xa6233bc0130ced 0x19ea14cc32d0c82) (w 0x4dc0ab467b8026 0xcac12346a781ca 0x24404b817c8d53 0x1b160888b8e8d57)) (q (w 0x9021d5ca9b0755 0x1192363c1cf0392 0x12bc23246d58902 0x91c0f98c188e57) (w 0x1cd604b81568e5b 0x91a3b4c43114e9 0x4dc4c7476b8356 0x1e423c6c86d0276))) (q (q (w 0x1ece43b87a1887a 0x27a3d0c15d0f41 0x235a3e9c6c3035a 0x1eb23f8c8a9085e) (w 0x1f02407c7ed0996 0x163a415c8db0996 0x177c2c841498292 0x21b428287d6906f)) (q (w 0x22c04880169073 0x10bc3d3483b812e 0x20fe07d8734907b 0x2712420c4311115) (w 0x6ac17248af81fa 0x6fc3188bfa91db 0x1fc04289c4837f 0x5340b0493d81fa)))) (q (q (q (w 0x25a619382e4928b 0x55a4bac02b02ad 0x27c0ab49979882 0x25d607d8974933b) (w 0x1e6a4d0c4310f49 0x26ae45489a58862 0x22e44dbc4310f55 0x140c28a87e09373)) (q (w 0x282621888a89403 0x243a510c603116d 0x180c4844a2992b2 0x28ce30187a8945f) (w 0xa6251cc6411875 0x1d1251ec32d017e 0x14d442c47058e0a 0x292e21e8786948b))) (q (q (w 0x1e1c3e184310f79 0x22ac61f88e4949b 0x294e218879894a3 0x1da63b4883d0f2d) (w 0x2804501483d94a2 0x29460d782449407 0x15042b24a5593e6 0x91252bc6450c82)) (q (w 0x14fa52cc027005a 0x2c8229fc5af0c7a 0x16be31a8637078a 0x12241ba8b210c71) (w 0x207a52dc5af0c2a 0x8440e082a507ee 0x207e2eb86550ca6 0x81252ec23905bd))))) (q (q (q (q (w 0x5fc3638245009e 0x175a0e4c1cf0392 0x29be1288a698ada 0x1782538c57d0bb9) (w 0x9942f04a758b12 0x2bc4540859a94f7 0x2a0e1e884ec94fb 0x11a45ca80070759)) (q (w 0x2a260018b90950f 0x1b04119803d0639 0x1592496c1e3125a 0xffc5754a8b8b0a) (w 0x2d4a1ffc3af13ba 0x25043c04a8d85da 0x112441849418a6a 0x89611285de9063))) (q (q (w 0x1f0a547c16d031d 0x23a2549c4bb0982 0x2a5654987cf097a 0x2a5e45e84cb0f7d) (w 0x5b254ec3c914c5 0x232a557c139027a 0x229a559ca95152e 0xb7a560c7bd097a)) (q (w 0x27144c04ac98566 0x12ac1e08b0a959b 0x238c25e87c8959f 0x1f3425e88e695a7) (w 0x2bb621787ca95cf 0xf0a59fc04f0481 0x2cfc12243c3812a 0x1d1427985f2967f)))) (q (q (q (w 0x73412244f38892 0x4dc5664b6183a2 0x2dfe07e86af0276 0x7fa5c8c143083d) (w 0xfbc20e41ff86e6 0xf0431c4b9f86e6 0x3cc4ff4bcf8956 0x27de04889f693ff)) (q (w 0x300625986391565 0x18ca602c6451131 0x154c1be854f09be 0xd9c2a0437d86ee) (w 0x2ca61b28b288a83 0x1722252c4a51699 0x153c59045c98aa2 0x41607e81049643))) (q (q (w 0x1ff2549ca93152d 0x14a43a247fd8026 0x2a5e0f98c128e8b 0x2f42476c0ff11d9) (w 0x13545e74b4d86ee 0x114e1ae8452979f 0x1bba5dcc0071771 0xd6c1ec46ef8a96)) (q (w 0x1e0e295878287b3 0x181a1e1c0050785 0x27f42d7460782ce 0x2b6e1b98ada8b5f) (w 0x28b22ddc5490b75 0x151c4114a2d82ca 0x1f4e01487d29047 0x1ff205ac5230169)))))) (q (q (q (q (q (w 0x14942b747fd8316 0x1dc629487708adf 0x28e2598c4d51661 0x148c5954a398c8e) (w 0x206e295881a9657 0xfaa418c5291061 0xcd43bc43eb9872 0x19de438867697a3)) (q (w 0x1562616c1ab176d 0x145ad4c338a6a 0xc42b08c2496b7 0x1e2421887dc9873) (w 0x30fe10f82049877 0x30fa621c44109f5 0x288a61fc241167e 0xe342ad4c4786e6))) (q (q (w 0x2b560798ad498a3 0x1e8a5c4c56b1711 0x1c0da4c538862 0x15442ee4c558536) (w 0x17ec2a04c578a9e 0x316615882e08bf7 0x177a62dc3ad095d 0x9c1714c5d987e)) (q (w 0x311e623858e98bf 0xb92630c1ad0b5d 0x2772631c0f3052a 0x319e6108c65973e) (w 0x1502634c0570839 0x2a6c2c845ab8b56 0x3cc0b745918aca 0x31b607982e498d7)))) (q (q (q (w 0x22e2637c4330f55 0x10bc3ce4c718862 0x31d656a801298e7 0x18d22bccba50af1) (w 0x277c3574c778afa 0x26439b4c7981fa 0xe4c1c484428e6f 0x63c0d5816c98f7)) (q (w 0x3cc07c892898fb 0x320604d8a2498ff 0x320e31a82b305c1 0xa343078c6105bd) (w 0x240c2b68910990b 0x32260098928990f 0x2400780130e49 0xeac2b44c8b91fa))) (q (q (w 0x2e660798b988757 0x27463e8c7f137a 0x3cc0ab4c8d9336 0x260408289cc991f) (w 0x1d1445e4c918016 0x180c4644c93919a 0x325e1e8859e992b 0x3082308c6110bfd)) (q (w 0x7cc1204c998702 0x32761e380389937 0xb8264fc08f014d 0x11242f64ca181e2) (w 0x3c00981729947 0x1ff2652c54d0012 0x4c0b64ca78512 0x32ae301890c9953))))) (q (w 0x1fb4656c50b11b5 0x32c61068bb0995f 0x2182022c167008a 0x2cec2c64cb38c06) (w 0x2afe55f8bfe9677 0x189a5ffc23b0839 0x99c1214cb58ada 0x196f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,11677712430),(17,109962371203209),(18,109412682498185),(34,247610677466957843638193053736),(40,544992735825428536),(42,1414162722278776874),(45,136354006221005),(62,15503843463),(81,74962293200719308780036296),(87,6937420966373282454330931436748870),(90,156547503123621811077211596800599509188642),(103,13893157009),(109,100615380688935),(116,118211795427475),(130,100615448510550),(154,707150362641645626),(161,1049465171377447046),(163,6862837375892594237487),(164,9150634525731381903510),(167,7453178238195995861035),(168,1035927976296177703),(177,80273610948643),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(187,14905419600110310195234),(188,873791246241448070),(189,873793445264703622),(190,873797843311214726),(197,107214464712872),(199,873799495061913738),(204,963870386017198219),(206,1089990971155439762),(207,10847144907794660253702),(208,10847144912192706764806),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(220,1035927981531652230),(223,75264155684704447117074579),(228,1053944579802652841),(229,1878064824006098994),(243,1950085030084952102),(244,10994520702001000833034),(245,2150183021712667094620374800023562),(246,10994736881380184383498),(255,1085496166949920910),(256,1053944579064430763),(257,1053937981860438154),(258,1053944578930204810),(259,1053944579064422538),(265,3166841946426044125748030028604974470801891354),(267,122105972384090723415695394),(268,1035947225669755014),(270,103915594293390),(274,132503836164269),(311,131953275027600),(312,175925820252177),(315,13651113095330943262770),(320,136905372827849),(321,16617053857906804222975521130776256530),(322,282280554205729115229634494482),(323,2312442300355490579888528234397714),(331,837769598330101906),(332,56826413423925238221193362),(333,1089973376486105234),(339,819741454247182390),(342,14020043469356679004211),(390,136351858475160),(391,175925618925585),(399,423370803921633306),(436,9187564043226314367183),(437,14794739153262386675778),(446,136904567341208),(449,16617195862012337906097615151594356742),(458,131951059927119),(459,6937391252185562137352696987500616),(460,2069053393575331976329668780900358),(462,1121523315976560841),(464,1121523315238314134),(469,8523413693231168536710),(470,1035941177416278150),(471,8486466158039662133442),(481,968387731553378443),(485,2028466290842674116885172300431366),(487,15089945614031377539106),(489,21475295261),(491,2028463814962558657141726528421898),(492,262473514573395310948597170186),(497,11437499272096421175334),(501,113263389532298),(502,8523413684433464967302),(503,1053962173263995018),(509,125908511481958),(511,4746653366473757432138642799214726),(514,74961333870937287085457558),(520,423364206314962958),(523,3800452647788931833870),(545,2028466291749516060052333485178886),(549,113261912653878),(552,152227352245898735853383168925775443311276603399633691749269495880),(553,282280555275775397087943393298),(554,1067481768373346442),(555,118211392954503),(556,132506856292457),(561,1089990970954121427),(562,981902380739747986),(563,1089988771796639890),(564,1089990970819895442),(565,1089990970954113170),(572,927841588461051958),(574,73450729868117028145094790),(586,132506856521931),(587,10469769277),(594,119861331779735),(603,122408203798455938494070850),(607,101167352135833),(616,9187505488733838868674),(617,129204361674891),(620,1080990361252012111),(621,9187505488733100589209),(622,133606837706953),(624,74962256293719262833090758),(627,1121528813870399654),(632,1585320401457315869),(633,284755831186615783449415794710),(634,130306021105806),(652,8412710713539151020189),(655,14832844956),(656,1121523865061097589),(659,75264635363109004216041653),(667,262474119589653374185372729350),(668,194621209362531),(669,194621209395299),(670,136355885498580),(671,1062978720112394410),(672,16242262243),(695,12618009843415447429145),(697,13208413748962376736809),(699,931039717331005828323848421448),(700,2434149150677748454006948261855266),(701,13282196226605859799080),(703,1121523315305160857),(709,1117024664621465800),(710,1080992019110232232),(711,1117020816129196200),(712,9150666051479267508390),(725,16242204843),(727,9187577558973266985127),(733,279807395206457740615961870370),(734,14610325769466728251436),(738,131957302051020),(739,131957302050988),(740,130307833176236),(741,423371354281492522),(743,13208765035231608365154),(763,886437914543026686858997063778),(764,51681006338090),(765,15705333939),(771,163425616307353245215308726278),(773,13724918087124272185396),(776,8966135550450710519986),(778,134706416484532),(779,100067437764751),(780,136355079839911),(781,136355885252788),(797,1360112928539418638),(813,3539038),(814,14351864145614343323654),(815,120410415939723),(816,8929034874177625145458),(817,14315123789751604543522),(818,963869287847886934),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,3449191),(823,69519986937908557633470598),(824,3481969),(825,2842939),(826,3547451),(827,837768498281513018),(828,1612345298024734790),(829,8412526042313250930856),(830,62476170260689030679343862227705364546),(831,3186967),(832,3547417),(833,3186971),(834,7158129430352400441490),(835,3318043),(837,3514653),(838,2271889873848535090615370251567138),(839,14647165183078376472610),(840,14794739135668052885538),(841,14499591248083033849922),(842,3187043),(843,9187573042176412975271),(844,3186983),(845,837748702038319162),(846,2150183023526277184971203076702218),(848,927843787484176442),(849,3350827),(850,270242369075757070),(851,102814606057614),(852,842269348727054478),(853,873797845257437327),(854,3547439),(855,118209782169742),(856,14315123807345938333762),(857,1950091627960025114),(858,3383607),(859,9187577545776375971992),(860,3449143),(861,109415424518961254791659562),(863,3547447),(864,3383611),(865,8486470663288824971407),(866,118211594363033),(867,101716571013289),(869,1711434386572542012),(870,80273610948675),(873,3088705),(874,995415378779332754),(876,3547457),(877,3187015),(878,2028448957264014187361744988487686),(879,14647165200672710262850),(880,3318099),(881,14942313105852063088706),(882,80273610948709),(883,15052993570294320398402),(884,1035908187906162790),(885,12064621030353373036610),(886,819750800968704143),(887,297140974714950986839901093940),(888,544997683627753528),(889,3481935),(890,3514703),(892,3187027),(894,1089951383434608754),(895,14020070494803673833564),(896,3383639),(898,284755528955165385041084342294),(899,3514711),(903,3383643),(904,3416411),(905,3514715),(907,1080944184179867760),(909,1715924790651093080),(911,3514721),(912,702641815480746012),(914,1116972981198831736),(917,65894427117316265315844242),(918,6862977020473640075402),(919,977399330801049742),(920,3481959),(921,2941275),(922,96217603424391),(923,13893181575),(926,2974017),(927,118211594215559),(928,3481963),(930,12618090910408166268950),(931,7707602885330583078687521311883330),(932,1053922586415644778),(934,517946396499173398),(935,96218677321870),(936,4464621029226762141752),(937,9150283194377475915866),(938,3449203),(942,63140763971218915807341201539184787522),(944,15705358563),(946,3449209),(947,8412710712439907877058),(948,131955220938849),(949,824254950485901447),(950,7896138818633998917771),(952,12618090910408166268998),(953,113809789468811),(956,6308724784),(957,3088755),(958,1040432681274695830),(959,3440734),(960,3473502),(961,4243215057748501389391),(962,74962293200719308780044488),(965,1414180314733232157),(966,85221144526906),(976,837753650914533434),(984,684627416971264024),(985,1080966174814773306),(1000,4464634545524142047326),(1001,4361238061868040971532107659731082),(1015,896376796195283413657660768326),(1016,1080983771161567322),(1018,819735405792378934),(1020,837749804301860922),(1022,1026919683100868776),(1023,1441283833832013884),(1025,927821796849270862),(1027,136903694680169),(1029,981864992377716826),(1031,9150287705671201398812),(1033,175925820325917),(1035,2842718),(1037,481935743771099215),(1039,4237642502641024136902981601790237691821367330),(1041,2454431560583041301546289728946210),(1043,1035943925054292115),(1045,9150566928848098377817),(1047,544998782736498744),(1048,34760011924705551143452694),(1051,9150648038178524889256),(1052,837755298839748666),(1053,96217066496016),(1054,16107815056),(1055,118209245298823),(1056,13086875665),(1096,2629726),(1111,968374534997622918),(1142,968374537145409671),(1161,95667176218673),(1162,1117005965339533409),(1163,136355549659256),(1164,196819561537603),(1165,196819561537571),(1166,1562782060006162458),(1167,113813010866315),(1168,1117019159009239136),(1169,1117019161626460249),(1170,833263249520951440),(1171,1117024659184681049),(1172,7158124910807975280774),(1173,118761685901447),(1174,124825538748690652589318155),(1175,1085494518957400233),(1176,13872496542763753201752),(1177,3383390),(1178,13893189647),(1179,544999332895195192),(1180,53332622934104),(1181,1080990364070625377),(1182,968374534997680271),(1183,2028448957264014187371642338213922),(1184,4243233078744483151910),(1185,113813010833543),(1186,66497856748214234832306316),(1187,4464634545523806421080),(1188,1855549574715605048),(1189,100615380738099),(1190,127008023109834),(1191,74962256293719262832951494),(1192,1094475876802961555),(1193,13892804747),(1194,1058448728514674830),(1195,11142297321521979711530),(1196,1116971880479072353),(1197,175929444204591),(1198,8855419025868775497821),(1199,3506270),(1200,113808983547975),(1201,1080949679992578107),(1202,13892698183),(1203,113811266068646),(1204,842273747109200022),(1205,11142315338119512449038),(1206,1396182408629731366),(1207,136355885252793),(1208,175925820325936),(1209,1121528813870399686),(1210,118210855911559),(1211,1445688469694529562),(1212,1044962122311065775),(1213,1121523864993988761),(1214,3121505),(1215,963866537121988686),(1216,963850593868234838),(1217,819733752497750062),(1218,3579091739248066789424),(1219,3121473),(1220,4280068013498871275549),(1221,3579078226249758515226),(1222,3416379),(1223,80273610948704),(1224,8043438020307035308110),(1225,3481903),(1226,657604169670852686),(1227,7158142929604531273862),(1228,78621524475950),(1229,13893132463),(1230,62266099870727869073277062),(1231,118761685926023),(1232,1053921484756230223),(1233,134706416525492),(1234,981863890114265167),(1235,1612345848116092966),(1236,3449175),(1237,981897978128900186),(1238,1117010367546572857),(1239,1040432131183337622),(1240,1117010367546597430),(1241,3416445),(1242,1121530462063755417),(1243,1116971880478941263),(1244,1117005966950203489),(1245,136351656443961),(1246,113811198787734),(1247,113811266068650),(1248,6899852479376994861102),(1249,986407080079573139),(1250,7932924192900087103622),(1251,102814740168794),(1252,96217603424395),(1253,102816082477195),(1254,14430003350),(1255,1414224295265525786),(1256,1396146123604959254),(1257,270242369075724302),(1258,1053944579265749130),(1259,1121523863249158325),(1260,127008023109774),(1261,9187528005075795230806),(1262,1035945575462789254),(1263,599232499111764944048062873743),(1264,1040432130981970062),(1265,101167351906343),(1266,8929260079443331440723),(1267,6308626461),(1268,842269348726947979),(1269,118207567044679),(1270,128653330300989),(1271,15503745190),(1272,13208413754460270542886),(1273,127008760782983),(1274,1053905541636317280),(1275,102816149790859),(1276,932347939015483531),(1277,972895731307430035),(1278,16711983288),(1279,102816686727315),(1280,119857237205085),(1281,14631010397),(1282,977399328853983289),(1283,3383659),(1284,981897974974726161),(1285,16174678121),(1286,1693419988063158328),(1287,16174678125),(1288,132502963200105),(1289,118211392684167),(1290,981863891188064346),(1291,1080983767000817754),(1292,1695939),(1293,63777848918072),(1294,544998782736498713),(1295,8486484158686758821927),(1296,1089984367642452046),(1297,130307833036972),(1298,113809588076679),(1299,27649343544),(1300,1117024658647875681),(1301,16616688732438838669006218255830958086),(1302,2089335797133173826439968242941962),(1303,1089999760805240938),(1304,3416435),(1305,1089950282781990928),(1306,11142315338119445266446),(1307,8929061902373466046630),(1308,968382784086392978),(1309,824250001340702771),(1310,56826413423925238221193367),(1311,113810661818503),(1312,1666398390298755122),(1313,120406926213216),(1314,8486321992267675230262),(1315,977398780709625990),(1316,136349642858551),(1317,684626315781611544),(1318,113259899387928),(1319,9150422825756194070571),(1320,1040428282691043463),(1321,963849491604750415),(1322,1040455770549117063),(1323,1044962120163614886),(1324,96768768532615),(1325,616567288431679170616388649127),(1326,6789226075725338370219),(1327,14430101639),(1328,10335928343),(1329,13893189807),(1330,13893189767),(1331,13208332681418425950255),(1332,13577348635934797389872),(1333,129207314800782),(1334,8486470663288824971398),(1335,13577348635934797389871),(1336,1121528814205984944),(1337,175929981067312),(1338,136905372336297),(1339,136352528539703),(1340,13651108582383788974135),(1341,132506721837225),(1342,486447590205538346),(1343,11585073225236054728730),(1344,3416427),(1345,104576031423286146071388186),(1346,1950091627960090666),(1347,4908912642396202648349303235002568),(1348,436899197540065328),(1349,1121523315976249510),(1350,51680737886233),(1351,7158165463545855164550),(1352,16175136817),(1353,117657945710681),(1354,136349643120727),(1355,1085496714558021774),(1356,1630427866859126826),(1357,127008761258150),(1358,13892968523),(1359,131953073455153),(1360,131951059410991),(1361,1396207697464320022),(1362,1711429987989159996),(1363,113810661916807),(1364,120410416210059),(1365,1080963428250878096),(1366,9150670557827942875336),(1367,986394982230483078),(1368,16174129201),(1369,136353804386393),(1370,1116994424494465176),(1371,123314603015266128867426370),(1372,1558298803491651610),(1373,13893157015),(1374,1914089222441615402),(1375,1035947225669820618),(1376,7896134288640320413774),(1377,8486326530506415587462),(1378,1121529363693240532),(1379,1094477526070509718),(1380,1103483076057931942),(1381,104575551798932480008347677),(1382,6752183951195412414550),(1383,70428415467721786926940354),(1384,6510305368),(1385,1053925882802675799),(1386,101167352160403),(1387,544998783139381304),(1388,423388948615282714),(1389,8486488679886425268418),(1390,53332421525578),(1391,1630365194696540234),(1392,136905372786864),(1393,16174096433),(1394,13873392827809613414425),(1395,1089954680358510679),(1396,1040449725517127830),(1397,1053962173465329862),(1398,1080947479962837016),(1399,123314123386402266375880770),(1400,3407966),(1401,53332622901277),(1402,3121246),(1403,63778922938460),(1404,53332622925912),(1405,486439341317906480),(1406,59379802406968),(1407,59379802398776),(1408,423371354281492506),(1409,423369154989801494),(1410,1121530462130856089),(1411,132506856521932),(1412,1950088878576943126),(1413,69521204589670402503540930),(1414,8486331036855090659496),(1415,13208413754460270772294),(1416,950360688727310483),(1417,1121523315976634537),(1418,1044962122311065769),(1419,1121523315976364201),(1420,70126220951341723301773506),(1421,1040455772629418119),(1422,1121530463808970968),(1423,8671005660219421860034),(1424,1080992019110232231),(1425,208923651702844),(1426,74961333870937287085834423),(1427,175929981108249),(1428,116009685147786),(1429,3579078226248215167005),(1430,1121530461929537689),(1431,927841585306451985),(1432,9187568539678377894089),(1433,1040450275608510671),(1434,136905372827879),(1435,544999332492312601),(1436,101167352135815),(1437,8855486620551492485288),(1438,15089887045795744907298),(1439,96768768655499),(1440,3984920108318981578781),(1441,16617114724944771795730637837180223498),(1442,1855615545748684825),(1443,238060442583100),(1444,175929981100057),(1445,1121528813869301820),(1446,1121529364297220297),(1447,1035945575932559499),(1448,1053937981860438159),(1449,6308692016),(1450,4464621029226359226415),(1451,69521315270132641979064454),(1452,972895730904776839),(1453,981886983818403975),(1454,145657470096019569166547312004427082432546),(1455,133603012305043),(1456,128104850071694),(1457,129206508961931),(1458,63777983397948),(1459,2332724719933924086383570313297926),(1460,1094493471136735379),(1461,6308724792),(1462,1711500361363849276),(1463,69293514628531661270652851772896010322),(1464,8486466158039527440518),(1465,62568626423976765698785326),(1466,579425459663930110101102878920),(1467,940939013525358918276846411805),(1468,9187564043225576104141),(1469,132506923172013),(1470,100066094661648),(1471,7932942225440269975638),(1472,13318999627365622546498),(1473,2271899778577775247328590166507564),(1474,229255959904316),(1475,118761685434451),(1476,1085496714625130601),(1477,14020647011079904788537),(1478,27649310768),(1479,118761685926041),(1480,8597218683924583137414),(1481,1711431637659377756),(1482,8929206035155875692742),(1483,8929264583050610270409),(1484,101167351947411),(1485,1094493471136465043),(1486,1080977172481187894),(1487,8634058125027780444298),(1488,1630361895557636173),(1489,1441218408795824169),(1490,13318999609771288756258),(1491,6308716592),(1492,1121529912375042229),(1493,14020070482157679116345),(1494,1666447868389384242),(1495,100065222451254),(1496,2028384577127457100133599765872650),(1497,8560329705972183711912),(1498,819741450354417718),(1499,8929061901822569136274),(1500,1089998115900416135),(1501,136905573728345),(1502,136905572950073),(1503,96723253146650683034533948),(1504,21476352048),(1505,819733753772818478),(1506,136905574121529),(1507,75264524651118265860980930),(1508,1116992766971658265),(1509,9150404798711757217846),(1510,70126220951343373106135234),(1511,1121514518809747640),(1512,51681006321693),(1513,21475319864),(1514,70428452361209932601024662),(1515,21475319856),(1516,522480785271013458),(1517,4280162597888548651090),(1518,132506721919145),(1519,842273746773524627),(1520,1612416766616059942),(1521,1711427238203187229),(1522,134706416484541),(1523,1121523865061089449),(1524,797232803033186448),(1525,14563418203),(1526,599232499111764944048062873734),(1527,131953610326070),(1528,21475827765),(1529,1085495067303846033),(1530,1121528813869301819),(1531,208928684867637),(1532,129206509478086),(1533,1044962122311327951),(1534,14315123789751940145186),(1535,932356185419800747),(1536,1044952773643403353),(1537,1121515068766748853),(1538,13087760490),(1539,9187564044322335940742),(1540,175925820301337),(1541,14905419600110645796898),(1542,1121515067826962569),(1543,819754099772031030),(1544,1666398390298886226),(1545,1085463729074946190),(1546,120406792102030),(1547,8486322025257252274310),(1548,8633913992245169733770),(1549,70729023428980979902234762),(1550,1044962122311000233),(1551,132506923172011),(1552,13893157039),(1553,842273196279382070),(1554,1049465169229701254),(1555,1040428282691272873),(1556,11585037213481465929757),(1557,1040455773166624934),(1558,73146875099735434166681735),(1559,1103514961828012178),(1560,7969961822627082592394),(1561,13208386729564038815782),(1562,132506990272685),(1563,1950085030084952078),(1564,128106460790951),(1565,927827294809759772),(1566,73148055835488931839885447),(1567,8744810635517526139046),(1568,873796744135131270),(1569,990912328102002771),(1570,69823804979453883109982342),(1571,74962145626768368505028776),(1572,97318255157274),(1573,113809520967819),(1574,16616688737389691836617105506075492358),(1575,8633913992245169840270),(1576,13208337187767973437478),(1577,1035907085978312783),(1578,599232499111751435999570624679),(1579,16175112368),(1580,851281496925184150),(1581,69521204589668203077222534),(1582,8892384588107202551974),(1583,828762947891355783),(1584,75264635363083714307678375),(1585,133602945056915),(1586,4746653365566915461945481910894726),(1587,4746653365566915461932287771361414),(1588,113810930253963),(1589,7158160953349493571718),(1590,100617260679315),(1591,1116971880479072335),(1592,1117005965339402257),(1593,79172421148688),(1594,8412544060559849750675),(1595,1121530463808970936),(1596,599232500181689616071511982226),(1597,2089335804690251633263741172465674),(1598,7158165463547801387146),(1599,7158160955548516860042),(1600,113811198763143),(1601,9187523484988258820246),(1602,75264598469595566888624303),(1603,9150675058121249792105),(1604,4624869764775942602002249773301894),(1605,1116991675178483832),(1606,932346290217803914),(1607,100615649910926),(1608,878302542450212950),(1609,103371201321300480420937750),(1610,1089988765688963158),(1611,13355924648408021327914),(1612,13892968519),(1613,1058442681200779430),(1614,1049431082355728518),(1615,7637744776267170939016),(1616,968375087236792473),(1617,13651113095330339184727),(1618,124806650757288),(1619,8412557571359201657000),(1620,564559297457987292910505246854),(1621,1090003059340124272),(1622,1117012562409136157),(1623,1117012564825276509),(1624,2028392006581302911773276692037642),(1625,1116992770998689846),(1626,13872496542763753201720),(1627,1085463728873414798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e61a382890659 0xcb265dc087048d 0xbc171412d825a 0x69c65382e0997b) (w 0xf3c3734cbf805a 0x330e32285409983 0x12c44e683bf0ecd 0x109437343bf895a)) (q (w 0x1d9e0148c5e884b 0x185614982890c29 0xb82098c1311971 0x317e148832d017a) (w 0x178265cc2390bc1 0x3dc1704c47988e 0x331e0d682de998b 0xb8417181a9194d))) (q (q (w 0x2bd657a86ca9993 0x25f6298897d0d95 0x24e2665c5810bc1 0x18045b24ccd8976) (w 0x18d44d18638999f 0x334e07e877c99a3 0x335617f83011949 0x335e5ca8483133d)) (q (w 0x33664af86f50829 0x336e07980f90f61 0x4c00780090e91 0x240b74cdd91e2) (w 0x65c4264cdf8026 0xa2c16f4ce19162 0x2ece2be8bb299c7 0x33962a785510bb5)))) (q (q (q (w 0x234a5c0cb810af5 0xf444664ce78a6a 0x78c42d4ce99156 0x132c49c4ceb908e) (w 0xc43687b719db 0x239c67687cc99df 0x14144054ced8006 0x263a678c721131e)) (q (w 0x237c00780130012 0x1986009866099e7 0x196a67ac2751619 0x65c48241e783ce) (w 0xfc6264cf790c2 0x91a626c2350462 0x12244b74cf9812e 0x33ee128835292df))) (q (q (w 0x31f267ec27b05a5 0x16fc26d4cff81e6 0x2eea680c639166a 0x153c3194bbb8c02) (w 0x65c47f45538aa6 0x340e11a896b10b6 0x63a5a9c2ef16a5 0x22c65b4d05967e)) (q (w 0x2ad60c28ab49a0f 0x1b8a48ec91d09d9 0xcfc59e4d098a1a 0x342e1e7875e967b) (w 0x1b9a686c5d30ca9 0x182a687c5110a1a 0x1952685c2a91a16 0x14446844d11967a))))) (q (q (q (q (w 0x344e2f28a369a13 0x343a58dc1af1635 0x6c0d04d158872 0x67a00dc2310466) (w 0x10bc1eb401d803a 0x10e428185110a1a 0xd4c36889b3154a 0x6860598452833f)) (q (w 0x6e33186990035 0x2ada1ebc1fd0485 0x1d042cd4ab7879e 0x346604a82429a2f) (w 0x1f7a68dc9f30755 0x2e143684d1d8a2a 0x26c0d58244970b 0x1dbc5d589389a3f))) (q (q (w 0x19ac6878bab9266 0x34865f883510852 0x289e4998bab144d 0x2eae49986cf1a41) (w 0x2602690c3e71651 0x6945454d23826e 0x16f634785bc9517 0x166a347c5b314f9)) (q (w 0x196a53ec741141e 0x98433246b38d66 0x284432a4d2584ca 0x349e21788c69423) (w 0x26f2694c75f0c15 0x2a7455c4d2b822a 0x34b604e8a6a953b 0x305c697c0311841)))) (q (q (q (w 0x10c445e4d31848e 0x34ce453808b0f32 0x2e9c0ec82490485 0xc4994d358bf2) (w 0x2eee5dd86569a6f 0x26b445e850315a2 0x1b3c3b7835105ce 0x18fc45d83371a6e)) (q (w 0x34ee69b86ce9a73 0x34fe19b8d3d86a2 0x165e32c859709d9 0x34ca69ccd3910d1) (w 0x9f40018d35013a 0x21a469c884f1192 0x34d61e385e09a67 0x2b2a69cc0291849))) (q (q (w 0x1a643314d418a0a 0x350e03682428d33 0x1de25d6c6011759 0x9f45804d458492) (w 0x76404582429a8f 0x231c4ed85e09a93 0x35361288ba69a97 0x1e64176815d0f7d)) (q (w 0x1b6419b827106a2 0x1b645df4d4f8cb6 0xedc2bd4bbf8cb6 0x353a6a8c5590aba) (w 0x20cc42788690006 0x14ec2ac4d339a66 0x353e28186568a77 0x23122e5c1e30b95)))))) (q (q (q (q (q (w 0x76c1184d538c7a 0x355e69f88689aab 0x302a68ec1591a39 0x34745134d599a12) (w 0x21a419b88bd0006 0x232c6ab82fb0f7e 0x1e6413385de944f 0x196446384310b62)) (q (w 0x347636889b3085e 0x355e17f83010cc9 0x1336349870d0999 0x16cc496819f0b39) (w 0xd4c3678a0703c6 0x2f1a0cfc33704a2 0x1a4e2ef85e10b86 0x355c1308a0f15fd))) (q (q (w 0x289c4348d3305ce 0x19942598ba88e1b 0x92413082651512 0x17fa496cd3310d2) (w 0xb82503c2db094a 0x1a5c3078a07051a 0x29d412181f10cca 0x31f4048892d1a0a)) (q (w 0x18f43b0870d16be 0x22ec2818bf51106 0x289c45e8d330c7e 0x78c18c469790d2) (w 0x5d41518b830e1b 0x195c1fc84770dde 0xee436089b30cb2 0xd4c54486cf0da2)))) (q (q (q (w 0x2db20bac503066e 0x2c32151c6d11366 0x17042c48665051a 0x2a12496c5df0bc2) (w 0x2c340f1877704ea 0x16c42c488c50cb2 0xb9c2ef85e1125a 0x5d412482a306a2)) (q (w 0x140c5fa86971066 0x22fc440863f1176 0x18744348337117a 0x173469985e5144e) (w 0x1a5e0018ba68547 0xc7418c80b10509 0x26cc5528d528163 0x7c433242858da2))) (q (q (w 0x31f441d81a30486 0x9746428b5f1a0a 0xd445eb82e70492 0x21a419b8883050a) (w 0x22ec28182a3118e 0x22f46998a270c7e 0x20cc0cf8d52850b 0x21a445f8881050a)) (q (w 0xa1615188c7117a 0xcdc151c0031a89 0x2c8c5df492d90d2 0xedc6848738940f) (w 0x14d44a085591aa2 0x1aac1eb8c7c876f 0x34140d1866518ea 0x23044968b7b1aae))))) (q (q (q (q (w 0x1aae6998a271106 0x230600182e716d5 0x2a264348a85866e 0xd4450381c1076d) (w 0x1dfc367876f0cda 0x352c0c68ba71266 0x23144968a891a0a 0x22fc44085cd0d56)) (q (w 0xcdc45e80031106 0x34cc513861d10d2 0xede41982851192 0x1aae3cc815b0fbd) (w 0x1c3c4d9843d16ee 0xd4436786d10d82 0x21a419b800305ce 0x1b4645e82851192))) (q (q (w 0x229c53183e91919 0x21a419b83531a3a 0x34cc32188bb0a06 0x333c63043e9917a) (w 0x1b441f482491a0a 0x220c32188bb0a06 0x21a419b88bd0006 0x231c4198d33144e)) (q (w 0x1a5c43443e9876e 0x2cfc52c8c408da3 0x24b60d6877d05be 0x76446185350d1d) (w 0x22c1228243035a 0x1b44124825d0f32 0xedc46383e9118a 0x23240018d331066)))) (q (q (q (w 0x33d42e54285850a 0x92453a8d4b0aaa 0xc4638a890d2e 0x8a46998a27066e) (w 0x1dbc50343b7918a 0x22ec28183371266 0x289c00188bd0c86 0x21a41db83e990d2)) (q (w 0xfa4462819f050a 0x21a445f8881050a 0xacc52d4285917a 0x14d42f943b78b5e) (w 0x16be59f8c1a87d3 0x2602368ca9106a9 0x75458a40e781ce 0x2bc4540859e940f))) (q (q (w 0x1cec6a84a278a6a 0x5643df4a598cd6 0x155c1da86249513 0x2c560d18a3695ff) (w 0x1f52591c0770465 0x12ec6384b6b85de 0x2dee2248a4096db 0x236a5c1cad110a1)) (q (w 0x93c5394bbf8a06 0x306e02183d8978f 0x19625b6cb6d0a61 0xba460586e307f2) (w 0xd641ae84a098e3 0x294604d8a50990b 0x12e425a84370dcd 0x33d612c8354999f))))))) (q (q (q (q (q (q (w 0x2543a74d1d85d6 0x352e024814c9a8b 0x24326a9c44915b1 0xd143ee4d57885e) (w 0x357621789069ab7 0x32ea6afc26b14e9 0x26c1234cbb83f6 0x14c425d87aa9ac3)) (q (w 0x145461d4b6d96da 0x21725b6cb6d1ac7 0xda6b2c8590afa 0x10c43d443c7878e) (w 0x12ec4874d67916e 0x159a6b4c531087a 0x123430a45678b0a 0x24cc367830e891b))) (q (q (w 0x14c42818a089ad7 0x121c1e284de9413 0x2d92243c6370c6a 0x97c1214b658a06) (w 0x1ed26b7c1ef1adb 0x9125e4ca491792 0x1de26b8c2630346 0x3c66f4d7384a2)) (q (w 0x9ac3fe4cdf8316 0xe043b8426b84d2 0x65c1c689409aeb 0x198647c86609aef) (w 0x1e3a47cc5890bb5 0x93c6bcc7ab05de 0x11526bdc35306a2 0x1e6a22ac0570b52)))) (q (q (q (w 0x35f621885a98a06 0x1b9a6bfc3450fd1 0x2cf26c0c5130a1e 0xd1457a4d8385f2) (w 0x361e0d48a369b0b 0x18926c4c3b3015d 0x17726c5c54b0a8e 0xb9c17145dd838e)) (q (w 0x363611a8355031a 0x363e17382751941 0x333a6c8c57d0c71 0xd842b14ccf8cd6) (w 0xfcc2764d9386ce 0x36562808af10e22 0x365e1a8895b1afd 0x10fa6cccb3d1a1d))) (q (q (w 0x242a21fc6df0dee 0xfcc60d46f7949e 0x2c1b083ec949f 0x10a46874c1b86ce) (w 0x1bbe1dd86ee9b37 0x2d4a6cec4b30e89 0x14146a94d9f84a2 0x354e46587ed1222)) (q (w 0x21da6d0cd57116d 0x6340f34da3885e 0x13b45b384ea9b4b 0xc14307863696cf) (w 0x36a61c6855c9b4f 0x22e25b5cb6b0fd9 0x322a6d5c84d05de 0x219a6d6cc0f05de))))) (q (q (q (q (w 0x78c64b4da39b46 0x2400987169b5f 0x11242f94db1801e 0x221449f4db384fa) (w 0x24fa6dac8cf1012 0x36de40e88f31136 0x31da6dcc50311a9 0x10bc4014dbb8c1e)) (q (w 0x47c09086669b7b 0x36fe22286dc8243 0x34026bac4b31ae9 0x337a680c3030afa) (w 0x65c6194dc18436 0x26864d088b29b87 0x23fc4838cb51215 0x21dc65a887a9b8b))) (q (q (w 0x78c4854cb590e6 0x30a446d4dc790f6 0x30a643d890b0fda 0x372643b81e3120d) (w 0x21da25fc275097d 0x1dbc5524147828e 0x256625d89589b97 0x4c00780091015)) (q (w 0x36c647a8db09b9b 0x22e26e7c38d1201 0x37326e8c7bd0996 0x132c43d4dcd91a2) (w 0x1eac26587869ba7 0x37462988dd10862 0x1eda6eaca031271 0x14543f64dd39ba6)))) (q (q (q (w 0x376628a87dc9baf 0x37426edc5150fd1 0x12f43e34ddd8a06 0x232c64a86569bbf) (w 0x378e30984de9bc3 0x282226cc4d91161 0x37446ee85a91056 0x379602f80a69bbb)) (q (w 0x138a6f3c4e1095d 0x9405344e386f2 0x4ce09984fa9bd3 0x379a6f5cad71219) (w 0x25326f3c3a307f6 0x253c5998b971a42 0x15541d183fb09c2 0x15546f343fb8b22))) (q (q (w 0x2edc0188bec89c3 0x6046c34b97904e 0x361e6f5890e9a43 0x24ec3d38a331261) (w 0xe8c257493b8f56 0x62c0048ca89467 0x11c0534ca9801e 0x20e641c886a808f)) (q (w 0x291e01784a7148d 0x28da6d2cda505bd 0x9da51bcb0d18aa 0x9de48689071956) (w 0x25ea517c5b3145d 0x2f5626b80f117aa 0x203a62ac5b315ed 0x12f44634de78a2a)))))) (q (q (q (q (q (w 0x2a9446b4deb8f96 0x1da620f87689bdb 0x21a26f7cad31189 0x63a6f8c7b7097a) (w 0x251a0c7ca8f0362 0x24c6254df38c06 0x37d604989d89897 0x37de3d580771171)) (q (w 0x336a64ec1d71939 0x446484cdb81da 0x2dfe2498b7e9923 0x2b6a6a0c5231a81) (w 0xdbc58f4adb86de 0x320e17f8c82963f 0x15e262cc2b518b1 0x59c5d845798a8e))) (q (q (w 0x32c60b38cb09763 0x28aa2dec5490b79 0x61c3494a2b82d2 0x35a62928d688d27) (w 0x35da382c5230e09 0x27f452d452d8a5a 0x33662958cd894b7 0x2db21dbc9fd076d)) (q (w 0x29ac2fb45258a4a 0x2db600a8c908bef 0x13ca541c52b1505 0x148c5b244f38a52) (w 0x14a62958b668a47 0x2402295c0f918d5 0x24ea13bc90f04ee 0x220249dc765087a)))) (q (q (q (w 0x2d961ac889f0ee2 0x2d9e3cd85050f11 0x262a635c21f19bd 0x63416e498b823a) (w 0x35de10d82029923 0x238a6fcc11d0fcd 0x28c45b74dfb8b66 0x15f45484b6f8e22)) (q (w 0x372412987a49523 0x280c57a425383c6 0x234a6fec8e911ce 0x37fe24f8745071a) (w 0xeaa700cc851101 0x24007801302da 0x31bc4874e038316 0x3816148817098df))) (q (q (w 0x21b2703c1ad0b21 0x321a434c8690976 0x24b2704c05115ae 0x177a705c1ad13de) (w 0x34d401b4c47988e 0x34d604a8b62806f 0x16ba6c3ce091b0d 0x38262f08c47039a)) (q (w 0x38361b083711649 0xb82707c4330f49 0x203c3f14e1181fa 0x384e31f88d6901f) (w 0x14fa4e7c9cf0485 0x60458a4e1597fe 0x13840e683fa962b 0x2e1a1fdcbfb1856))))) (q (q (q (q (w 0x36f44c74e178966 0x78c18f4dbd8e2e 0x322c25d8cf29c33 0x12ec4724cf38cca) (w 0x21ea70dc90f118e 0x1814411486990d2 0x17cc06d855c9c3b 0x12b425784410702)) (q (w 0x30ce0c68c3281b7 0x337a70fc2911989 0xd947064e2183de 0x24ec3bf4e0d86da) (w 0x21cc6f988789277 0x68c59f4df390ee 0x389614a8cc49c47 0x28321ebc08107ad))) (q (q (w 0x249c3b187cd0ada 0x361c49984cb1246 0x270e07b89c29c4f 0x1ec2714c2fb16a9) (w 0x180c4984e2b85f6 0x1d8c3e587c70f9a 0x24c6713893305f6 0x38b6149866f158d)) (q (w 0x280a717c63f10d5 0x319420f4e3182b6 0x21dc5a487ca98cb 0xa4407b8ac29c67) (w 0x1f242d9881e9c6b 0x249c48c891b0f8a 0x188426584c31246 0x1d2c3b7866d0c46)))) (q (q (q (w 0x24cc3bf8e271262 0x389e3208645103f 0x1f3419b86030a45 0x24c42658dd31056) (w 0x1d4240fc81f0c86 0x140c46987c105f6 0x24e43678e330c7e 0x207e713881f1266)) (q (w 0x1b9c5d38bf1079d 0x1ee449986cf086a 0x374c49387c50f5e 0x207c26584c3098e) (w 0x564390481f9c4e 0x27fc4e587169263 0x207c0ae893a9c4f 0x2b4432388d69277))) (q (q (w 0x302c3bc493b9276 0x24e46878d09167a 0x32e06581129c67 0x16ee40c88970b75) (w 0x29a2566c0f11599 0x208444f89031982 0x152c3018a2f086a 0x1f42517c4c70986)) (q (w 0x23142b687d18b66 0x1f444844a699186 0x343c37f47d1990e 0xb9c1aa8dc5079e) (w 0xd7c2a282751942 0x1f442f685f102d6 0x29a407884ad0882 0x12ec2598bf1145e)))))))) (q (q (q (q (q (q (q (w 0x1d8c3a586cf098e 0x2bc451889330ede 0x2f6a517c6450fa3 0x3c425689070882) (w 0x32ac4868e1b0c8a 0x24ec2598a2f1202 0x38ca49dc641103e 0x1e8443b4a2f8ae2)) (q (w 0x2e9c3018d0c8f43 0x1de2534c903066e 0x1b9c0bb83cf0666 0x246c4a3847b0dc6) (w 0x362c534856d1232 0xbe417a84350872 0x24e43b1876f0cda 0x37cc499877f1b0e))) (q (q (w 0x8543bc49479276 0x143431286551046 0x1d8c3b782f50a22 0x20744998d8715ea) (w 0x243465589011136 0x1c6c6a742f5866e 0x251c17a471b8a06 0x21e217ac93b1be6)) (q (w 0x180c4a3c351066e 0x363c2f84a698c42 0x36d25edc879196a 0x95c29186570a22) (w 0x2f6c5d38ba3066e 0x1f445f8864314d2 0x12b422084c70986 0x12ec14280f10966)))) (q (q (q (w 0x24cc3b787630d9e 0x2eda3e8caf11462 0x207a534c2e5018e 0x1f4649d82f50fa2) (w 0x241c321852311ad 0x32ac48683371282 0x6343e8890110ee 0x12b4257838114d2)) (q (w 0x12cc25d828501e2 0xbd649d881f05ea 0x36d23e8cad11c5d 0x96c12b8bf10c7e) (w 0x1b3c288850d0872 0x24cc49c8ad1174e 0x1f4649d82f50fa2 0xbd43e88ad11c25))) (q (q (w 0xb8c1e78bc08fa3 0x10d42a2818d0dce 0x246448d855713e2 0x2a9248ccbf10ada) (w 0x234c47f83370a06 0x1dbc336891910e6 0x130c499877f0d9e 0x12cc2578381098e)) (q (w 0x18f425d828501e2 0xa1407884ad08ba 0xbd43e884b30976 0x155a48cc81f1276) (w 0x19b430f86590b2a 0x24cc3bf85230ede 0x140c31e890715ba 0x240443b88d7066e))))) (q (q (q (q (w 0x110422e83811232 0xa1407884ad095e 0xbd43e884b30976 0x2f7a17ac81f1276) (w 0x24a222ec2910cde 0x22c0b045959336 0x1f4603f81568cdf 0x1c82073c0f101cd)) (q (w 0x207e09d81370252 0x246609d81370e2d 0x12cc25d84ad0509 0x4e408289c49237) (w 0x2f407387b09277 0x2e8e0ae87ca817b 0x1ec25e0c0f717bd 0x40c1884acd959a))) (q (q (w 0x2b34547817902fa 0x273a081c4931c1a 0xf240a749cf8cea 0x22e456f859b0106) (w 0x1742d9842f0a6a 0x1fb43228a291216 0x244457889e71502 0x243c12889050c82)) (q (w 0x7646d2405d908a 0xcbc4ad832d05ce 0xa444998d730d9e 0x2114128805d0e4a) (w 0x56c3d5405d921e 0x2f440a7c7ed087a 0x2114487825110f6 0x279a02ec2f500ba)))) (q (q (q (w 0x10bc45c89f90492 0x27e602e82f5121e 0x2043a78d6f1915 0x4c40fc843d0f56) (w 0xbd448789f90fda 0x26da4fcc05d03f2 0x55c4dbc8b90116 0x1c94514c0f3137a)) (q (w 0x27e602e82f513f2 0x10e4237829f1981 0xd4449c8d951602 0x14145e8811d1a82) (w 0x1c4c49986cf066a 0x236c0a7829f92be 0x209445188fb10f6 0x27e617a89f9121e))) (q (q (w 0x24544fc8aa900b9 0x1aba4fcc2f5121e 0x3cc4de4aa98122 0x27e4392805d159b) (w 0xbd4487891505ea 0x24e470b84ea80bb 0xc4248ac95f0e26 0x3240d182b7021e)) (q (w 0x11847128b6905ca 0x172087c0f7052a 0x49c3f649f98276 0x228c41288db053e) (w 0x2f6e09e887b11f6 0x2f6a643c0fd1229 0xbd4487805d13f2 0x27e409b872493f3)))))) (q (q (q (q (q (w 0x1fb25edc05d05ea 0x228c412829f024a 0x328646d887b11f6 0x243a4b7c96f0bfd) (w 0x1744fc87251942 0x1c9409c82f517b6 0x17602e82f513f2 0xbd609b813b0e49)) (q (w 0xe0424f8ae50f7d 0x107c36c87010eca 0x14c439187190e3a 0x55c06c80ed1566) (w 0x574529471d8126 0x24e425d8ab3114e 0x3b40b0471d8e3a 0x294e049896493f3))) (q (q (w 0x1c1238eca010e39 0x123c0a647058a06 0x5645598af8891f 0x37325edc05d0e3a) (w 0x27dc3a7813104c2 0x20d2098c1f90122 0x1e6c17d81311ad6 0x56c0ac8bdb0f82)) (q (w 0x316a098c05d0e3a 0x1c76234837508fe 0x3f40498e2d0d86 0x2f6e00686af1552) (w 0x5ac2f941318262 0xfe41414c5b82d2 0x2dbc57b85ef089e 0x2bc46f08c95067e)))) (q (q (q (w 0x24cc3b7877f0eaa 0x2dbe46488bf1102 0x32da48fc057123d 0x280c6c24ca18102) (w 0x3cc22e4cab8fc2 0x2dbe29a8b6e996b 0x33066788ccd1301 0x2dba666ce350205)) (q (w 0x230c46488c50a06 0x2b4425d84c3098e 0xfa2686c2c316df 0xc4c68643e98892) (w 0x33363228131199a 0xb0c189864516dd 0xb9c44886d09a1b 0x2f7c0d181491c3e))) (q (q (w 0x3334686810301ee 0x2246320813100ba 0x2fc431282f9145d 0x1dfc3b2860315ae) (w 0xa0a517c9330d9e 0x143431285ef0ae2 0x24e45d0860317e2 0x233c44283130586)) (q (w 0x1d543b285350152 0x2a0449986cf0efe 0x36a141c8d315e2 0x12ec41588bb01ce) (w 0x19b43aa82830966 0x191446a85350efe 0x4c440588d311b2 0x1f3206dc6411122))))) (q (q (q (q (w 0x3f45f640e782b2 0x208463d4131801a 0xa0e3a2849f093a 0x240a448c00d17d9) (w 0x2242141c7450506 0x14046c5828301b2 0x1dfc49c87070eca 0xa1425d803b12be)) (q (w 0x1c7638e8a6c9123 0x224606d81311121 0xa0c63dc0d91391 0x1c1c3b285011b16) (w 0xec4af877f1272 0x33d2141c2850976 0x2aa41414ccd85f2 0x2b42141c89101b6))) (q (q (w 0x33d614288918976 0x3f448d85fd1585 0x2b4406d828319ea 0x224455482848507) (w 0x388a141c0db0506 0x2b9407145fd84ca 0x7c1d986b10cfe 0x39a00fc7450ee2)) (q (w 0x246a071c7eb15ca 0xa1407e84af172e 0x36c56884b30976 0x209c4b78b6881cf) (w 0x19fe0818e25052a 0xa0c56884bb050a 0x2e5e07380db0ec2 0x1c6e30183370e35)))) (q (q (q (w 0x39e5cb863d01cd 0x330457281590f61 0x12ec49987630d9e 0xdec2008aac95cb) (w 0x2ab6575841906e6 0x2a46c582c3003d 0x14045b28ae501c6 0x1d8c38384ff0a0a)) (q (w 0x24cc4af89390d9e 0xa0c14284bb00ba 0x1c6c37e401f81b6 0x52436840e38ff2) (w 0x29a466281a305ce 0x3dc5668a6d018e 0x17408189330d9e 0x36c14180e7003e))) (q (q (w 0x43e0878102803f 0xa0c073801f19ea 0x854411401f81b6 0x2e9c5f886250caa) (w 0x1b3c2868603066e 0xfdc499876f0ec6 0x202444280e79272 0x12ec46c886b11a6)) (q (w 0x68c1204149850a 0x131c6ac428384ca 0x28bc5d38bf115ea 0x1b4649986cf066e) (w 0x131c28882f91b69 0xd4432a82150986 0x2e9c0738bf115ea 0x20244428603066e))))))) (q (q (q (q (q (q (w 0x234c499876f0d9e 0x36c00f886b11b2 0x38cc3708d8881cf 0x14345f8824d1816) (w 0x1b3c25d8939174e 0x22144af87071266 0x17944358809119e 0x208c4d38db48dc3)) (q (w 0x1e6a38dc809110a 0x63438d825502be 0x202a4d3c249167e 0xbe43e089a712a2) (w 0x2fc41a88b2705ce 0x19b450185110a1a 0x1dfc49c8ba70d9e 0x1b8400c83371266))) (q (q (w 0x21ac46982850976 0x2c4115871a8a23 0x14341a8824b049a 0x233c19b8ba717e2) (w 0x1dfc33689330d9e 0x24e41fb865b0cea 0x1b8646985e50586 0x302c3108d090cad)) (q (w 0xcdc5d38bf106a2 0x131c499876f0d9e 0x233c44280190dc2 0x43a370c86b1012) (w 0x39c28886e11552 0x191c00fc0db003e 0x39e0a98c7e81b7 0x230c4028a2f1191)))) (q (q (q (w 0x2eaa087c49d1c02 0x180c510889f1042 0x227c4108e328e37 0x269e508862492a3) (w 0x28464e18aa90205 0x1f343dc87af0da1 0x36407e810e8da3 0x13ec220882717da)) (q (w 0x362c4af87070032 0x24e427e89330ec6 0x180c1d88950821f 0x14431280a305f2) (w 0x2fc424a856b0a9e 0x1b3c02e8d8b021e 0x7c32189330ec6 0x1b42087c0db0032))) (q (q (w 0x3c46e989230f8a 0x132c14289c317da 0x6408784b30976 0x1a6a087c0db003e) (w 0x16c4688469b82b6 0xeec1af85db1a1e 0x2f6417c81690ad6 0x180c56b8a410c4a)) (q (w 0x362c3bf87550ede 0x1c6a368c9330ec6 0x82461f86190832 0x38242ef85e1134e) (w 0x2e9c1a8824905f2 0x11043688879066e 0x13f43b786cf09f6 0x24cc3b18d8b1272))))) (q (q (q (q (w 0x16740ef866a8c33 0x227c41089091a1e 0x192c30183b110f2 0x14431280a305f2) (w 0xf2424a856b0a9e 0x2a045f88d8b0c32 0x2bc449c86cf0ec6 0x31c58843b19266)) (q (w 0x43c32183b08c33 0xec602e801f01b6 0x36c25d8a110509 0x7c08783b10966) (w 0x4ec00fc01f0c7e 0x236409a8caa81b7 0x40a087c31316de 0xb0c06d810f026e))) (q (q (w 0x1c7206dc649003e 0x38c405410f81fa 0x38c0928dd481c7 0x4ac579872081c7) (w 0x24ea09ac13d0272 0x12ec14283b1827a 0x7c06d813f026a 0x52209ac64501b7)) (q (w 0x4c20a4c13515f2 0x43a368c149026a 0x524368810f9a6a 0xa120a4c0db001a) (w 0x4d40a484bb0262 0x52425d8285021e 0x43e09a80db001a 0x38e00f813501c6)))) (q (q (q (w 0x2f448d80c50205 0x38c25d84cb050a 0x190c09a801f021e 0x124c1d840bd81b6) (w 0x38e32080bc81b7 0x49c41c8e190fcd 0x2b44288410f84ea 0x38c05e82850976)) (q (w 0x19fc0878ac28263 0x643b0811501fa 0x45407e89150a0a 0x2f43708131003e) (w 0x140c48a410f81c6 0x4d45d3886a826b 0x14c121824901fa 0x7c08a8103009a))) (q (q (w 0x38e071810f0262 0x2da4081c96f1989 0x4c407180c3018a 0x18fc3b080bd003e) (w 0x7e05e863d017a 0x107a05ec535192d 0x2acc3a240e3811e 0x24c0ab80d901da)) (q (w 0x31e2087c8cb1372 0x1dfc4d4810f17b6 0x7c39288db1222 0x19040ba887a821f) (w 0x1eac127810f0bca 0x23ec451805d0b9a 0x43e00f884511b6 0x1fb455985051271)))))) (q (q (q (q (q (w 0x1fc0ad815d0d5e 0x7c39288db021e 0x3b45598ad0821f 0x1c940878aa91392) (w 0x3242087c01f11b6 0x9c4422413185ce 0x321c6a9413590f6 0x56c3f68505023a)) (q (w 0x117443d81350f56 0x3cc46d89330d9e 0x3cc23e801f021e 0x2b344db4149821e) (w 0x43c07981570292 0x9c43d5410f803e 0x19720a4c87b108a 0x12745fe8393089a))) (q (q (w 0x232c5e88c09093e 0x1fb43e78ab301b2 0x56c0ae81570d5e 0x1b3c383814900fe) (w 0x191c43d893312be 0x23ec45188251222 0x2114392803b021e 0x43c31f801f120a)) (q (w 0xe242268dbe8293 0xfdc24f849d0726 0x24444af89390e0e 0x241447d88a3104a) (w 0x2acc06c88cb0076 0x18fc55489c901da 0x43c00f87250292 0x10a46c089388293)))) (q (q (q (w 0x5d647d88a31566 0x19ac0ba845f0d85 0x2f44604824b049a 0x2343f687cf1172) (w 0x4d43d5815b02ba 0x32d443d89330d9e 0x55c08788fb104a 0x7c422814901e6)) (q (w 0x43e00f81491452 0x1b241a8894b0635 0x12cc25641358dae 0x5d60e782728293) (w 0xec60d5809b1831 0x91412381cf1c41 0x1cfc27b86ae889b 0xcdc1a287d688bb))) (q (q (w 0x13de2a0856888fb 0x1c32288c0071879 0x2742ca467f866e 0x184614686108b2b) (w 0x12aa06ac0d50299 0x1a92364c36506c2 0x3b418846d183c6 0x5b40b88a8f05ca)) (q (w 0x197a370c17d02f2 0xcdc368471b8126 0x28c2a784948da3 0x2c1c2a787848147) (w 0x21161348de48f0b 0xeb248ac0f716ad 0x24c5b143ad8782 0x24ee12885d69267))))) (q (q (q (q (w 0x21724a8ca071a41 0x16cc2dd447988f2 0x25be07a8b9a8b77 0x55a4d3c00507dd) (w 0x5e42c849b78332 0x180c50d4a0782da 0x2fc4de4a11868a 0x28a61a28aa49443)) (q (w 0x18cc17386011435 0x15f45e64a1b8c72 0x2b960e38a74945f 0x2be65d9857d0aca) (w 0x305a588c6451a65 0xd7c29b4b5783f2 0x205e40b8a828a6f 0x2dbe12485df1541))) (q (q (w 0x20f25cbcded11a9 0x56c3c84b9b82b6 0x47419d891c974f 0x2eae1e8891d8006) (w 0x21b234dc69b10d9 0x78c5d54bb3885e 0x2f6e3078b1c9757 0x104600181970821)) (q (w 0xc455881711c5 0x2f9e2c48be6902f 0x239261ecd5d11c5 0xc49c4c799bf6) (w 0x321e17680b09273 0x2b7a648c077002d 0x92462b4cab87a2 0x32d6133824498af)))) (q (q (q (w 0x14c2660cbc906a9 0xc3bc45318006 0x33d60018d728ef3 0x1e3a4c3c98719f5) (w 0x21da686c7a3032e 0x159a5d9c8671766 0x6bc2b44567834a 0x261c5524d118752)) (q (w 0x34860fc816e930f 0x353e480819710b9 0x2d4a3bfc0030efd 0xc56c4b538006) (w 0x19be337815695b3 0x5ba6a9c4a505c1 0x356617288ed01ee 0x13b224cc0030931))) (q (q (w 0xc27544ed8006 0x13a600184e889d7 0x128224fc003093d 0xc24e44a18006) (w 0x13be00184ee893b 0x105224dc0030935 0xc4f344158006 0x2616001898493cf)) (q (w 0x2c0a56bc00315ad 0xc4c44b038006 0x24de00189369313 0x2bc232dc0030cb5) (w 0xc4af4af18006 0x1e06001878092bf 0x2ba18fc003063d 0xc5bb40af8006))))))))) (q (q (q (q (q (q (q (q (w 0x2d060018b4096ef 0xe5a00cc0030031 0xc2fc43978006 0x2b2e0018aca8bf3) (w 0x2f624a0c0031281 0xc5464bd98006 0x2bde0018af6951b 0x2c0257ac00315e9)) (q (w 0xc3474b018006 0x165e00185968d1f 0x35322e5c0030b95 0xc5134d4d8006) (w 0x79e00181e6944f 0x282220bc003082d 0xc6ca4a098006 0x1ace00186b29abb))) (q (q (w 0x3742642c0031909 0xc5e84d738006 0x36060018d9e97a3 0x1d426a3c0031a8d) (w 0xc62a47518006 0x36160018dfc98ab 0x13c26c3c0031bfd 0xc6ee44f18006)) (q (w 0x14600180509b13 0x3802579c00315e5 0xc4be4d8f8006 0x7e001801e92fb) (w 0x1726b5c0031ad5 0xc378405d8006 0xa7e001829e8de3 0x1daa001c003021d)))) (q (q (q (w 0x1d4221410f804e 0xf4420a842700e2 0x10045ba4071871a 0x6203ac5df075e) (w 0x1c1c24f44278486 0x1dae6a985fe8887 0x28be4b98361145d 0x107c5bac0311979)) (q (w 0x78c4ab4cbd8ece 0x365601481b69aa7 0x90a339c6731595 0x1b9a565c2411a72) (w 0xc2269cc4c50992 0x2b9452b4d9f8572 0x24b400c4ae58afa 0x33ec1a882e70492))) (q (q (w 0x2b2431b492d86a6 0x191427b4da585fe 0x331227bc1b1074e 0x3dc4fd428b8516) (w 0x2d6607f8b5893f7 0x31da096c2910259 0x1b72564c2ff1592 0x8c26dac4710166)) (q (w 0x88c5704dbf837a 0x209c5364223966a 0x7142bc4827800e 0x6e6df801a8af3) (w 0x363636c86ad1b19 0x18e41e08b2105c5 0x36fe26b8303095e 0x374607580e50df9))))) (q (q (q (q (w 0x127a6eac419116d 0x2446094ddd8702 0x37b669b876e9bc3 0x7641964df38cb2) (w 0x37f60f1831e9bf7 0x1faa6ffc34519f5 0x140c2744e0182b6 0x358404a81709c1b)) (q (w 0x6ac148816c9c27 0x4b270bc2e305c2 0x1c44274412d8692 0xc041704e198e06) (w 0x388e11f83aa9c43 0x55a716c1ad0ad1 0xe9c6104e2f8d52 0x38de2248ad89c67))) (q (q (w 0x13ba5eecbdd0c71 0x31f400c4e398892 0x38f611a80189c77 0x322600780091911) (w 0xf0c00c4a97952e 0xfbc5ff82029c7f 0x31a210dc21b123e 0x2d46531820316a2)) (q (w 0xc1e183830519bd 0xa041bf8b35163d 0x2ffe1768852963f 0xc6c46a870d1bf1) (w 0x269c55f470d8e1a 0x286457584d10432 0x31a63898a82934f 0x1eaa6fcc57d1b25)))) (q (q (q (w 0x18c44bc4e41849e 0x18c6480885d0efa 0x1972543ca8708c5 0x364c58c4e43807a) (w 0x5a722c57d1633 0x2e32723c011002a 0x39261738b8d9a6e 0x105c4234e4b8492)) (q (w 0x13aa681cd0310e6 0x11242504e4d8892 0x21b440987e29c9f 0x1c07c8bb69ca3) (w 0x35b60f98d6c9ca7 0x195272ac7070941 0x9445c64ded9bda 0x72e0e58af09caf))) (q (q (w 0x14c255ecabd0f01 0xad44eb4e598a06 0x34966928ae093af 0x18ce3198d9f0c71) (w 0x37b26cfc7410f01 0x36541204e5b8b66 0x1cc43c04d958486 0xbb45444e5d8ab2)) (q (w 0x213c4f38b8d0fbe 0xa1e05682869513 0x5dc1dd8d091179 0x19541a683430bae) (w 0x16cc31b860118aa 0x201445f8b11118a 0xbac4d682e71102 0x1dbc3a5884f05d2)))))) (q (q (q (q (q (w 0x191c45d4e5f9a6e 0x397c25988bd1cb2 0x397e69b87191a66 0x3582730c50509d9) (w 0x9743554e63835e 0x34dc3678b8d07a6 0x70c34646ab9cbe 0xcb409d8d228d1b)) (q (w 0x275c15785e10472 0x349669288ca9a47 0x158c01886351a46 0x158e465857d0aca) (w 0x1072691c2b91a49 0x2f342f084950c2e 0x34cc2b18d231b22 0x232c2be85651106))) (q (q (w 0x34cc32286ab118e 0x185e1248b528ac7 0x34dc4a44d23909e 0x26b630e89ad1293) (w 0x348c692c5e10ad6 0x1aac4638563192a 0x1aac69288c68ac7 0x354230bc84f0c2e)) (q (w 0x2cf42f7873b058a 0x1de4398875505d6 0x14d43c0877f171a 0x230c40288bf118a) (w 0x3652691c2490c8a 0x349635588c714ea 0x5dc33383d512fd 0x64c2db827f048a)))) (q (q (q (w 0x166c2f78021031a 0x1d542ab829d0ab2 0x15ac33287310e82 0x14d451387810efe) (w 0x7bc46285e114ea 0x348c69281d903f6 0x213c4408805117e 0x1aac4638d331192)) (q (w 0x185c46585631186 0x14d453e87808327 0x7640fd88c504ff 0x1aac4638d331a4a) (w 0xf5630188cb1186 0x19342cc80450b35 0x2e343bc874105d6 0x191446285350f02))) (q (q (w 0x64c30483d50492 0x213c45f85631186 0x8a44648d330626 0x24da022cd331986) (w 0x32544d6419385e2 0x370c4ed88ca87ab 0x1aac427856b07aa 0x1e0439888331192)) (q (w 0x9245444045808a 0x2c4446280450bc2 0x34cc32086ab118e 0xf561e88abc808b) (w 0x158e1a483470cf5 0x216c22483d109dd 0x51a30bc851109a 0x51e11a823704a6))))) (q (q (q (q (w 0x94e25a84b90dcd 0x3982212c42b0849 0xcd4359442b823a 0x180c4c4464d823a) (w 0x110e221895e8ccb 0xcdc6f94667871a 0x20163018af68d57 0x9da275cb8709d5)) (q (w 0xb9c1708275076e 0x196c3aa86d906a2 0x1904322832f0efe 0xb547134277835a) (w 0x9dc0d581ef065a 0xcb411f8156876f 0x68c47a83b7194e 0x9de0d5891904ee))) (q (q (w 0x90436382211b61 0x25c22643b7856a 0x272c44e8e168d8f 0x25fe1248b8c909f) (w 0x213c14482770d8d 0x272c148871711ea 0x1c5a13bc27705ca 0x9dc07980f913ee)) (q (w 0x9ca363cdb1039e 0x7e459f82470102 0x213e07982768103 0x5f40fc804d0659) (w 0xb5c44e8027109e 0x202026c2b504ee 0x14ac12340818302 0x2274363804d0102)))) (q (q (q (w 0xcb2026c27705b2 0x23d422683b702aa 0x61413b82d705b2 0xcb2026c04d03de) (w 0x43c12382db1232 0x317c38b809104ee 0x20613b810f009a 0xb7c0d6801f11c9)) (q (w 0x9dc08780810642 0x14aa040c90f009a 0x9dc44e808103f2 0x9dc44e8cfe8103) (w 0xaf4630410f809a 0x9dc16d832d14b6 0x24643208081009a 0x7e404889e1000a))) (q (q (w 0x7e40488247021e 0x112470c404d821e 0x142c3f340818ee2 0x5566cf859e821f) (w 0x16f213bc2ef10f5 0x3f41e143b787fa 0xff6584865a8787 0x1136728833512ed)) (q (w 0x8c218fc27d063d 0x1abc5c846c784a2 0xbfc646800512a6 0x3d4717484f813a) (w 0x30842d68143040a 0x266c612816f083a 0x8124bbc91f013a 0x32042d68c391c5e))))))) (q (q (q (q (q (q (w 0x25dc04e841d1842 0x30e461045ad923e 0x15f442785ad048e 0x225a2d6c185013a) (w 0x213e1ad835f0b32 0x2c7a1e2c3c50b19 0x11ec30549778b7e 0x1dbc19b86ab0caa)) (q (w 0x71c4aa49899a6e 0x23324d6c1fb0486 0x9843fe4a15942a 0x202c6ce863694fb) (w 0x1dfc4d486470c2a 0x5c41b882d701b2 0x41414982910dfa 0x22c41f488a69513))) (q (q (w 0x2af645488b71166 0x121a4fac9f511c1 0x13cc4664487891a 0x1e1a279c8e7117a) (w 0xe347274b09897a 0x2a2607c8a889623 0x1236246848f0c29 0x137c243848b0299)) (q (w 0x3b407e834900c6 0x1ff42c38a890276 0x27f41498cd10b12 0x29a243c28905ae) (w 0xa240a9816104d6 0x140768c9d01da 0xa244fe8cd11512 0x123e243829305ae)))) (q (q (q (w 0x18563d186670f31 0x279633389e50939 0x2c7e3ef824f13cd 0x123c02fc05f02c1) (w 0x1ff454480ed090e 0xa244fe8cd10b12 0x1232243c29305ae 0x3792246c34900c6)) (q (w 0x3b464e826b00fe 0x27e414487fd000a 0x1ff42438637091a 0xa241498cd10b12) (w 0x2a2409d82d713fa 0x1236049841e890f 0x123e47389f509e5 0x2a2400282190919))) (q (q (w 0x24c4f4448d81fa 0x107c0a1863889e7 0x1234049800505ae 0x24ea0a1ca8901fa) (w 0x14bc246c8e518f2 0x27a669b874b18aa 0x261a4fccdeb11c9 0x276c46287df068a)) (q (w 0x20441a49878886 0x2064c388431066 0x18dc00c860113d1 0x2042598def13f2) (w 0x15ac137815b1406 0xf7c2e282270103 0x89e0fa83c90096 0x29a02fc06300bd))))) (q (q (q (q (w 0x1464e81610102 0x18e09d80590792 0x17c02c8349044d 0x18c0fa80930276) (w 0x153c3fe81f500be 0x15a42b28b170702 0x24c27981430aaa 0xb6c16b80d90512)) (q (w 0x2a2407680fd090e 0x349a02fc2930a82 0x1c1c3aa8abd13ca 0x18e247895f0efe) (w 0x15ac4fc842f0919 0x1d543a58abd1802 0x18c00c877f1a6e 0x1406c85410756))) (q (q (w 0x121c02f80ed01fa 0xa4c16b82db1512 0x244123405f84ea 0x2a2416d805f03f2) (w 0x18e6c388a880bf 0x17a040ca3115e1 0x11a202fc6470c8a 0x35fc1a941438906)) (q (w 0x6740a18636844f 0x27f4181837c84df 0x27e42178ac085af 0x22ac5d587e286fb) (w 0x280c43688cd11c6 0x123e50c887e890f 0x2b7a2bcc3bb0af1 0xbfc6dd45c58792)))) (q (q (q (w 0x183c3b58ba89067 0x22723b5c2ff051a 0xc8c12148359bf2 0x276e61c85e0930f) (w 0x1124a1c94305c5 0x34d463f49e581ea 0x8624f4c09d1336 0x68c2d74219894e)) (q (w 0xd8c210467b8cf6 0xdcc1f7442186c2 0x2c824fecb211676 0x17c1714a898ac2) (w 0x118407b84b09643 0x162453d4b3b8746 0x2e1e25d853094f7 0x55a590cb2105bd))) (q (q (w 0xc045904ba98132 0x154463541a7834e 0x30061288dc89757 0x2452612c0071c69) (w 0x7c46f04915800e 0x30c63648c3098c3 0xeba585c6c91615 0x364c5e643af9432)) (q (w 0x2b3e3648ace979b 0x3222635cdf91a01 0x59c0f5418b8316 0x322606384ac83d7) (w 0x319a346c5470d19 0xd746da4c67813a 0x31c61a68c70992b 0x7a10cc02f0431)))))) (q (q (q (q (q (w 0x37e4572401f8c3a 0x2fe05f8c8895cb 0x36fa07bc0f7104d 0x3ac39a482781e2) (w 0x32264df80188e6b 0x1f8a64ec24b0d19 0x6345904cc3823a 0xf061e08a8899ff)) (q (w 0x1c821e2c3c50c69 0x93c3ce4a8989e2 0x239c4fa8e5c9a03 0x358c49c4d2391c2) (w 0x349e1768d3c9a4b 0x21ea0e3c1c71995 0x6ca665c7b705f6 0x17742b241c7838e))) (q (q (w 0x74461345dd8b02 0x7cc6ca4c27983a 0x238c63c83d483e7 0x114a699c8cd1156) (w 0x211a059c0b308de 0xbbc487427784ee 0xbbc5e9445390ba 0x358e28188a888df)) (q (w 0x29f26c3c8230d19 0x384c1234a7d84ca 0xf3c17b83549b3b 0x133437186e702ee) (w 0x2bee19b8afa9b6b 0x921ecc3f307b1 0x26f2012c0a702be 0x373c45a415f8216)))) (q (q (q (w 0x23e62df88f89b77 0x14c26dfca9f0ef1 0x82c0f54d9b9b36 0x82e18d83190082) (w 0x84a6e7c2e71c21 0x278c2ad42138772 0x389431785fe93c7 0x1d840818b69052a)) (q (w 0x2da414a84611676 0x216c539890a8207 0x18be1278bd088c3 0x13a2539c1e30d65) (w 0xbb43e04b6987ee 0xd4467d84529bc3 0x241c1f489009bcb 0x37ae463890d11ae))) (q (q (w 0x26aa6f9c5ab0ad1 0x26ae49c8c3b0a0a 0x2d32708c2fb0f59 0x7bc6094b4d8bca) (w 0x2ff46aa86629c27 0x33f26aac2e905d6 0xfe42cc4cfd81be 0x6f42ac43f387e6)) (q (w 0xde44bb43f9838a 0x385e524835092ef 0x386643a853510e5 0x34c2522ca4510b5) (w 0x6341fe4d31813a 0x1041c886dc9c4b 0xecc2278447192e 0x14d4541841507e6))))) (q (q (q (q (w 0x1d0437983d11036 0xfce4af87130f02 0xf1a36ec9651281 0x1d043f741d783ae) (w 0x9245078aa0878f 0x283e07c8ba88fdf 0xa241884e27827e 0xb94171803503a6)) (q (w 0x27d456f40338066 0x107201ac8e511c6 0xd143f240a38146 0x239c28a8a2883a7) (w 0x250a144c9090fd6 0x17ba514c41b005e 0x190427b4e358c06 0xdcc1cf8aea89ef))) (q (q (w 0x19141f7458d8b1a 0xdcc1cf84191c9f 0x170c1f7439f800a 0xfbe0028a650bbe) (w 0x19142e1c00912fe 0x389c1cf858f05fe 0x13dc0ea82e70a9e 0xe7c322858c873f)) (q (w 0x75627b81d51c4e 0x69c590864513f9 0x1cdc2c5439f800a 0x1d9c51f439f873e) (w 0x328c45f458b9642 0x152c2a288cf11ee 0x163c0e880748b1b 0xe7c2c5800b173e)))) (q (q (q (w 0x389c0ea800509ee 0x1d40158aac80eb 0x75427b839f0b16 0x2dec3d540759c4e) (w 0x2c7c3cc41d58f36 0x38e44f387e0873f 0x1d632280748b17 0xb9c39bcaa11719)) (q (w 0x9140f781748ecf 0x6404d81ab1ac2 0xc9450741758ece 0x358420f802f05ba) (w 0x1d9e0ba809b0356 0x645078129073d 0x9c4a1439f8ece 0x4542c583c91452))) (q (q (w 0x5d41cf8a0f0252 0x1d9c4af8713153e 0x37fc3f5439f9c4e 0x37ac1cf8a0f0252) (w 0x28c432d86d90032 0x190427b876715e2 0x9d459c439f9c4e 0x5d63228175073e)) (q (w 0x393a013c0271449 0x1453285db0802 0x1d60ba80751c4e 0x23920baca9f1719) (w 0x1f0a1cfc8e916aa 0xbec1cf47679c52 0x38721cfc8e90f86 0x226c40e821108f6)))))))) (q (q (q (q (q (q (q (w 0x2c9c5c68629121a 0x1b6417d862b1c52 0xfdc69b87630cb6 0x56c3f648bf9272) (w 0x236c4bfc5051287 0x389c49c8075117e 0x10e43718216917f 0x13fc67a8a6f0de2)) (q (w 0x1f3c3d787b90f96 0x24e41fb88bf0f82 0x163469b874b073e 0x2acc7138af11462) (w 0x1f1c17d86f0842f 0x2acc10b89051202 0x10fa10bc6410032 0x24e41c483f709fe))) (q (q (w 0x1c1c55987c30ee2 0x1f1c3dc87cd12be 0x102c3e087bf0f8a 0x173471380750142) (w 0xe7e69b8b448713 0x24e21c4c3891566 0xe2446d88e912fe 0x389c03a82171566)) (q (w 0x85e03a815d0c82 0x6c41d380f90065 0xce03a8089042e 0x86c16e837b194d) (w 0x35bc6b08b8d05ce 0xbc6b882450492 0x6ac65d8e27083e 0xce03a80890066)))) (q (q (q (w 0x370465382fd05b9 0x191413583ee8363 0x1d45ba80ce842f 0x256c3228dea8437) (w 0x28c432d86d904ea 0x85c00c829315e2 0x2417380751c4e 0xcc0d3821b05fe)) (q (w 0x177c2e083ee842f 0x3e4172426984d2 0x19ac39d8d51031a 0x37ac48382a10a6a) (w 0x9343c087311a7a 0x24045788a310b1a 0x2e34128881d121a 0x85c13486410c8a))) (q (q (w 0xb9c17f80090412 0x69c30e8e270436 0x13dc03a80330032 0x85c16b8032842f) (w 0x9147258b20842f 0x22401982170356 0xb5c004403380ea 0x6ac00280330e5a)) (q (w 0x73c63e40098136 0x14003800b0012 0x2604d81ab048a 0xbfc003800b18f9) (w 0x2392004c0050012 0x258a03ac86d1a9a 0x2e34128887702b6 0xb9c00c81751a7a))))) (q (q (q (q (w 0x260198009197a 0x30b2044c7070939 0x13e45074175800e 0x18f42e1421794ca) (w 0x394c17382ff0602 0x26420f803116ea 0x297c10b803319ca 0x86e6b5879c842f)) (q (w 0x2610b8a5f0011 0x2cda10bc0050761 0x2545ab42699526 0x984120426b800a) (w 0x162149c1ab03de 0x254c1ef8061123e 0x174c35540598106 0x60455540618d2e))) (q (q (w 0x24e4310852285af 0x3e439042dd9a7a 0x363432d437b81e6 0xec604689d88713) (w 0xfbe09381250e49 0x139a21fc25d0f49 0x284a27bcca9194a 0x13e66158c450dda)) (q (w 0x27622e0c58917b9 0x67c3a445c3813a 0x188638b86e50d9a 0x1c0178969176d) (w 0x16ae2d58df30756 0x2ee2376cddf11c1 0xeac015802f1c5e 0x262239dc1ad1c5a)))) (q (q (q (w 0xf3c2f4875f8ebe 0x16cc02a859b0bf2 0x196c33a87810e82 0x1d7a3dfc3371cb6) (w 0x1bbc2eb475f879e 0x166c2fc87bf0bd2 0x1e043a0867100aa 0x396c23d865b0cea)) (q (w 0x16cc35583f7066e 0x17a41dd8b5c8bd3 0x25c42eb82eb07ee 0x196c36c87810ce2) (w 0x1aac19b8e5b08f6 0x26fc45c45e98b66 0xf3c00c81d9084a 0x17a412482510f7e))) (q (q (w 0x11ec47d88a3104a 0x16cc35583371cb6 0x2f4a212c87b1216 0x196c36c842505d2) (w 0x10c4474442590f6 0x26fc338c8b90bd3 0xa8c6a446ef8492 0x1bdc43d83170f56)) (q (w 0x1efc37787788f7f 0x21ec18b86f703b2 0x1bbe04a8724862f 0x236237bc1af19f1) (w 0x12ec27847bf8c8e 0xeec2118d8689e3 0x144155821108f6 0x34f46768b8d126e)))))) (q (q (q (q (q (w 0x132c17d889f1042 0x191c43c42118f9a 0xcdc6438bd2917f 0x78c34b824b049a) (w 0x19d436c890911ee 0x1f3445f88430cb6 0xcfc69448bf8c86 0x177c2d88b3d15ee)) (q (w 0x34f42628249049a 0x20846768939151a 0xbb472b890d11ee 0x1f3446c85031086) (w 0x14147004969917e 0x262646c893912ff 0x83443c8cff0d8d 0x1b3c21a8db50666))) (q (q (w 0x34dc17382f31326 0x208472b8cf50f02 0x131442188f7113e 0x26fe26589110992) (w 0x2fc1598b210535 0x36445868637036a 0x29c041817a8537 0x21e43f58065184a)) (q (w 0xd545e983d30492 0x19841118d3b1142 0xe414d82e705fe 0x2d644df890d0b82) (w 0x132c46489111662 0x1f344c484b315ce 0x1964b4885f117e 0x93472c8b3d1a71)))) (q (q (q (w 0x2084173835506a2 0x1c7c42188f7113e 0x20e69b86cf12be 0x83443c8cff0461) (w 0x2bba118c8430666 0x108c69c893909fe 0x92c11887789143 0x8c63c089931086)) (q (w 0x19ac1798b3d06a1 0x228469b86cf1042 0x20c118889f11ee 0x84448888d90846) (w 0x217c03288b70b9a 0x20e3e688bf12d2 0x84612682f71719 0x22dc10880831aad))) (q (q (w 0x1963e6884300ca 0x34e4371850d1271 0x19ac0bb84370876 0xbcc42f89110462) (w 0x35ac54682e705f6 0x93c47b889f1042 0x1943e688430f52 0xbdc6b587a88107)) (q (w 0x210c3e680650106 0x20e0ae806591ce 0x1941a281590fd5 0x1ea4127877880cb) (w 0x19603288430106 0x2bcc69e868b0425 0x2e02041c51512be 0x8c60e283bd0c46))))) (q (q (q (q (w 0x10c44868cb50f51 0x320403288b7085e 0xbde0328097005a 0x3640328c990885) (w 0x1bf407a88c915ce 0x1ea21decdd105ee 0x24e421888d912fe 0x2b9c1de88b70c8e)) (q (w 0xbdc37e80f51192 0x32846b342f79ba2 0x16b42b0858e877b 0x31840ff84950cc2) (w 0x1945318c210122 0x1ea40ad82888b1f 0x1dbc2c7890d087a 0x13cc6a286451a6e))) (q (q (w 0xa2617b806503f2 0xbdc0fc83bd1b42 0x139a144c28900ca 0x239a17bc57d1972) (w 0x382c42f42898512 0x34f412482e705de 0x21e419b80650d2e 0x9144ed841e877b)) (q (w 0x188e69b8dca8b1f 0xb8237ec3050581 0x184c24847eb8606 0x210e15789ae8923) (w 0x2e7a45fc0ed0ef9 0x23664ee841d00ae 0x2cf472d82a91a79 0x19144a342a9879e)))) (q (q (q (w 0x25a61778d3c928f 0xc400f497f967a 0x2626257877d05c6 0x75c46483a519ad) (w 0x1f3459e811304a6 0xb8442f8a8d05d6 0x191c21b82b3057e 0x359c33086370c72)) (q (w 0x99c13082650f52 0x19447b889f1042 0xa245c682e70ef2 0x34dc3678bd710f2) (w 0x191448442bf8966 0x243421a875d0b66 0x21e43b788f7113e 0xee469b86cf17ae))) (q (q (w 0x16c457b43a58a5e 0xafc31b85df0c02 0x14bc2598b8d05ce 0x217a15fc61d074a) (w 0x12ec5a988c91312 0x19425982bf1222 0x21e41448b8d05ce 0xa2669b86cf17ae)) (q (w 0x21e41448ad10f7d 0xa2669b86cf17ae 0xf241c0840d1ba9 0x22dc07187a8857f) (w 0x38e032842f087a 0x5dc684875d1271 0x1ea412a843b086e 0x9145d5808f053a))))))) (q (q (q (q (q (q (w 0x20840c681bb0482 0x34dc3b788f7113e 0x177c2d88a7b0c3a 0xe96144824900ca) (w 0x19b41d28c990ab5 0x15ac57089030efe 0xa2412480650bc2 0x19860458064874b)) (q (w 0x76460f859d1211 0x1d0415f86610486 0x1942ef85b10f02 0xe946b382890492) (w 0x6340458244857f 0xe946b382bf0ab6 0x2b842f089030ad6 0xa24124877f0cda))) (q (q (w 0x6b45ef42bf80ca 0x1b8c2618938874b 0x10ec21b81771a12 0x1b3c5f88ccd04aa) (w 0x6b400f475d9a6e 0xf4c70047bf8356 0x9143df885f05de 0x1b3c03282490cc2)) (q (w 0x24443ae87a91a6e 0x227c47b8289057e 0xef43af42bf9042 0x191442f82e910f2) (w 0x240c48481ad128e 0x6340ec855b0b3a 0x107412282430792 0x22dc3d48381011e)))) (q (q (q (w 0x10f42e985d501c6 0x92415f890d085e 0x19447b88210512 0x34dc367877f0cda) (w 0x19647387810e82 0x331c705828d14f9 0x38e550896a811f 0x192144c63d00c9)) (q (w 0x2d1c38a42bf8c7e 0x2d0408e84ed0b62 0x2bd21dec3370a16 0x180c72d463d8676) (w 0x198632080648c7f 0x1c5619b8b8b17a5 0x1d76093812502dd 0x1ac23d4cd5507c5))) (q (q (w 0xc62280c4ff0a02 0x1efe13e83e30456 0x292a3e6c27d0bf1 0x236a410c9f9097a) (w 0x128422487c10982 0x2d9c298449f893e 0x1b0c0ab485f887a 0x21e61c085688d87)) (q (w 0x1c9244fca2b0631 0x358245bce6312a6 0xa8c12148c99a5e 0x1aea473c32f013a) (w 0x14d41c083f91962 0xec322890b1282 0x1cc43a08c5f0e4a 0x1de43c082e7054a))))) (q (q (q (q (w 0x6340d58905171a 0x90c12389e10492 0x194114831311f6 0xcb235dc8e70c82) (w 0x26c39281370522 0x26e47386bb012a 0x1aee4738a210659 0x229435d8e251b39)) (q (w 0xcb413a809b10c2 0x8f420f46bb91ce 0xc445281370d0a 0x8f445b8c170d76) (w 0x1aec09b86850136 0x1bbc123409b914a 0x1aec09b809b1ac2 0x4dc04e815701b2))) (q (q (w 0x1a1646487248137 0x1aee04a86dd1209 0x10741e48add11d1 0x107c1d188cb0892) (w 0x254123818d0d76 0x236c032890b0d0a 0x26c32386410c8a 0x206c3258bd8812b)) (q (w 0xf443c087410b32 0xe4433c86de8137 0x5540f486070d3e 0xe463bf866d07a2) (w 0xe440208ab911d1 0x16dc04d844f088e 0x1c4c3a085990b6a 0xf444af878102aa)))) (q (q (q (w 0x242c323853511b6 0x241432080650c8a 0x8a418988fb1146 0xe621c8c0951172) (w 0x401f84150766 0x236c1e888fb1146 0x1b465b87aa8003 0x1b7c1c38415085a)) (q (w 0x40f486070d3e 0x228c65585b5121e 0x257c37a822911f6 0x325c1e88599041e) (w 0x646d87810e82 0x32bc1a483471915 0x177a1c3c32f0cae 0xe6648785b114fa))) (q (q (w 0x236c216c50311d1 0x2e4c1cc8af68b33 0x34dc3b788fd0b32 0x32842f487aa8733) (w 0x2bda2dac5b3121e 0xa3c39285b5085a 0x179c1c3832d0732 0x15046138d110002)) (q (w 0x25445c83130b26 0x113c69b876f0bca 0x236c22488cb088e 0x31ba000c3910aaa) (w 0xe1e47e8a7d04be 0x90c03683b30829 0x7a434f86df070e 0x72c32583d50082)))))) (q (q (q (q (w 0x13bc1a4832d04ea 0x1c4c2838caf0a12 0xf444af881b0dea 0x1914032890b0002) (w 0xc4c47d88a30c82 0x82404a88b90452 0x55a000c8db1916 0x27433841e98116)) (q (w 0x13da1c3c08b0f56 0x13b21c8c22317b6 0xba41054399881e 0x326a105c1c104fa) (w 0x1464099442d84c2 0x3244401444f87ce 0x343403b8ce08a0f 0x14665f086388a13))) (q (q (w 0x192146c28d00c9 0x17fc03245b58c1e 0x14f62f2853c8bd3 0x1922a0c5e50a81) (w 0x179423445f58bea 0x118e2f2846288d3 0x11aa233c5e508cd 0x1794324446b8bca)) (q (w 0x183630680648bff 0x2b1214ac29500c9 0x2b1c032460f8bca 0x19262f28b948c83) (w 0x2ee2325cb5f00c9 0x179459846718bca 0x137626e80648cf3 0x2eda342c5e517d9)))) (q (q (q (w 0x17945f2469f8bca 0x1b762f289de8d77 0x268a36fc5e514b5 0x17941fd46ef8bca) (w 0x22de2f28a3687f7 0x2d92464c5e51b09 0x179458a48e78bca 0x240e2f28a6891ef)) (q (w 0x1c72288c5e50a21 0x17944a8471d8bca 0x184630880649213 0x2a1a486c96f00c9) (w 0x179461749118bca 0x20ce4198064928f 0x9ba4a8c5e519a1 0x179455e426f8bca))) (w 0x6762f2819c92df 0x50a4c4c5e51a45 0x1dac03241438bca 0xed7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5030577380086666374012628246937720),(1,9150620989089882620001),(4,136903090692231),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,1425454),(13,411078048925822023393198867443441444667426),(14,10847144907794660253719),(15,1035928528602734689),(17,109962371203209),(18,60150553536432805996773516),(19,13892771975),(25,963884132261617799),(26,109416642166248085255880778),(27,8892123369431062618246),(34,14362787926),(35,6493952051612128206984),(38,1080966727188471920),(40,66527433523256),(42,1414162722278776874),(44,113813211979915),(45,136354006221005),(46,9150666050926625734753),(47,1121499123834839191),(48,7584055355),(49,6937153602761000305435512970862614),(50,1982578),(56,454635022720153215127120197213664087130129),(58,131953878368303),(62,15503843463),(64,371),(65,247617326743442170384931332122),(68,1932092624492707862),(71,73451135912689120964960431),(74,9150517408498885935224),(77,4243233075995502854223),(81,74962293200719307370725518),(87,846853145309220565352855535686),(88,52174511276858908223245567086349860904),(89,282280555386464868729455443995),(90,156547503123621811077211596800599509188642),(94,109412029908202684592807978),(95,118761685672083),(101,65288783476244755810246792),(103,13893157009),(106,4462655056206179551408873255616652),(109,986406528176316550),(113,91282754466637057448337422),(115,873798944769106058),(116,118211795427475),(123,8486470661088258408595),(129,8966171580347039801491),(130,100615448510550),(135,1053928081825964123),(144,122407096840672632358789126),(150,6899906537418346700947),(152,824256598410469415),(153,8117553796212875042955),(154,15791237168294584082458),(161,1103501769634365555),(163,747788327911460538984306098190),(164,118211594076249),(167,1116958685869645852),(168,1035927976296177703),(170,58830449360938),(175,977394930338185369),(177,80273610948643),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(186,8929061901823173116039),(187,14905419600110310195234),(188,873791246241448070),(189,873793445264703622),(190,873797843311214726),(197,8412526041763293757582),(199,8523269561548874596490),(201,544999332492271641),(204,963870386017198219),(206,981904029939548275),(207,34156102457758341510160431),(208,282280555275775397087943393307),(211,1121499123834757255),(216,37886791143605540932545076570524688534),(217,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(220,1035927981531652230),(223,75264155684704447117074579),(227,8892371075109162901638),(228,1053944579802652841),(229,63779392602162),(233,126454307012669),(234,916150590515426508145647042576),(235,128102769434758),(243,26391433527334),(244,96217603424401),(245,262473513392659557448776220682),(246,10994736881380184383498),(249,71032878224385271357874344),(255,1085496166949920910),(256,1053944579064430763),(257,1053937981860438154),(258,1053944578930204810),(259,1053944579064422538),(261,52174531574135881641439197620817240110),(264,3154452505),(265,386577386038335462755241217985166960730138),(267,8634008573885799587975),(268,126458401448087),(269,79171280109615),(270,103915594293390),(273,136905372786861),(274,132503836164269),(275,1441283832623792176),(280,277330306792439746886575341625),(297,123314123386405015691821122),(308,7895891077219287007257),(309,8486434621845811880075),(311,9187460449436949430387),(312,175925820252177),(315,1116994974383554617),(319,8892123340291521175594),(320,136905372827849),(321,1085468127255675049),(322,14362820694),(323,2312442300355490579888528234397719),(324,1925234),(325,968375087236817043),(326,100617462112370),(329,8892172917275381571719),(330,100617327632498),(331,837769598330101906),(332,56826413423925238221193362),(333,41377130308681979111114787106384576646),(335,279804675603064522010156875805),(337,1450044),(339,819741454247182390),(340,123616834501696630471065634),(342,14020043469356679004211),(351,1794162),(363,131953543487632),(366,544988887400538172),(378,1116995522328051832),(379,9187564043226314039467),(387,9187505471138766872729),(390,136351858475160),(391,175925618925585),(395,9150639005135377096731),(399,517946396431958042),(436,9187564043226314367183),(437,14794739153262386675778),(445,824244503850336284),(446,8855401038960741064793),(449,16617195862012337906097615151594356742),(451,136351187067000),(452,824241198402494478),(456,75264598474125008059433128),(458,131951059927119),(459,846849518089030855946956030024),(460,12765561280205808680975),(462,1121523315976560841),(463,132499272040473),(464,1121523315238314134),(466,8523238035801190350995),(469,8523413693231168536710),(470,1049465170840576134),(471,1035945575932575944),(472,127008023109777),(475,277331515939638287204440408098),(478,1085417542941892637),(479,8412710711340798935190),(480,131957033328807),(481,968387731083419787),(482,75264635363109005356892328),(483,1052357241145241328294950420550),(485,2028466290842674116885172300431366),(487,15089945614031377539106),(489,21475295261),(490,486447589735653418),(491,1058442681200550027),(492,32040223946947669726396426),(497,11437499272096421175334),(500,111829881547431942942285874),(501,113263389532298),(502,8523413684433464967302),(503,1116979029653635192),(505,19109822912281631034617071769791774734),(508,1612345298024603689),(509,74962256293718162583183475),(510,30239925518358),(511,4746653366473757432138642799214726),(514,74961333870937287085457558),(520,463901001343385614),(522,1504245711217672206),(523,463901001410535438),(528,13893132430),(530,9150639005135377670199),(531,96768432914478),(533,12765583798203610259485),(534,1085496714558021798),(543,1053921485226065969),(545,48384350666774),(549,113261912653878),(550,460560846263167038119680909338),(551,564566854351322172346376364171),(552,152227352245898735853383168925775443311276603399633691749269495880),(553,1117024661197946937),(554,130305953980587),(555,118211392954503),(556,132506856292457),(558,8080642278821190549639),(560,11807033228536776048688),(561,981902380739747955),(562,981902380739747986),(563,963886882650996851),(564,981901281160478835),(565,981902380672106611),(567,175929981100087),(572,1080977172481572918),(574,12483526717),(579,70730204155715732374290479),(582,13577884630810639466543),(583,1597518),(584,75263749811297729922900116),(586,132506856521931),(587,10469769277),(588,1540279456911474758),(589,12617969311018801217558),(590,1540279456911474710),(591,846825948315481241548315213846),(592,1540278906820018198),(594,119861331779735),(603,122408203798455938494070850),(607,101167351930931),(614,2434136767347830231678982132613144),(616,9187505488733838868674),(617,129204361674891),(620,1080990368231374945),(621,9187505488733100589209),(622,132505044328562),(624,74962256293718162583183510),(625,1117012018358452376),(627,1121528813870399654),(628,1558296054712647754),(629,104580053358461655569883162),(630,1558296054712582170),(631,1558295504352788506),(632,1585333595798167581),(633,932347938948300939),(634,130306021105806),(635,75264524642111064458494120),(636,69823804979453883109982376),(640,117269494288334069109948482),(643,62265066808017147323080719),(644,69520835506133846053937167),(648,8043748803866770071667),(652,108208048306936699987476518),(655,14832844956),(656,1121523865061097589),(657,63778184716348),(658,106394622638975222121504855),(659,75264635363109004216041653),(660,57491443542417847953778846112267059206),(661,873798944500670602),(662,34760565381070958293868591),(664,193520556802136),(667,32040297801453765893636102),(668,194621209362531),(669,108211921663782136115421222),(670,136355885252723),(671,1062978720112394410),(672,15705333875),(681,16711983320),(689,68915745429563624255717533),(691,1121523314097250473),(695,12618009843415447429145),(697,13208413748962376736809),(699,931039717331005828323848421448),(700,36271648864092855810228258),(701,13282196226605859799080),(703,1121523315305160857),(709,856720399398554260308465418266),(710,1666464917665529957),(711,8892262988718240293006),(712,9150666051479267508390),(714,932341339932147846),(715,940939005888303287318314573850),(716,136354072559709),(724,981863890114289680),(725,73148535446330701119840422),(726,9187564044324550647983),(727,8633913992795529773222),(730,136905640812658),(733,70726329902555008782991400),(734,277331515939561726010775109666),(736,136905372663977),(737,127008023109807),(738,1630414673122517090),(739,131957302050988),(740,130307833176236),(741,481918149437308975),(743,13208765035231608365154),(750,1085497268072366249),(756,1099002567986659442),(762,16443531378),(763,108207753172554966517997666),(764,3959832618),(765,15705333939),(766,1085468127255666827),(767,128657491705971),(771,163425616307353245215308726278),(773,13724918087124272185396),(774,136905641074802),(775,1121523865061326963),(776,8338887703498350567538),(778,69521130482871455388450832),(779,7018293144695921571928420030791706),(780,116010826260627),(781,136355885252788),(784,594281946404500827703855243311),(785,62129588371516),(791,32438747373585),(792,5050914270840438401461761145094198),(793,9187523502580377649304),(797,1360112928539418638),(798,544998783004925981),(799,544998784414605372),(800,842273746773524594),(804,8043753311868605218931),(805,101167351881842),(806,50031738830877),(813,432),(814,14351864145614343323654),(815,120410415939723),(816,1532018),(817,14315123789751604543522),(818,4464630029828141572125),(819,463919145969901590),(820,15089733908562725388294),(821,15089887040847405711394),(822,3449191),(823,788215707032813718),(824,1040433780785995891),(825,11621863147636018077725),(826,3547451),(827,837768498281513018),(828,9187460451637516640371),(829,579424854020289055635369484460),(830,62476170260689030679343862227705364546),(831,1414189110826254383),(832,3547417),(833,3186971),(834,569508639874179046496250413171),(835,3318043),(837,3514653),(838,277330306866150144393750085666),(839,62129588420650),(840,14794739135668052885538),(841,9187564032778806100141),(842,3187043),(843,483376),(844,10884029392041627942946),(845,102265118122042),(846,2150183023526277184971203076702218),(847,6863013045421294633075),(848,927843787484176442),(849,3350827),(850,270242369075757070),(851,102814606057614),(852,842269348727054478),(853,7248511035),(854,3547439),(855,118209782169742),(856,14315123807345938333762),(857,32989308600346),(858,3383607),(859,9187577545776375971992),(860,3449143),(861,134704403030131),(863,3547447),(864,3383611),(865,8486470663288825004182),(866,118211594363033),(867,1360149213027319846),(868,14497276099),(869,1711434386572542012),(870,80273610948675),(872,481917598943272974),(873,3088705),(874,995415378779332754),(876,3547457),(877,3187015),(878,569508639874179046496250486899),(879,75264487744095128156168307),(880,9150458859502760444038),(881,14942313105852063088706),(882,80273610948709),(883,15052993570294320398402),(884,1035908187906162790),(885,12064621030353373036610),(886,1035911484024758359),(887,134704738500723),(888,66528037503032),(889,3481935),(890,3514703),(891,127005338452103),(892,3187027),(894,75264635128894884081246356),(895,14020070494803673833564),(896,3383639),(898,4243188036150737166358),(899,3514711),(902,777497074875149279111913291823),(903,3383643),(904,3416411),(905,3514715),(906,14020966784803711713339),(907,1080944184179867760),(909,14698537099),(910,569518312461471699435135221875),(911,3514721),(912,702641815480746012),(914,1116972981198831736),(917,65894427117316265315844242),(918,6862977020473640075402),(919,977399330801049742),(920,3481959),(921,2941275),(922,96217603448967),(923,131951059468335),(925,73148535500378296238399663),(926,2974017),(927,118211594215559),(928,3481963),(930,12618090910408166268950),(931,7707602885330583078687521311883330),(932,1053922586415644778),(934,517946396499173398),(935,96218677321870),(936,544997684231733304),(937,9150283194377475915866),(938,3449203),(942,873792346491412614),(943,2434171436923296868801944423374882),(944,15705358563),(946,3449209),(947,45943645766385135535194159),(948,1080972771884908641),(949,9187496482082192269426),(950,7896138818633998917771),(952,12618090910408166268998),(953,113809789468811),(956,491568),(957,3088755),(958,1040432681274695830),(959,420),(960,424),(961,4243215057748501389391),(962,9150670556728431050952),(965,1414180314733232157),(966,85221144526906),(976,1080966175418753082),(980,64473846090296095888964230058988584994),(984,684627416971264024),(985,1080966174814773306),(991,6369444173129812637842476311650351),(998,63225878470698),(1000,84672462856331),(1001,4361238061868040971532107659731082),(1013,1121496924475826326),(1015,79172152467503),(1016,1080983771161567322),(1018,819735405792378934),(1020,837749804301860922),(1022,1026919683100868776),(1023,1441283833832013884),(1025,927821796849270862),(1026,66528171884636),(1027,136903694680169),(1029,981864992377716826),(1031,1116978479696125980),(1033,175925820325917),(1035,8634004020802041372698),(1037,481935743771099215),(1039,102814740168732),(1040,72543445067967612878266455),(1041,2454431560583041301546289728946210),(1043,9187559539076192723097),(1045,9150566928848098377817),(1047,544998782736498744),(1048,34760011924705551143452694),(1049,9187564043223428407410),(1050,136904701403248),(1051,9150648038178524889256),(1052,981886983817895994),(1053,96217066496016),(1054,16107815056),(1055,118209245298823),(1056,13086875665),(1057,8523229028602338467990),(1058,8892109845987662585992),(1063,199027308986435),(1071,106393515609144219029741656),(1076,1117010367815032890),(1084,127008760971335),(1096,66526963785815),(1103,427411269541433626037819477481425268195334),(1104,123314123386406114666496025),(1111,968374534997622918),(1115,569508639911113083534869594227),(1119,1040432681274695833),(1120,1515580),(1124,9150566931048329642044),(1132,4746653365566915461945483857084550),(1139,12618536779965616816195),(1142,968374537145409671),(1147,6863017558368448749683),(1148,1121528814138663081),(1153,7785363769252576936051),(1156,8523413677836462268531),(1158,118761685409906),(1160,569518312498392242719450267763),(1161,95667176218673),(1162,8486488680436113793171),(1163,136355549659256),(1164,1080966725309087856),(1165,7748470262960195641433),(1166,3394610777814538207261),(1167,13892935819),(1168,1117019159009239136),(1169,1117019161626460249),(1170,833263249520951440),(1171,1117024659184681049),(1172,7158124910807975280774),(1173,118761685901447),(1174,11806956645352945360956),(1175,1085494518957400233),(1176,689131016598634524),(1177,15772278923),(1178,13893189647),(1179,66528238829624),(1180,6510313560),(1181,1657386792527921199),(1182,968374534997680271),(1183,2028448957264014187371642338213922),(1184,517972787932479526),(1185,136349173612572),(1186,66497856748214234832306316),(1187,1103481976277581939),(1188,66528238960696),(1189,100615380738099),(1190,127008023109834),(1191,74962256293719262832951494),(1192,1121523862913581171),(1193,13892804747),(1194,1058448728514674830),(1195,11142297321521979711530),(1196,9150233641035196211287),(1197,175929444204591),(1198,8855419025868775497821),(1199,428),(1200,113808983547975),(1201,1080949679992578107),(1202,13892698183),(1203,113811266068646),(1204,8120664119),(1205,11142315338119512449038),(1206,1396182408629731366),(1207,7505070978810781986970028349177906),(1208,175925820325936),(1209,1121528813870399686),(1210,118210855911559),(1211,616566986015747811327707029698),(1212,1044962122311065775),(1213,1121523864993988761),(1214,4464630033127347781692),(1215,15089981642828597755938),(1216,963850593868234838),(1217,819733752497750062),(1218,436899747295887408),(1219,851283145722814606),(1220,8634112117639264075814),(1221,3579078226249758760989),(1222,3416379),(1223,80273610948704),(1224,8043438020307035308110),(1225,3481903),(1226,657604169670852686),(1227,7158142929604531273862),(1228,78621524475950),(1229,13893132463),(1230,62266099870727869073277062),(1231,118761685926023),(1232,1053955572166901857),(1234,981863890114265167),(1235,616564870211096047189250138316),(1236,3449175),(1237,8043708243432174264408),(1238,1058448728514699406),(1239,1040432131183337622),(1240,1117010367546597430),(1241,3416445),(1242,1121530462063755417),(1243,7896026203352466571403),(1244,1117005966950203489),(1245,136351656443961),(1246,113811198787734),(1248,6899852479376994861102),(1249,986407080079843475),(1250,7932924192900087103622),(1251,102814740168794),(1252,96217603424395),(1253,102816082477195),(1254,14430003350),(1255,130872714015405558066536474),(1256,1396146123604959254),(1257,270242369075724302),(1258,1053944579265749130),(1259,136904768463029),(1260,127008023109774),(1261,1085476923818508455),(1262,1035945575462789254),(1264,1040432130981970062),(1265,108205650081569638412247110),(1266,100065692770390),(1267,393245),(1268,1058459724167897239),(1269,118207567044679),(1270,128653330300989),(1271,15503745190),(1272,13208413754460270542886),(1273,127008760782983),(1274,1053968764360220768),(1275,102816149790859),(1276,1080981568514555993),(1277,972895731307700371),(1279,102816686727315),(1280,119857237205085),(1281,14631010397),(1282,977399328853983289),(1283,614090803558139176332473483398),(1284,12987489725866499047441),(1285,16174678121),(1286,1693419988063158328),(1287,113811735658631),(1288,544998783004901405),(1289,118211392684167),(1290,119856432029786),(1291,1080983767000817754),(1292,1695939),(1293,1121523865060343868),(1294,544998782736498713),(1295,8486484158686758821927),(1297,130307833036972),(1299,517972787932512298),(1302,2089335797133173826439968242941962),(1303,75264524642109967430238414),(1305,1040450275608486038),(1306,11142315338119445266446),(1308,968382784086392978),(1309,824250001340702771),(1310,56826413423925238221193367),(1312,1666398390298755122),(1313,120406926213216),(1314,8634112154473641828406),(1315,119310837670039),(1316,136349642858551),(1318,113259899387928),(1319,32040223946947669726396443),(1320,1040445325188653191),(1321,13892673607),(1322,1040455770549117063),(1323,1044962120163614886),(1324,487304290122605574901487157182466651111458),(1326,6789226075725338370219),(1327,14430101639),(1328,10335928343),(1329,13893189807),(1330,13893189767),(1331,13208332681418425950255),(1333,129207314800782),(1334,8486470663288824971398),(1336,1121528814205984944),(1337,481918149437284378),(1338,136905372336297),(1339,136352528539703),(1340,13651108582383788974135),(1341,136905372328105),(1342,8892357563211104788655),(1343,11585073225236054728730),(1344,3416427),(1345,12765628834750780792858),(1346,1515579),(1348,106391228167839785646039128),(1349,1121523315976298665),(1350,3691380761),(1351,7158165463545855164550),(1352,136905372786737),(1353,117657945710681),(1354,136349643120727),(1355,596758131740044746872449204366),(1356,1630427866859126826),(1357,127008761258150),(1358,12766079240343653146650),(1359,131953073455153),(1360,131951059410991),(1361,1396207697464320022),(1362,1711429987989159996),(1363,113810661916807),(1364,968374536943911051),(1367,986394982230483078),(1368,16174129201),(1369,136353804386393),(1370,136351858401432),(1371,2292159902540046336915620455915554),(1372,1558298803491651610),(1373,13893157015),(1375,1035947225669820618),(1376,7896134288640320413774),(1377,8486326530506415587462),(1380,9187564043223428407462),(1381,8597218666330316988586),(1382,932345739924947091),(1383,8597218685024632193230),(1384,6510305368),(1385,1053925882802675799),(1386,101167352160403),(1387,66528171720760),(1388,50583642456090),(1389,1035948325181448397),(1390,53332421525578),(1391,1630365194696540234),(1392,136905372786864),(1393,16174096433),(1394,1121528813870080169),(1396,1040449725517127830),(1397,1053962173465329862),(1398,1080947479962837016),(1400,416),(1401,6510280733),(1402,66528171753532),(1403,7785513052),(1404,9187564043226314096814),(1405,59379802398768),(1406,59379802406968),(1407,931039112868096016611281748041),(1408,32989308665882),(1409,30790016974870),(1410,1121530462130856089),(1411,132506856521932),(1412,5608458770086332391440),(1413,8486475169637500305608),(1414,8486331036855090659496),(1415,13208413754460270772294),(1416,103367400792108542871592982),(1417,1121523315976634537),(1419,1121523315976364201),(1420,8560329705974331457736),(1421,1040455772629491847),(1422,1121530463808970968),(1424,1121499123901980838),(1425,11142189231282564972561),(1426,74961333870937287085834423),(1427,175929981108249),(1428,116009685147786),(1429,3579078226248215167005),(1430,1121530461929537689),(1431,927841585306451985),(1433,1040450275608510671),(1434,136905372827879),(1437,8966158069548157690003),(1438,1842027227269890082),(1439,96768768655499),(1441,16617114724944771795730637837180223498),(1442,1855615545748684825),(1444,175929981100057),(1445,1121528813869301820),(1446,1121528812863561843),(1447,1035945575932559499),(1448,1053956125815570603),(1449,8120623152),(1453,981886983818403975),(1456,128104850071694),(1457,129206508961931),(1460,1558295504352813130),(1461,1116992773615460380),(1462,13087727702),(1463,129752036155439),(1464,8486466158039527440518),(1465,62568626423976765698785326),(1467,114860719424482289627127837),(1468,9187564043225576104141),(1470,100066094661648),(1471,968376736503939206),(1473,981884780835176502),(1474,176479401771068),(1475,1585333595798208599),(1476,1085496714625130601),(1478,458800),(1479,118761685926041),(1480,8597218683924583137414),(1483,114856808354507317928738876),(1484,101167351947411),(1485,16107815069),(1486,1080977172481187894),(1488,1630361895557636173),(1489,131951127035928),(1490,13318999609771288756258),(1491,102265117949968),(1492,113809789468807),(1493,130304208887976),(1494,1666466566462398514),(1495,100065222451254),(1496,247605539200129040543652315146),(1497,131955221282874),(1498,819741450354417718),(1501,14020646993487718981692),(1502,136905572950073),(1503,1117012562409168989),(1504,968376736504135827),(1505,819733753772818478),(1506,136905574121529),(1507,1441218404903411729),(1508,136351656902713),(1509,9150404798711757217846),(1510,8560329705974532849870),(1511,1121514518809747640),(1512,3959816221),(1513,21475319864),(1514,9187518998431128805529),(1515,21475319856),(1516,63779392733266),(1519,842273746773524627),(1520,1612416766616059942),(1521,1711427238203187229),(1523,1121528812863414441),(1524,797232803033186448),(1525,14563418203),(1527,131953610326070),(1528,21475827765),(1529,1085495067303846033),(1530,1121528813869301819),(1531,208928684867637),(1532,129206509478086),(1533,1044962122311327951),(1534,14315123789751940145186),(1535,100062001045529),(1536,8855491099951259574315),(1537,1121515068766748853),(1538,13087760490),(1539,9187564044322335940742),(1540,175925820301337),(1541,14905419600110645796898),(1542,1121515067826962569),(1543,819754099772031030),(1544,1666398390298886226),(1545,1085463729074946190),(1546,120406792102030),(1547,8486322025257252274310),(1548,8633913992245169733770),(1549,127006680727726),(1550,1044962122311000233),(1551,132506923172011),(1552,13893157039),(1553,842273196279382070),(1554,8486470650642897944723),(1555,1040455770481967273),(1556,777501306706093033125370069039),(1557,1040455773166624934),(1560,972895730300936330),(1561,13208620921142909927527),(1562,132506990272685),(1563,1950085030084952078),(1564,128106460790951),(1565,927827294809759772),(1566,131957099675727),(1567,8744810635517526139046),(1568,873796744135131270),(1569,990912328102002771),(1570,69823804979453883109982342),(1571,74962293200719305290121384),(1572,97318255157274),(1573,13892763787),(1574,3367548648892260790728930442054176270729756678),(1575,8633913992245169840270),(1576,13208337187767973437478),(1577,1035907085978312783),(1578,63779258589276),(1579,16175112241),(1580,103916131229846),(1581,203417369329699),(1582,8892384588107202551974),(1584,132502896615563),(1585,133602945056915),(1586,579425459663930110096941596806),(1587,579425459663930110099156189318),(1588,15827788350986566361114),(1589,75264524660127115456733337),(1590,100617260679315),(1592,517245814935963455138394303790344781029410),(1593,79172421148688),(1594,8412544060559849750675),(1595,1121530463808970936),(1596,131957099700320),(1597,96217603334167),(1599,7158160955548516860042),(1601,1121523862846480534),(1602,188022327369750),(1604,113811266027566),(1605,1116991675178483832),(1606,932346290217803914),(1607,100615649910926),(1609,103371201321300480420937750),(1610,2028471242300489109506482273075206),(1614,277330306866150144393750110242),(1615,7637744776267170939016),(1618,124806650757288),(1620,1026919682631073959),(1622,1117012562409136157),(1625,1116992770998689846),(1626,1085463728604979342),(1628,1085495065290563751),(1631,68915671629080378624761991),(1632,1441288232415461424),(1633,702614324535320603),(1634,968375087236792467),(1635,1040432681274720431),(1636,69823878640316744065187990),(1637,1116994972370288697),(1638,175929980952593),(1639,16617317561422626187907447355697545233),(1641,1040449723772100783),(1642,1121521114201645228),(1644,409871001766641678),(1645,100615448510488),(1646,1053941280395296874),(1647,1026919682631098536),(1648,8486430115490425069607),(1649,828762948898177171),(1650,1974501),(1651,8486484121854260568154),(1652,981897975645864011),(1653,8633913996085943459883),(1655,837753101695549498),(1656,8043483057952845250653),(1657,9150548929847785488473),(1658,7583793199),(1659,9150620988537844391975),(1661,175929444237359),(1662,11437373171306787553299),(1664,79171280052271),(1665,747786514375157185341655736334),(1666,7158165463547868733606),(1667,132502896590993),(1668,14942313113000029519938),(1669,2434178864865948503441732438204450),(1670,8486322008206566809616),(1671,15052993577442286829634),(1673,6863017558368784269427),(1674,15053052125886978695234),(1675,1914089222441812010),(1676,932341891634380939),(1677,8523413693231168536719),(1678,175925551767569),(1679,932345739992227975),(1680,7158178969948368552070),(1682,927827294809759832),(1683,4026982425),(1685,113811198754843),(1686,129207314800815),(1688,1035941725963935914),(1689,8855491117553982111786),(1690,129206509232267),(1691,413),(1692,123314123386405014953541657),(1693,321),(1694,491576),(1695,483384),(1696,12765583798204147130397),(1697,96768768688143),(1699,517946946456313882),(1701,66497856824778177679360139),(1702,7583785007),(1703,8855473083357954695207),(1705,91277847448039477437923375),(1706,7870322672225898957079418149060642),(1708,532372856547274895651708911754),(1709,113260167282749),(1710,53332421484570),(1711,136905372278929),(1713,981897974974750798),(1714,9187527987483609186358),(1716,106394622792065170369339409),(1717,3758481425),(1718,1058442131310518414),(1719,842269349196734606),(1720,824254950418817166),(1721,106394622638973023098249308),(1722,12618550336945597931607),(1723,1053939631262097546),(1724,1116992772810154000),(1725,11807033199946923212847),(1726,981863890114289743),(1727,131951865233469),(1728,66528037232687),(1729,15089981642829000548386),(1732,106394622693045905977901153),(1733,206716307021912),(1734,15975704609030874193934),(1735,188030850195478),(1736,1121528813870317752),(1737,15571148995),(1738,8486322025807343861928),(1739,1441283832623333423),(1740,247617327739620402908436430882),(1741,123323420558933362301591618),(1743,363),(1745,1080977172749623354),(1746,1121515066753458342),(1747,1121529912375025817),(1748,13208332681419566997542),(1749,1117005969499996217),(1750,9150404814659709632569),(1751,109411734719758510718410799),(1752,1080962878159519856),(1753,111829881506892948957519927),(1754,29231370945154217205021091533280833882686824480802),(1755,594245071879327059109264850984),(1756,1053962166686457949),(1757,8855473096552094556231),(1758,1080977170065604742),(1759,131953073455164),(1760,1026919682966642856),(1761,108203104088588605979025455),(1762,931005871798913197877985361976),(1763,9150639005135377129515),(1764,8855491099955487432747),(1766,981883686357368922),(1767,118209782366265),(1769,9150422813660022513722),(1771,1116978477548707933),(1772,927827291655610446),(1773,1080949679992873053),(1774,1540340479873966102),(1776,981868287690743863),(1777,75264672153005564112576664),(1778,11807033231835310555183),(1779,9150287705671201431641),(1780,60150553536430057217704076),(1782,7785513020),(1783,1053959970750283865),(1784,7896044216647773003834),(1786,127008023109771),(1787,9150512881256066572303),(1788,136905372786883),(1789,846779546229489707),(1790,481917599077490714),(1791,175929444130845),(1793,571997215260455925765106925736),(1794,7158178974346951868550),(1795,74962256293718160435437736),(1796,614091105900292554434501009580),(1798,1558298803491717194),(1799,1053921485226065999),(1800,702645112874147868),(1801,1085470326278955150),(1802,71335294362919492103053487),(1803,1441288230401441847),(1804,8634112156672665083962),(1805,1117024663345430617),(1807,968376736571383955),(1808,1121496924475957398),(1809,571996610354788214841436921990),(1810,91812912316438),(1813,5608467799828595679289),(1814,1040455772025577647),(1815,842269348727013518),(1816,14630920285),(1817,127007485976711),(1818,1666398390298886194),(1819,517964540790104090),(1820,12765664862997775466522),(1821,7158165463545855164462),(1822,1360182748199043086),(1823,968387731553083438),(1824,1116971880478548015),(1825,117570471080877648846643206),(1826,75264524642109967228846280),(1827,107212048482320),(1828,1515568),(1830,12765664863547799822362),(1832,1441254145809711160),(1834,1932092074401251350),(1835,7583760431),(1836,193520556793944),(1837,63779258589244),(1838,57181517660198),(1841,1040445325121503367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1924d1cb3b00c9 0x17942c641038206 0x5d62f281748b1b 0xa6a39dc5e50e75) (w 0x17942d5429b8bca 0x179663180648b57 0x192047c08f00c9 0x369c03243918722)) (q (w 0x244e4898e3c80cb 0x209a4dfc96310ed 0x238a4efc30317aa 0x23944a0855b1712) (w 0x1e04219838d0e62 0x8f463a87d3050a 0x23dc30c88e1031a 0x1df44ff864b05c6))) (q (q (w 0x266404e879d11be 0x2444c780f30452 0x39245cc47d3812e 0x1f8a4fec0f302ae) (w 0x4940ec82e7089a 0x45409b8b990f1a 0x27f412481570486 0x34f2121c0f3000e)) (q (w 0x4b4337444d866a 0x1c436878d03de 0xbfc0098a8501e6 0x22c3e983030602) (w 0x1dfa096c8df0486 0xc451c42438d72 0x25c07d80071c5e 0x27f667480348fa7)))) (q (q (q (w 0x4542858c6912bd 0x19143a489c7103e 0x1f4c09d85951006 0x1c445784a21826e) (w 0xf4455c898e944b 0x20ec218898e9453 0x28ae3e985951006 0x263c00b84b31411)) (q (w 0x28ac494815b0d92 0xb32364c7d30b2a 0x2ec430382eb0322 0x18242f385eb02aa) (w 0x196440d86570b6e 0xd14285811b022e 0x8a451486c90e42 0x1c6437286cd0626))) (q (q (w 0x257c3898d370ede 0xf44272877f0d72 0x46e3e985951006 0x1f4c08d86471015) (w 0x19143a4411b8cc2 0x35a08dc7d30236 0x434245814b0576 0x20ba06bc4ad0192)) (q (w 0x58426b800105de 0x2bd4000410d8966 0x4346188c391436 0xb0c66e82210482) (w 0x288407a81570116 0x43c191832f0cc2 0x6322864711aa 0x582086c2ef1421))))) (q (q (q (q (w 0xad4086890b136a 0x22c08787e70002 0x1aec32388d502ae 0x3d419080d708b6) (w 0x19142a08c271442 0x3372000c3230cc2 0x309c00083470692 0xc8c33086450a82)) (q (w 0x365453a89068003 0xbbc124843f1216 0xc8c0008d3d0ef2 0x55c04582c3065e) (w 0x1914510811b01ea 0x35e53a8c3c8003 0x180c6e28a0b0c4d 0x1922086c38705de))) (q (q (w 0x241c2f083ad0c5a 0x238a0a5c8b31c1e 0x1f2469e8b3d1142 0x52c16086fd05ce) (w 0x8ec08680d719be 0x1d8c1968d1d03de 0x116c05d80c70d9e 0x23543e986c31a6e)) (q (w 0x23c40ab808b0f4a 0x22cc40c889711de 0x35e51080f5137a 0x139c1c382ef1419) (w 0x295c2b58433120e 0x19842a0808b0f4a 0x242a086c7630c8a 0x30e44b686ef0c6a)))) (q (q (q (w 0xb3425884ad05ce 0xcb413a828f018e 0x1ae4086818d047e 0x541618d370efe) (w 0x3d44de88b302ae 0x198432280d71442 0x608d80010c8e 0x164c46689f50135)) (q (w 0x31c6be8938818f 0x1e5c5048998818f 0x116c32484b3018e 0x15f436183ad0882) (w 0x55c69b8719107a 0x31e330864701ea 0xbbc69b87631419 0x8a42b580c7070e))) (q (q (w 0x55c04589bd0fa6 0x31e51080f50cc2 0x183a06bc5e11079 0x35a086c4ad08b6) (w 0x22c4de8b8d0492 0x31c51080f502ae 0x378456887c281af 0xe1c086897b0966)) (q (w 0x35c17382ef05da 0x55c3238661018e 0x46c0008a2101ea 0x31e45787f48003) (w 0x8a44c1808b175d 0x34f206bca2102ae 0x3d406b410d868a 0xcb41978d3c81af)))))) (q (q (q (q (q (w 0xa445ef82e7047e 0x3d40ab80d71c3e 0x28843e98001018e 0x35e2598af28003) (w 0x46e00082a313ed 0x56c3c783c3165d 0x272c42983450faa 0x45108aa90236)) (q (w 0xcbc196827507fa 0x364123818d0236 0x40fc80911396 0x165c18e411b9442) (w 0x52e08e850b0676 0x646131825f001d 0x305a12fc6730f15 0x98e002809103fa))) (q (q (w 0x1c8a1d6c1271391 0x26142988249139e 0x27344e4816c8787 0x90c16843fd907e) (w 0x10fe5e48b8c8487 0x352a245c15d1079 0xf54426459780a6 0x16ae0d685aa8bcf)) (q (w 0x181e3c085351a2d 0x166a316c8b11166 0x1e043a083d519ce 0x233425d88da8c93) (w 0x7642d886488ce7 0x17e419b82ac8c93 0x1dbc3a0859b1c32 0x19243238d370f02)))) (q (q (q (w 0x18b42d381d90b62 0xab62d881d90b4e 0x12cc324c9111615 0x1aee46a88e315a2) (w 0x1b26402850311c5 0x235235dc6470d75 0x1aea364c6470d92 0x288c1bc8373055a)) (q (w 0x18da35dc5a7043e 0x2bdc4858601060e 0x37bc4718db90976 0x1aec46287830966) (w 0x87c2a8864711aa 0x23fc2d881d90c5a 0x2c4235dc5a7055a 0x119a377c8d518f6))) (q (q (w 0x172451184fb06f2 0x14c006821f0b4e 0x80414286ef08cf 0x1c1c10f820500a6) (w 0x1952377c5a712be 0x2aa442d46fd866e 0x14c10085f904fa 0x1bbc43a821f040a)) (q (w 0x76431688ff0d76 0x169c15684550b62 0x17646d28e06855b 0x91434f84a71756) (w 0x6b44bc8e2d1212 0x804027800d0a82 0x242a316c5a7043e 0x1aee2a08af90d92))))) (q (q (q (q (w 0x1b262a08b7f0755 0x1d9460584b70c49 0x15ac3bf81e70c06 0x23147228b191216) (w 0xa74364818d16fe 0x6435d892f1756 0x171c0fc837307e2 0x1402785ff1446)) (q (w 0x150410f81d90b62 0x206444b88ef055a 0x35642d546bb8b4e 0x3340a645ab835a) (w 0x295400083aa819b 0x171c2a085650bb2 0x1aec10f8203040a 0x189a000c5a7055a))) (q (q (w 0x194c3ba876505de 0x15ac30180cd021e 0x2b842f08bab1216 0x8e40d281af02da) (w 0x101c2d5885b0002 0xc9c2e48a230b8e 0x814101832b0646 0x87c2d888d50d76)) (q (w 0x62d38899055a 0x119c31687cd10b5 0x4323820510ea 0x115410f85a703b2) (w 0x1f344304001855a 0xcdc6f6440790f6 0x32e42b2465384ee 0x180c32989488d77)))) (q (q (q (w 0xbdc35d856b080e 0x17fc2e384670c5a 0x150422a81d90b62 0x169c10f8201055a) (w 0x30fc2ec8564880f 0x219c1ea886a88ab 0x18b6523815688cf 0x18b45c78de902c1)) (q (w 0x3624674446988d2 0x53406880250c5b 0x257c38f864708d2 0x2eac3c087410b3a) (w 0x15941d585810bb2 0x16c457c81c707da 0x4156854103b2 0x124029800d000a))) (q (q (w 0x17240fc8323009e 0x101c2e38a2306f2 0x3322012c21f0b4e 0x2eac2a882fd01da) (w 0xab42a08025125e 0x87c2d384070b8e 0xeac16c815685fb 0x14f41608b7f0a82)) (q (w 0xa6c5238c8288d3 0x15f44b98e4505fe 0x34c234429b925e 0xc8c027805305fa) (w 0xa6c0068379064e 0xdcc012892f1756 0x7e410f85c71446 0x15041568005080e))))))) (q (q (q (q (q (q (w 0x18b42ce40d38b4e 0x1e041248741014e 0x6344af871f03ce 0xe416f86470032) (w 0x34c0a680d1056e 0x944978bab0536 0x172451185c706e6 0x101c191832703f2)) (q (w 0x140298049009e 0x150410f81d90b62 0x600082ad0b4e 0xe1c1d581490c55) (w 0x2ec05b8157047e 0xc9c1868bc90582 0x96195832314aa 0x9408d8e230d4d))) (q (q (w 0xde429e877f0eca 0x15ac19385ab05ee 0xdbc2ec8a5502de 0x80c35d85811756) (w 0x288c2e382ad0a82 0x87c2d38001040a 0x961ea88da8003 0x1f7201cc46710e9)) (q (w 0x2bf4285810f07aa 0x172415b859708fa 0x8040e48bab056a 0x4330821f040a) (w 0x1262d881d90b4e 0x34dc3b78a030cb1 0x12443587e10676 0x2eac15a82b70b2e)))) (q (q (q (w 0x172410085b10392 0xafc10f85a7040a 0x2972024c0010cc2 0x23c5d58c47051a) (w 0x80410285510bfa 0x87c2d385c70cc2 0x29e1248e0880a7 0xa1205dc86b12e2)) (q (w 0x12dc25980d9095e 0x30e4393862b05a2 0x115429c856b031a 0x14cc05d85550d76) (w 0x1d8c35f87410b36 0x34dc32d87810d9e 0x221446788d510a2 0x171c10081d90b62))) (q (q (w 0x169c10f8a2307e2 0x1240298661057e 0x179c42d40bb8002 0x36439585e881a3) (w 0x34416682d104ea 0x18ac35f86010966 0x3415f865b0c4e 0x2cfc0c68c390abe)) (q (w 0x7642d8856b0bb2 0x198410285c70402 0x169c10f8a2306f2 0x2ec000804900a6) (w 0x25c401c40498ec6 0x1242f082490073 0xafc0ec85b10d9e 0x87c2d385c70cc2))))) (q (q (q (q (w 0xe2024cd370002 0x12432d86d9014e 0x171c10081d90b62 0x198415f821f0b4e) (w 0xbbc06840498002 0x14c2d381d90b62 0x29e000804905ce 0x14c05382ef10a1)) (q (w 0x415f804905ce 0x22e4012890a8093 0x169c0ec85b10092 0x1daa012c001057e) (w 0xe2024c8330ec2 0x31dc12482e71a76 0x29ec5d585b515c2 0x87c2e380250402))) (q (q (w 0x169c0008661057e 0xe2029c5b103b2 0x1b6412485d9178a 0x14c0db865b187e) (w 0x81400281d90b62 0x29ec5d580490b6a 0x171c01286610402 0x169c00082bf043e)) (q (w 0x288c2008b508003 0x96000821f0b4e 0xe63f389410fc9 0x1fb2029c9df00b9) (w 0x175a053c8e91a82 0x5643f040bb8af2 0x34e0ae879a81a3 0x2ada0a4c70712bd)))) (q (q (q (w 0x20e449c41c98872 0x10f45d3420190da 0x214c06b87d4843f 0xa361b984e281af) (w 0x1d1214dc5150c79 0x2f2456b42ad8292 0x1f5217bc4b310c2 0xd2a17ec85d1bfe)) (q (w 0x34fc42343238442 0xcae5e48d6a864f 0xd4a1a5c57d08f1 0x1d2c2eb436f865e) (w 0x101e42d85b31a6e 0x72a18bc3170631 0x29c46d44558892 0x11a6127823288cf))) (q (q (w 0x219a23ccc350031 0x346225bc7dd089a 0x93452c44e383e2 0x5fc0f78d948a17) (w 0x154666188cc8a67 0x157e3f6811d11b5 0x76167801d0599 0x2154321819f10b5)) (q (w 0x211c42988291092 0x253402d45798c8e 0x4bc3fa405b95f2 0x2b6c251844f09f6) (w 0x2994321854100b6 0xdcc28d83db0832 0x16e06b88571096 0x218465984590c49)))))) (q (q (q (q (q (w 0x12cc42b884b09a2 0x33aa097c77f0eca 0x2afc1e48a270c8e 0x190c42d8859025e) (w 0x15da02dc22900b6 0x1d9433e412f8e72 0x24e43bf83f70a1a 0x155457c88611966)) (q (w 0x214c259884910aa 0x16c227c54110ba 0x16e114885d0c86 0x214c06b843d16f9) (w 0x291404e85f688b3 0x20a4583857d1aca 0x190c22c885d00b6 0x21443bf866d109a))) (q (q (w 0x1166259885315a2 0x10c43c7815b01ad 0x2f6222cc45910a6 0xe5a222c44508f6) (w 0x32cc09743978892 0x218442488551a12 0xbdc0ac80d6825f 0x214222cc45905ef)) (q (w 0x214c2598ad10af2 0x190c2278a448947 0x12cc4298ad110a2 0x114442c451b8946) (w 0xbdc30e885b089e 0x2a043bf87550cda 0x342439c851b15e2 0x2134214836b0df6)))) (q (q (q (w 0x214441484a300b6 0x24e4286885515a2 0x11641f888530966 0x16fc20442f79092) (w 0x1e3c03382f707c2 0x217402d884d0862 0x24e442884fd0946 0x214c06b84b315a2)) (q (w 0x213202dc82908b2 0x214c22b8067976a 0x308217bc0d700b6 0x2f0c4268157094e) (w 0x214c0ad878f0862 0xbdc153805b0452 0x56426f405b81ae 0xde41b980d700b6))) (q (q (w 0x2d840c5405b88b2 0xbde23f846281af 0xdae1bb854f1631 0x24e21bbc4310f0d) (w 0xbc456b43e186fa 0x102606e82ad11b6 0x180c56b82c70395 0x1f043e78449055a)) (q (w 0xc1433b42c78f6a 0x114625d8ad6889f 0x1fd222cc1fb0a81 0x1502231c17d14ee) (w 0x15341b5447f92aa 0x128e56088aa86d7 0x35aa253cb090f39 0x1bac1cb44df85f6))))) (q (q (q (q (w 0x10dc27f88e70b1a 0x1c1c3aa84310876 0x146e4af877f1272 0x364458e82b909ed) (w 0x34ca15cc26504c2 0x380a1f0ca0307c2 0xdac18082ff19aa 0x1d241e888028a9b)) (q (w 0x45409b89c71c72 0xbbc1a8454f944a 0x15e671982f48aef 0x1a9c38486d91981) (w 0xe9c2248d210942 0x108461088db0702 0x15e62bc815701b2 0x30841c08149093d))) (q (q (w 0x20c46f084068b2f 0x35fc3238a03171a 0x56c53183c90ef2 0x15e2203c24904e6) (w 0x364203857d0c8e 0xe0409b86a702ae 0x24a4124856b03a2 0x91c12285650ad2)) (q (w 0x2c6c04e899b09e6 0x191c24f41d18a82 0x2f2416886bd0e0e 0x34840ab86a701b2) (w 0x266c430809505ea 0x12cc22142f5813a 0x257a203c1a50c66 0x364203449f9caa)))) (q (q (q (w 0x27409b86a702ae 0x18e2203c5610702 0x4ec0cc815f0212 0xbd420385951396) (w 0x150458d83810ac2 0x191461081d1031a 0x14ac1d28d2083a3 0x6b401989e109e6)) (q (w 0x165a17ac09d1336 0x36430e86a70c8e 0x74404e813702ae 0x2c6a0e8c2f5008a) (w 0x2c1a1d2ce6308b2 0x107420f83df0ac2 0x664322815d04e6 0x13cc4fb89cb0e9e))) (q (q (w 0x7441d285951a42 0x74617a809d1336 0x150217ac54f02ad 0x180c22a43a58c8a) (w 0xeaa203c6471016 0x116604b81d1074a 0x101a279cd3b069d 0x153c1968275051e)) (q (w 0x5b42198834880f 0xe1c147883b1006 0x19142a78407065a 0x11411f8091012e) (w 0x10cc3ca4407835a 0x37822bcc87f106a 0x36407282d1055a 0xbdc2bc816d0192)))))))) (q (q (q (q (q (q (q (w 0x275c31b834b0966 0x6342a7877f0d72 0xac432382bb008a 0x2bd2064c2b5057a) (w 0x191406483871406 0x101c19785630c8e 0x6b411e836b1952 0x2440458459034a)) (q (w 0x118a064c1d1012e 0x261a11ecbc90d4e 0x1592158c32f0546 0x26b40d28b610a82) (w 0x13cc62b8db0856b 0x36b43228cdd0c7e 0xad615a8c8b0316 0x27dc0d7823d1a79))) (q (q (w 0xaee3bc8249048a 0xad215ec3bb0c49 0x90c3fa42b58576 0x20dc58c42bb831a) (w 0x8e4012853d06ea 0x2dc186832d0582 0x36415d86a7051e 0x11417a823d0a9e)) (q (w 0x6bc0c086450a82 0xb4c2928852816f 0x1dfc69b86b90e32 0x3640ac815d04ea) (w 0x272c09d8199065a 0x1140c680b703f2 0x118c22889c0816f 0x8e635380eb0e4a)))) (q (q (q (w 0x8e455988790885 0x7e43228541008a 0xf4446d4239848e 0x11845a9858b1ab6) (w 0x45409f81290c2e 0x1b64578871102ae 0x36411c423d8cb6 0x9243228045047a)) (q (w 0x2b5a05bc0b7048a 0x303c64582ef19e6 0x8e45b08c1c8473 0x19142a082b5016e) (w 0x2de06481d10562 0x56c0ab813f07c1 0x764139802f02ba 0x91427383ab0ad2))) (q (q (w 0x150454581d1048e 0x6bc4e582f48473 0xf54328881a847b 0x21446f082d08563) (w 0x128c1588ad2856b 0x1ae415a8449055a 0x3640c680450efe 0x364215dc48b0563)) (q (w 0xac415d83050216 0xac6022823d0c8e 0x9d414782d30fe9 0x153c15881d9065a) (w 0x6bc0c6877f0d72 0xac6022823d01b2 0x5740858d9104e5 0x9ce4fb8199060a))))) (q (q (q (q (w 0xaee7228a2f1699 0x11d41da8169127d 0x195c25085f1042a 0xad422482ad0caa) (w 0x5b41bf86a707e2 0x1dfc3aa89a90d72 0xb060c68af11366 0xb046028e5b1069)) (q (w 0x70431b86010c26 0xa743bc8d3d05ce 0x42c15682b4853b 0x3643bf86b90966) (w 0xac619782b0856b 0xa741ba85830c1d 0x191c2c682b50562 0x8f406c8d8f04e6))) (q (q (w 0x62c11c818d035e 0x1dfc54589a90eaa 0x7441b580450a82 0x2de06480b70c8a) (w 0x2dc0d6847f0e75 0x2de00c81d10192 0x1c62064c38115d5 0x16cc30341d19a6e)) (q (w 0x7b610781ec8473 0x1aba107c2751601 0x3fc0ba423d822a 0x3fe07f851082eb) (w 0x3452139c50300c1 0x223440885430552 0x339447a825b11be 0xa7432188f0853b)))) (q (q (q (w 0x1845eb850311a2 0x339447a887111be 0x25ea158cd370d9e 0x71459e42b58606) (w 0x343c3bc8b8d0bae 0x22344088543053a 0x16cc69b874b0872 0x71646f8ce511ea)) (q (w 0xd0c23b84351b69 0x188c62a893917ee 0x20442a18439038a 0x1b3c46f8493111a) (w 0x19144788d370ede 0x187467288f50562 0x19840e286fe853b 0x34dc3b7829d11fa))) (q (q (w 0x339447a864511e2 0x191c46841c58562 0xa7615888df0a06 0x624259855319e5) (w 0x24e40e281870306 0x11aa0c1c29d11be 0x21da0c3c6610c8e 0xb9c72b41899cae)) (q (w 0xa761ba876c838b 0x2aea158c43d02a1 0x61c14242c18952 0x119217ac0fd0182) (w 0x24a414ec29d0cbe 0x3e40608365013a 0x1f140cf42f781fa 0x12f46f78df10f72)))))) (q (q (q (q (q (w 0x2a841b7419f93f2 0x14c4501815b029a 0x1c2438086d90e32 0x12c242819f0936) (w 0x10741c084650daa 0x36420f871b12a6 0x6417a80ed0882 0x30407e81870126)) (q (w 0x2f5a0cfc2f71266 0xf2463c859d0e7a 0x23941288093083a 0x3f40c3886d03c6) (w 0x238c17b80190182 0x2a3a0cfc933033e 0x640cf8717038a 0x3e4060836505ee))) (q (q (w 0xbde17382de833f 0x5c0a2815b06f5 0x14c41a8830f020e 0x1c0436c86810e32) (w 0x3641c0849b0e12 0x12f42ca80190882 0xd9462082f705ea 0x30407c8b2919b6)) (q (w 0x33c6b58016820f 0xbdc2ca8019020e 0x3e459483651882 0x14bc5fa41078182) (w 0x126c5a78ab31be2 0x107c232838106ea 0x110436787010e36 0x25120a2c1870126)))) (q (q (q (w 0x119436a804b090a 0x24c38d8953083a 0x93c0a28353065e 0x56c2d440a18142) (w 0x1c6429881459406 0x2c7454a849b0e02 0xe041ba8483169e 0x1c6c20f84a508ca)) (q (w 0x3b4060844101b2 0x24c0cf82f501fa 0xa7400c4187820e 0xbd407680d90142) (w 0x3f40838093033e 0x127a050c1870182 0xbd4083c44101b2 0x2844ca841f0702))) (q (q (w 0x286060840b01f2 0x28406080270201 0xde41ed84648203 0x67e233887a830f) (w 0xa22080c2c10201 0x3bc06083e508d6 0x32424f429d8202 0x28402280d90882)) (q (w 0x30408080ef030e 0x18bc00b40c9853a 0x6432387f902ba 0x3ac06483e70b2a) (w 0xf9c49881010182 0x30408080eb0192 0x1141c081068183 0x30420c80a10952))))) (q (q (q (q (w 0x54421e8d4e8143 0x65c4a040c19a1a 0x3263fa86e90e92 0x17a2080c2b11a19) (w 0x30da083c2890ec2 0x61e0f3865b0a12 0x102414ecb8310a5 0x60c1bf42b1858e)) (q (w 0xb1e0c1894e8583 0x3a009c1830025 0x60c268400f8306 0xbde0c184da85eb) (w 0x32fa186c1830ff9 0x60c1df434b8306 0xdbe0c18cde86d7 0x2a5a1bac18318d5))) (q (q (w 0x60c183437b8306 0x62e0c1818a860f 0x37021bfc183134d 0x60c33d43bb8306) (w 0xf6e0c18ca8877f 0x25da1f0c18314f9 0x60c27b43e58306 0x6c60c181b087cf)) (q (w 0xe42047c183011d 0x60c0c843918306 0x35e0c180d68323 0x342a0c1c1830571) (w 0x188c69e877908f6 0xd2c59042b99cb6 0x2e321a5c18505fe 0x367c56f42c98592)))) (q (q (q (w 0xd741af8c10880f 0x640f181548813 0x110e431835f06b6 0x114659980a11465) (w 0x1bd40ec8d430829 0xd6c1ac895f02aa 0x2cd4451445986be 0x213c231c5b116a6)) (q (w 0x9242c98af11502 0x8b4231445988b2 0x1bd45408415109e 0xd644af8af102aa) (w 0x642c9835f06b6 0x1142116c87d08b2 0x118e5bc845985ea 0x124c04e8e13016d))) (q (q (w 0x11961148661045a 0xbbc204877b0c55 0xda4259856b1146 0x1194440845117f6) (w 0x164c3308541045a 0x10262ee84f886d3 0x2c7445184bb1111 0x102444084990966)) (q (w 0x2a04300884f0b62 0x257c5788bd90e0e 0xd64330854106d2 0x164c161835d06be) (w 0xcd43ec4369845a 0x26f408a815914fe 0x321406c80dd0f72 0x1d643ab86750e0e))))))) (q (q (q (q (q (q (w 0xd741af827d0be6 0x12cc1c888a28813 0x2224442898b0976 0x6bc0d28aaf0fb2) (w 0x26f43dc8c4f02b2 0xd741ab80d901ba 0x27443184090b26 0x69611683690886)) (q (w 0x13bc0d78aaf1109 0xd5c1ad8115189e 0x204c3ec41af86ba 0x3644451815905de) (w 0x26f4431815f0212 0x2a8a084c22d0886 0x6643dc8c1905da 0x1c440d789bd0212))) (q (q (w 0x1c2438186d90d7e 0xb0c04e81a5190a 0x8b41b484430b26 0x170c44041098926) (w 0x8b41b484430212 0x57e21887928213 0xcdc5e9820b17ad 0xd741af8a78834b)) (q (w 0x82e1448896835f 0x2040d7422d8212 0x218a116c22d035f 0x225c11683578c8a) (w 0xd6c70641098212 0x34ac277422d86ba 0xd5c0d7828886d3 0xd741ad8368835f)))) (q (q (q (w 0x1e0433683c686af 0xd7c1ad83590efe 0x225c084889306d3 0x83434e4109835e) (w 0xf1e21788888723 0x127c38980d906ad 0x10261ae835912be 0x17ca203c407112d)) (q (w 0x6bc20340818102 0x42444d835f06b6 0xd640a484988213 0x1bcc3c0414986ba) (w 0xd7c1ad8154835f 0x20b40f18289112e 0x101e4318289112e 0x8b444444658cc2))) (q (q (w 0x9241a786cf0e1e 0x6b40478c5d05ce 0x1984431833708ca 0xafc44281091092) (w 0xda4105422d8512 0x1c52105c22d1126 0xf1c44d422d8966 0x1024203434f8416)) (q (w 0x220415f88850cc2 0x24c43e436990fa 0x1c4c11e84ee878f 0x1b342cf83c70e86) (w 0xa2444b810303c6 0x218c1ae835f06b6 0xda415f88850cc2 0x21f408488490012))))) (q (q (q (q (w 0x1f6419a8134847b 0xd5c1d681150e26 0x198443180fd1552 0xda443e82bf110a) (w 0x20b41abc1091092 0xa24081423d847a 0xf1c11e86cc878f 0x21f408488490012)) (q (w 0x1984221423d86d2 0x101c5b18896880f 0x21f4049835710fa 0xa544d18ac286af) (w 0x3f404e80990d9a 0xda443e81091092 0x1ccc587435786ae 0x276408a889309de))) (q (q (w 0xd7c1ad83590d5e 0x226c084884906ba 0x21f415f88850416 0xd5c11e88a306d2) (w 0x56c0af420b869e 0xc40ce84ae82bf 0x49434f86cd0e7e 0x82c0958129024e)) (q (w 0x49e084884901fa 0x274416824f0711 0x1abc036815f10fa 0x3f4093815b0f26) (w 0x1262093c1091092 0x257c3dc8707097a 0x22041ae835902b2 0x202093c889024e)))) (q (q (q (w 0x9d4105835d06be 0x1ee407687eb0103 0x52425d84bd1146 0x4320a4c1091092) (w 0x3f404082e105ce 0x49c3ec81491102 0x20644481091092 0xdba084c1af0829)) (q (w 0x2ef2086c34b034e 0xe9433041278c02 0x161418089508293 0x18a4302868c82bf) (w 0x184c16041a78c56 0x2160428156835f 0x12041b5420b81f6 0x132c49c423d8a3a))) (q (q (w 0x7ce0bf81f28697 0x7221a7c82115a1 0x56c4ce41c98102 0x3cc092800d000e) (w 0x92c150866a86af 0x22845818d3d0422 0xd6604082ed151a 0x2174487846f10ed)) (q (w 0x34dc3678de486b7 0x22d46d58e5686bb 0x8d4217815086bf 0xe26217885286d3) (w 0xd7c1c48d81122d 0x1ec03c865c8713 0x2a0c4f643a58102 0x191408a81290a06)))))) (q (q (q (q (q (w 0xcbc323832d11ae 0x76418a887711ca 0xa845fe83a5046e 0xb345a98275015a) (w 0x353c487845305a2 0xe24479881d10ba 0x1ae4578871106be 0xd743c089930efe)) (q (w 0x2284108866a815b 0x207447984078102 0x1982204c8e50f96 0xa84155887708aa) (w 0x231c1a184090662 0xaae2b88afe8543 0x13a2204c11b0031 0x56429244438a5e))) (q (q (w 0x13bc721870a88cb 0x2041e584cf082a 0x5ac6d4881488cf 0x1bb4461446b82ca) (w 0x349421884a688eb 0x145419d897c88f7 0x12060408b4288ff 0x34f2241cce31a25)) (q (w 0x8a45614485937e 0xd440e080b08933 0x2c636c867506a6 0x14c224dce1b1271) (w 0x381a252c8e513f2 0x17e46e480190c62 0x155432185411212 0xafc16189151386)))) (q (q (q (w 0x54620887704ea 0x1282267c007001a 0x323a165c9410596 0x190c4838a3500da) (w 0x134609c87811326 0x9d4268818d18d9 0x646e488770bf2 0x1f3442e44d18c86)) (q (w 0xafc00c8dc909a2 0x3062268c8770c86 0x26f404e80d91c4a 0x134409c8643001a) (w 0x136e15f887704fa 0x134426d8acd10b9 0xe52268c6470272 0x1344245439582b6))) (q (q (w 0xb9c1ab848489b7 0x133c48a8cc5135e 0x133e079864709a2 0x144c12584291b6d) (w 0x23942528bd10a1e 0x641ab82110fd2 0x302438c84d1116a 0x191c43b8d370d9e)) (q (w 0x133e26784db0f96 0x3cc26781e91079 0x2a320f4c4d10272 0x2e6c3f444cf9542) (w 0x7a442e82ed1026 0x34dc36784db0f96 0x7a6323887709a2 0x13465e886890425))))) (q (q (q (q (w 0x39426dc9bd0915 0xba41a08cce89e7 0xc3c3ff8d1d0a62 0x23cc40e86cf0e32) (w 0x34dc04087a70032 0x5643f488e512ba 0x231c42e81e902ba 0x27c35389be89ef)) (q (w 0x1c0ae81590ffe 0x13e669b86cf001a 0x136e07284db09ed 0x21da27bc4f309f1) (w 0x1cc353865d0f52 0x264c35c806d00de 0x353c3c0877f082e 0x2a44868a331202))) (q (q (w 0x6407288f3103a 0x2572037c08110ba 0x1b5c38f853102b2 0x135c4728453061e) (w 0x1e9c54f806f0966 0x13cc00c84f702ba 0x26fa037c1e909b6 0x12cc08889851c3e)) (q (w 0x14a039c1e912ba 0x239400380731466 0x112412f887680a7 0x1fac13a82951c0a) (w 0x235c0068015000e 0x257424d407383d2 0x231c03981e911ca 0x3944de8a9f00a6)))) (q (q (q (w 0x5644ae87e902ba 0x20f40f4806f11ca 0x2574472405382ba 0x1be029812503d2) (w 0x24e469b84d10909 0x1fa403788e5137e 0x45448c812510ee 0x23cc40e800700a6)) (q (w 0x257429840538102 0x1ce176830e80df 0x474409894b1601 0xc4c3f489bf04bf) (w 0x3632187cd370d9e 0x2a7c00c849b80da 0x4940ad89bd02ae 0x7a446b865b061e))) (q (q (w 0x136e176881289a3 0x217469b86cf0fd2 0x13ce02987cb09a2 0x26f400c815b099d) (w 0x134442e84f3024a 0x259a268c0530f96 0x1cc1aa80190492 0x1fa40c6815b0f4e)) (q (w 0x1f2c17684db05a2 0x23944fc806e80e7 0x364029807289e7 0x196c35f8d370d9e) (w 0x1ce26880f310ba 0x1ce03983951169 0x235c03980f3061d 0x1b3c26d430f83d2))))))))) (q (q (q (q (q (q (q (q (w 0x1fa402987cb1a6e 0x1ce187885d00e6 0x108c19e83411b6d 0x84469384c50992) (w 0x56c3f4895d1272 0x3400388b5013e 0x55c0f480530f96 0x46c00c80f5026e)) (q (w 0x133a187c07310ee 0x14c3e5830f011a 0x3d409b815711ca 0x1cc43b811b0032) (w 0xcbc6fd8236861f 0xcf632d8d3d0d5a 0x387c5e082e7031a 0x1b4187885d0522))) (q (q (w 0x3d408d81570032 0x1ce0398877026e 0x23940f48ad111ad 0x14e029807313f2) (w 0x1b8a039c0810cd1 0x20435841e98102 0xd0604086e6861f 0x2d21cac0810cb9)) (q (w 0x20451640b58102 0x13460408822899f 0x313226dc0811a11 0x20468744f78102) (w 0x14260408c7089f3 0x482297c0810e8d 0x20414f41218102 0x14f60408d38853f)))) (q (q (q (w 0x94a266c0810999 0x20410942538102 0x150e0408d9a8427 0x22821f9c08107e5) (w 0x204118454f8102 0x20e04080828463 0x227a2a9c0811b31 0x20428045638102)) (q (w 0x646a782428103 0x56c3f4424390ba 0x8c62a382308a03 0x2ba20dcc1c70371) (w 0x1a5a0e3c451033a 0x5fc0db4571849e 0x6de4ed8b3e82ff 0x216c43a846f1215))) (q (q (w 0x1f8c5f1886c8af3 0x5444c4458b98f2 0x34344a087a28b2f 0x15ac61945a78f4a) (w 0x27c22d5c6390906 0x622dac75113d6 0x93c59145c79832 0x17660d68ac88b93)) (q (w 0x2c0c4af85eb0111 0x22617880dd0326 0xbbc31485eb059d 0xb3e0c18ae08327) (w 0xc6a043c0871969 0x62a178c3511476 0x177612282e3039e 0x10618c80410635))))) (q (q (q (q (w 0x179e045809d0f2d 0x186c41a85b307a9 0x108414b88030bd2 0x1d24405823f030a) (w 0xafc1f68569040a 0xd940b981d90512 0xa5e0b7837106c2 0x45435c8a6105a5)) (q (w 0x9f40ec831f0efe 0x15a411f818d0ff2 0xfb40b9816f06c2 0x5bc1b081730586) (w 0x56413487b087ab 0x229430186650e42 0x124c2248d4d106a 0x190c405833716da))) (q (q (w 0x212c7168019040e 0x5bc1b0817307aa 0xa2410343d58ff2 0x5cc1ea82971c5a) (w 0x146a14bc16f06c2 0x1ec44c78795097a 0xf56405815902b6 0xf54678881b091d)) (q (w 0x112416180c70aaa 0x1d245b686471016 0x5bc14b866103ee 0x80c322829683ef) (w 0x5bc0b983611c5a 0x7341ed41f783ee 0xfb46c9856903de 0x46c05b41cd86c2)))) (q (q (q (w 0x7341f681850452 0x5bc1b081730cc2 0x202a0e6c1f7052e 0x19143238749017a) (w 0x1a1406c8b1083ef 0x1f343fa43d596da 0xf563fc86e907aa 0x94428dc5df1139)) (q (w 0x108403682330492 0x190c1ea880a8bd3 0x17a440181f7040e 0x1e0438389930e82) (w 0x5bc0ec802512be 0x7de0e686e90032 0x7dc1448661040d 0x81e247816e83ef))) (q (q (w 0xf2a11cc2390a35 0x5fc60c43cb896a 0xb0c144817f840a 0x2c21eac1cd03ee) (w 0xcdc34b86ab042a 0x1b940ec83d50a06 0x1b4405865b0ff2 0xf560b7888b0cc2)) (q (w 0x11244c7840f0885 0x1c4c45789810f06 0x153c3d8440f92be 0xb4c0cd815900e6) (w 0x474390898f14c2 0x9f408a803d023e 0x1fe420787f5063e 0x1ae405e889903f6)))))) (q (q (q (q (q (w 0xf543c0877f0e82 0x81c372816303b2 0x202c03681cd0dd2 0x1de208fc16f03ee) (w 0x2502041c3450106 0x275411c41fb831a 0xafc01286430e92 0x6346d48b6c8473)) (q (w 0x30640bf87310a6a 0xafc32187810e92 0x191c03686e9040e 0x5bc0e681f7023e) (w 0x1ba40ec8238823f 0x8e60b781cd0c8e 0x2602084c38d0211 0x1ba41e881090236))) (q (q (w 0x1d2408f8207039a 0x8e440581f70c8a 0x56c21887948237 0x46c3fc864d0e42) (w 0x8e4405820703b2 0x46e0b7888b02de 0x3564476811f802a 0x736421877c82df)) (q (w 0xb4a0fbc0d905a1 0x136c0bb4239831a 0x238c368886c87ab 0x12bc0ce84b0881f) (w 0x91c0e783ba833b 0x11f46a341cf848a 0x123e25984508887 0x1bf228dcd070031)))) (q (q (q (w 0x99c00c45e98c06 0x12bc39784b084cf 0x17ae01285de8963 0x17c622f80f50959) (w 0x12ac17383810a31 0x146606c80a105a2 0x622fbca4f15b9 0x7bc00c460584c2)) (q (w 0xa4e149801883df 0x349a2b3c5670031 0x1e0c4704613866e 0x188e3a288da8c37) (w 0x2134428878310b1 0x18b619b882e8c53 0x34f2318c3330035 0xbec49c89370c9e))) (q (q (w 0x18fe3808b448c67 0x1ae44d481930939 0x1c1443541938eca 0x31dc6f18d908ca7) (w 0xe5c36d80808cbb 0x24e438387710766 0x1be4187408192be 0xfdc2868429015e)) (q (w 0x2be3bf89391352 0x26a4031c2ad00c5 0xc3e314877f01ba 0x621cbc65310d9) (w 0x29ec00c43b39826 0x26a40c9862287ef 0x188e4848e068327 0x18a6435886915a1))))) (q (q (q (q (w 0x269230dc61b1199 0x98429946538f06 0x26e224809a84c3 0x263469b86cf0349) (w 0x14ce6a681a595e2 0x197e0b38165046d 0x162a332c4490cc9 0x73c3be458b9406)) (q (w 0xae619b82b8839f 0x203446e88e511c6 0x19ee18188be8cd3 0x217233ec43d1af1) (w 0x1fcc423885b0572 0x2e1c45c468190aa 0x1a6400e4689885e 0x1a3612580b0803b))) (q (q (w 0xcdc34b81e30cb6 0x1a7613a82cc8d33 0x8de11b8c010469 0x73a358cd8b11f5) (w 0x204a0e7c1ad039a 0x11f469e46b985f6 0x23e04786bb85ce 0x236c3e0882b1439)) (q (w 0x123e24782848d7b 0x219c45c846f1099 0x21ec13b8ad68d93 0x1b4628180b48d9b) (w 0x396236ac16d1855 0x28d236bc86d10d2 0x15a420f818d00da 0x2f5c36986248db7)))) (q (q (q (w 0x177c2ed82490ad6 0x2b8c31245db8c06 0x1dd436c876517ae 0x176c2d886550eee) (w 0x21a22edc603066e 0xa12312c4b308a2 0x1b4e25984bb08a2 0x175e2a385490bad)) (q (w 0x1bc2371c66b04a5 0x14f42a146e79362 0xbce21182f30cd6 0x1f5c23e851515e9) (w 0x188e31180188a7b 0x243a375ce2d0031 0x240a344cb870d12 0x130c2a146ed8952))) (q (q (w 0xd0621184290682 0x2a3a097c2bd025d 0x2c215ec1ad0906 0x2072241c24b03c6) (w 0x1a32377c1650d8e 0x3724346c697066e 0x1be632d887711e6 0x1bee22982ef0849)) (q (w 0x38e237ec8171199 0x1c7237fc8cd19d2 0x1c065368003018a 0x2472381c6ff11c5) (w 0x284c00f47058a0a 0x63417385b48e13 0x29b438e89030c32 0x131c29745b582ea))))))) (q (q (q (q (q (q (w 0x1dbc2818ad10986 0x16dc2cd44c39a6e 0x10e427c44c783be 0x8542cd42a98552) (w 0x2e141a841df83be 0x14141cc42158b62 0x621ccc95f0e26 0x347c00c4217842e)) (q (w 0x28e0ff80a289f3 0x14be2a585490ca9 0x166e16789251b21 0x2b8459a85bf05ea) (w 0x2b82385cdf90446 0x166e1118a2f0b36 0xd52388c33713a5 0xa2a12dc2eb04b6))) (q (q (w 0x35c40c5428b85fe 0x88c1ed418b9ada 0x135626a8b4c8e47 0x2f4c26381c105e5) (w 0x23da393c5350d2e 0x2a4434b472b8602 0x180410a8a708e5f 0x2c740c1833705ce)) (q (w 0x6920c1c05b1b22 0x18044da421591de 0x5ac34788188e67 0x39643f8468f82ce) (w 0x536201814c8e73 0x2cb2201c1730da9 0xd8416346d58c1a 0x118a163c36706da)))) (q (q (q (w 0xfd464a44639bf2 0x9e419c85ca87eb 0x21ac58888668673 0x14dc6d9473d90e6) (w 0x1894568453781c2 0x123a312c86d10d6 0x257c38f8939170e 0x1cfe54e886a891f)) (q (w 0x2b72261c6030985 0x168459a47438892 0x2b444ac8e1a8b43 0x1b5c4354747942e) (w 0x1d3e0ae87908daf 0x2b7407080df0795 0x219c39e842915a2 0x112462d895f0e0e))) (q (q (w 0x1ce239ec77f0eaa 0x1d4634485990976 0x2e1a275c11509d5 0x1fa23abc8b91ac6) (w 0x10bc6d187f10296 0x196c33a895f0e26 0x8023b2cd370ede 0x2b4405747759ba6)) (q (w 0x12cc2288922815f 0x1df628a8be28ef7 0x2bca3c5ca630031 0x1dbc28a833b1776) (w 0x379c6b9433b9a6e 0x374c57947939a4a 0x1dec55947958fae 0xdde1bb87bc8ef7))))) (q (q (q (q (w 0x2223d4c22307cd 0x1c43d540898982 0x130608a8e3680e3 0x1ee643d8b7711b5) (w 0x623e6c173140d 0x8a40d941a38346 0x7f60fe80188367 0x620d5c1ab0031)) (q (w 0x8a404f4097812e 0x9161228018813f 0x80a132c2650031 0x8a413642038452) (w 0x91e123801884db 0x620fcc1f90031 0x24400c41ad835a 0x22e04580188123))) (q (q (w 0x6211fc23f0031 0x8ec00c409d813a 0x7c60f880188477 0x620dac2290369) (w 0x87400c476d8eda 0x134e2698018843b 0x1a123e9cc170031 0x115c00c46858452)) (q (w 0x1f66610801888af 0xfb23f8c9290031 0x8a436e43ed8452 0x1ff61148c448dbb) (w 0x623ffc99b0031 0x1cb400c46a98d52 0x90612080188e5b 0x62402c9550031)))) (q (q (q (w 0x26f400c4811967e 0x208663f8018902f 0x301a411cc8d0031 0x327c00c48298452) (w 0x20be4fb8018905b 0x62419c9e10031 0x25e400c483598ce 0x20e66698018906f)) (q (w 0x2c3241dcd050031 0x35bc00c483f8452 0x212611488b69087 0x3092427ce150031) (w 0xa0c00c48578452 0x218e69a80188507 0x62434c9c90031 0x17f400c40e781ce))) (q (q (w 0xf5e1eb80188bfb 0x2be2438c9cb0031 0x19bc00c48798452 0x21f61148be88cdf) (w 0x620b7c16f0031 0x2b2c00c437b86f6 0x3de11480f69103 0x62442cc610031)) (q (w 0x13400c4889935e 0x22366ca8018809b 0x62449c2291aed 0x16b400c489794a2) (w 0xefe1df80188b5b 0x6244dccc70031 0x27a400c47358e6a 0x22861148dbe913f)))))) (q (q (q (q (q (w 0x620dcc2290371 0x295400c43e187c2 0x22c669880189147 0x6239dc73b0031) (w 0x9ac00c48b3996a 0xe1e1c3801884d7 0x6204ac0950031 0x10b400c458f8b1e)) (q (w 0x22de1148912885b 0x6245fcd210031 0x35c00c43fd87fa 0xf0e1e1801881af) (w 0x622e1c5c30031 0x64400c48d19636 0x98613080188323 0x62271c4e30031))) (q (q (w 0x1bdc00c426384c6 0x4b609680188def 0x622cac5950031 0x16bc00c43ad875a) (w 0x7ce0f980188b5f 0x90a1abc22906ad 0x6dc00c42438452 0xb3e1678018836f)) (q (w 0x622ecc5d90031 0x177400c467b8cf6 0x5fe0bf80188bbb 0x62043c0870031) (w 0x179c00c41cd839a 0x237e69680188bcf 0x62114c2291835 0x62c00c408f811e)))) (q (q (q (w 0x1cae39580188317 0x622dac5b50031 0xaf400c41cf839e 0x5d60ba8018857b) (w 0x620c1c1830031 0x4408f40198e7e 0x161c160411f8016 0x12f422880448b0f)) (q (w 0x4840bb473f8966 0xc40ad876882ef 0x1b3c1aa8249048a 0x25c4728d37090a) (w 0x1da6197877886ab 0x205c3ae80310fb1 0x9140c682d101b2 0x92435f847d1912))) (q (q (w 0xbbc5a9865b1a7a 0x11f23aec09d0ffe 0x1e4469e88e782b6 0xbbc3ae8d3f1ad6) (w 0x25fc12c8ba68ebb 0x34f438c847d0682 0x21bc4338b531a6e 0x34fa12cc2ef0fee)) (q (w 0x1d7412c88ed85de 0x96469f886c84b3 0x694144425985de 0x96443d88fb0b26) (w 0x95421d83d48ebb 0x1fb2477c6971272 0x23d657988f182b2 0xcdc161815d1af5))))) (q (q (q (q (w 0x1b3c70b8d370d9e 0x21ec19b875d1a6e 0xef43f6425984b2 0x2eb456743bd91b6) (w 0x13da3aec6390c6e 0xb4c67e816701c2 0xc5618a819712ae 0x105c4ab803f0721)) (q (w 0x17ba01fc7f710e6 0x1d721c8c54b0a8a 0x65c72e454589ae 0x96c174803e8ebb) (w 0x21dc0c4825119ea 0x1ab469b86cf10de 0x15ac290403f8cb6 0xe04220855b0396))) (q (q (w 0xb4c06c84af095a 0x1dfc336865b0d7e 0x11b623684cc8397 0x2e343eb825d174d) (w 0x148669b86cf07a6 0x148417687a10f6d 0x692290c86d10ee 0x1dfc3aa83910b26)) (q (w 0x23de29087d784fa 0x1dfc3aa83910349 0x23f626b81ca834b 0xcdc3098ba31141) (w 0x164c01f890d9a9a 0x9f40d2403f91ee 0x174e2e9875e834b 0x279201fc03f0511)))) (q (q (q (w 0x364013817d1062 0x205c1bd83810792 0x4541fb87d90f16 0x237c43580190a06) (w 0x257c389809d04c6 0x15ac307401990ca 0x1fe41c0845b0ab6 0x24ac28c84af095a)) (q (w 0x1dfc336865b0d7e 0x38dc25a85f684c7 0x24cc13180450892 0x140c56883b90966) (w 0x64321819710d6 0xb0c437886d10e6 0x96401f840b0b26 0x233419d81228033))) (q (q (w 0x140c1168ad08247 0x8b669b876f0d9e 0x8b44708a050395 0xe5407080450246) (w 0x198c16986830156 0x351c02081670456 0x92c12682e705d2 0x1a5c5e983370bf2)) (q (w 0x9f41c881a50c86 0x1b3c2c982c30032 0x196c33a86bf1a6e 0xa2412c877f0eaa) (w 0xa9417583148033 0x1ab43bc8b8d12ae 0x177a0e5c65b0d7e 0x98e2df83dd109e)))))))) (q (q (q (q (q (q (w 0xe5a0f9c60503e5 0x1143db8df101ba 0x18e218ac86d0586 0xe5e17b86d50b0e) (w 0x1466436874310d5 0x1d322c3c15d0d41 0x146a2fbc2ed01ba 0x10c43c88267183e)) (q (w 0x6401f886d10ce 0x6961448593034a 0x11f44888d2708d9 0x1e4426a815b1616) (w 0x10c421480450966 0x21ac211873d15a2 0x1874161886f10ce 0x1a1c116812288db))) (q (q (w 0x351c60582d30156 0xba40b381e10456 0x17e419b869705ce 0x11b413e839117a6) (w 0x196c35f8d370d9e 0x1120f0c77f0eaa 0x302c2a2812101c2 0x1f0c17382e91a8e)) (q (w 0x2f4c19b869705a6 0x23340a8827d0c26 0x784436880d11ba 0x34dc36782c30c86) (w 0x1dfc3aa865b0d7e 0x69401f82590032 0x12ec04040198512 0x48612e8b8c807f)))) (q (q (q (w 0x59400e41a58f3a 0xf8c19983310376 0x196c35f8d3d171a 0x9f43bf87550722) (w 0x19d43df8970803b 0x59619b86d90d7e 0x1d6436080410a6d 0x1d340b286cf01be)) (q (w 0x6ee19b827d17a6 0x656070819505a5 0x1b3c3b7850906a5 0xc6c0ed817683c3) (w 0x1ad436081950632 0x159c6ba857e82ef 0x16145e68b12832b 0x8ae6a688b483b7))) (q (q (w 0x6ba18dc139102d 0xc1431c86370b06 0x1edc17b81950cee 0x116402284490ade) (w 0xb0c432886d10d6 0x1c1c321801904b2 0x2eca0cac95f0fae 0x6560ca81af8fae)) (q (w 0x6560ca83dd0f15 0x6ba199c1151601 0x87c23e4195832a 0x87e43b81af99ea) (w 0x1d541c8853311ad 0x164c116827d0efe 0xbac0bb81e088db 0x12d40dd84b905d2))))) (q (q (q (q (w 0x140c19b827d016a 0x1d4236821e82ef 0x190c0ca81bb84b2 0x36442bf844e832b) (w 0xf94321831505ee 0x9640ca8df908c6 0x87e3eb81e18032 0x21ac56884b3059d)) (q (w 0x9640ca864310da 0x140c5fa42cf8032 0x11b60ad870a862b 0x280c23685a10575) (w 0x190c00c82cf17ea 0x87e10f8259032a 0x36442bf830507cd 0x5da167cdf905ee))) (q (q (w 0x1f043e187c50f5e 0x78402282cf0bee 0xb0c205846307ca 0x37e432185550b26) (w 0x87c00c8259032a 0x364422787b682ef 0xd0c25984070b82 0x140c5a58939067e)) (q (w 0x21bc436886b10ce 0x640bb872f0fee 0x87c0ca864304b2 0x23dc32181ba82ef) (w 0x5dc00c82590446 0x10e41ea40198512 0x5de0308609098e 0x76420f85cf0c0d)))) (q (q (q (w 0xb0c5d9809d1162 0x3864439877f0cda 0x65600c887710ea 0xbc46c8e3f02fd) (w 0x107c18f8115102e 0x110a0bfc8b103b2 0x8e20ddc1150256 0x1c6c40b85c701b2)) (q (w 0x310a0f0c019013a 0x87e2f983c909fa 0x2a0429a81770bdd 0x1d5413e839115e2) (w 0x34dc367825b0efe 0x5de10a868f09b2 0x11cc6db83b90a85 0x17bc17482eb0cd6))) (q (q (w 0x2f4c0ef84230be6 0x240434b88b50a6a 0x1c643678177103a 0xe445788a811a6e) (w 0x78410a877f0eaa 0x9f40dd865b0d7e 0x1aaa0bbc1950032 0x31e44fa8035043e)) (q (w 0x1dfc3aa81bb02ee 0x9f400c8af11502 0x2740bf4035832a 0xd40ca80190586) (w 0x10f40a2806082ef 0x1d920a2c195006a 0x8540a288b51736 0x65400c803502ee)))))) (q (q (q (q (q (w 0xd40bb821513fa 0x645788a81032a 0x15dc18b8d46806b 0x196c33a8d370d9e) (w 0xf8a0a2c27d0032 0x172c0cb8d53069a 0x106c433417784fa 0xe041e4841300da)) (q (w 0x65c5338adf046e 0x21cc70c887510ee 0x1dfc336865b0d5a 0xd400c8af11502) (w 0x6566a6890682ff 0x6ee0bf80350032 0x9f40efc1e30bf1 0xd40bf81bb03c3))) (q (q (w 0x292419a88f0806b 0x155400e82ef028a 0x1f0c0ae879c803b 0x22c63985e682ff) (w 0x92412e81d9084e 0x6ee13e86970bf2 0x228c21380910e2d 0x1a5c2fc824903b2)) (q (w 0xd42a081bb00a6 0x6ee290827d0032 0x2ea0b3c1670ddd 0xba410ac5b30686) (w 0x9444ad8cf51b02 0x15543fb887510ee 0x34dc3a586cf006a 0x2a8201ac0190376)))) (q (q (q (w 0x14cc483421f82b6 0x1dfc3aa827d0722 0x6ec01a827d03be 0x11dc30540358032) (w 0x1e1c26586f08377 0x8de0ac815b0f3a 0xeb440880d91545 0xd5435f82490e2e)) (q (w 0x243c32d8b53090a 0x8e602982c308a6 0x34f412e823708f9 0x8e437d8425171a) (w 0x395a11bc0190586 0x34dc367835b0df6 0x8de00c82c3046e 0x23fc0cd838b0ab5))) (q (q (w 0x7ac2b185bb0ba2 0x95c3af82b90a1a 0x196c33a868f00c2 0x14bc34b877f0cda) (w 0xbac174876f066e 0x66e69b86cf17a6 0x1ca447f82c50a75 0xf3c15c80410ba2)) (q (w 0x19d4347819b0ebe 0x1a5c3bf866d0cb6 0xba43b783370a5e 0x66e69b86cf17a6) (w 0xee421b84771b6d 0x1e9c579865704aa 0x5640ae87e91bb6 0xba434b83370ede))))) (q (q (q (q (w 0x34dc3678bd305d6 0x18740cd86130f96 0x6401a8521046e 0x187434785d28337) (w 0x34dc3b7852f0d2e 0x52c5cb41eb866e 0xa5c3f48ddb0e36 0x14c6448159112e)) (q (w 0x196c33a8d370ede 0x1a5c124895f0e26 0xba40f587cb120e 0x8dc0cd83371a7a) (w 0x642908613006a 0xba40f587cb0916 0x6401a86131a7a 0x19a42908337046e))) (q (q (w 0x187400c8521006a 0x24342904035846e 0x23442ca4035806a 0x52e04e871b182a) (w 0x28d20cdc2490b1d 0x2ff413d82c5074a 0x196c35687790b96 0x2e942bd41eb85d2)) (q (w 0x7741258956846f 0x9665488b8c8473 0x72c1ca834d0081 0x23f402280e119fa) (w 0xb4c40c87c91aaa 0x1ab4161819702ee 0xe4432d86750d7e 0xb9c3bf875504fa)))) (q (q (q (w 0x56429e404185da 0x21ec366886d1ba6 0xcdc0a241778586 0x76413f414582ee) (w 0x2e341248a75111a 0x1de404e819a82ef 0x5740ac847d0d42 0x21cc0bb82ed0f6e)) (q (w 0x64161887510da 0x22320bbc035028a 0x17e412481d914ea 0xb0c0bb827d0d2e) (w 0x142a0bbc145006a 0x1b3c1a88b8d067e 0x66e3bf866d1a6e 0x66c17482eb14b1))) (q (q (w 0x386443981970472 0x17343fb886f10ea 0x19b432d86ad006a 0x5920cdc0190efe) (w 0x66c0f088ff0082 0x196c0a2861d02ee 0x181434940418032 0x33bc327893682cb)) (w 0x15dc23e81591ba6 0x1b3c161887b04ee 0xbbc86d1a6e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15906488491),(1,9150620989089882620001),(4,136903090692231),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,15772106807),(13,411078048925822023393198867443441444667426),(14,74961924049601819214012462),(15,1035928528602734689),(17,109962371203209),(18,1941675),(19,13892771975),(25,963884132261617799),(26,16107651127),(27,8892123369431062618246),(28,70730646652354481600380956),(31,299616249887962151446268010574),(32,126456320385079),(34,14362787926),(35,6493952051612128206984),(36,75264524655616365983866994),(38,1080966727187955758),(40,66527433523256),(41,16107331696),(42,1414162722278776874),(44,113813211979915),(45,119309226369078),(46,9150666050926625734753),(47,1121499123834839191),(48,7584055355),(49,846820508149536170096974290966),(50,1121515066619011186),(51,927841589333336118),(55,106394327545113236149641304),(56,30511612167709800151641673470340260763679257591842),(57,1841990940500246534),(58,131953878368303),(62,15503843463),(64,284757040333823350210204196942),(65,450413291332935706),(66,84672462856327),(67,1085458779393286190),(68,544998782669348889),(69,9731956782),(71,72846303865313608063664174),(72,9597706286),(74,9150517408498549981230),(75,9597673518),(77,4243233075995502895183),(78,13892706350),(79,7600707155339020124207),(80,14161666199),(81,9150670556728431075470),(83,104581233684353502224728123),(86,9150666050928169631791),(87,34458075644729221595127878),(88,1072090532096617398152890515498),(89,282280555386464868729455443995),(90,19109802627395240610011181250073182242),(91,8523359635189950996526),(93,61146921975065661993044060364001869858),(94,109412029908202684592807978),(95,118761685672083),(96,8855473083360102178855),(99,968354193495605302),(100,4746653354684074017435684610555951),(101,65288783476244755810246792),(102,66497856869814173953056908),(103,13893157009),(104,119857035821084),(105,119857035821072),(106,4462655056206179551408873255616652),(107,1049437680767713326),(109,986406528176316550),(113,91282754466637057448337422),(115,873798943158386734),(116,118211795427475),(123,8486470661088258187311),(127,8043748803868984664179),(128,8486322008210996060199),(129,8634044614227690414194),(130,100615448510550),(131,1099004767009914994),(132,463918595677175822),(134,9187320822454533054599),(135,1053928081825964123),(141,94018043199622),(143,1597611),(144,7583760401),(145,5720256068262581155102843631452170),(147,136897050124345),(150,1121496922394984494),(151,4192877687674134084470198527603609886830297142),(152,824256598410469415),(153,8117553796212875042955),(154,15791237168294584082458),(161,1103501769634365555),(162,136351925035063),(163,747788327911460538984306098190),(164,1859771),(165,8523413695980014608430),(166,66498484158208914511577236),(167,1116958685869645852),(168,1035927976296177703),(170,58830449360938),(175,9187518980838674210931),(177,80273610948643),(178,9187564032778806075438),(179,166042362306595),(182,873790146729820294),(183,64986515114352048893673518),(184,873796743799586950),(185,124804368777350),(186,7932937721840172687406),(187,136351924568119),(188,873791246241448070),(189,873793445264703622),(190,873797843311214726),(191,6442647568),(193,616566985867966638719412650030),(195,69520835506133846121111594),(196,1080966169043075119),(197,8670793972341076508718),(199,8523269561548874596490),(200,810745249437671470),(201,1042420474522404676952757035030),(202,1080992560543391791),(204,963870386017198219),(206,8043748798918967836787),(207,104581233963612967367802962),(208,282280555275775397087943393307),(209,100616656707630),(210,79172421287992),(211,511804786755282129721090455014657052999714),(213,100616522227758),(214,127005875298350),(215,837731659607916591),(216,3793263735438554786575352534868118),(217,819747502366441519),(218,1035920284480225327),(219,8892226959921221034030),(220,1085467576962695215),(221,13724918087124272226356),(223,75264155684704447117074579),(226,12416065583),(227,69823509831548701609443443),(228,34155844189823362929139746),(230,1040432131384459310),(231,1040432129304018990),(232,353),(233,126454307012669),(234,916150590515426508145647042576),(235,128102769434758),(237,9187519004480456212649),(239,58827831918639),(243,26391433527334),(244,1824012830304206920),(245,2170465439477084623838824846712866),(246,10994750418568285085706),(247,102815948431406),(248,95119232557102),(249,8892389115896488370222),(251,1396198901371297830),(252,102815813951534),(253,752164366870962246),(254,129204093018158),(255,1085496166949920910),(256,981886983817855034),(257,1053936882281431087),(258,1053944578930204810),(259,770195809891303502),(261,118207835938951),(263,98410317701146),(264,3154452505),(265,47189622319132746696989962409880035354),(266,61146921975065359761607173854265212962),(267,8634008573885799260206),(268,126458401448087),(269,79171280109615),(270,103915459821614),(271,131951931826223),(273,136905372786861),(274,132503836164269),(275,1441283832623792176),(276,127006680727599),(277,1080977165501554735),(278,136895707963451),(280,4132543599405718667321),(283,2434166482744992814041768730624034),(284,11142315362309238022189),(285,97318255845422),(286,995415378846384278),(287,94019452526638),(288,96768433111086),(289,72544035498868365467181078),(290,96768164479022),(291,93469629595694),(297,15052993577442018517068),(300,136905372786744),(301,175929444196393),(303,96720817753091287584038941),(304,8892366574258851520558),(305,8892389115898166353966),(306,132503030800430),(307,132503030603822),(308,7895891077219287007257),(309,8486434621845811585070),(310,797231703320035375),(311,9187460449436949430387),(312,175925820252177),(313,62128917274683),(320,136905372827849),(321,1085468126920122414),(322,14362820694),(323,2312442300355490579888528234397719),(324,1925234),(325,1121514516997644435),(326,136354006147224),(329,8892172917275247042606),(330,100617327632498),(332,56826413423925238221193362),(333,544998783340470301),(334,119858981961782),(335,34155844189827211689476125),(336,594275901996646566211476758575),(337,1450044),(339,819741454247182390),(340,279806791333956348493970079778),(341,113652235457531251960594505),(342,517963990832963606),(344,74961444416261848979669079),(346,1121523864993980569),(348,36271980955053269495275554),(349,75264524642109967228846195),(350,4685716995400618433612464750747694),(351,1794162),(352,116561924391106),(355,136355549864131),(356,30239791308823),(357,6936868843000473018281953585455155),(363,131953543487632),(366,544988887400538172),(376,792376532571739135308892430362),(377,7139655797812611033232186573864985),(378,1121515618656944322),(382,11806997171150709506095),(387,1121498023584948377),(390,98968060395688),(391,569518312129322200471960215577),(394,9187564043217656307771),(397,986402127915147310),(401,103916332548273),(403,102266795655222),(405,1116992773346942993),(409,85216178167858),(412,517972784979550255),(413,1121497468795052061),(414,56523849801459286612951054),(416,15054128497742993694799),(421,66526963793945),(423,72543445067967612878282839),(427,927842139089559599),(428,2028481148238765635688335702958102),(430,1117024661197520943),(431,9150666037732418633775),(436,747785303678121320238717198350),(437,995413729243398294),(439,98967590625448),(442,9187564045425672904857),(443,927825095786504216),(445,72846451475293346297135150),(446,8855401038960741064793),(447,75264266383184937822576844),(449,16617195862012337906097615151594356742),(451,136349039394862),(452,9150666037732418920495),(456,203417369485362),(459,75264524520495183090098290),(460,3579078221298399395855),(462,1121523315976560841),(463,132499272040473),(464,1121523315238314134),(469,8523413693231168536710),(470,86321730248750),(471,1035945575932575944),(472,127008023109777),(473,1085462629361762350),(475,277331515939638287204440408098),(477,98967926169768),(478,74962293128621025563066427),(479,70729023460508926341382190),(480,131957033328807),(481,351604291002770912147912638490),(482,75264635363109005356892328),(483,968387731620257906),(485,136129065503743931046655107892832507150342),(489,21475295261),(491,1058442679187234862),(492,32040223946947669726396426),(493,98967590600871),(496,1085466478256726062),(499,9187564043223227007144),(500,111829881547431942942285874),(501,113263389532298),(502,8523413684433464639535),(503,1116979029653635192),(505,2332742054721878788405404268511246),(506,2028471242300452216018334853971974),(507,136905372278830),(508,1612345298024603689),(509,74962256293718162583183475),(510,7932852137505340932142),(511,4746653366473757432138642799214726),(513,69823399115048315239088262),(514,74961333870937287085457558),(516,14429937710),(519,8633913948806540812302),(520,463901001343385614),(522,1504245711217672206),(523,463901001410535438),(528,13893132430),(531,96768432914478),(533,12765583798203610259485),(534,1085496714423746606),(543,136351656902704),(546,517967839459205205),(549,113261912653878),(550,3959881757),(552,127008090284239),(553,1117024661197946937),(554,522480784801194034),(555,118211392626734),(556,9187518998432672481474),(558,8080642278821190549639),(560,11807033228536776048688),(561,1121528813870309583),(562,106394622638973572854063191),(563,17377065107396725235215872413134773559489896203139951542550534),(564,1360112928807854094),(565,1612415116274950179),(567,175929981100087),(570,1035945572240769113),(572,132506990256174),(573,62265435778930714585260111),(574,12483526717),(575,4464630033127079108637),(576,2028456387322359838346022978994186),(577,8782565641052585654026326000410671),(578,1080966175620202552),(579,70730204155715732374290479),(582,13577884630810639466543),(583,8523328109439380889692),(584,75263749811297729922900116),(586,132506856521931),(587,10469769277),(588,8486326530504804843567),(589,15975704609037249544239),(590,1540279456911474710),(591,47834259308566),(592,1540278906820018198),(593,963883580156223566),(594,12987588809460038893660),(595,684626314170916880),(600,968387732626915470),(603,927843788289327160),(607,101167351930931),(608,698121170335785047),(609,36574249298940924825182299),(611,1630361895557357613),(614,297135835857889432578000748568),(615,255045873156951779398740230154),(616,299613227610234533879222730786),(617,129203757473838),(618,1121528812796452979),(621,1824012831176761416),(622,132505044328562),(623,66523607801873),(624,74962256293718162583183510),(625,932341891499909166),(627,1121528813870399654),(628,1558296054712647754),(629,104580053358464408241274971),(630,1558296054712582170),(631,1558295504352788506),(632,1585333595798167581),(633,106394327545145124940087408),(634,130306021105806),(635,411077715827796721407849408258558233034758),(636,932345739991900206),(640,131951127035932),(643,62265066808017147323080719),(648,8043748803866770071667),(652,8043618148895813091386),(653,132502560841774),(655,14832844956),(657,63778184716348),(658,106394622638975222121504855),(659,75264635363109004216041653),(660,57491443542417847953778846112267059206),(661,873798944500670602),(662,34760565381070958293868591),(663,25502195772),(664,193520556802136),(668,194621209362531),(671,1062978720112394410),(672,15705333875),(673,15054128486197920202831),(678,75264155630656302309892268),(679,15052993577442152669209),(680,981870487116668955),(681,30226724577590380878692386),(687,9150566931048664883227),(696,3959808017),(697,13208413748962376736809),(699,175929981108279),(700,11807033228537045106794),(707,927843788088156218),(709,114856808354507324237512800),(710,1666451723256750181),(712,9150666051479267508390),(714,932325396476641326),(715,70730646769448074194190383),(716,136354072559709),(717,75264524642109967228846224),(720,1121528814138876131),(723,579425458335449234233570484240),(724,981863890114289680),(725,59488003666212613389503346504907972711),(726,9187564044324550647854),(727,8633913992795328397358),(730,32703664017738734952550731854524219007199855042606),(734,277331515939561726010775109666),(736,136905372663977),(737,127008023109678),(738,1630414673122517090),(739,8633913987295756763182),(740,1360130521329647633),(741,481918149437308975),(747,202317723639856),(748,9187564043223428407342),(749,1085434038368010299),(750,55314997849946225621712942),(754,100616455217266),(755,78620316254224),(756,1711434386572673083),(757,16174678187),(760,120411020517523),(762,16443531378),(765,15705333939),(766,1085468126852767790),(767,128657491705971),(770,132503030833198),(771,517973337956999210),(774,136905641074802),(776,8338887703498350567538),(777,3959873561),(778,69521130482871455388450832),(779,7018293144695921571928420030791706),(780,116010826260627),(781,69521277926224054522142799),(784,594281946404500827703855243311),(785,614090803558139171936909811758),(786,9150625511934520672314),(788,9150566962938931585082),(790,544998782736490552),(791,32438747373585),(792,3367551376800415157656411500290138221190660130),(793,66526963761177),(797,1360112928539418638),(798,544998783004925981),(799,1544867171460120601),(800,842273746773524594),(804,569518312498405754068088193139),(805,101167351881842),(806,50031738830877),(809,539785382701146987553343856719),(813,432),(814,616566985868110800645122334872),(815,166029410197518),(816,1532018),(818,4464630029828477116445),(819,463919145969901590),(821,15089887040847405711394),(822,3449191),(823,702646214466912302),(824,1040433780785995891),(825,1117012560395837527),(826,3547451),(827,837768498281513018),(828,9187460451637516640371),(829,1121523313090437166),(830,9150404794864540327993),(831,1414189110826254383),(832,72544183090873840855564342),(833,3186971),(834,569508639874070957905364803631),(836,106394622792125094088638551),(837,3514653),(838,130870426281324815894044714),(840,14794739135668052885538),(842,3187043),(843,483376),(844,4206339588945447665711),(845,102265118122042),(846,1396214294534086694),(847,6863013045421294633075),(848,927843787484176442),(849,3350827),(850,270242369075757070),(851,102814606057614),(852,842264400186425390),(854,3547439),(855,118209782169742),(856,206724829847640),(857,32989308600346),(859,9187577545776375971992),(860,1441218405171699737),(861,12483764380),(862,74961444281133517985497148),(863,3547447),(865,8486470663288825004182),(866,118211594363033),(867,1360149213027319846),(868,11807033213143882317902),(869,1711434386572542012),(872,2332739578539458077771506561695778),(873,8523328109439380889689),(875,12987624840460242468922),(876,3547457),(877,747785607533313106172325617711),(878,569508639874070957905968783407),(879,75264487744095128156168307),(880,9150458859502760444038),(881,2028481147634597968364542093492258),(882,80273610948709),(883,74961296842292216738545718),(884,1035908187906162790),(885,1040455772025577518),(886,64987548226604016281632883),(889,3481935),(890,3514703),(891,127005002620974),(892,72544183090836456922857519),(894,8634058124470977789978),(895,856720401243228678676013572122),(896,41210733363348076436328412483154763873),(897,856725237389638826925878861850),(898,3579078218551633723421),(899,3514711),(900,69521167660138610362884193),(902,777497074875149279111913291823),(903,3383643),(904,265738769448353806),(905,3514715),(906,14020966784803711713339),(907,1080944184179867760),(909,14698537099),(910,569518312461471699435135221875),(911,3514721),(912,702641815480746012),(913,9187564043223226974375),(914,1116972981198831736),(915,4036914051678120043425878233759816577431388185),(917,9187316318854703898670),(918,6862968009424483991598),(919,136905372786747),(920,3481959),(921,1121514517064523893),(922,84672664100910),(923,131951059468335),(924,12987588811662685904984),(925,69823804974949733793423406),(927,8523328107238746955801),(928,3481963),(930,12618090910408166268950),(931,74962256235164765591969879),(932,1053922586415644778),(935,102264849514512),(936,106394622792131698473312343),(937,9150283194377475915866),(938,3449203),(939,106394622693045902286446670),(942,468430992672481327),(944,15705358563),(947,45943645766385135535194159),(948,1548336),(949,9187496482082192269426),(950,7896138818633998622766),(952,12618090910408166268998),(953,113809789468811),(954,74961444434278448995508282),(956,491568),(957,1117006517242740825),(958,1711427238538731549),(959,420),(960,424),(961,4243215057748501389391),(962,9150670556728431050952),(966,85221144526906),(969,106394622638975222658760801),(970,9150422815862736822330),(976,1080966175418753082),(980,1121528813870022824),(984,684627416971264024),(985,1080966174814773306),(988,7708172398804647650946117236842525),(998,74962256293700565766062214),(1000,84672462856331),(1001,8486322022506594091054),(1004,13893156910),(1013,1121496924475826326),(1015,79172152467503),(1016,7157994304219489812526),(1018,819735405792378934),(1020,837749804301860922),(1022,69823804979453883109654575),(1023,13893132334),(1025,927821796849270862),(1026,1058448727910498350),(1027,136903694680169),(1029,981864992377716826),(1031,1116978479696125980),(1033,175925820325917),(1035,113809789468718),(1037,481935743771099215),(1039,102814740168732),(1040,7158160942353773314094),(1041,932346290217500718),(1043,9187559539076192723097),(1044,9187564044321865908271),(1045,9150566928848098377817),(1046,7637744759774160945198),(1047,102816149495854),(1049,1040432130646196270),(1050,579425459663930110096673128494),(1051,1044962122311065646),(1052,1040449723772100654),(1053,7158165463547868659758),(1054,16107815056),(1055,8486331036855090610223),(1056,13086875665),(1057,842268247806033966),(1058,8892109845987662585992),(1060,569508639911113083534466506799),(1067,8486470650642897723439),(1071,106393515609144219029741656),(1073,129206508937262),(1076,84672462807086),(1080,102814404665390),(1084,9187564043226314096687),(1086,797231153564221487),(1088,8597218666330316947502),(1090,132502762119214),(1092,1040432131183132718),(1094,8486322025807008301102),(1096,66526963785815),(1097,1053939631060500527),(1101,1040432681274720302),(1103,1058459724167700526),(1104,131951059501103),(1111,968374534997622918),(1112,1035941725963894830),(1113,1085458779393343534),(1115,11142482000992471924750),(1119,7158178967747667476526),(1120,1515580),(1124,9150566931048329642044),(1128,1040455772629164078),(1135,129207314800686),(1139,12483436605),(1142,8120655927),(1143,247617327555094407678194368529),(1146,1116976828281266264),(1148,1121528814138663081),(1153,7785363769252576936051),(1156,8523413677836462268531),(1162,8486488680436113793171),(1164,1080966725309087856),(1165,7748470262960195641433),(1167,13892935819),(1168,1117019159009239136),(1171,1117024659184681049),(1174,11806956645352945360956),(1175,1085494518957400233),(1177,15772278923),(1178,13893189647),(1180,6510313560),(1181,1657386792527921199),(1182,968374534997680271),(1184,517972787932479526),(1185,136349173612572),(1187,1103481976277581939),(1189,100615380738099),(1190,127008023109834),(1192,1121523862913581171),(1193,13892804747),(1197,175929444204591),(1198,8855419025868775497821),(1199,428),(1200,113808983547975),(1201,1080949679992578107),(1202,13892698183),(1204,8120664119),(1205,11142315338119512449038),(1206,1396182408629731366),(1207,7505070978810781986970028349177906),(1210,118210855911559),(1214,4464630033127347781692),(1216,963850593868234838),(1221,3579078226249758760989),(1223,80273610948704),(1224,8043438020307035308110),(1225,3481903),(1226,657604169670852686),(1227,7158142929604531273862),(1231,118761685926023),(1232,1053955572166901857),(1236,3449175),(1237,8043708243432174264408),(1240,1117010367546597430),(1243,7896026203352466571403),(1244,1117005966950203489),(1245,136351656443961),(1250,7932924192900087103622),(1251,102814740168794),(1256,1396146123604959254),(1257,270242369075724302),(1260,127008023109774),(1262,1035945575462789254),(1265,108205650081569638412247110),(1267,393245),(1270,128653330300989),(1271,15503745190),(1273,127008760782983),(1274,1053968764360220768),(1276,1080981568514555993),(1277,972895731307700371),(1279,102816686727315),(1280,119857237205085),(1281,14631010397),(1282,977399328853983289),(1287,113811735658631),(1290,119856432029786),(1292,1695939),(1293,1121523865060343868),(1295,8486484158686758821927),(1299,517972787932512298),(1306,11142315338119445266446),(1310,56826413423925238221193367),(1312,1666398390298755122),(1313,120406926213216),(1314,8634112154473641828406),(1315,119310837670039),(1318,113259899387928),(1321,13892673607),(1327,14430101639),(1333,129207314800782),(1334,8486470663288824971398),(1337,481918149437284378),(1344,3416427),(1345,12765628834750780792858),(1348,106391228167839785646039128),(1350,3691380761),(1353,117657945710681),(1354,136349643120727),(1356,1630427866859126826),(1357,127008761258150),(1360,131951059410991),(1362,1711429987989159996),(1363,113810661916807),(1367,986394982230483078),(1368,16174129201),(1369,136353804386393),(1370,136351858401432),(1384,6510305368),(1386,101167352160403),(1387,66528171720760),(1388,50583642456090),(1390,53332421525578),(1392,136905372786864),(1394,1121528813870080169),(1396,1040449725517127830),(1397,1053962173465329862),(1398,1080947479962837016),(1400,416),(1401,6510280733),(1402,66528171753532),(1403,7785513052),(1405,59379802398768),(1408,32989308665882),(1410,1121530462130856089),(1413,8486475169637500305608),(1415,13208413754460270772294),(1416,103367400792108542871592982),(1419,1121523315976364201),(1420,8560329705974331457736),(1424,1121499123901980838),(1426,74961333870937287085834423),(1427,175929981108249),(1429,3579078226248215167005),(1438,1842027227269890082),(1442,1855615545748684825),(1444,175929981100057),(1446,1121528812863561843),(1447,1035945575932559499),(1449,8120623152),(1453,981886983818403975),(1460,1558295504352813130),(1461,1116992773615460380),(1462,13087727702),(1463,129752036155439),(1464,8486466158039527440518),(1465,62568626423976765698785326),(1467,114860719424482289627127837),(1473,981884780835176502),(1475,1585333595798208599),(1478,458800),(1480,8597218683924583137414),(1484,101167351947411),(1486,1080977172481187894),(1488,1630361895557636173),(1491,102265117949968),(1492,113809789468807),(1503,1117012562409168989),(1504,968376736504135827),(1507,1441218404903411729),(1508,136351656902713),(1509,9150404798711757217846),(1511,1121514518809747640),(1512,3959816221),(1513,21475319864),(1515,21475319856),(1516,63779392733266),(1520,1612416766616059942),(1523,1121528812863414441),(1525,14563418203),(1527,131953610326070),(1528,21475827765),(1529,1085495067303846033),(1531,208928684867637),(1532,129206509478086),(1534,14315123789751940145186),(1535,100062001045529),(1537,1121515068766748853),(1540,175925820301337),(1541,14905419600110645796898),(1542,1121515067826962569),(1553,842273196279382070),(1556,777501306706093033125370069039),(1557,1040455773166624934),(1565,927827294809759772),(1572,97318255157274),(1573,13892763787),(1576,13208337187767973437478),(1577,1035907085978312783),(1580,103916131229846),(1581,203417369329699),(1586,579425459663930110096941596806),(1595,1121530463808970936),(1596,131957099700320),(1601,1121523862846480534),(1604,113811266027566),(1607,100615649910926),(1609,103371201321300480420937750),(1614,277330306866150144393750110242),(1618,124806650757288),(1622,1117012562409136157),(1625,1116992770998689846),(1637,1116994972370288697),(1638,175929980952593),(1644,409871001766641678),(1645,100615448510488),(1646,1053941280395296874),(1648,8486430115490425069607),(1652,981897975645864011),(1656,8043483057952845250653),(1658,7583793199),(1659,9150620988537844391975),(1661,175929444237359),(1664,79171280052271),(1665,747786514375157185341655736334),(1670,8486322008206566809616),(1677,8523413693231168536719),(1682,927827294809759832),(1683,4026982425),(1691,413),(1694,491576),(1702,7583785007),(1709,113260167282749),(1710,53332421484570),(1711,136905372278929),(1713,981897974974750798),(1716,106394622792065170369339409),(1717,3758481425),(1724,1116992772810154000),(1725,11807033199946923212847),(1726,981863890114289743),(1728,66528037232687),(1729,15089981642829000548386),(1732,106394622693045905977901153),(1733,206716307021912),(1734,15975704609030874193934),(1736,1121528813870317752),(1739,1441283832623333423),(1745,1080977172749623354),(1748,13208332681419566997542),(1751,109411734719758510718410799),(1755,594245071879327059109264850984),(1756,1053962166686457949),(1757,8855473096552094556231),(1758,1080977170065604742),(1761,108203104088588605979025455),(1763,9150639005135377129515),(1764,8855491099955487432747),(1766,981883686357368922),(1767,118209782366265),(1771,1116978477548707933),(1772,927827291655610446),(1774,1540340479873966102),(1776,981868287690743863),(1784,7896044216647773003834),(1786,127008023109771),(1787,9150512881256066572303),(1788,136905372786883),(1790,481917599077490714),(1791,175929444130845),(1794,7158178974346951868550),(1800,702645112874147868),(1803,1441288230401441847),(1805,1117024663345430617),(1807,968376736571383955),(1808,1121496924475957398),(1813,5608467799828595679289),(1816,14630920285),(1818,1666398390298886194),(1819,517964540790104090),(1820,12765664862997775466522),(1821,7158165463545855164462),(1824,1116971880478548015),(1827,107212048482320),(1830,12765664863547799822362),(1832,1441254145809711160),(1835,7583760431),(1836,193520556793944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e1fb85eb1119 0x2a3433b80650f6d 0xfdc0cd82490c0a 0xafc4358ad10966) (w 0x104161886d02ee 0x239c3c84065806a 0x72e43d8bc70aee 0xb4419f824d050d)) (q (w 0x1b3c1a88b8d059a 0x78632d86bf1a6e 0x9de2ef808d09e9 0x180415f852310d5) (w 0x219c2a184b30c6e 0x924127879104ee 0xbac33587190ef2 0xbb43db839705d2))) (q (q (w 0x8e40f082e710ca 0x65c43a865b0d5a 0x1043fb886f10e6 0x19443681cb006a) (w 0x72e00c8d370d9e 0x10741c08be10929 0x1dc5d34277883e 0x340c036827710ce)) (q (w 0xb0c0e5847d069a 0x7843bf866d006a 0x8e4020886f032e 0x21cc32d86ad00ca) (w 0x1963fb801910ea 0x100432a8733075d 0xe5c1b985df0b62 0x148c15f88da8397)))) (q (q (q (w 0x954348875b0376 0xbac0ae88f50f56 0x20944748e1705d2 0x14bc237869717a6) (w 0x1b3c02081bb866e 0x7860328d370ede 0x1a5c12480350336 0xafa0cdc0650586)) (q (w 0x72c3e442398082 0x8b43e142779132 0xf421081230396 0x2ff451a868300da) (w 0x172c0b4827b058a 0x196c356827714e6 0x184c3b783370a5e 0xba417386970492))) (q (q (w 0xf669b86cf17a6 0x48e471822d11a9 0x7ac455822d1151 0xf409185cb02d2) (w 0xcdc2978bd30472 0x1b3c020803503c2 0x19400c8d370ede 0xe043ec403d8336)) (q (w 0x1dbc36781ba8083 0xf40bb801d1a6e 0x10741e48154803b 0x1b2434a808d0a72) (w 0x1546bd81eb17fa 0x209419b869717a6 0x78c0a288ed11f6 0x19d401e855502ee))))) (q (q (q (q (w 0x34dc36785790cb6 0x7600e82c30032 0x7401e82590069 0x1e4421d855280ab) (w 0x92413389390ef2 0xbac6c88ae10966 0x21bc436805505ce 0xf400e80350fee)) (q (w 0x7401e80350e5e 0xb9c2fa8c7680cb 0x19443c854100aa 0x74161803d006a) (w 0x5b427340198032 0x9cc428401d82e6 0x64423885d10a6 0x1cb416b85dc806b))) (q (q (w 0x4942ca81ab09f2 0xf640b809d02b6 0x11f45ad805d1191 0xd444f8817007a) (w 0x155a02ac64310c6 0x2164522856d0082 0x19b400c885d10c2 0x155a020c0550efe)) (q (w 0x23844fa892112ca 0x10410b805d11ca 0x1543bf866d013a 0xf61d6803c8083) (w 0xd202ac0410511 0x2a4c0284065857e 0xf43e180fd05f6 0xafc2c5414582b2)))) (q (q (q (w 0x248469b876f028a 0x85c02e88e511d2 0x106020805500ca 0x190c022889110a1) (w 0x214c430805b08a2 0x227c0e740558032 0x10404e805500cb 0x2f240a58850828b)) (q (w 0x1144d886e70102 0x215442e885310c2 0x5142a0862307f6 0x1042aa840b0032) (w 0x1b4c15f829c828b 0x1040a2885310c2 0x247c2e341558032 0x5540d6883302e7))) (q (q (w 0x1040a28289013a 0x51632180348083 0xc0c17f818b02c1 0x227c01e88631046) (w 0xf6020809d028a 0x1a5c03083f90551 0x29143bf866d064e 0x2174429885910b6)) (q (w 0x6442387f310aa 0xc6c3f84155807a 0x1ffc04e871b1042 0x55400485ff02ef) (w 0xd201ec041007a 0x10430e868114d6 0x214c5b98019007a 0xefa01ac01910ba)))))) (q (q (q (q (q (w 0x254c2ca415589c6 0x2404e83c70d5e 0x183428e80d48317 0x3b416d810702c2) (w 0xc8c0c882470142 0x15c02583df102e 0x20d4006895302aa 0x1d843b5818b083a)) (q (w 0xd400481770512 0xd6020803d013a 0x7f41dd82ff0579 0x27bc3958833048a) (w 0x5643da403d835a 0x2142025c7d50e7e 0x20206ac643045a 0x1554205829f0096))) (q (q (w 0x722025c8550fe6 0x18434b8c090a1a 0x12c428814b0f6a 0x3542a08d370d9e) (w 0x1fcc42a885d10a6 0x170c1428019108e 0x5ca025c0350082 0x240d68833007a)) (q (w 0x10401a809d0096 0x32240ec80b0807b 0x2bec3bb824904ae 0xcdc2d98503154a) (w 0xa2442d82bf10a2 0x211c42a885d10a6 0x91a020c03d0032 0x6b4144809d02e6)))) (q (q (q (w 0xd401e80410097 0x1e446658120806b 0x274032403d90ee 0x1c3c27588168083) (w 0x25f4022876f1796 0x16c43088910d96 0x140c00c8847066e 0x286c2d680d680cb)) (q (w 0x27401a850300ca 0x64423833700b6 0xa2442881f310a6 0x19601a80190c86) (w 0x211c01a81830511 0xa22040c0650032 0x156032808100aa 0x1a5c1028249036d))) (q (q (w 0x9400c884708f2 0x154458809d083e 0x18fc2504065806a 0x1f6440b838101b2) (w 0x1f540ac82a70f6a 0x20642884491316 0x2040a58bc90c59 0x114414288531362)) (q (w 0x60c468886100b6 0x19400c8035108e 0x2b4202ac0550a82 0x6443088530da6) (w 0xafc4288853062a 0x64423806500aa 0x300c1604055806a 0xb02032c4d505ea))))) (q (q (q (q (w 0x20626a82f513f6 0x18d431c84890581 0x10742d28b910502 0x10841bd82ff00ca) (w 0x20b206ac2630012 0x2ad40b0806b04ce 0x3a409282e50046 0x205c41185950186)) (q (w 0x227c258839b0582 0x254c07f87ff013a 0x21b2035c89f102e 0x19943f140d78c52) (w 0xef2074c8e9119a 0x4941e480e9003e 0x27401a8595083a 0xa1444f881712a6))) (q (q (w 0x41e02a88df01ae 0x6ac27c8c49048d 0x45404e80d7020e 0x15444f881711be) (w 0xde43628404820f 0x1ac411839b018a 0x41c07f84b1018e 0x237c04e80350032)) (q (w 0x15444f881712a6 0x1ae04e80350146 0x1cac0bb80d50bfd 0xd404e806b0012) (w 0x18140aa406b80aa 0x35601a85fd001e 0x108463281030fe1 0x28430882c0820f)))) (q (q (q (w 0x107440b83df09ba 0x5dc08380d512a6 0xd414482170ec2 0x15403587ff013a) (w 0xd40208054806b 0x1db404e85c68083 0x1042a08c2b1536 0x12c02a8035035a)) (q (w 0x217201ac055006a 0xd400c88471a9a 0x2140ad8b5a8083 0x56c3a3404b81f2) (w 0x2ea40a08709050a 0x174003800501f2 0x10401a864300ea 0x10403a805d0132))) (q (q (w 0xa7c0a74005806a 0x23ec48788db11d2 0x190c0b3800510f6 0x1601a865b0d5a) (w 0x1abc24c80c30d09 0x2a4267405581fa 0x3cc14a849880d7 0x78c4b08a268187)) (q (w 0x23844fa88e3161e 0x1443688e511d2 0x35601a877f0cda 0x352083c19510e9) (w 0x1fe2090c04100ba 0x794437887300d6 0x41c152820d12d6 0x2a8411987371142))))))) (q (q (q (q (q (q (w 0x1b40468093028e 0x196c35680050242 0x1e84665406b806a 0x4c436341218312) (w 0xcdc18e41259cae 0x41c06a812103c6 0xd432d8675000a 0x3e45d481150132)) (q (w 0x37f2035c06b0082 0x35624c811504ea 0x55a090c0fd0d5e 0x23407140d581aa) (w 0x2acc3b340e380da 0x3b409088e511c2 0x41c02e886d01aa 0x23a40208035000a))) (q (q (w 0x363206ac04100ba 0x38c550803d01da 0x1ab406a806d011a 0x1402081070cb6) (w 0x1d3c665403d806a 0x21dc4368e57087a 0x9d409286f881ab 0x1ab406a81e31bfa)) (q (w 0x3e408380190cb6 0xf407c8ba9022a 0x104002803500d6 0x564195878e800b) (w 0x14c201ec01902b6 0x204c282811d0426 0x1c7c345833517a2 0x1ae69b86cf12be)))) (q (q (q (w 0x1ae46bd815d0f69 0x211c01e87d5066a 0x34dc367801910c2 0x7c436403d806a) (w 0x1fb206ac03d10f6 0x236c1f780e380d6 0x7c00188fb104a 0xbe412583b6820f)) (q (w 0x2f5c5f885e915ea 0x164c2e6833717a6 0xa24090c80d11d2 0x34dc3b786cf006a) (w 0x3540028a6b020e 0x93c6c64125807a 0xf432181068263 0x3cc6c6414181aa))) (q (q (w 0x5043ce898f049e 0x494036808d0126 0x49601a803d0cb6 0x25aa0a0c0a30009) (w 0x323c036808d1c82 0x139438d87530e4a 0x1ab400f81071216 0x16dc058414b8cb6)) (q (w 0xf242ce8a27066e 0x238446e81e3083a 0x2bc4540865b11c6 0x50609281408163) (w 0x1eaa0a7cd01081d 0x53a0aacdc708d2 0x5040b9c06d011a 0x49401e80d50296))))) (q (q (q (q (w 0x312c06340d5806a 0x1b5a092c3c701fa 0x1c7c06a8a5f0c86 0xcdc178414192be) (w 0x45404c841f0062 0x35407c8ba90282 0x196c33a8d370d9e 0x1404c80a3007a)) (q (w 0xcc4318400581aa 0x196c67a8e570d5a 0xf2454c40a384a2 0x78c1d1894d0db6) (w 0x506499871681ab 0x1436986431705 0x64429801910c2 0x1a462c80cc8297))) (q (q (w 0x8f40b08ab50622 0x3140d48bf90222 0xec40e389030c32 0x114407e8ae91bea) (w 0x1a632180050746 0x11fc44880d10d79 0x1a406b8285066e 0x52c00286d30c86)) (q (w 0x56413487c2819b 0x33407483370c06 0x190c03480d7050a 0x1c4c09a40cd8296) (w 0x564053855f01a3 0xcdc05a877b01da 0x20944748bbf0892 0xa1406b80cd11b6)))) (q (q (q (w 0x1554205864300d2 0xa24002814b0b26 0x1b4046814680d3 0x6345578c8f0d5a) (w 0xb1c2c887cd0cb6 0x15044848671006a 0x1e42053c71b000a 0x2346c6824f0bb6)) (q (w 0x3cc09c8c8f00da 0x29c32d8a190dc2 0x19c403480350da6 0x29e38d803d000a) (w 0x1b404686ad02a9 0x1d4c3928c8f0cb6 0xd4272871b014e 0xf4002867100d2))) (q (q (w 0x29c03485fe814f 0x9c4046879c814f 0x1c6c521898f191e 0x1dec1cf87c2816b) (w 0x233432687e302b2 0x1b6405188e5016a 0x2034471865b03c6 0x29c43688e911ba)) (q (w 0x1a42aa80350032 0x28e01e80050ce2 0x36e424740a7857e 0x107c06c8ddc816b) (w 0x16a2066c0931896 0x192c0ad82e71ad6 0x35414280cd0dc2 0x2a045018a1900fa)))))) (q (q (q (q (q (w 0x189424787070d5a 0x2d44af865b15e2 0x1403480350da6 0x1605380a3007a) (w 0x21b446e869911c5 0x1a3432d403d8032 0x21ec47d8dc700fb 0xd400c803d000a)) (q (w 0x2712002c0a300d2 0x40c6fa89d90132 0x252c56b403d81fa 0x852034c60308aa) (w 0x18844c74099854a 0x1a5c55886068147 0x1072053c1e30dd2 0x24d435240b5892a))) (q (q (w 0x15f45708249092a 0x233c24140d5866e 0x21dc0d7886c81af 0x14c0a040e9806a) (w 0x2401a80e91a9a 0x1c5a074c005028a 0x323a081c18f038a 0x3634173806d1732)) (q (w 0x3f457441419cae 0x28e05187f8828b 0x11f40ad8d4d0f65 0x51e01a807519ea) (w 0x193434b821f0fd1 0x51c43b88d71b92 0x10400480a30e36 0x28e01a80e9000a)))) (q (q (q (w 0x94407981410cb5 0x14c020803501d3 0x6fc30c40418146 0xf601e81450a82) (w 0x16c40ad877d0fa9 0x924127878f0bbe 0x214c69b86970ede 0x10401a8019108e)) (q (w 0x12e425a83d88147 0x177c43e853e8283 0x2041ee85bf11f2 0x2db402a8685011a) (w 0xd4249846301fa 0x15600282890012 0x38dc56880430281 0x21bc43585190a06))) (q (q (w 0xa1432185930816 0x104051828900aa 0x2b546af88488087 0x202c12782e70f36) (w 0x2411686971a7a 0x190c1448933066e 0xd400280410146 0x37c436840438086)) (q (w 0x50614287f710d6 0x37320a2c9331015 0x3cc641815f0446 0xdd40a08315028a) (w 0x102c02185550afa 0x15432185930012 0x1402080a30512 0x1e740ad87e28087))))) (q (q (q (q (w 0x19d4389824f16ee 0x196c4af86970ede 0x10c43688cd1a6e 0x10e01a86430512) (w 0x243a480a70ff1 0x142ff80350e36 0x15602080a30086 0x93c3c8867f0f49)) (q (w 0x9d4036808d1b1a 0x3cc09c8499191e 0xd432d867500aa 0x1405185ff0012) (w 0x88c13640558086 0x5b4647808d15c2 0x37e42738b17155e 0x15042ff871b00aa))) (q (q (w 0x1040518009006a 0x49202ac043000a 0x2d3c3fc40a78012 0x15405384dd0012) (w 0x6400280410146 0xcdc06b8696814f 0x196c0538123045a 0xafc02180350032)) (q (w 0xd4061800500aa 0x15400280a30012 0x766fc801c814f 0x2400e80930169) (w 0x29c2be80a30086 0x1c8a05ac0050082 0x2d432585e50602 0x15415f8049014e)))) (q (q (q (w 0x10c00280a30082 0x640b980b080ab 0x10c01a805510da 0x21b447181e301aa) (w 0xd4020804300aa 0x3e434f4005800a 0x2e7201ac0070356 0x3762020c0050032)) (q (w 0x368c41e806102b6 0xff2021c005085e 0x1c7407e891501b6 0x5d407e869f035a) (w 0x7f42134055800a 0x9241738e3b0122 0x14c44e869717a6 0x3b44fc866680c3))) (q (q (w 0x63434f80a381b2 0x1b3c03089071282 0x21dc4808dbb1a6e 0x1541428005116a) (w 0x186020804300a6 0x1cec38b84d30a81 0x15403081ad0ce2 0x14020804300a6)) (q (w 0x238448a85b480c3 0x29e00c8853000a 0x73c173808b0349 0x1dfc33680a71072) (w 0x3f402a812d11d2 0x18aa053c01910a6 0x57454a87c305f6 0x23a421989210f3a)))))))) (q (q (q (q (q (q (q (w 0x2c419b892c8163 0x222c436801910a6 0x34dc3b186cf1156 0x1447280a7050a) (w 0xf5c71d40b180c2 0x92412e82e70f3a 0x4b4445869717a6 0x155c2ea8696816b)) (q (w 0x21b4470838d13ea 0x1dfc33680051156 0x30c2a0873a8187 0x34dc36780b1016a) (w 0x21b447280a7050a 0x1400c806110a6 0x14115886680c3 0x3632053c42f00c2))) (q (q (w 0x3f4036893d1542 0x258c59387ca8163 0x1b3c41e815b02ba 0x1443b890f1a6e) (w 0x36da06ac0a70187 0x10a43bc850f0496 0x24e41f889630fd2 0x67425982f50256)) (q (w 0x1b3c1088c09095e 0x34dc3e580310d5e 0x18441386850dba 0x1445a8877113a) (w 0x29c02980fd0d3e 0x1c4206bc04101aa 0x1abc036893d1542 0x496029887701b6)))) (q (q (q (w 0x2a8449e80470d5d 0x14a2023c0530492 0x2cac03d87130992 0x257408a89d3026a) (w 0x56c35789630fd2 0x8c023883d127a 0x6741e082b50f96 0xe8438b812511ae)) (q (w 0x1a7c0c680d70ce2 0x23cc40e806101fa 0x1445a805310ee 0x8e02080d5014e) (w 0x9e4289850f1b6d 0x70425284290496 0x12140ae87790b96 0x1e9c0ad89630fd2))) (q (q (w 0x190c4838dc90b92 0x21dc69b8719116a 0x8c002865b0d5a 0x2282020c0a700c2) (w 0x1fa40ad81590542 0x8c02088d700d6 0x20744798877116a 0x1d40028061014e)) (q (w 0x2440b8402380c2 0x1060e78889012e 0xa22023c0430185 0x34421540618046) (w 0x56c35787e9022a 0xf4419b883d0116 0x22d407e82bf11ae 0xc0c11889e2814f))))) (q (q (q (q (w 0x27e425a8bd30846 0x196c05787310db2 0xa146dd80a30f02 0x21dc4798901014e) (w 0x8c00c885d116a 0x1844838005008e 0x17ec44d40a38086 0x24441981f10a9a)) (q (w 0x3e407e87170756 0x18405181ad0082 0x14c44e8005008e 0x10600c804310ba) (w 0x1f42023c0051079 0x8c15f4061827a 0xf4438285008147 0x235c14489071b92))) (q (q (w 0x21dc01180470146 0x1040218005116a 0x1f8c35c87c28083 0x10cc3ce815b02ba) (w 0x21b4474865b0db2 0x238a021c0051156 0x196c15c86d9016a 0x187440688dd10da)) (q (w 0x6442980230086 0x1d2011c04111ca 0x152011c0230082 0x200a020c005122a) (w 0x97a021c80b1622 0x11e3cd8789066a 0x67438e80310d3d 0x1d600280fd01ee)))) (q (q (q (w 0x1b2c051c4db1815 0x29e34b8bf1066e 0x144338c5110e5 0x99c00085de815f) (w 0x2f4c12582f28003 0x10b465240b58d2e 0x17640d6872b0a82 0x60c42340c3906e)) (q (w 0x15f406180230032 0x17ac01140c38046 0x346011851b04ce 0x35600280190895) (w 0xbe412a85bd0ca9 0x18f428b860317e2 0x1f8c728879d06a6 0x1494436880d11d2))) (q (q (w 0x34dc36787190ede 0x11f401185cd000a 0x1040ac828501af 0x7c4c7412581aa) (w 0x4e60ba8700826b 0x1406b88c9050a 0x3b4092815908fa 0x180c13440d781aa)) (q (w 0x21b447487c3066e 0x23a45a487c2824b 0x1b3c38c8d8910da 0x190c69b813d800a) (w 0x35e068859301ae 0x67a09cc0050271 0x209445c890500e2 0x268425d84b90ce6)))))) (q (q (q (q (q (w 0x26ac09c82850b1a 0x257c38987810de6 0x1c6002877f0eaa 0x2acc35085db1371) (w 0x1c64011852502b2 0x10414280051a6e 0x13442ab413981aa 0x1b2c2638ba1088a)) (q (w 0x238c19b8bf1071a 0x22ac47488e113ea 0xa1409c886d101a 0x1dbc36780d50082) (w 0x1e043a087311a6e 0x1c44644139800a 0x4f4076815908fa 0x35406b8d370272))) (q (q (w 0x10a4053407181a2 0x29e69b86cf0ede 0x2154429884d10c2 0x1400c88470fe6) (w 0x2d610880b481a3 0x23ec41288b90f9e 0x1b740ab40d790f6 0x1f9c35c87c88273)) (q (w 0x1e5408a8a7310ea 0x3e40ad808508fa 0x35c69b86cf003e 0x1b3c4af871f02ba) (w 0x7a206bc0051a6e 0x17b41558c0b08e2 0x180c34b83370cae 0x78c2cf83cd0672)))) (q (q (q (w 0x23a447089f511c6 0x21b446e880d1156 0x1cc469b876f0ec6 0x1dfc3aa87810e82) (w 0x143504141800a 0x1e9431787e6828b 0x1e5c31787dc828f 0x204c4a583188297)) (q (w 0x52c2e48789066a 0x34dc367814703c6 0x1432d86750d5a 0x146fb8154828f) (w 0x51c095813882ab 0x7c00380f9028a 0x1ab40a080d702aa 0x1c406886430cb6))) (q (q (w 0x4e67188b8681af 0xa1409c87b91285 0x196c33a8d370ede 0x257c38f871300ea) (w 0x36bc471413981a2 0x22ac466812113ea 0x1dbc367802310da 0x143c087411a6e)) (q (w 0xa14232813c8243 0x1c7c69b80d100ea 0x48409c800512be 0x1ef426f879681a3) (w 0x4e63298c528243 0x1c603880d701a1 0x1f544238bc90899 0x574459815b035a))))) (q (q (q (q (w 0x34601180190116 0x17c406bc1110621 0x3f402a8839039a 0x190c2a0892f0e76) (w 0x1c400280d101aa 0x4741e140d18046 0x1f5426583350a0a 0x214c43088510f6a)) (q (w 0x56c45981ad108e 0x8c00c808b02ba 0x24bc2d185e28223 0x4c1f082830b02) (w 0x1b8407981cd1112 0x19c4011842d09a6 0x73406b411d835a 0x3f441c86ed095a))) (q (q (w 0x150449785690e76 0x44406a81ad023a 0x8c038800501a2 0x14053884c81a3) (w 0x1fcc42a885301a2 0x29e00c8861108e 0x35e14d8e111a79 0xa341b583eb09f5)) (q (w 0x18437085f108be 0x57400280fd01b6 0x24e406b8dd680c3 0x18455981250f2a) (w 0x19c40ad847d02ba 0x2902030c071014e 0x34f46e7844104ea 0x349423e82851236)))) (q (q (q (w 0x1407681590a4a 0x1dfc3aa8d370e32 0x28d412787a480e3 0x1a7c036818d1b1a) (w 0x35e35680fd0d5e 0x2acc21886330f0d 0x4ac1ab864301ae 0x1c6403881210f26)) (q (w 0x140a28d370cb6 0x15c43d5407181aa 0x344030807110f6 0x21b42b8879c80e3) (w 0x344030807101ab 0x1c60ae877480c3 0x203c3d787c500d5 0x1eb206bc4cb1056))) (q (q (w 0x2d143d787c100d6 0x8c0ae80d71b16 0x56c0388d370ec6 0x38c46d40db80c2) (w 0x36c071c8fb104a 0x36e030815b00e2 0x21b43f183351191 0x36e030815b01b6)) (q (w 0x36c088c1590279 0x11a08ec0611a6e 0x1b3c06b80ed0862 0x26ac0a2814b1a6e) (w 0x5140718047800a 0x29c03080d1023a 0x34406d80d501b6 0x1b7422e869e80c3))))))) (q (q (q (q (q (q (w 0x1e22053c0fd0d0a 0x1ab42e4879b0c9a 0x1403340d18cb6 0x19e00c88530032) (w 0x23ba06ac16d0d3d 0x302434b8bd30382 0x219c40088ad0bce 0x36e69b86cf000a)) (q (w 0x1e7c3d187270f49 0x36c23584310f22 0x3540968377097a 0x30c00280e702ae) (w 0x1d0439886cf006a 0x18469b87190f02 0x38e0028a4c81b7 0x9240c68697015d))) (q (q (w 0x125421382470ad6 0x13f4220813300ae 0x8c25e8939093a 0x257c38387810e62) (w 0x15e1d680d90122 0x9242ae818d0b5d 0x23844fa8697071a 0x38c02b886d1156)) (q (w 0x1e0439880db110a 0x190c0958041050a 0x19c0ac80c3000a 0x1060ad80610046) (w 0xa2c22d81650025 0x1407e805514da 0x19c01a872b0186 0x358a009c0610046)))) (q (q (q (w 0xddc25e89390272 0x1407380d5025a 0x19c01a815902b6 0x1840618041050a) (w 0x2c443e340578026 0x18a033c7bd0f82 0x2332031c95f0e0e 0x128c23a84bd1622)) (q (w 0xeb406c806700c6 0xa144af870700ae 0x140ac80410026 0x1ed2009c0610186) (w 0x1b3c38c8159016a 0x21543f988471a6e 0x64002884d10a6 0x320c3d440418026))) (q (q (w 0x1a1434f857d0352 0x141ab802301fa 0x1ba425e866680af 0x1e5a057c8030f62) (w 0x34dc367886704e2 0x129c30a40b5800a 0xa140ad80b50862 0x1dc321814e81ab)) (q (w 0x2c440ad84a7119a 0x35445588e10cce 0x1a144af80d90e0e 0x15c142800506ae) (w 0x166c2d0854081ab 0x56402b80d502b6 0x1402080610046 0x1e0c3cd40578026))))) (q (q (q (q (w 0x4c206ac7a3094e 0x2d403bc0d500ee 0x4ac03a865b050a 0x56c36e815702b2) (w 0xd5c02b867101f2 0x4e00280130082 0x1c54010838507e9 0x15642f685570b3e)) (q (w 0x4643218a4510b6 0x76432686b310a2 0x18e4300856b1102 0x1cc43a087550c6e) (w 0x92417386cf0ede 0x34f469b87810efe 0x30c19a88590ef2 0x2154426805b0faa))) (q (q (w 0x1400c88470fe6 0x1419d88668043 0x1f942d587e68083 0x21a419d84b302e2) (w 0x190c55785871a4a 0xb8c0ae8035000a 0x1cc418180ed0fd6 0x4c010867b0f02)) (q (w 0x11f432b405780c2 0x12cc58286011406 0x34dc3b780571356 0x4c010815d000a) (w 0xccc434405780c2 0x21b43f1898f066a 0x1fac13a8057025a 0x4c010803501da)))) (q (q (q (w 0x314337405780c2 0x1407e805514da 0xb9c0204055806a 0x10600287dd096e) (w 0x1423d80010a35 0x15402082850046 0x15c03080130042 0x7f44fa855c8003)) (q (w 0xb9c41d8427031a 0x1de469e87310492 0xcd41c687810122 0x1f8c4708285131e) (w 0x154096886d1156 0x4c0108035000a 0x30c000805700c2 0xb9c19d400180c2))) (q (q (w 0x4c3ea83351a7a 0x214c00c8061108e 0x1ac45440218032 0x219c45588010fba) (w 0xacc4244035800a 0x8c5f38637107e 0x12cc49c861a8083 0x34f417380350082)) (q (w 0x11f403a858d050a 0x1dfc3aa86431406 0x8407b80a680ab 0x36a202bc0050002) (w 0x1f7202dc8e113ea 0x2382035c8ab15e6 0x199c3e3839105e6 0xb7c06c80ed04ea)))))) (q (q (q (q (q (w 0xe2053c2e705c6 0x16a01cc7e5071a 0x29c0c6803915e6 0x104259806b08d6) (w 0x34f4126824b05ce 0x15c142847d0ef2 0x1e043988d370e32 0x154002877f0eaa)) (q (w 0x18400980010042 0x12cc06c806280af 0x16e002804105c6 0xcd417082750e19) (w 0x804031803901b2 0x10402d84b3031a 0x1aec002865b0cea 0x1d42c68285006a))) (q (q (w 0x1dfc3aa805500ae 0x8403080010026 0x11f41518ae08003 0x18400980010046) (w 0x140c19b82dc8003 0x211c00082bf10a2 0x6443088530032 0x8600082be8027)) (q (w 0x840ad8d370221 0x1ab40238154806b 0x41c03840398cb6 0x2d6c4ba40418096) (w 0x12bc220819f003e 0x1044d584b3095a 0x3f44af8713000a 0xcd41078dce808f)))) (q (q (q (w 0x21b43f18e510aa2 0x1b3c0108035008e 0x442023c0131a6e 0x8436b81070096) (w 0x11c0098d370e32 0x12c02085248097 0x4c69b87190042 0x1060238285000a)) (q (w 0xb9c58084bf0f85 0x39442a883350d72 0x23a443680350fc6 0x4c69b86cf0082) (w 0x404740418042 0xd400980230082 0x11e00082888083 0x24e4038815d01ad))) (q (q (w 0x11c24380391852 0x280c002865b0cea 0x1040108013006a 0x214c423822d0027) (w 0xd600c802110a2 0x131425e84230341 0x2b7438984ed0992 0xf443db850315a2)) (q (w 0x21ac0ac887512be 0x14437886d10ce 0xe600080210512 0xefc32588851c75) (w 0x1a5c5e9824905ce 0x414480210092 0x34dc3678023006a 0xe601c80358026))))) (q (q (q (q (w 0x106002869b10cd 0x1dbc19b852f00f9 0x10409181e31a6e 0x4c01082890032) (w 0x148a01cc0390002 0x21ac1008d3d024e 0x11f4010801310da 0xd601a80418072)) (q (w 0x11f4091852f0d31 0xd469b876f0082 0x414480190072 0x391a000c0210026) (w 0x2c011851b0862 0x222c002887f023e 0x3b405740138002 0x22bc142800501b2))) (q (q (w 0x212c0058011002a 0xafa010c0010032 0x5400580210d0a 0x442580131116) (w 0x56454440358032 0x14469b8e2b0e32 0x2c64452856b0976 0x22bc14280351bf2)) (q (w 0xdb400583670046 0x6442580150022 0xd6000888b000a 0xa2413a81df1131) (w 0x8400986850932 0x54005888b10ca 0x4e00c80011096 0x336c44380690511)))) (q (q (q (w 0x15ac01a805105f6 0x141b683671632 0x37e4452888b0976 0x22bc14280230026) (w 0x212c00880150016 0x342010c0190002 0x22640f1815902ba 0x12ec0288e2b0042)) (q (w 0x1bac58c88a50ad6 0x22bc14280131bf2 0xd9c011888b006a 0x441b0836d0016) (w 0x219400c884b002a 0x6002800110fe 0x191c00040058626 0x6614780008027))) (q (q (w 0x2010c3470001 0xca400040238c8a 0xe609f8000806b 0x2020c13b0001) (w 0x4a40004047864a 0x12e09b80008093 0x2028c32d0001 0x7bc00040558cc2)) (q (w 0x16e0fc800080af 0x2030c2910001 0x7d400040638642 0x1c61a4800080d3) (w 0x203ac9c70001 0x308c000407d8c82 0x29e002878c811f 0x2057c6a90001))))))))) (q (q (q (q (q (q (q (q (w 0x28f400040b58d4e 0x31614c80008187 0x2068c8050001 0x210c00040d7905e) (w 0x38e42b800081b7 0x2073ce1f0001 0x27fc00040f790e2 0x44640f8000820f)) (q (w 0x208cc9190001 0x2b94000411d9782 0x1360268000823f 0x2090cb210001) (w 0x9ac000405f80be 0x4960d880008247 0x2019c0330001 0x25400041278526))) (q (q (w 0x4a645f8000812b 0x2002c00503d9 0x1024000412b84c2 0x2de05b8000825b) (w 0x2098ce050001 0x524000410d821a 0x619e80008267 0x23cc47280830fd1)) (q (w 0x13c43ea4137903a 0x10bc035413990c2 0x4ee22b803280d7 0x4f618081a30241) (w 0x213209ac1350e49 0x4fe42c8851017a 0x2bda0a0c8810bc1 0x2cf20a2c54b0a92)))) (q (q (q (w 0x15dc29a83410ae6 0x202446788d311aa 0x1b6442888a911b6 0x1cc469b87190cb6) (w 0x7c04a41478f02 0xe040fd40958276 0x11c20f8c6502de 0x16c1c389051216)) (q (w 0x4ec04a801f0006 0x11e0ff8b4e803f 0x8fc1b782ff0241 0x4a204ac13d00ae) (w 0x38da086c057021a 0x2bc40b413d8a0a 0x1f646328031005e 0x4c011809d0246))) (q (q (w 0x130c4854149825a 0x52c1e88adc8297 0x17340a3814b8892 0x1c6402287570ea2) (w 0x1dfc3aa858d1a6e 0xb2a0a7c12d0046 0x22ac1c683e90892 0x214c47088cd11c6)) (q (w 0x1dfc4d48755029e 0x4c01180450292 0x2a0a0a7c055025a 0x2acc49c41558a0a) (w 0x154011801e82bf 0x3b455982ac803f 0x22f4053881701b2 0x4ec02a801f119a))))) (q (q (q (q (w 0x25c0ab401f825a 0x596001813b81f2 0x22ec45381550fbd 0x4f43ee4155918a) (w 0x994092413d9152 0x21c123824502c2 0x4f4217804d024e 0x3444af871302aa)) (q (w 0x3e404b81ab00fa 0x124020804b026a 0x7c0968165022a 0x155c30f8bd8809b) (w 0x14d439884490f06 0x2334471878100aa 0x1f645e88e1071a 0x13447488ab0046))) (q (q (w 0x53c0968013003e 0x1f640178c64803f 0x27409188170046 0x12f4187404d825a) (w 0xdbc01b80ca810f 0xde094823b060e 0xdc0a0824913cd 0x20f461d812b07ee)) (q (w 0xddc0ac8d250966 0x21c00f81570116 0x4b40228013009a 0x10e02186e8806f) (w 0x39409487d30122 0x21c01b80d900ce 0x4b44af8707008a 0xde02a8013009a)))) (q (q (q (w 0x154048c08700cd 0x25c39a815701b2 0x1344af80370e0e 0xde009812d008a) (w 0x1f64018809d015d 0xdc020804b0b2a 0x1d46788e4c809b 0x12c0208049022a)) (q (w 0x3640758090815f 0x10c406987c08197 0x21c5018e3701a3 0x4540098045027a) (w 0x4b402680370092 0x1114233403780aa 0x38406e80df0772 0x127c40d86f50e26))) (q (q (w 0x1e0c471895f13ea 0x237442980230892 0x22ac1c688cd101a 0xdc0a4805511c2) (w 0x11400f861d0026 0x14ac0ab4037825a 0x38ea026c05b012a 0xcbc460805b820e)) (q (w 0x256026813100a2 0x17c124876900a1 0x252069c0f701ae 0xdc02680d30276) (w 0x2bc4c0404d803e 0x1c4c1248427012e 0x104096895f171a 0x43402a82e70096)))))) (q (q (q (q (q (w 0x134020804b00b6 0x7e00f80370026 0x1ef201bc13f10b5 0x43a026cd5b1a4e) (w 0x16e71b8e3907a2 0x2563f08de107a5 0x257c389804d00b6 0x41204bc65b0db2)) (q (w 0x10e06c80f90086 0x86038802107b5 0x26c4429851512f9 0x1ea2057c8610faa) (w 0x30a069c01f023e 0x30e04e8817043a 0x5ea06bc4971191 0x10400f80570dee))) (q (q (w 0x22c06d40dd8096 0x374061883c8117 0x2dc045818500ae 0x22e02a801f025a) (w 0xcbc0388969015d 0x11544b6885080e3 0x180c038805104ea 0x4c022865b0d7e)) (q (w 0x9040c683b3070e 0x4b405b80570c0a 0x2dc0c280dd01a6 0x154045812d003e) (w 0x2742a08d1a80e3 0x2dc02b88330046 0x7c03881ad025a 0x26447f401f80aa)))) (q (q (q (w 0x70c0ee823680af 0x8ca038c4170822 0x13da045c7811326 0x33d412d82510bae) (w 0x1ab469b874b0d9e 0xb2411a409d8cb6 0x15d42a98b86815f 0x33d449d84390132)) (q (w 0x257c38f825112b6 0x34dc3a5865b0db2 0x4bc5c340b78b66 0x218402288531362) (w 0x6a409040c39966 0x1d2c04c40d38602 0x36e69b8e5719ea 0xad40788561095d))) (q (q (w 0x14bc05140dd89ae 0x3274313834d15ea 0x34dc3b787630852 0x180c32d86d917e2) (w 0x1de46c18b8c8147 0x257c38f83410146 0x152449d88f28147 0x1a8c12940df8a8e)) (q (w 0x19440028c791272 0x231405d801b0b72 0x94415280990686 0x1ab430e8e5719ea) (w 0x34dc3a580df0cb6 0xb540284005803e 0x6d40c089508037 0x236a04cc1211052))))) (q (q (q (q (w 0x38d205dc8e91cb2 0xa078c16902d6 0x23a42cc88db0982 0xe0c5b440f79196) (w 0x482083c38f0902 0xea40ce410d8606 0x47e077871c821f 0x48e0ae807f136d)) (q (w 0x49600f809f132d 0x3640658bff00cd 0x1c82033c95f0e0e 0x33a2093c7171bfe) (w 0x356c4f68415085e 0x14c0ab8cfb00da 0xfb41c0812701ea 0x1bd42a0801f0026))) (q (q (w 0x4a632d86d912be 0x2e7402682ed15d9 0xb9c31c856b091a 0x5741f68d97148e) (w 0x1d2c094807f02ae 0x7c32d8d370db2 0x8c2a0820b02b6 0x76c0d9404d808a)) (q (w 0x8c2a0801f0756 0x15a2026c04d0926 0x134042802d005e 0xb641e80230a82) (w 0x55c6ad806d06d1 0x14c07a825119ea 0x1ba017c65b0d5a 0x2c2c2598a0500d6)))) (q (q (q (w 0xb9c017826f179e 0x257c38f815b1b2e 0x1ce2017c65b0db2 0x238a026c71f06fa) (w 0x22ac429806b8a5a 0x33d472b8057009a 0x36f4029815d04a2 0x4c01780450246)) (q (w 0x34dc3a5895f0c3a 0x8c32d86ad02ce 0x19a017c01f005a 0x1140ad8d970026) (w 0xbc042815d0416 0xb400f865b0db2 0x6041e28636805f 0x34026c0c5128e))) (q (q (w 0xcbc1738051024a 0x61c450873703b2 0x7c0178aa1005a 0xb9c026805080cf) (w 0x228439b81d9065e 0x2a840338007030e 0xb600f802d005e 0x33d46ad842f092d)) (q (w 0x454024802f826e 0xb600f802d009b 0x3634058825100a5 0x19e357806d01fa) (w 0x40c00f406f8cb6 0x57400284f28163 0x257c38f82c302b6 0x8c009883d0076))))))) (q (q (q (q (q (q (w 0x1ab40b385550162 0x7c016806f0cb6 0xb841738d96800b 0x2c603080f306ae) (w 0x2140ab8aa10935 0x2c4002810381f2 0xb400f865b0db2 0x1b7c0c0883e800b)) (q (w 0x55c173805f0242 0x20f40ad807f1b2e 0x196c36c80b11b7a 0x40c00f802d000a) (w 0x16016801f0cb6 0x20f2016c0dd0219 0x13400240b1810a 0x24c2014005803e))) (q (q (w 0x2dc66e404d93b2 0x5e40bd81630046 0x1b9438b898f02fa 0x112450a40b7803e) (w 0x1b641c08227093e 0x196c550815907da 0x48c06c81990a82 0x2dc3b980230e36)) (q (w 0x155400f804d008a 0x2fe42a0404d800a 0x7c3fe83a308b2 0x8c06d89ec816f) (w 0x9443bc855502b6 0x378442840dd80a6 0x1b8a081c045069e 0x8d442f820d037a)))) (q (q (q (w 0x2d403681590116 0x11402984350206 0x1ab40b3895f0e3e 0x238a081c2a50cb6) (w 0x8c009810301b6 0x1de45c680df01ba 0x1ab43a5816704a2 0x14c05b865b1a6e)) (q (w 0x155430e801f009a 0x4cc2b4404d800a 0x1402683a7154e 0x1f2c6ff87ac809b) (w 0x79a05bcd9705da 0x2dc17e40db8182 0x14205bc15b02ba 0x149a06ec20702e2))) (q (q (w 0x31602880c5128e 0xb9c06281d901b5 0x2a844508737065e 0x1b640098679016e) (w 0x134002801f0cb6 0x56c0918126816f 0x2fbc403875c818b 0x5640e989ed0a6a)) (q (w 0x1dcc01181990216 0x1cdc19782e701ba 0x196c36c80c51142 0x14205801f016e) (w 0x40445b40b7809a 0x1b4046865b0d5a 0x31602980f502ae 0x27b420e85350b89))))) (q (q (q (q (w 0x14c67a815b011a 0x25041c9809c81b7 0x40c0a8885311c6 0x8c009805701b6) (w 0x94472b80df054a 0x1d2c540816719ea 0x196c69b8af10d5a 0x187400f80c5008a)) (q (w 0x14c054804d000a 0x9c5d4404d816e 0x136002804d004f 0x24e42238a8d0999) (w 0x357412884391c6e 0x4643728cf115b2 0x454053808f00ea 0xe402580490082))) (q (q (w 0x23e07d851080af 0x38dc67a83450fc1 0x23c0228a03026e 0xe40248115000a) (w 0x7c30e804d00ae 0x38c011803c809b 0x7c07e8773115e 0x764028403d8012)) (q (w 0x1dcc0c682db0d8e 0xcbc17380dd0242 0x7c67a8e5701d2 0x196c35680090816) (w 0x396407689f880af 0x239438b88d70ee6 0x257c38f805700a6 0x140048013007a)))) (q (q (q (w 0x38dc4c0403d809a 0x1d467888af00af 0x10401c80490096 0x134004803d022a) (w 0x5744934005800a 0x2a8412581a70013 0x114c4878429171a 0xd7c2aa838911ca)) (q (w 0x59c69b8763015a 0x7c002865b0d5a 0x57404f80b4807b 0x395c121404d801a) (w 0x3bc2a08bc90ffa 0x23e3b9802301b2 0x4cc11a84e10181 0x9440ab806d011a))) (q (q (w 0x23c06e805301ea 0x196c1ae86ad065e 0xf42058005003e 0x36046568d68811f) (w 0x2dac22989bb1af2 0x2a840ac8b8d17de 0x1143b981230332 0x40a04ec95f0e3e)) (q (w 0x395c21f89bb02ba 0x27406e805304a2 0xd743a5832f01be 0x7c04780131a6e) (w 0x9c01e840b000a 0x57433e403d807a 0x94472b843f1376 0x1cdc0048938811f)))))) (q (q (q (q (q (w 0x23c472845312ba 0x7c01e80390092 0xfc4534009800a 0x155421788b91152) (w 0x34dc3a580df00ba 0xbec219817e807b 0x395c01e88ab11d2 0x24002801f00de)) (q (w 0x2ac083403d8026 0x1dc427f840d09de 0x386c34484490e8a 0x1c4c38f806f118e) (w 0x235c4af803b0e0e 0x23cc40e88e50e2e 0x4c01e8053116a 0xee0048005003e))) (q (q (w 0xcbc20580e901b9 0x22ea01ec01f19ea 0x324c49c80cd0a06 0x1dcc06c80ed1566) (w 0x196c3838067007a 0x4c002801f12be 0xfa01ec0090076 0x235c463805d0aaa)) (q (w 0x19c47988e5121e 0x102c009865b007a 0x24002801f0076 0x3e45d480b08077) (w 0x7a01dc0090076 0xec0248115005e 0xbc07f8032805f 0x10401c804b0dc2)))) (q (q (q (w 0x1600280090076 0x1f1a004c879003d 0x23ac40a88d306b2 0x33844e887bc805f) (w 0xbb405e87c88077 0xbc0cb82d11bc2 0x196c35f80370076 0x142017caf11502)) (q (w 0x9bc35b8309055e 0x12cc58585c10286 0x35f201bc4d51272 0xdc6b18a0102b6) (w 0xbe011802f03b2 0x214c3e1815113a1 0x3bc32d86bf005e 0x1504004871d01b2))) (q (q (w 0x4c002801f0046 0x8c2968cdc805f 0x5ec40187f50dd2 0x7c00e817d02f2) (w 0x279c3f78658803b 0x1dbc5018c3b068a 0x5641bb40379a6e 0x114043803b806e)) (q (w 0x48c01185410b36 0x27d404d88e2807b 0x166c01e88ab119a 0x7401181230a82) (w 0x7c009802f008a 0x24e42cb401d800a 0x1784324856b0966 0x116c01184d51406))))) (q (q (q (q (w 0x56c57086c308be 0x3d40ab809f014a 0xf2c274402f801a 0x10a43c184490a06) (w 0x1ef43e387c101c2 0x21c04887af0f6a 0xf64af87130e0e 0x22ac429806b11c1)) (q (w 0x8c2a08009007a 0x4c3bf87550b1a 0x2a4026802f008a 0x76002801f003a) (w 0x280c49c83d3101d 0x1c7c5e48d8902b6 0xbe32d86d912be 0xbc0ac815d006d))) (q (q (w 0xf600e8013003e 0x1fc11781f702ad 0x2f1c674879d082a 0x214c4c788e316a6) (w 0xf445588e91376 0x1bd400f83ed0702 0x196c35f86d912be 0x8c2a0801d0026)) (q (w 0x4c08f802e80a7 0x125a029c053003a 0x2f1c2bb879d02b6 0x7c02988e910a6) (w 0x14e00e865b0db2 0x1d5a02ec1b90755 0x257c38f81470296 0x263c091821a80cf)))) (q (q (q (w 0x163402e80671376 0x8c2a08053008a 0x7c009877f0eaa 0x14e00e80050b9a) (w 0xbe0268013005d 0x56c01784971a79 0x3407a8157013e 0x1f0a017c04d1792)) (q (w 0xf447488530112 0x14c026802f008a 0x67200ec01f003a 0xbe00380fb12ea) (w 0xf60228ab30561 0x11401e815d08c9 0xbe009802e80a7 0x21c06580850075))) (q (q (w 0x14004895f0e0e 0xbc02280130a82 0xee00e801f0046 0xbc01d81d100a5) (w 0x55a01dc01d0026 0xaec4f9803d01d6 0xbc022852d11c2 0x8c2a088e30026)) (q (w 0x7401d88ab10a6 0x57a00ec005003e 0xbe0ad815d1406 0x23a201dc4651b11) (w 0x254201ec8ab00fa 0x58464180210036 0xb4273857d009e 0x1c74063893d01a6)))))))) (q (q (q (q (w 0x6e07e86af0586 0x38842be8bf307cd 0x38c1458081013e 0x7c00d800d00c2) (w 0x6e35780fd000a 0x1e7c3d580a30f2d 0x1ab46c6865f049e 0x33a466c40218cb6)) (q (w 0x8445588e3119a 0x1c7449e83810aaa 0x8603680fd033a 0x80c1ed8c5900a1) (w 0x4740738ab5125e 0x34030804d01c6 0x3f4357801b0042 0x4c2a085cd003e))) (q (q (w 0x36002801d0046 0x1a402882210449 0x3cc02f8043001e 0x1e6200dc95f0e0e) (w 0x1fc4b780771ad6 0xc0c0ab82750262 0x1dfc3aa801b0932 0xb9c17f83010cb6)) (q (w 0x150400f82bb0132 0x1400e80230026 0xbc6c4401b801a 0x3640768ab31926) (w 0x864af871f0e0e 0x34046c48159006d 0xb61d5818d046a 0xc07b807d1155)))) (q (q (q (w 0x1c7c2a0802c8007 0xc32d86ad12be 0x280c0af80d68007 0x1b4001815b02ba) (w 0x3400d802102ae 0x740118013003e 0x1e5c06a87988007 0x4341738b8d049e)) (q (w 0x362a082bb0242 0x22ec4618a0307e5 0xec4d08159114e 0x197c4af871f1b12) (w 0x1d542c6865b0d5a 0x344f9803d0efe 0x1b40158029033a 0x1c07c808502ae))) (q (q (w 0x8c2a080130006 0xe002801f003a 0x3c03282b70921 0x1e146af8c0d108a) (w 0x1c6c02c851f0582 0x86425480f50192 0x33c0ab83810736 0x1ff40ad808d02ba)) (w 0x3c01f0a82 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6567734475372695437326),(1,113262718042227),(2,16107716723),(3,40047739989244631124141407017775448179),(4,9187564043226314195126),(9,219),(11,657604719695413264),(12,12148170899),(15,1589294),(17,235),(18,1941675),(19,13892796551),(23,1117012568717795425),(25,117661637206151),(26,1466523),(28,1794203),(31,299616249887962151446268010574),(32,1269899),(34,14362787926),(35,72846414743953479778287755),(36,1286299),(37,1269907),(40,103366039781530),(42,114),(43,529882467698463601543699193882),(45,856725235101832721025060167706),(49,1548467),(56,1338197176192772320601281808523540557876969486),(57,1841990940500246534),(58,10402971738),(65,450413291332935706),(69,26391433527310),(74,11806898077664988053559),(75,4746623651377055083918283814395930),(80,14161666199),(83,10402971744),(87,11142081144891507925006),(89,282280555386464868729455443995),(93,1585403422906974296),(95,118761685672083),(97,7627057595721981829406613603926070),(99,968354193495605302),(100,4746653354684074017435684610555951),(103,13893157009),(104,981838051121160216),(107,1117012564825235552),(110,58639838920715845990662222),(120,203417772253219),(130,100615448510550),(132,463918595677175822),(135,69823509831517365259526259),(136,10402971676),(141,94018043199622),(152,873798945037435014),(156,106394622530888827910414390),(158,539804122564038071545196298266),(162,827484),(166,66498484158208914511577236),(168,1035927976296177703),(170,7018293144696216827942531100229658),(177,80273610948643),(201,1042420474522404676952757035030),(206,8043748798918967836787),(220,1085467576962695215),(233,126454307012669),(234,916150590515426508145647042576),(235,128102769434758),(255,1085496166949920910),(268,126458401448087),(276,127006680727599),(310,797231703320035375),(390,98968060395688),(421,66526963793945),(447,75264266383184937822576844),(460,3579078221298399395855),(462,1121523315976560841),(471,1035945575932575944),(505,2332742054721878788405404268511246),(511,4746653366473757432138642799214726),(543,136351656902704),(560,11807033228536776048688),(565,1612415116274950179),(586,132506856521931),(591,47834259308566),(592,1540278906820018198),(615,255045873156951779398740230154),(627,1121528813870399654),(630,1558296054712582170),(643,62265066808017147323080719),(653,132502560841774),(658,106394622638975222121504855),(664,193520556802136),(672,15705333875),(679,15052993577442152669209),(681,30226724577590380878692386),(710,1666451723256750181),(723,579425458335449234233570484240),(724,981863890114289680),(779,7018293144695921571928420030791706),(797,1360112928539418638),(813,432),(814,616566985868110800645122334872),(815,166029410197518),(822,3449191),(825,1117012560395837527),(846,1396214294534086694),(854,3547439),(856,206724829847640),(863,3547447),(876,3547457),(882,80273610948709),(894,8634058124470977789978),(895,856720401243228678676013572122),(897,856725237389638826925878861850),(899,3514711),(905,3514715),(907,1080944184179867760),(911,3514721),(938,3449203),(948,1548336),(953,113809789468811),(956,491568),(959,420),(1022,69823804979453883109654575),(1029,981864992377716826),(1037,481935743771099215),(1056,13086875665),(1097,1053939631060500527),(1167,13892935819),(1180,6510313560),(1187,1103481976277581939),(1192,1121523862913581171),(1199,428),(1223,80273610948704),(1224,8043438020307035308110),(1226,657604169670852686),(1231,118761685926023),(1245,136351656443961),(1262,1035945575462789254),(1270,128653330300989),(1280,119857237205085),(1281,14631010397),(1287,113811735658631),(1295,8486484158686758821927),(1321,13892673607),(1327,14430101639),(1369,136353804386393),(1384,6510305368),(1387,66528171720760),(1388,50583642456090),(1397,1053962173465329862),(1426,74961333870937287085834423),(1446,1121528812863561843),(1463,129752036155439),(1464,8486466158039527440518),(1478,458800),(1508,136351656902713),(1525,14563418203),(1531,208928684867637),(1581,203417369329699),(1609,103371201321300480420937750),(1638,175929980952593),(1645,100615448510488),(1656,8043483057952845250653),(1659,9150620988537844391975),(1670,8486322008206566809616),(1691,413),(1717,3758481425),(1725,11807033199946923212847),(1761,108203104088588605979025455),(1788,136905372786883),(1819,517964540790104090),(1827,107212048482320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x18dc4a3891f00a1 0x35ac3bc82e7065e 0x86406485a7049e 0x7c2a087fd0702) (w 0x2b444ca400d81ea 0x12ac259841f1322 0x1c009840b001a 0x28407a8023000a)) (q (w 0x16a41a5400d8006 0x35ac3d5879d0f0e 0x4c077800d1792 0x8c002801f000e) (w 0xe040ce400d8006 0x2fac05f400f8192 0xcbc0ec8a1f00a2 0x1ab43bc808b046a))) (q (q (w 0xed4038401b8cb6 0x169c5fb8ad11b86 0x1e3c3cd87a30b52 0x6c127879f0f4a) (w 0x19b469b876f0db2 0x196c356865f0efe 0x1e740a8863a803b 0x1ab430e800f003a)) (q (w 0x1dcc2a087fd0cb6 0x200ec15700da 0xd343c78d0d0d3a 0x8632d86bf049e) (w 0x845c6801b1375 0x1b400e800f1af6 0x4c006877302ae 0x1ff432d86d9000e)))) (q (q (q (w 0x1400185cd003e 0x2142003c0230a82 0x127c0098449012a 0x56c067838102ba) (w 0x364022865b0db2 0x54c0ff8b70801b 0x9b41108050801f 0x10042c485df1126)) (q (w 0x277457583af092a 0xdcc1bf8b4c8037 0x1504004800e803b 0xc0118005000e) (w 0x37452984a08053 0x35ec339832f0892 0x173400f80c30326 0x196c36c871f0816))) (q (q (w 0x140068d370ec6 0x257c38380290efe 0x36402280030026 0x1554007400d800e) (w 0x8c0028007001a 0x2b5c05d400d8006 0x340728ab31792 0x257c38f80130052)) (q (w 0x93c3b4400d800e 0x3e00f801701ba 0x2bac03180b90299 0x27741d783ff0036) (w 0x2400f8161003a 0x6a00bc0050a82 0x794267401b803a 0x82415289ed03a6))))) (q (q (q (q (w 0x2e343bc808b046a 0x10042c48b6f061a 0xebc00c8aeb092a 0x56400e801b13ba) (w 0x1400f8009002e 0x1b432d86ad0a82 0x1dfc3aa80130b1a 0x55c046800f0152)) (q (w 0x8c003800d0ee6 0x177a00bc0030816 0x64a00dc0251126 0x44c09c84b3015e) (w 0x35ac21f89bb02b2 0x2e40ea830b049e 0x6c02882750032 0x6e42b2858103ae))) (q (q (w 0x1c7c2a08d7b065e 0x196c35686d912be 0x1b43b9877f0eaa 0xfa00cc157011a) (w 0x79450f8cf7099e 0x8d44dd82a5041a 0x842308b8d0116 0x2a400b80191af6)) (q (w 0x234009858d001e 0x343b9815700da 0x1dfc36c86ad0eaa 0x7c00380450cb6) (w 0x8c001840b000a 0x2b42003c003004e 0x336c4c7880b097a 0x2542006c0f3020a)))) (q (q (q (w 0xe742be82d90cba 0x154c3bc400f89ce 0x16a421d824f199a 0x1ac4017893901e2) (w 0x1d8c3aa8c930176 0x1dfc383871f0db2 0x2acc4af865b1a6e 0x5c0078046802f)) (q (w 0x3f4076800d0126 0x1504002801f01b2 0x1c00180230026 0x6341738000801b) (w 0x4c403682e505c2 0x7c006877302ae 0x1c5078003000e 0x58c04140018006))) (q (q (w 0x45408880a70dca 0x43a001c04b0082 0x1f82003c04b0072 0x2334404800d8106) (w 0x1a007ca031c6e 0x574292400781f6 0x11430b809701ae 0x257c389871f000e)) (q (w 0xe402481150012 0x150400280010006 0x2b6400640058046 0x5143bf875518b6) (w 0x1c220899e800f 0x280c37e89390966 0x45401c80490006 0x11ac02d800c800f)))))) (q (q (q (q (w 0x1142c68703027a 0x1c4c3368755000e 0x8c002895f0efe 0x401c8049022a) (w 0xc401a82e4800b 0x1040638039033a 0x407e804b0586 0x12f40684005800a)) (q (w 0x14c40aa8e37027a 0x257c38f87130dfa 0x238c37f88bc800f 0x257c38980071402) (w 0x12408a8023000a 0x2002c0010072 0xe0028a5f0006 0x1dfc3aa858d001d))) (q (q (w 0xe40248115008a 0x15a003c0030002 0x1c019807519e2 0x12402580050006) (w 0x408a80410072 0xe005800180aa 0x2002c36d0001 0xd84000400786ca)) (q (w 0x2e1b880008013 0x2006c0110001 0xd8c000400f802a 0x563fd80008023) (w 0x46a00bc88f0001 0x660068003001e 0x21fc38b842f1115 0x340008003001e)))) (q (q (q (w 0x37e459282288037 0x2c00280090002 0x2cc49c4005800e 0x33c41f9881b09da) (w 0x220c002815b112a 0x391c21184290e26 0x221c1e8895f0862 0x6c01188990026)) (q (w 0x5400b888b10fe 0x40078003001a 0x4c5688886800b 0x2294000888b0976) (w 0x1408488951bf2 0x21fc009888707a2 0x400d80231132 0xe6408b8072800b))) (q (q (w 0x56c3dd87db0a9e 0x4c443887f02ba 0x400b80151116 0x14283807900f6) (w 0x3c001800d10fe 0x210472340058002 0x21fc00d80050a36 0x106400180190002)) (w 0x90022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h62 h79 h80 h95 h96 h111 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3993,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1071,(R u98 Z1937 98),Z2965⟩,⟨⟨Z329,Z4081,Z329,Z329⟩,Z1254,(R u98 Z2148 98),Z3439⟩,⟨⟨Z562,Z4154,Z562,Z562⟩,Z1429,Z2331,Z3716⟩,⟨(R u82 Z907 82),Z1746,Z2680,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),Z3087⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,(R u18 Z1293 18),(R Z2196 u59 59),Z3524⟩,⟨Z638,(R u125 Z1480 125),(R (R Z2379 u112 112) u126 126),Z3763⟩,⟨Z941,Z1780,(R u125 Z2731 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),Z2064,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,Z2233,Z3589⟩,⟨Z669,(R u32 Z1514 32),Z2539,Z3806⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z2783,Z3930⟩⟩,⟨⟨⟨Z277,Z4048,Z277,Z277⟩,Z1212,Z2106,Z3319⟩,⟨⟨Z532,(R Z4135 u112 112),Z532,Z532⟩,(R (R Z1390 u95 95) u123 123),(R Z2274 u112 112),Z3635⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u98 (R u65 Z1689 65) 98),Z2630,Z3854⟩,⟨Z1037,Z1886,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R Z1955 u104 104),(R u62 Z2972 62)⟩,⟨⟨Z333,(R Z4085 u112 112),Z333,Z333⟩,Z1262,(R u98 Z2157 98),Z3451⟩,⟨⟨(R u80 Z597 80),Z4159,(R u80 Z597 80),(R u80 Z597 80)⟩,(R Z1441 u96 96),(R u62 Z2337 62),Z3724⟩,⟨(R u82 Z914 82),Z1754,Z2691,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u40 Z2016 40),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,(R u18 Z1303 18),Z2211,Z3539⟩,⟨(R u79 Z647 79),(R u125 Z1492 125),(R u63 Z2394 63),Z3774⟩,⟨Z952,Z1792,Z2736,Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,Z2076,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,Z1349,Z2241,Z3595⟩,⟨(R Z695 u16 16),Z1534,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u82 Z998 82),Z1852,(R Z2804 u126 126),Z3935⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4054,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1224,Z2115,Z3327⟩,⟨⟨Z542,(R Z4139 u112 112),Z542,Z542⟩,(R u32 Z1395 32),(R Z2297 u61 61),Z3642⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1719 34),(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨Z1044,Z1894,Z2921,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4002,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),Z1969,Z3001⟩,⟨⟨(R u79 Z340 79),Z4090,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1273,Z2166,Z3491⟩,⟨⟨(R u80 Z610 80),Z4165,(R u80 Z610 80),(R u80 Z610 80)⟩,(R Z1446 u96 96),(R u62 Z2343 62),Z3735⟩,⟨Z925,Z1765,Z2699,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1151 u31 31) u55 55),(R u40 Z2020 40),Z3117⟩,⟨⟨(R u1 Z423 1),Z4108,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨Z652,(R u32 Z1501 32),(R (R Z2458 u16 16) u64 64),Z3789⟩,⟨Z963,Z1799,Z2753,Z3921⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1191 32),Z2086,(R u62 Z3197 62)⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),Z2252,Z3615⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨(R u82 Z1009 82),Z1866,Z2872,Z3942⟩⟩,⟨⟨⟨Z304,Z4058,Z304,Z304⟩,(R Z1233 u96 96),(R u34 Z2122 34),Z3335⟩,⟨⟨Z548,Z4144,Z548,Z548⟩,Z1404,(R u125 Z2310 125),Z3670⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),Z2655,Z3874⟩,⟨Z1052,Z1905,(R (R Z2935 u59 59) u61 61),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1095 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3016 u126 126)⟩,⟨⟨(R u79 Z344 79),Z4094,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1285,(R Z2191 u59 59),Z3498⟩,⟨Z626,(R (R Z1469 u31 31) u61 61),Z2362,Z3758⟩,⟨Z936,Z1770,(R (R Z2721 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4026,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1156,(R u40 Z2028 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4112,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),Z2228,Z3575⟩,⟨(R u79 Z657 79),(R u62 Z1507 62),Z2512,Z3799⟩,⟨Z969,(R u40 (R u34 Z1810 34) 40),(R u62 Z2767 62),Z3926⟩⟩,⟨⟨⟨Z244,Z4044,Z244,Z244⟩,(R u32 Z1199 32),Z2093,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,Z1375,Z2265,Z3619⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z1023,Z1875,Z2898,Z3947⟩⟩,⟨⟨⟨Z316,Z4062,Z316,Z316⟩,Z1242,(R u34 Z2132 34),Z3380⟩,⟨⟨(R u79 Z555 79),Z4148,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1412 32),(R u125 Z2322 125),Z3697⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2671,Z3880⟩,⟨Z1063,(R u40 (R u34 Z1917 34) 40),(R u125 Z2955 125),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3994,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1072,(R u98 Z1938 98),(R u62 Z2966 62)⟩,⟨⟨Z330,Z4082,Z330,Z330⟩,Z1256,(R u98 Z2151 98),Z3441⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1430,(R u62 Z2332 62),Z3718⟩,⟨(R u82 Z909 82),Z1751,Z2681,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u40 Z2013 40),Z3091⟩,⟨⟨(R Z374 u16 16),Z4099,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u18 Z1297 18),Z2198,Z3525⟩,⟨(R Z640 u15 15),(R u125 Z1482 125),(R u63 Z2385 63),Z3764⟩,⟨Z948,Z1789,Z2733,Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4031,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1179 u95 95) u119 119),Z2065,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2235,Z3591⟩,⟨Z671,(R u62 (R u32 Z1515 32) 62),Z2541,Z3808⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),Z2795,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z281,Z4051,Z281,Z281⟩,Z1214,Z2111,Z3323⟩,⟨⟨(R Z533 u15 15),(R Z4136 u112 112),(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1392 u95 95) u123 123),(R Z2275 u112 112),Z3637⟩,⟨Z830,(R u98 (R u65 Z1692 65) 98),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z1038,Z1887,(R (R Z2911 u104 104) u128 128),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1077 18),Z1958,Z2989⟩,⟨⟨(R u79 Z334 79),(R Z4086 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1264,(R u98 Z2158 98),Z3456⟩,⟨⟨(R u80 Z598 80),Z4160,(R u80 Z598 80),(R u80 Z598 80)⟩,(R Z1442 u96 96),(R u62 Z2339 62),Z3725⟩,⟨(R u82 (R Z916 u66 66) 82),Z1756,Z2694,Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1130,(R u40 Z2017 40),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4105 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨(R u79 Z648 79),(R u125 Z1493 125),(R u63 Z2396 63),Z3784⟩,⟨Z960,Z1794,(R u125 Z2744 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4037,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1184 32),Z2077,(R u62 Z3194 62)⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,Z1355,Z2242,Z3596⟩,⟨(R u80 Z709 80),(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u82 Z999 82),Z1854,(R Z2805 u126 126),Z3936⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4055,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,Z2116,Z3328⟩,⟨⟨(R u79 Z543 79),Z4141,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1399 32),(R Z2299 u61 61),Z3644⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),Z2647,Z3866⟩,⟨Z1046,Z1900,Z2922,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),Z1971,Z3007⟩,⟨⟨(R u79 Z341 79),Z4091,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1274,Z2170,Z3493⟩,⟨Z615,Z1447,Z2344,Z3739⟩,⟨Z926,Z1766,Z2700,Z3904⟩⟩,⟨⟨⟨Z139,Z4023,Z139,Z139⟩,(R (R Z1153 u31 31) u55 55),(R u40 Z2021 40),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),Z2223,Z3561⟩,⟨Z653,(R u32 Z1502 32),Z2488,Z3791⟩,⟨Z964,(R u40 (R u34 Z1800 34) 40),(R u62 Z2755 62),Z3922⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4041 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,Z2088,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R Z507 u66 66),Z4127,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3616⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u82 Z1010 82),Z1867,(R u40 Z2875 40),Z3943⟩⟩,⟨⟨⟨Z306,Z4059,Z306,Z306⟩,(R Z1234 u96 96),(R u34 Z2125 34),Z3337⟩,⟨⟨(R u79 Z550 79),Z4145,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1406 32),(R u125 Z2319 125),Z3684⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2656,Z3875⟩,⟨Z1053,(R u40 (R u34 Z1906 34) 40),(R (R Z2938 u59 59) u61 61),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R (R Z2006 u104 104) u111 111),(R Z3017 u126 126)⟩,⟨⟨Z345,Z4095,Z345,Z345⟩,Z1286,Z2192,Z3506⟩,⟨Z627,(R (R Z1470 u31 31) u61 61),Z2364,Z3759⟩,⟨Z937,Z1777,(R (R Z2722 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z194,Z4027,Z194,Z194⟩,Z1158,(R u40 Z2029 40),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),Z2229,Z3577⟩,⟨(R u79 Z658 79),(R u62 Z1510 62),Z2513,Z3800⟩,⟨(R u18 Z971 18),(R u40 (R u34 Z1811 34) 40),(R u62 Z2768 62),Z3927⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4045,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1200 32),Z2094,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z520,Z4131,Z520,Z520⟩,Z1381,Z2269,Z3620⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z1025,Z1880,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3948⟩⟩,⟨⟨⟨Z319,Z4063,Z319,Z319⟩,Z1247,(R u34 Z2134 34),Z3384⟩,⟨⟨(R u79 Z556 79),Z4149,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1413 32),(R Z2324 u111 111),Z3703⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2673,Z3881⟩,⟨Z1064,(R u40 (R u34 Z1918 34) 40),(R u125 Z2956 125),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3995,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1074,(R u98 Z1948 98),Z2969⟩,⟨⟨(R u79 Z331 79),Z4083,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1259,(R u98 Z2152 98),Z3446⟩,⟨⟨Z568,Z4156,Z568,Z568⟩,Z1436,Z2333,Z3719⟩,⟨(R u82 Z910 82),Z1752,Z2682,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1120 82),(R u40 Z2014 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u80 Z387 80),Z4100,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1299 18),Z2200,Z3536⟩,⟨(R u79 Z645 79),Z1490,(R u63 Z2388 63),Z3765⟩,⟨Z950,Z1790,(R u125 Z2734 125),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4032,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1180 u95 95) u119 119),Z2067,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1343,Z2236,Z3593⟩,⟨Z690,(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u18 Z985 18),(R u98 Z1839 98),(R Z2800 u126 126),Z3932⟩⟩,⟨⟨⟨Z287,Z4052,Z287,Z287⟩,Z1215,Z2112,Z3324⟩,⟨⟨(R u79 Z539 79),(R Z4137 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1393 u95 95) u123 123),Z2276,Z3639⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1694 65) 98),(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z1039,Z1892,Z2912,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3999 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),(R u40 Z1959 40),Z2994⟩,⟨⟨(R u79 Z335 79),Z4088,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1265,(R u98 Z2160 98),Z3488⟩,⟨⟨(R u80 Z604 80),Z4162,(R u80 Z604 80),(R u80 Z604 80)⟩,(R Z1443 u96 96),(R u62 Z2341 62),Z3726⟩,⟨Z917,Z1763,Z2696,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1132,(R u40 Z2018 40),Z3111⟩,⟨⟨(R u1 Z420 1),Z4106,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1308 18),(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨Z650,(R Z1494 u95 95),(R u63 Z2399 63),Z3786⟩,⟨Z961,Z1795,(R u125 Z2746 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4038,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1187 32),Z2080,(R u62 Z3195 62)⟩,⟨⟨Z491,(R Z4124 u112 112),Z491,Z491⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3613⟩,⟨Z722,(R u32 Z1617 32),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u82 Z1000 82),Z1855,Z2859,Z3937⟩⟩,⟨⟨⟨Z300,(R Z4056 u112 112),Z300,Z300⟩,(R Z1229 u96 96),Z2117,Z3331⟩,⟨⟨(R u79 Z544 79),Z4142,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u32 Z1400 32),(R Z2300 u61 61),Z3651⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),Z2652,Z3868⟩,⟨Z1048,Z1901,(R (R Z2933 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),(R Z1984 u55 55),(R Z3012 u126 126)⟩,⟨⟨Z342,Z4092,Z342,Z342⟩,Z1277,Z2172,Z3495⟩,⟨Z618,Z1452,(R u62 Z2345 62),Z3741⟩,⟨Z934,Z1768,Z2706,Z3905⟩⟩,⟨⟨⟨Z172,Z4024,Z172,Z172⟩,(R (R Z1154 u31 31) u55 55),(R u40 Z2025 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4110,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),Z2224,Z3572⟩,⟨Z654,(R u32 Z1503 32),Z2499,Z3792⟩,⟨Z966,(R u34 Z1801 34),(R u62 Z2761 62),Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1196 32),Z2089,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4128,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1369,Z2257,Z3617⟩,⟨(R u79 Z761 79),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2594,Z3837⟩,⟨(R u82 Z1011 82),Z1868,(R u40 Z2878 40),Z3944⟩⟩,⟨⟨⟨Z307,Z4060,Z307,Z307⟩,Z1235,(R u34 Z2128 34),Z3339⟩,⟨⟨(R u79 Z551 79),Z4146,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1407 32),Z2320,Z3686⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),Z2665,Z3876⟩,⟨Z1057,(R u34 Z1910 34),(R u125 Z2943 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3071⟩,⟨⟨(R u79 Z346 79),Z4096,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,(R Z2193 u59 59),Z3517⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),(R (R Z2376 u112 112) u126 126),Z3760⟩,⟨Z938,Z1778,(R (R Z2724 u55 55) u61 61),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4028,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1161,(R u40 Z2031 40),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4115 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),Z2230,Z3578⟩,⟨(R u79 Z659 79),(R u32 Z1512 32),Z2537,Z3801⟩,⟨(R u18 Z972 18),(R u34 Z1813 34),Z2776,Z3928⟩⟩,⟨⟨⟨Z275,Z4046,Z275,Z275⟩,(R u32 Z1202 32),Z2102,Z3317⟩,⟨⟨Z522,(R Z4133 u112 112),Z522,Z522⟩,(R Z1388 u95 95),(R Z2270 u112 112),Z3632⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z1027,Z1881,(R (R Z2907 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4079,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1248,(R u34 Z2137 34),Z3392⟩,⟨⟨(R u79 Z557 79),Z4150,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1423,Z2329,Z3704⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2678,Z3882⟩,⟨Z1065,(R u34 Z1922 34),(R u125 Z2957 125),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1075,(R u98 Z1950 98),(R u62 Z2971 62)⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,Z1260,(R u98 Z2154 98),Z3447⟩,⟨⟨(R Z588 u16 16),Z4158,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1440,(R u62 Z2335 62),Z3722⟩,⟨(R u82 Z912 82),Z1753,Z2690,Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1126,(R u40 Z2015 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z402 u104 104),Z4103,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1302 18),Z2205,Z3538⟩,⟨(R u79 Z646 79),(R u125 Z1491 125),(R u63 Z2390 63),Z3773⟩,⟨Z951,Z1791,(R u125 Z2735 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1181 u95 95) u119 119),Z2070,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4120,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,Z2240,Z3594⟩,⟨(R Z694 u16 16),Z1532,(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),(R Z2801 u126 126),Z3934⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,Z1218,Z2114,Z3325⟩,⟨⟨Z541,(R Z4138 u112 112),Z541,Z541⟩,Z1394,Z2280,Z3641⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1695 65) 98),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨Z1043,Z1893,Z2920,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4000 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),(R u40 Z1962 40),Z2995⟩,⟨⟨Z336,Z4089,Z336,Z336⟩,Z1267,(R u98 Z2163 98),Z3489⟩,⟨⟨Z607,Z4163,Z607,Z607⟩,(R Z1445 u96 96),Z2342,Z3733⟩,⟨Z924,Z1764,Z2697,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4021,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,(R u40 Z2019 40),Z3113⟩,⟨⟨(R u1 Z421 1),Z4107,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3553⟩,⟨Z651,Z1500,(R u40 Z2446 40),Z3787⟩,⟨Z962,Z1796,(R Z2749 u119 119),Z3920⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4039,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1190 32),Z2083,(R u62 Z3196 62)⟩,⟨⟨Z492,Z4125,Z492,Z492⟩,(R (R Z1364 u31 31) u59 59),Z2249,Z3614⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 Z1007 82),Z1860,(R u40 Z2871 40),Z3938⟩⟩,⟨⟨⟨Z303,Z4057,Z303,Z303⟩,(R Z1232 u96 96),(R u34 Z2119 34),Z3333⟩,⟨⟨(R u79 Z545 79),Z4143,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1401 32),(R Z2302 u61 61),Z3661⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),Z2654,Z3873⟩,⟨Z1051,Z1903,(R (R Z2934 u59 59) u61 61),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4006,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1094 18),Z1997,(R Z3013 u126 126)⟩,⟨⟨(R u79 Z343 79),Z4093,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1282,Z2181,Z3496⟩,⟨Z625,Z1455,(R u62 Z2349 62),Z3756⟩,⟨Z935,Z1769,Z2710,Z3906⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4025 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u40 Z2026 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4111,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1328 82),Z2226,Z3574⟩,⟨(R u79 Z656 79),(R u62 (R u32 Z1504 32) 62),Z2511,Z3794⟩,⟨Z967,(R u34 Z1802 34),(R u62 Z2762 62),Z3924⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4043,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1197 32),Z2091,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R Z511 u66 66),Z4129,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1370,Z2259,Z3618⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1659,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨(R u82 Z1012 82),Z1874,(R (R Z2881 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨Z310,Z4061,Z310,Z310⟩,Z1236,(R u34 Z2131 34),Z3341⟩,⟨⟨Z554,Z4147,Z554,Z554⟩,(R u32 Z1411 32),(R u125 Z2321 125),Z3691⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2670,Z3879⟩,⟨Z1058,(R u40 (R u34 Z1916 34) 40),Z2946,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3085⟩,⟨⟨Z349,Z4097,Z349,Z349⟩,(R u18 Z1290 18),(R Z2195 u59 59),Z3521⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),(R (R Z2378 u112 112) u126 126),Z3762⟩,⟨Z940,Z1779,(R (R Z2726 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4029,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1167,(R u40 Z2034 40),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),Z2231,Z3579⟩,⟨(R u79 Z660 79),(R u62 (R u32 Z1513 32) 62),Z2538,Z3803⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),Z2782,Z3929⟩⟩,⟨⟨⟨Z276,Z4047,Z276,Z276⟩,Z1211,Z2103,Z3318⟩,⟨⟨Z528,(R Z4134 u112 112),Z528,Z528⟩,(R (R Z1389 u95 95) u123 123),(R Z2271 u112 112),Z3633⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1669 1) 34),Z2624,Z3849⟩,⟨Z1032,Z1882,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4080,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1251,(R u98 Z2145 98),Z3422⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,Z1424,Z2330,Z3706⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),Z2679,Z3883⟩,⟨Z1070,(R u98 Z1936 98),(R Z2962 u123 123),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
