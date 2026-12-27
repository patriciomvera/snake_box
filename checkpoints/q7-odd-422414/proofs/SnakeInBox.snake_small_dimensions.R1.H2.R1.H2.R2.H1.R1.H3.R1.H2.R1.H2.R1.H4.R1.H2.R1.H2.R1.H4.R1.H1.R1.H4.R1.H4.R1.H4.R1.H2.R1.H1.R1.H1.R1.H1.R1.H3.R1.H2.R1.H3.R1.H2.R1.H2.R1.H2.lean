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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136354877866086) (lf 90119) (lf 90119)) (lf 97318457409704) (lf 12617996333166656798742) (lf 3375425)) (node (lf 1140973581) (lf 8120639529) (lf 8929260084949279064226) (lf 3539315)) (node (lf 1237135) (lf 1876173) (lf 7315742797) (lf 548892)) (node (lf 32438747488267) (lf 13758980237) (lf 1990875) (lf 133053121708086))) (node (node (lf 2617434119) (lf 100617462112403) (lf 66526426882073) (lf 3342667)) (node (lf 14161436819) (lf 12685107371) (lf 128108608643271) (lf 3359103)) (node (lf 1417385) (lf 118210990497927) (lf 132506990739632) (lf 12483584058)) (node (lf 8633913991695749628042) (lf 7583932433) (lf 3195139) (lf 14362894422))) (node (node (lf 2885787659) (lf 12416622771) (lf 12765561280206010400794) (lf 3391835)) (node (lf 12282159251) (lf 4094009373) (lf 62129453998121) (lf 14362001424)) (node (lf 56628540137479) (lf 14564270279) (lf 16309182643) (lf 15704809578)) (node (lf 15906250925) (lf 133605361377491) (lf 3195173) (lf 13825253454))) (node (node (lf 13691363466) (lf 101717107859607) (lf 14832853205) (lf 3309929)) (node (lf 50029725442067) (lf 680003) (lf 1925227) (lf 1597464)) (node (lf 7046766631) (lf 129207314800843) (lf 1103514964915290292) (lf 126455514972206)) (node (lf 96768768688270) (lf 16443416787) (lf 3162419) (lf 15369715802)))) (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 119311441649815) (lf 3506497)) (node (lf 1204243) (lf 136901614297257) (lf 860261) (lf 3408249)) (node (lf 352291) (lf 47834058006599) (lf 110016382146554406048989228) (lf 14630469660)) (node (lf 90067113590792198824411146) (lf 6375989323) (lf 1794235) (lf 113262180548666))) (node (node (lf 10134610055) (lf 133603213631667) (lf 136903762043093) (lf 3211601)) (node (lf 46732801122323) (lf 12550758555) (lf 127558852821158) (lf 3473791)) (node (lf 1876141) (lf 127008023044231) (lf 1990771) (lf 1597603)) (node (lf 3020251149) (lf 63227757764691) (lf 3449251) (lf 1876163))) (node (node (lf 5033517067) (lf 16443187381) (lf 121510733439131) (lf 3318163)) (node (lf 14429642887) (lf 12685099180) (lf 136905372803303) (lf 15435874320)) (node (lf 127005338443943) (lf 1663051) (lf 66528306159701) (lf 16241680498)) (node (lf 26941189349415) (lf 8043744303020015894674) (lf 3162407) (lf 131955220676686))) (node (node (lf 25839664226311) (lf 101167352135830) (lf 6376087631) (lf 3457387)) (node (lf 12550627475) (lf 1728707) (lf 1630362445917470762) (lf 827416)) (node (lf 7046766601) (lf 8634004080183119200394) (lf 66527500640313) (lf 136351119769646)) (node (lf 3288719405) (lf 16443482325) (lf 3359031) (lf 133055537627226)))) (node (node (node (lf 1335435) (lf 63225878454323) (lf 118761685926038) (lf 3195205)) (node (lf 5570453523) (lf 136351858458792) (lf 1908965) (lf 3187075)) (node (lf 1400995) (lf 56630151012359) (lf 1080994218402152620) (lf 15704342556)) (node (lf 129204361732267) (lf 13893189830) (lf 7315628093) (lf 126456320278586))) (node (node (lf 13355901063) (lf 8929061900174174208146) (lf 16711885013) (lf 3391829)) (node (lf 14228299922) (lf 4094124077) (lf 66528037642343) (lf 229392)) (node (lf 30239724216359) (lf 8486466157489704943750) (lf 1666395641519816786) (lf 14362632278)) (node (lf 7315365933) (lf 63228026183699) (lf 3383707) (lf 15705071722))) (node (node (lf 11476885643) (lf 1499191) (lf 14698504347) (lf 3309923)) (node (lf 48929945346069) (lf 175925887434800) (lf 136904835915945) (lf 16643981328)) (node (lf 127005875364007) (lf 58829174300683) (lf 8121131061) (lf 102266258800686)) (node (lf 1360113478899384334) (lf 7852433491) (lf 3162411) (lf 14362124374))) (node (node (lf 11745222795) (lf 3825655849) (lf 1802456) (lf 3375473)) (node (lf 14698373275) (lf 11953940565911115726914) (lf 15906726059) (lf 16107044888)) (node (lf 15637749927) (lf 6241755211) (lf 1693419987324829752) (lf 113261912113206)) (node (lf 62125695688721) (lf 48934106587207) (lf 3506487) (lf 16108003440)))) (node (node (node (lf 873787397950750854) (lf 63225878437907) (lf 66526426882133) (lf 3211591)) (node (lf 12013723795) (lf 1414163272303001626) (lf 1612345848116297798) (lf 3416479)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 7584161841) (lf 11677319203)) (node (lf 6862972516324592599178) (lf 113813011087502) (lf 208914457788476) (lf 136351925076026))) (node (node (lf 22541666230281) (lf 7852171315) (lf 52233044189267) (lf 3473751)) (node (lf 47830433718291) (lf 4094124077) (lf 66527500754985) (lf 12482723856)) (node (lf 56628540153895) (lf 729161) (lf 16443662563) (lf 1876131)) (node (lf 12684992683) (lf 120410953392339) (lf 3424537) (lf 16643981379))) (node (node (lf 1155085) (lf 1396146674501730326) (lf 51133398294557) (lf 3424615)) (node (lf 10330573028832560988168) (lf 175925887434800) (lf 9150666052579048063176) (lf 11677319192)) (node (lf 8486285992611741450374) (lf 120410416455883) (lf 136905641320629) (lf 117659421818926)) (node (lf 97318524477583) (lf 7852433429) (lf 3359023) (lf 131955757547606))) (node (node (lf 13892706439) (lf 3825639449) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 10478164998020038606860) (lf 1679561) (lf 1062978719843958954) (lf 1335324)) (node (lf 1400875) (lf 7315628109) (lf 136905574121656) (lf 15369420854)) (node (lf 7583703081) (lf 52232641470487) (lf 3473723) (lf 16644874360))))) (node (node (node (node (node (lf 155659) (lf 131957099724906) (lf 155659) (lf 155659)) (lf 131953275027628) (lf 12617996332616565440534) (lf 3408193)) (node (lf 3288473615) (lf 8120639513) (lf 8929278099347788546210) (lf 3342709)) (node (lf 10403111055) (lf 1876181) (lf 7315742765) (lf 1597468)) (node (lf 58827831894059) (lf 15906611405) (lf 1990843) (lf 136351656640566))) (node (node (lf 4765048839) (lf 133602945179827) (lf 66526426865689) (lf 3408207)) (node (lf 7748434236364146507923) (lf 102816351084699) (lf 128108608643239) (lf 3383707)) (node (lf 1482921) (lf 127008023109831) (lf 16175169712) (lf 548899)) (node (lf 1417261) (lf 7583899665) (lf 3293443) (lf 14630469699))) (node (node (lf 1812062219) (lf 12685058227) (lf 12765570287405265141786) (lf 3473755)) (node (lf 14429642899) (lf 499757) (lf 108807456308923179341512744) (lf 14630469648)) (node (lf 88858040197222780681601030) (lf 15638012103) (lf 1099011914909499570) (lf 16107044899)) (node (lf 15906349229) (lf 120410953375891) (lf 3227941) (lf 15369617486))) (node (node (lf 13691617421) (lf 100617327796375) (lf 14832853197) (lf 3342697)) (node (lf 32437539397643) (lf 811075) (lf 59930565173291) (lf 13825064984)) (node (lf 3825606697) (lf 120410416439435) (lf 1117027413064843444) (lf 128654538260526)) (node (lf 96768768655502) (lf 14832836821) (lf 3309875) (lf 126458467762266)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 32439284441139) (lf 118211661586583) (lf 3522881)) (node (lf 1812127763) (lf 101717040857256) (lf 893029) (lf 3424633)) (node (lf 417827) (lf 56630151028807) (lf 132507057873101) (lf 827420)) (node (lf 90068884478223274941366282) (lf 52232104501263) (lf 133056612221114) (lf 117660227125306))) (node (node (lf 11208351879) (lf 133602945163411) (lf 14564384969) (lf 3162451)) (node (lf 29139004497941) (lf 846779546229620890) (lf 127558852591782) (lf 3506559)) (node (lf 1876149) (lf 7896134315035445444742) (lf 64329148555347) (lf 13825064995)) (node (lf 7315234859) (lf 63228026200147) (lf 3482023) (lf 15435874371))) (node (node (lf 10403045515) (lf 12685058197) (lf 14832853195) (lf 3342687)) (node (lf 14429905047) (lf 12685050028) (lf 132506789404873) (lf 15704342544)) (node (lf 100616656707719) (lf 50033081294923) (lf 66528306159669) (lf 16643981347)) (node (lf 26941189349391) (lf 8929188018558074372242) (lf 3211559) (lf 133054732320846))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 6376054863) (lf 3506539)) (node (lf 14698111123) (lf 1859779) (lf 1630362445917274154) (lf 1875992)) (node (lf 89464347826477860678582280) (lf 8634058123378647646346) (lf 1693419988130267224) (lf 102266795671606)) (node (lf 3288719401) (lf 14832803989) (lf 3408183) (lf 136354072559706)))) (node (node (node (lf 1597579) (lf 32439284424723) (lf 118761685827734) (lf 3227973)) (node (lf 10134659219) (lf 1531963) (lf 1941733) (lf 3219847)) (node (lf 1466531) (lf 56630687883271) (lf 1067481769849749676) (lf 16107044892)) (node (lf 102816082649227) (lf 113813011087502) (lf 208914994790492) (lf 128655343566906))) (node (node (lf 13356032135) (lf 1482805) (lf 16711885001) (lf 3359063)) (node (lf 14228553877) (lf 4094124061) (lf 62129454243913) (lf 1335312)) (node (lf 25841275035655) (lf 598087) (lf 1666395641519816754) (lf 14630469667)) (node (lf 7315234829) (lf 102157552558725185994768402) (lf 3326221) (lf 16107044931))) (node (node (lf 13624369291) (lf 31339772796967) (lf 990912328639266970) (lf 3342691)) (node (lf 48932092846103) (lf 21475328056) (lf 136905372803273) (lf 229400)) (node (lf 127005338427527) (lf 58829979607051) (lf 66528305913909) (lf 11677491246)) (node (lf 1360112928808026126) (lf 6241853525) (lf 3244331) (lf 15369683030))) (node (node (lf 13892706443) (lf 3825655833) (lf 1859683) (lf 3441009)) (node (lf 981886983751221386) (lf 1646787) (lf 130307900137643) (lf 16241279000)) (node (lf 12416589993) (lf 7315497035) (lf 136905641238745) (lf 117659958689846)) (node (lf 3288702993) (lf 52232775721031) (lf 3522871) (lf 16241279077)))) (node (node (node (lf 1105927) (lf 92484965266054652776169490) (lf 48934106603545) (lf 3342663)) (node (lf 14161207443) (lf 1414163272302936090) (lf 1612345848116297766) (lf 3441021)) (node (lf 1384611) (lf 127007486189767) (lf 1657386792527921200) (lf 11678277678)) (node (lf 8633913991695816810658) (lf 7583948873) (lf 3129438) (lf 13825065027))) (node (node (lf 40133852274697) (lf 4094107701) (lf 12765570287955625001034) (lf 3490135)) (node (lf 30238247673863) (lf 4094124061) (lf 57731273269289) (lf 548880)) (node (lf 30239724199943) (lf 860233) (lf 16443662547) (lf 15435874339)) (node (lf 15906218155) (lf 133605092925651) (lf 3391773) (lf 16644595832))) (node (node (lf 15944059559947) (lf 1396146124410372118) (lf 6241869853) (lf 3457383)) (node (lf 10330573028832560971784) (lf 1597507) (lf 8855486620552901755048) (lf 12214255640)) (node (lf 8486322021408760414342) (lf 129206509478091) (lf 134706483601589) (lf 119858445107246)) (node (lf 96218744414351) (lf 102762974726248130400632852) (lf 3408175) (lf 133055269191766))) (node (node (lf 113811198697607) (lf 8120639541) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 10478164998020038557708) (lf 1745097) (lf 1941613) (lf 11677319196)) (node (lf 32438747504683) (lf 7315496973) (lf 136905573990584) (lf 126456051843126)) (node (lf 7583703057) (lf 12617996333166656897094) (lf 3506491) (lf 128658296356966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133056611369066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131953275027624) (lf 119311441748167) (lf 3440961)) (node (lf 1140957193) (lf 66524279021593) (lf 1876069) (lf 3252619)) (node (lf 10335993998) (lf 1026937276964864194) (lf 7584194637) (lf 13825064988)) (node (lf 58827026554891) (lf 14832738445) (lf 1925339) (lf 12482797626))) (node (node (lf 9597689991) (lf 102816485367955) (lf 66526426767385) (lf 3457359)) (node (lf 1220629) (lf 12550824107) (lf 128108608413863) (lf 3408255)) (node (lf 1876137) (lf 118211393151111) (lf 16175136944) (lf 1597475)) (node (lf 3288703019) (lf 1513271052682756168) (lf 3326211) (lf 14631329882))) (node (node (lf 2885804043) (lf 16443154611) (lf 121510733439179) (lf 3490139)) (node (lf 118209782145171) (lf 499741) (lf 108807751456828358694338600) (lf 827408)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 2007157) (lf 16107462768)) (node (lf 8707709976289488486540) (lf 133605092909203) (lf 3309861) (lf 126457662455886))) (node (node (lf 1171471) (lf 828762948696850582) (lf 121510666338508) (lf 3359083)) (node (lf 50029725442059) (lf 1630403) (lf 59930564976683) (lf 14362001432)) (node (lf 7046832169) (lf 129206509461643) (lf 2039929) (lf 131953073193006)) (node (lf 96218677297294) (lf 16443449557) (lf 3326259) (lf 128657491050586)))) (node (node (node (node (lf 1597575) (lf 136355683172466) (lf 1597575) (lf 1597575)) (lf 63225610018867) (lf 118761685926086) (lf 3547567)) (node (lf 3422773267) (lf 136351858475188) (lf 958565) (lf 3449251)) (node (lf 811043) (lf 56630687948871) (lf 132507057627309) (lf 1875996)) (node (lf 102816082665643) (lf 12322848423038629232654) (lf 7852630109) (lf 119859250413626))) (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 16711885015) (lf 3277139)) (node (lf 46731190542357) (lf 1548349) (lf 127008761233574) (lf 3539327)) (node (lf 1026919682631073954) (lf 8486430125394151096454) (lf 64329148555315) (lf 13825761358)) (node (lf 4094042157) (lf 63228026216531) (lf 3514795) (lf 15436636262))) (node (node (lf 11476787339) (lf 16443220149) (lf 121510733373595) (lf 3514795)) (node (lf 118209782145159) (lf 4094107697) (lf 132506789404841) (lf 16107044880)) (node (lf 127005875314855) (lf 58829979639883) (lf 7852679221) (lf 16644333688)) (node (lf 1360113478899417126) (lf 8929206032956583854226) (lf 3309863) (lf 136353267253326))) (node (node (lf 43433863536651) (lf 100617260679318) (lf 1576312102422495310) (lf 3244397)) (node (lf 12550627467) (lf 598083) (lf 1630361895557480490) (lf 15435874328)) (node (lf 11879653543) (lf 1679437) (lf 1693419988130267192) (lf 12214362166)) (node (lf 3288719377) (lf 1761367) (lf 3424567) (lf 15436914790)))) (node (node (node (lf 1335443) (lf 63225878470707) (lf 118211594469526) (lf 3293509)) (node (lf 14161191059) (lf 32439015923739) (lf 2007269) (lf 3375485)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 1974385) (lf 16241279004)) (node (lf 129205167055019) (lf 13893189774) (lf 208914994790460) (lf 131953878499386))) (node (node (lf 7305658333200028598407) (lf 3825639475) (lf 1117012018962530504) (lf 3408215)) (node (lf 1237015) (lf 499771) (lf 62129454243881) (lf 11677319184)) (node (lf 56628003282983) (lf 5973286983) (lf 1666395641519685682) (lf 14631067738)) (node (lf 90673421238059478307651596) (lf 102158438002440724053245970) (lf 3457297) (lf 16107724912))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 1810525) (lf 3359079)) (node (lf 10330428896601853558792) (lf 21475328048) (lf 136905372803241) (lf 286744)) (node (lf 127005875298439) (lf 99739700883462732043010058) (lf 112434528969722038816768052) (lf 13087653934)) (node (lf 97318524510375) (lf 5973385237) (lf 3309867) (lf 126458199326806))) (node (node (lf 113811198697611) (lf 8120639543) (lf 63229100089443) (lf 3457393)) (node (lf 51129237069845) (lf 1679555) (lf 15772442795) (lf 16643981336)) (node (lf 15637815465) (lf 761933) (lf 136904835801273) (lf 119858981978166)) (node (lf 7583703085) (lf 52232775720983) (lf 3359035) (lf 16242221170)))) (node (node (node (lf 1543626759) (lf 92487031301390908245950482) (lf 66526426882121) (lf 3244363)) (node (lf 12013756563) (lf 1414162721943142426) (lf 1612345848116068390) (lf 3473789)) (node (lf 1417379) (lf 113812943986823) (lf 132507057856689) (lf 12214255651)) (node (lf 8633859947400709554314) (lf 5302198289) (lf 3162371) (lf 13826023502))) (node (node (lf 11275411590) (lf 7852204085) (lf 12765570287955625000986) (lf 3539287)) (node (lf 47830433718279) (lf 4094074909) (lf 66528037642313) (lf 1597456)) (node (lf 56628540203047) (lf 7047159881) (lf 16309313747) (lf 15436374118)) (node (lf 12685025453) (lf 118211795902611) (lf 3522845) (lf 117661569302606))) (node (node (lf 24740957921293) (lf 101717107957927) (lf 6241820701) (lf 3506535)) (node (lf 1269787) (lf 581699) (lf 9150634525732254580904) (lf 12482723864)) (node (lf 8486322024707295297670) (lf 113813212455051) (lf 136905641074869) (lf 11677769774)) (node (lf 792729753094504590) (lf 14564368595) (lf 3457327) (lf 136353804124246))) (node (node (lf 13892968591) (lf 66524279119897) (lf 133606435250403) (lf 3424627)) (node (lf 1269911) (lf 1876169) (lf 7584194667) (lf 12214255644)) (node (lf 58827026571307) (lf 14832738507) (lf 136904768684216) (lf 128655075131446)) (node (lf 132503030849709) (lf 12617996333166656897046) (lf 3522875) (lf 131956831289446))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 131953275011240) (lf 119311441748119) (lf 3473729)) (node (lf 10035244958226898321416) (lf 136901614297269) (lf 827491) (lf 3375481)) (node (lf 319523) (lf 1630279) (lf 7584194605) (lf 14362001436)) (node (lf 58827831861259) (lf 1695823) (lf 1925307) (lf 13087752250))) (node (node (lf 10134560903) (lf 102816619585683) (lf 14564384981) (lf 3490127)) (node (lf 15944596496403) (lf 12550824091) (lf 127558852821190) (lf 3441023)) (node (lf 1482925) (lf 127007486173319) (lf 132506990739632) (lf 1335363)) (node (lf 4094009387) (lf 1728595) (lf 3350935) (lf 1597541))) (node (node (lf 2885902347) (lf 12685090997) (lf 14832853203) (lf 3539291)) (node (lf 12282159239) (lf 12685099188) (lf 108807751488355205353373736) (lf 1875984)) (node (lf 100617059377319) (lf 1044953874296258696) (lf 8121131123) (lf 16241279011)) (node (lf 1433647) (lf 8929206034056162730178) (lf 3326245) (lf 128656685744206))) (node (node (lf 25839664226315) (lf 101167352135846) (lf 6376087639) (lf 3391851)) (node (lf 50031738724379) (lf 1663171) (lf 1630362445917470794) (lf 14630469656)) (node (lf 7046897705) (lf 8634058124478226456770) (lf 66528306077785) (lf 133052584837166)) (node (lf 1450033) (lf 14564368533) (lf 3391797) (lf 131956025983066)))) (node (node (node (lf 1204363) (lf 32439150206995) (lf 972895731106496662) (lf 3178821)) (node (lf 5570256915) (lf 136351858475176) (lf 1876195) (lf 3539321)) (node (lf 1368227) (lf 47834057990151) (lf 1080994218402152652) (lf 15435874332)) (node (lf 96218878664843) (lf 113813078204559) (lf 7852630077) (lf 15369453626))) (node (node (lf 11208417415) (lf 8929043885775664726162) (lf 136903762043081) (lf 3293523)) (node (lf 10182981059645284720658) (lf 4094124085) (lf 1908841) (lf 196624)) (node (lf 1368103) (lf 8486466154191170060422) (lf 64329148424243) (lf 14362001443)) (node (lf 7315267629) (lf 63227757748243) (lf 3547567) (lf 15704342595))) (node (node (lf 13624270987) (lf 9002857885867424759956) (lf 14698569883) (lf 3162467)) (node (lf 963870385950048390) (lf 175925887434800) (lf 136904835915977) (lf 16241278992)) (node (lf 100617059360903) (lf 50033081278475) (lf 8121131093) (lf 100067235512366)) (node (lf 1360113478899417102) (lf 6241820755) (lf 3424553) (lf 119861129461846))) (node (node (lf 43433863536647) (lf 1515577) (lf 1810649) (lf 3285391)) (node (lf 14698111115) (lf 630857) (lf 15906726091) (lf 15704342552)) (node (lf 12416524455) (lf 630859) (lf 1693419988130136120) (lf 13087719478)) (node (lf 7583703087) (lf 52232775721043) (lf 3473719) (lf 15705350250)))) (node (node (node (lf 1597587) (lf 63225610002451) (lf 1777753) (lf 3342661)) (node (lf 10403111059) (lf 1414163272303001642) (lf 1892455) (lf 3391869)) (node (lf 434217) (lf 98531217821732469624815622) (lf 62129722695729) (lf 16643981340)) (node (lf 129204361715851) (lf 13893157006) (lf 208914994659388) (lf 133053390143546))) (node (node (lf 13745036271623) (lf 4094074931) (lf 1794139) (lf 3424599)) (node (lf 30238247673875) (lf 4094124085) (lf 66527500755017) (lf 12214255632)) (node (lf 30239321546759) (lf 7047028807) (lf 1666395090623021106) (lf 1335397)) (node (lf 11879686315) (lf 102158438020455122562727954) (lf 3227925) (lf 16241942642))) (node (node (lf 7453250302387237781643) (lf 1396146674501828630) (lf 6241869909) (lf 3408231)) (node (lf 10330573028832560988180) (lf 21475295280) (lf 136904835670185) (lf 1335320)) (node (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 136905641320661) (lf 113261375242286)) (node (lf 97318524510351) (lf 7852499029) (lf 3391789) (lf 128657222615126))) (node (node (lf 11745222791) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 10478164998020038606868) (lf 1745091) (lf 15772246187) (lf 286748)) (node (lf 15637881001) (lf 893005) (lf 136905574121688) (lf 12214640694)) (node (lf 3288670225) (lf 52232641470535) (lf 3391803) (lf 16643981413)))) (node (node (node (lf 2617368583) (lf 102816619602099) (lf 48934106505241) (lf 3260747)) (node (lf 14161240211) (lf 12685107379) (lf 1612345298024710182) (lf 3539325)) (node (lf 1482915) (lf 127008023060679) (lf 16175169768) (lf 12215148598)) (node (lf 8633913990596238000266) (lf 7583948817) (lf 3187075) (lf 14362001475))) (node (node (lf 1138699) (lf 93091568025198314593337364) (lf 12765570287955624935450) (lf 3359067)) (node (lf 47832447000599) (lf 499765) (lf 66528037642281) (lf 13825064976)) (node (lf 56628003266567) (lf 7047028745) (lf 16309313715) (lf 15704342563)) (node (lf 11879686285) (lf 133605361361107) (lf 3178789) (lf 119860592590926))) (node (node (lf 9887797121270329483274) (lf 101717107957911) (lf 6241755165) (lf 3211625)) (node (lf 32437539397651) (lf 614467) (lf 9150666052578913616040) (lf 548888)) (node (lf 3825541159) (lf 120410282221707) (lf 1117027414004498644) (lf 15369355310)) (node (lf 96768768688294) (lf 14832804051) (lf 3522863) (lf 14630559834))) (node (node (lf 927837190347636870) (lf 3825541145) (lf 8634112179769926238370) (lf 3506547)) (node (lf 1269903) (lf 1745101) (lf 62129722712109) (lf 12482723868)) (node (lf 58827831877675) (lf 15906480331) (lf 1990891) (lf 131953610063926)) (node (lf 132503030849705) (lf 12617969311018801217558) (lf 3350935) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad2407c3c10819 0x1262408c1fb03de 0x126a409c2dd05c6 0x1b4240ac107021a) (w 0x1a8c32a481783f6 0xe5240cc6010cab 0x1a8c300481b809a 0x182e2d7860a903b)) (q (w 0x181440fc68d0d15 0x1a2c34686729043 0x208e01483968ce7 0x129a412c1fb05ad) (w 0x1a8c2ec482788fa 0x20ae258856a9053 0x20b62d886a10b35 0xe52417c6a30d0d))) (q (q (w 0x1a2c2b7483180ca 0x1a8c35048338b52 0x20de35185f4906b 0x46430a86490b89) (w 0x16ac32d483985e2 0x9a241ec49f1077 0x20d4343483f82de 0x20ac420c59b106b)) (q (w 0x2116343856c9087 0x17a22ecc81d0bb1 0xc1c1c8482f905e 0x21261378268908f) (w 0x137a425c3230721 0x13c1cb484d82e2 0x21460258394909f 0xb5a429c19503c9)))) (q (q (q (w 0x1aac2cd485583de 0x2166159871290af 0x9b242dc307072d 0x1f40f1485d825e) (w 0x21860c181ce90bf 0x8742df86910bc1 0x32c08245e18232 0x219613a825490c7)) (q (w 0x219e1a184a509b9 0x158a434c2b505a1 0x19cc28d486b8492 0x21b627e84b10ae2) (w 0x1802437c2410459 0x1a142db4871906e 0x21ce0a884a88b6f 0x6243ac07d0f79))) (q (q (w 0x1dc243bc7a10e62 0x6243cc74f00fa 0x1d3c3b7871f00e2 0x189633b862490f7) (w 0x17b2313c64d0c4d 0x1a6430145ed8b52 0x21fe16a887d8d2e 0x17ea31fc6a30c7d)) (q (w 0x1a642fb45ad8b5a 0x16b62d686449103 0x1cd63d287350031 0x62441c63f0d29) (w 0x166a390c7870e42 0x1f43df46a78d4e 0x11ac3e748858eb6 0x1cc3df488788d2))))) (q (q (q (q (w 0x16ac2ee48898e6a 0x223630381d11117 0x1dd2447c8290d29 0x1f82448c77308ce) (w 0x62449c7d308ce 0x1a8c2f447398e72 0x2256410856e8bd3 0x96444bc5e90c01)) (q (w 0x18de34686369133 0x62319c6a30c65 0x1aa238fc76f0e3e 0x166c2ee889b8cee) (w 0x177a44ec1d10bbb 0x9d43ee45df8b5e 0x9b2450c773113f 0x1a6434b48a382a2))) (q (q (w 0x229e0b8812c914b 0x782454c07d0209 0x1cc409648ab80fa 0x183c17847318fa6) (w 0x4642d385c6915b 0x12542ac88a68b4f 0x171e087857b0afa 0x9b2453c3c30821)) (q (w 0x1cd2457c10f0226 0x22c607880ed01d2 0x3b4459c0710209 0xb941748414916b) (w 0x22e644682d4916f 0x190245dc0eb0031 0xc8c1cb46418d32 0x1f6426487d4917b)))) (q (q (q (w 0x2306137857a917f 0xe52461c2e5065d 0x54425548c586ba 0x23260a881e4918f) (w 0xe5c1ca832f00aa 0xeb43f148cb80ea 0x207435048cd8ffe 0xb14350c59b05aa)) (q (w 0x1e44159870e903b 0x1c541598796919f 0x234e0c981e491a3 0x1c4246ac2c50df5) (w 0xbac25648d7858a 0x12c424e48d985ca 0x1c6c3aa801891b7 0x22dc45780188e37))) (q (q (w 0x1e743968018915f 0x23760c981e08e5b 0x56246fc3bd0821 0x19343554159821e) (w 0x124424a85788d57 0x238e113826891c3 0x19d2472c3450a49 0x1a8c33248e78b56)) (q (w 0xe5a474c6870ccb 0x12bc29248eb864e 0xaec0c1829a91db 0xa3c091828c91df) (w 0xa3e0f682d6851b 0x7b4478c88d05ad 0x19f6346867c91e7 0x180433cc6a30cf1)))))) (q (q (q (q (q (w 0x23d627d85228d47 0x80247bc325072d 0xb9c1c848f982e6 0x21f416948fb85ca) (w 0x23fe16288fd8b2e 0x15c2480c13d11e5 0x16a434d49038d0e 0x144a2d4c68b0b2e)) (q (w 0xc41cb468b8926 0x1a264528688920b 0xa62483c56d0b26 0x242e169890990e2) (w 0x16fc486c6910b39 0x614487c119000a 0x1a6433d491182fa 0x245633c86869227))) (q (q (w 0x74a48bc1e70a45 0x13ec28f49198306 0x19ec34c86569237 0x73c2ec82d48cf7) (w 0x247e0f682b5123b 0x16762cf859d0009 0x16522cfc3630729 0xcc1cb49218a8a)) (q (w 0x24962a385349247 0x20be12c882f0ae1 0x67a493c87105a9 0x1a642ed4929836e) (w 0x9d437a45db8bee 0x21c414d45f784e6 0xad4496c2d31257 0x1e640c18768925f)))) (q (q (q (w 0x16be2d785fc9263 0x165a2fec4fb0b31 0xaec2cb49338a8e 0x24de03c88f6926b) (w 0xe5249cc0b50209 0x1e41ca493b80fa 0x4542478480927b 0x17d40bc829a8903)) (q (w 0xe522d8c5b103ca 0x9d416b45f586c2 0x240e2588902927f 0x181a4a0c4b10ae1) (w 0xacc48545ab8b56 0x16ae2d586749217 0x14da33ac2151215 0xc641c84943842a))) (q (q (w 0xb4c44b8256928b 0x19a633b8668928f 0x6f40f049498bf2 0x5b40f041b98372) (w 0x253610a82989297 0x199a4a7c18309d5 0x25462f586678d32 0x252614d894909d1)) (q (w 0x14924a9c5af052d 0x1a44315495583ce 0xbc41d9862b8c1e 0x2566257849892af) (w 0x22ee3f587bb1175 0x256e03c807d0e35 0x25763b281ed0d99 0x25724afc4210ae1))))) (q (q (q (q (w 0x25724b0c1c703de 0x4bc12c495d9022 0x259627e859892c7 0x259e03c802f0209) (w 0x104418c84270609 0xc642094969882a 0xf7c238496b8856 0x25a4182896d87ba)) (q (w 0x113c082496f92d6 0x1966346865892e3 0xc1241fc83f02b1 0x1184238497388c6) (w 0xbc019841492eb 0x25e61f1830492ef 0x25ee01580330725 0x25f601780330825))) (q (q (w 0x81a4bfc0eb0209 0x5d426e4981824e 0xc124c1c51f0a46 0x10524c2c4270856) (w 0x10cc1824987864a 0x103e4c2840e9313 0xa424c5c4fb122d 0x1114207498d8242)) (q (w 0xf7c182440f86fa 0x15f41248560931f 0x11844b949918aee 0x265622384109327) (w 0x151c4cbc4210add 0x81409082029333 0x12bc2a285768407 0x15ec0bb84da840b)))) (q (q (q (w 0x5d42be499b8aee 0x7940c7820702e6 0x65c0f2499d83c6 0x26860808396933f) (w 0xe524d1c66909d5 0xb941c849a58202 0x73c4478598934f 0xe62447c18309fa)) (q (w 0x119c43b49a980fa 0x20fc13649ab8e6a 0x1b8436b8018935b 0x1f0c23487e08daf) (w 0x14486860e935f 0xec01b860f85e2 0x35c06c80ad014e 0x82c109890e921b))) (q (q (w 0x1f3423487ea9363 0x46e08d80189367 0x26d639a84690e59 0x26de2bb84951321) (w 0x26e63ba84690ee1 0x1b9a4a4c1831291 0x1f9a4ddc6e308d2 0x9b24dec6c3073e)) (q (w 0x119c3de49bf8452 0x1f0a4e0c8870f7e 0x21da4e1c7d308d6 0x24324e2c72d08d6) (w 0x11ac3ce49c78742 0x11ac3eb49c98f42 0x11ac35f49cb8f8e 0x11ac3ac49cd8d82))))))) (q (q (q (q (q (q (w 0x11ac3e449cf8eae 0x119c3c649d18fb2 0x39c38349d38f16 0x119c3f149d58f9e) (w 0x119c3ad49d78faa 0x119c37349d98eb2 0x9cc36c49db8dca 0x116c2cc49dd8e9e)) (q (w 0x119c3f349df89fa 0x123c23f49e18fb2 0x278e1a0832a88ff 0xe42484c90905a9) (w 0x10bc2bb49e586c2 0x5dc2bd49e789ae 0x225c16b49e98aee 0x884134489784ae))) (q (q (w 0x166c41a856e93d7 0x190435248358a8e 0x27be2cd843b13db 0x27c601c828501b1) (w 0xd2e1a5834f0c1d 0xb4a1a7c42d0821 0x225416949f3858a 0x144e1c18512912b)) (q (w 0xa5627682950a6d 0x14924fac4fd09cd 0x79c47649f78992 0xb5c4fdc57113f3) (w 0x10c44c449fd8506 0x147c0e085129313 0xc8c20a49ff8a4a 0x252e4a581e49403)))) (q (q (q (w 0x1882428c05310a1 0x141ab85a50bfe 0x53426684a89407 0x281e0b68158940b) (w 0x1aae2cd86ab0c75 0x1a64504c6a50b35 0x28362c98a0b8d2e 0x1a5e34b86990d49)) (q (w 0x196a30bc61705e1 0x41232dc59b1136 0x21f42cc46a580e6 0x18ee326863a9137) (w 0x1a5e2cd86970b31 0xf94507c3e908e1 0x284e2d786ac9423 0x27ca14ec59b053a))) (q (q (w 0x18342f94a158c16 0x166c12b86ad0be7 0x10340188410942f 0x286e15d82989433) (w 0x96a50ec41708e1 0xcb42064a1f8be6 0x24f41974a219432 0x10b44cd432f8722)) (q (w 0x289621684709447 0x562513c45b0df5 0x28a61338269005e 0x11c2515c43508e1) (w 0x12c424c4a2d8706 0x28c604d8268945f 0x1344519c14d0951 0x184e30982f0946b))))) (q (q (q (q (w 0x129c25480330655 0x28e619384ac946f 0x2136253884d0959 0xcba51dc4c90aed) (w 0xe7c35a4a3d86b6 0x29060b884da947f 0xbc2521c5450b2d 0xa0c16946158c2a)) (q (w 0x1aa6354859a948b 0x126424f8161098d 0x29262168a20948f 0x1912315c62b05e1) (w 0x284c2cd46458c9a 0x1d8442187648c9b 0x273c2138a209427 0x193414c4a4b8eaa))) (q (q (w 0x293614186d88c9b 0x27b62cd89ed0879 0x147a527c3230819 0x4bc24d4a518992) (w 0x2956141889494a7 0x295e134802f04cd 0x11fa240c2eb0901 0x44c118447f822a)) (q (w 0x55e08781568463 0x157a0aec10f02b9 0xba41e4455f892a 0x158624a85608793) (w 0xcc2241c1150905 0xb94195433185ca 0x8be089822e8657 0x6621e6c2e90799)))) (q (q (q (w 0x4440cd41998222 0x67e088819e8337 0xf1a0cec1110339 0xba41e543c785d2) (w 0x56e087815a8797 0xcb2433c49110cd 0x44c116432d85ca 0x21ae24a886a845b)) (q (w 0x6822b1c4950ac5 0xb9c1b541a18222 0xda6173836886d7 0x13621b3c2e706cd) (w 0x124426d44d98922 0x137e24884de89b7 0x1442287c4930a1d 0x124426e45118926))) (q (q (w 0x21be089886e89bb 0x24a24adc07312b5 0xb944f149298222 0x62e084818a93c7) (w 0xc5a261c4890985 0xb7c1ab431785ba 0xd5616f835486af 0x131a262c4890989)) (q (w 0x12342aa44c78912 0x876085821c8aab 0x50a10dc10b0435 0x122c2844143820e) (w 0xede17083b68a13 0xed21d9c2e10765 0x4240c443b585c2 0x51608381448313)))))) (q (q (q (q (q (w 0x11e218ac2dd0629 0x43423b4479821a 0x11ee086847a88ef 0x22ea4cfc071133d) (w 0x42c2f048bb8e9a 0x280e16f8a028bc3 0x25a2465c0131195 0x4244884969916e)) (q (w 0xd2e16f834a9223 0x25ba207c2e7081d 0x1c44ce496f916e 0x168e2d18004933b) (w 0x122d2c5a50009 0x16fc08c40058b42 0x16fe2e081188b43 0x4622e0c5c30231))) (q (q (w 0x173c0b541198b8a 0x6d62eb81b482d7 0xbc211fc5e7047d 0x18c41ed42f18c22) (w 0x11b6325846c87b7 0x16ea2cdc6ad0b35 0x1a640da45bb8d32 0x8fe34c823e836b)) (q (w 0x16e21edc69907b5 0x1a340b545b98d1a 0x16d633b85b482d7 0x193a2dec60d0b79) (w 0x1a442e445c38d22 0x172634885d08b8b 0x16fa002c6930009 0x1a4c17845bf8d26)))) (q (q (q (w 0x170634285c085e3 0x187a2e7c6850c25 0x192431745d18cde 0x168e32485a28baf) (w 0x16ca2f3c6490c29 0x17fc2f245b38bfe 0x16962ff85a48bcb 0x62087c10f0031)) (q (w 0x45400c411f823e 0x4460888018822b 0x62089c1130031 0x1c9c00c411d823a) (w 0x183639b80188bff 0x62308c73d0031 0x1d1400c46138e92 0x187e37c80188c2b))) (q (q (w 0x62317c74d0031 0x1acc00c46318e82 0x2e005812c8033 0x4b2008c0110259) (w 0x1ca40964015802a 0x11e61718478825b 0x11ea23bc2e308ed 0x121c23c447b85c6)) (q (w 0x11de243847688f3 0x1ce223dc48708f5 0xbac23f46498f52 0x120e24784828c97) (w 0x452327c17110cd 0xb6c2ff411585d6 0x18363d3860c8bff 0x1842096c7a90259))))) (q (q (q (q (w 0x1edc30946118f5a 0x18563da86148c27 0x18ba30fc7030c3d 0x1ec4318462f8f76) (w 0x6635e80188c63 0x179a337c0071195 0x11c233bc41d0832 0xaec326468586fa)) (q (w 0x1492346c6fb01ce 0x1a2c0e0812109ba 0x286a349c9830d23 0x2764346469981ce) (w 0x1d44104875b0d1b 0x1d9427d89828d5b 0x20dc34a89df0b32 0x1bec07382bb0532))) (q (q (w 0x1d8c238875f08aa 0x21ba359c2090afe 0x1acc2bd86f984be 0x1ab421384110132) (w 0x150c3ad875f060a 0x1d5423f85830ea2 0x1d7c1828a110afe 0xb342b646ad8eaa)) (q (w 0x2294343851b0b2a 0x1aa4504882d11ce 0xc144b686ac8d67 0x1ab62c087550ebe) (w 0x44a393c02b04d9 0xb52394c0110016 0x39c485473792ba 0x1b6437d82830e73)))) (q (q (q (w 0x150c2c182090ea2 0x15fc3ad875508fe 0x1d0615982d28e7b 0x10f43a2c0e70df5) (w 0xa0c4f9474988aa 0x166c30586d90df6 0x1014342474d8ed2 0xf144ad8397072a)) (q (w 0x1d3423489d90eae 0x1d6c35687690e7a 0x1a6415d89268d0b 0x148c37d81e70e7b) (w 0x1d7c4cd84710706 0x1ea4216868c8f53 0x150c2c182090ea2 0x1d6c356875508fe))) (q (q (w 0x282223fc6850afe 0xd344f7468d8c82 0x110427285988f53 0x20dc31f88a50536) (w 0x39c16a86010c06 0x148c3a881e70576 0x11541c186fb0b06 0x1ab43af899b08e2)) (q (w 0x219e1d3857f0ec6 0xff405f89ad0e9d 0x26c05088570c76 0x27641e486d90012) (w 0x219c20b842d0eb2 0xbfc342847f074e 0x148a23fc75b0d5a 0xce441c46858706)))))))) (q (q (q (q (q (q (q (w 0xf540d4816310cf 0xa6c28d856d0ad6 0x239c40f80f701f2 0x1a7434d85bd0b5e) (w 0x12c427e85970d3e 0x1bec3b282bb01ce 0x1d743af845513fe 0x1d8c1b687190ea6)) (q (w 0x48c11984dd08e2 0x1d842c185630ea2 0x15142bf86ad05fe 0xa0c16b41a98ed2) (w 0x1a3c30586d91022 0x105c3b087651056 0x16f6344882a87ab 0x1a2625b84b91071))) (q (q (w 0x13741ea82010a49 0x6a42b18123024e 0x1d6c35682ff0ed2 0x10420d4c47f0a8a) (w 0x11a44ec8757134a 0xaec2cb8695105a 0x1d6c22a837d0df6 0x11fc2a286ad08e2)) (q (w 0x24d21eac5830ea2 0x20b434a86fb08b6 0x1d441ea842d13b2 0x15143ad81a90b06) (w 0x26c4d641a988fe 0x14ec0d443d58012 0x20b430041a988fe 0x6a62c081a888ff)))) (q (q (q (w 0xdaa34ec359065d 0xe5c1c886ad809e 0x249e52787569197 0x1a2a49ac46913b2) (w 0x269628f85250382 0x1d944fa86690d51 0xeec4ec4a118ec6 0xb0c2d343bf877e)) (q (w 0x29661a483949437 0x39c346c68d087d 0xd343a884550df6 0x1664441843e94b7) (w 0x297615d845b01ce 0x1d443b284fd0df6 0x16043ad8757069a 0x297e2bf87630b06))) (q (q (w 0x27f2530c5571475 0x20b4531c6010d0e 0x105c4c486d90ed2 0x1d5c52d8a5f08e2) (w 0x1d543af857f0ec6 0x296e2c0875b0b06 0x297e3b284fd0d2d 0x1932532c7630576)) (q (w 0x269425085430412 0x11541a48a650722 0x39c15d83df07d2 0x79c16a4a658df6) (w 0x29a6305852314cf 0x13ec27e86470eca 0x39c5328a5d087e 0x1d8c22a86fb0576))))) (q (q (q (q (w 0xad45224a6588e2 0x160c3a8882d0c02 0x29944c486d90ed2 0xc140d4857f14b6) (w 0x160c3a887550ebe 0x249a522c5810eb6 0xefc4ec8469084e 0x6a42c0875b148a)) (q (w 0xefe3aa875f060a 0x249e36c842113f9 0x1a5e22a88d50d2d 0xf224fec89b05a9) (w 0x70447c4a458136 0x2996026819c94b7 0x1d5a535c47f05ad 0x29b61a4834d1096))) (q (q (w 0x29be16b88210ae1 0x148c28f81e7095e 0x54005871a94e3 0x240794a738022) (w 0x297e52f876294eb 0x1a5c44084e50535 0x39c37d82bb1412 0x39c22a868d0df6)) (q (w 0x1d442bf87630df6 0x29b421a468d8b06 0xbfc0d4857f0ec6 0xefe3468471077e) (w 0x18fc3a28a27087d 0xad414182d30c02 0x1d443b483bf0db2 0x30413443bf8b06)))) (q (q (q (w 0x7ec16a468d8456 0x166434f860b0d6a 0x212234bc2bb09fa 0x79c4fe47458412) (w 0x132428f852509f6 0x27f434b876493fb 0x1d8c37d82b508b6 0x15fc2c18751077e)) (q (w 0x257435043bf8352 0x16043ad469791aa 0x10521dfc3bf13fb 0x256c0618a6d878a) (w 0x11a43ab8323072e 0x105253bc75b13b2 0x160453b4a798652 0x165a0d4c1a9077e))) (q (q (w 0x182c16943bf914a 0x220e441843c94ef 0x197249ac9350eb5 0x126421d865d8c8a) (w 0x27ca53dc34d061a 0x11fc1694a7d88fe 0x2a0647a859894ff 0x282440e88a503ce)) (q (w 0x39c44185969507 0x161c3a848838576 0xefc5044a858ec6 0x2a121dfc7510576) (w 0x165c2c982bb09fa 0x151c3b28a0b150b 0x11540d487670ed2 0x1d3c13b856c950f)))))) (q (q (q (q (q (w 0x1d8406584b10db2 0x276449a8a4b12d2 0x2a1434d881f150e 0xf7c1f184550eca) (w 0x1da42a384610df6 0x1d7c18281a90ece 0x48426e4a858eaa 0x2a1e4c189a50a26)) (q (w 0xe321dfc547077d 0x29342b64a898c4a 0x2694257882d0d0e 0x1bec22a83bf0b0e) (w 0x6a43b387690a8e 0x13bc1ca43bf950a 0x30c4c18a8712b6 0x276449a8a4b12d2))) (q (q (w 0xf7c1f18a85077e 0x1d543af830508c2 0x1d4407389ec877f 0x182c16c4a4d875a) (w 0x166440882d98d3e 0x1d8c27e826f11aa 0x11543b28a4d0b0e 0x28543234a4d8df6)) (q (w 0x9bc3a880e7087a 0x2a1e4618396950b 0xdac545c04f000e 0x29ec3ab832f151b) (w 0x2a142c3876308ea 0xeb45268a3b0ec2 0x1d6c37d84550eb2 0x15ec0d4876708c2)))) (q (q (q (w 0xfa41df8577095e 0x1d543af830507c6 0x1a64297843c949b 0x22043208a7b8b2e) (w 0xaec4168a090d2a 0x28fc3ab4a8f81ce 0x1d7c3b2899b149e 0x2a462978596947f)) (q (w 0x180c41b88a50d32 0x2a1415d82d30c02 0x2a1613785870ea2 0x1d8c23a865b0931) (w 0x28fc51d8761150a 0x1154526840d060e 0x11843ad86fb07be 0x12bc2bd81a90ece))) (q (q (w 0xf8c1f483bf0aee 0x28fe3aa875f060a 0x90412382ab0b15 0xe54145836500aa) (w 0x32c4ad871b01fa 0x292c2088a190186 0x15ec51f89d9126a 0xf7c1f483bf13d2)) (q (w 0xc140d483e308c2 0xefe23887550ebe 0xb1438dc87f0b2d 0x204449ac54708b6) (w 0x292e015810e947f 0x116c16285a90add 0x179c33045a98a8e 0x130c2d286628cc3))))) (q (q (q (q (w 0x16fc32f84c2949b 0x1c0398a868987 0x20ac47489f4950b 0x1bea474c54708ea) (w 0x220a549c2830b52 0x141441c488388b6 0x22942ca4a958a0e 0xa0c15a8894952f)) (q (w 0x1d4454dc5471533 0x1b64549875b0b12 0x1d9c3b483bf082e 0xb1452a4a938352) (w 0xc1421883be94ab 0xefe54987550ebe 0x15ea52dca5b0a3d 0x29ea549c26f0a8a))) (q (q (w 0x277a53dc45b01ce 0xf5243fc2c510fe 0x2a761e683d58142 0x105254fc1e71269) (w 0x186418b4aa1805a 0xd244f7431785e2 0x29ce3af8a7293df 0x164a1dac62b0769)) (q (w 0x26c1e6462b89fa 0xc7c551c413081a 0x14263368508954b 0x147a336c4af1235) (w 0x741c64aa78686 0xda2187c30f0802 0x33453c4aa986fe 0x2aae183841294f3)))) (q (q (q (w 0xde61bc837109cd 0x18aa556c5a70cc5 0xd0c2544aaf8a8e 0x180416b4ab1895a) (w 0x2ad604e82689567 0x2ade0fc828110d1 0xfea55cc2b50d41 0xbec5524abb861a)) (q (w 0xbe417d8464954b 0x2afe2158470957b 0x132e17c84cb1349 0x99a560c4770a61) (w 0x174c0c54ac38452 0xd0c4c84ac58b82 0x2a4e5498596958f 0x12a4253803302ad))) (q (q (w 0x9ac12082309593 0x31c0aa8acb84da 0x2b3e1378578959b 0xc12568c50b0a3d) (w 0x10a41824ad389a6 0xd0451b4429885e 0xfa44c84ad5894e 0x2b662648a3b15af)) (q (w 0x2b6e17d84d31321 0xb5256ec2b505a5 0x2b6c34b4adf856a 0x11c423183bf0ebe) (w 0x622570c74d0eb6 0x26422e4c5a10b92 0x19f42984ae3895e 0x11d44ac4ae58d4e))))))) (q (q (q (q (q (q (w 0x169c1ce861695cf 0x7cc0fb827908ba 0xb1440e89f31506 0x1d7437d86b50d2e) (w 0x18041b687190ea6 0x1d543af8989105a 0x2a0e570874d0db2 0x9b2570c1730a49)) (q (w 0xa1c2bd4ae9844e 0x2bb6126856095d7 0x1344577c2890af9 0x2bce0db820095e3) (w 0xefa57ac45508e1 0x1bea57bc2fb05fe 0x289c2c38751151e 0x289257cc7671506))) (q (q (w 0x48c2b04afb86fa 0x14ac2c94afd89b6 0x284434a8a270f52 0x2a0c1a68767105a) (w 0x2be43b1876509fa 0x1d343af89910992 0x2a8c3ac4a1195ee 0x26da513c307061a)) (q (w 0x19645138499095e 0x28443b084750d4e 0x2be43b18767086e 0x284657b874d1506) (w 0x1aae35583ad1575 0x1bec07284590c1d 0xfec22180b90612 0x18ec322830f07fa)))) (q (q (q (w 0xd343d488570c4e 0x1b641d68af90ec6 0x2624216836d0eb2 0x1d9c5418a11082e) (w 0x1d4c3ae875f0eaa 0x2baa187c74d0e32 0xafc16944598ab2 0x289e23284709423)) (q (w 0x2bdc21b81a905f2 0x1d3418781a90866 0xe42187c30f13fa 0xd2442349fd86b6) (w 0x29ee15d8a7a908f 0x18fc1fd88470875 0xc8c25348478c66 0xe441a0832e9507))) (q (q (w 0x1d8423a84989577 0x2bae1c8884b060e 0x104a57cc55d0af5 0x562411c3251046) (w 0x169a57fc4d50992 0x8342994b0183f2 0x151c5094b038a9a 0xbec18c8aa2960b)) (q (w 0x18661788618960f 0x126a580c1f51601 0x1782584c4b90272 0xac0ab4b0b846a) (w 0x2c3e1be8978961b 0xe52588c3430721 0x3142084b1386ca 0xdfc28f4b15878a))))) (q (q (q (q (w 0x2c66264884b162f 0x2c6e18284d31349 0x28f258ec3c50821 0x1ab41cb4a3d85f2) (w 0x1a42356c3231096 0x2c5c4d2469186fe 0x1a463488982962f 0xd0c4d24b1f865e)) (q (w 0xbe42c0857f1196 0x2c8e1be898e9643 0x2a0a420c8410ae1 0xe3c2294b258992) (w 0xcec24c4b27882a 0x114c1c781049653 0x2cb61ee83cc9657 0xc8c209809b149d))) (q (q (w 0x129c1a2884c965f 0x19fe31d867e9663 0x55a4adc0eb12b5 0xc741cb4b3382da) (w 0x2cde1d683fc966b 0x139a59cc3ad07f5 0x2252336c4990cda 0xf142064b3b8a8e)) (q (w 0x20b44814b3d8632 0xe441ad84829207 0x2c1259fc2f9109a 0x10b419187691306) (w 0x105c3af830f0eae 0x284c1918b3e960b 0x1d543af830f0eae 0x4045004a138ed2)))) (q (q (q (w 0xd6c34889ef074e 0x28324f7c3970722 0x284c4f78b0509f6 0x10ac4c287690a8e) (w 0x1d7c1878757085a 0x1d6c22d85290eaa 0x25724f7c4170df6 0x16640f384fb0a46)) (q (w 0x180434a88d505aa 0x27bc3ac83ad108e 0x116c1878757082e 0x1da2423c6fb0eb6) (w 0x1d8c5578aeb15c6 0x1d4432c88a50b0e 0x1d9454786a71412 0x14a437d875b08b6))) (q (q (w 0x211c238846506fa 0xc3c3ab875f15ee 0x161c547875093df 0x196c5754a1388b6) (w 0x147c2578a130ec6 0x28b43ad86fb13de 0x211c238846506fa 0x196e187875715ee)) (q (w 0x39c2d6c5ad0535 0x13e43a881790e92 0x1da44c884a10b0e 0x14a43b28a5f147e) (w 0xbe41978391145a 0x211c238846506fa 0x1d5c3aa875f15ee 0x116c1d688d5061e)))))) (q (q (q (q (q (w 0x196c3ac86fb0eb6 0x148c54f87688943 0x196c19784a115b2 0x119417c8a2d06fa) (w 0x2bdc3ad884708e2 0x1d543af830f0eae 0x114a250c5290df6 0xe441ca840512b6)) (q (w 0x1d5c4c2846306b2 0x196e3aa875f061e 0x26923a4c44b0721 0xefc1a2834113ca) (w 0x14340b68200908f 0x132428f85250952 0x1a742c28483086a 0x196c34b884705f2))) (q (q (w 0x1d54187875715ee 0x103a32dc4a10a52 0xc641cb83910202 0xefc3af830f0eae) (w 0x16243a8440f88c6 0x1bec2c28a5f0576 0x128432d847108aa 0x1d5618d87488d2f)) (q (w 0x211e294875f15b5 0x1a6c305881f124d 0x2a9c27d85930d3e 0x249e2a383610722) (w 0x126429883f10ad5 0x1a9c32c867d103e 0x27fc3b084af08ea 0x151c49387630996)))) (q (q (q (w 0x103c3ac88470ed2 0x115423183bf0d2e 0x1d5c250865b08e2 0x1d32187c75f061e) (w 0x2bdc23284710866 0xc3c3b381a905f2 0xc3e18787670b02 0xa6a1f8c3e90609)) (q (w 0x1324253440f8b5e 0x196e1f285608943 0x8c234bc24d0af1 0x1d36133826b0182) (w 0x1d5e1a2817509bd 0x211e017809b021d 0x1ada493c3250825 0x1e0a4adc771073e))) (q (q (w 0x11fc43449ef8506 0x28fe15d85989427 0x297e25e84bf1529 0x2842547c89b15bd) (w 0x8f42cb4a1184f6 0x1682557c2bf05a6 0x2b7a571c1e903d6 0xb4a495c2b51256)) (q (w 0x1c7a575c2af04f2 0x2c163bc80150022 0x14c259fc2c50df9 0x7645994b418a8e) (w 0x2c5824b338056 0x2d0e0fe81e0960b 0x7925a2c3dd0791 0x25ca5a3c94b02b6))))) (q (q (q (q (w 0x24a40f2497387c6 0x67c0ef4b4983c6 0x2d3656889889697 0xe5a5a7c1490951) (w 0xf745224b5180fa 0x206640c849a948b 0x29ba582c7791609 0x2d4e0f78a6f8962)) (q (w 0x77a5aac17102b5 0xe0c4c14b578292 0x2d6e07388ee96b3 0x15da4a4c2bb1291) (w 0x21442294ad795ae 0x264457e899a96bb 0x19ee33d85309323 0x104a57ec245045d))) (q (q (w 0x20ba5afc40d108e 0x129c25684af025e 0x126c0e484e8905f 0x239c41d86690a36) (w 0x2d8e2ef81ce96c3 0x1a025b2c2731201 0x8241378537142a 0x25fa340c26d04d6)) (q (w 0x9cc4a3497f8186 0x9cc44b49478566 0x285644c82d6912f 0x261c5b3cb2d0825) (w 0x2640894987864a 0x56c090819e96d3 0x2d1c0288b49168e 0x2db6428810496d7)))) (q (q (q (w 0x2dbe0f280511691 0xb4a5b8c5030b29 0x226615982731132 0x10445b9c3410659) (w 0x2dde1e18b75882a 0x9aa1c4c38913e9 0x43c0f24b7982a2 0xb9c4d44b7b8222)) (q (w 0x1f447b4b7d85ca 0xc8c02a8b4696ff 0x28525c0c397072a 0x30c39a4a1584e6) (w 0x5c40ab4b838192 0xa6a5c2c4a7095a 0xacc16a4b878bb6 0x226605f88989713))) (q (q (w 0x1b5a2edc5db052d 0x12b25c5c6e50186 0xc8c5c24b8d8646 0x5bc1188268971f) (w 0x2e4656581590246 0x243a5c9cb670829 0x14c209ac13f026a 0x7c435c413f88ea)) (q (w 0xb7430c8314972b 0x2e5e48985348c33 0x9525ccc5df0399 0x2a0c3f64b9b842a) (w 0xe5a5cec48f0922 0x17640e64b9f880a 0xb8c243890e8bb3 0xe641a484ec9743))))))))) (q (q (q (q (q (q (q (q (w 0x2e9609e87909747 0x1244249851f0fe1 0xd141a18412974f 0x18042f482549753) (w 0x2eb60bc892e9757 0x1054208802d16e5 0x2e440158aca96e7 0x176e2ed81d2975f)) (q (w 0x12b2555c4171555 0x15b25d8c02b005a 0x60c48f4bb38a8e 0x2ed60f68ade923f) (w 0x1b343b2891f1005 0x30443b47658f2a 0x3c0674bb7818e 0x2edc0824bb9800e))) (q (q (w 0x2ef629685949777 0x2da252cca5909d5 0x2efe1358267018e 0xe5a5e0c0ab01b5) (w 0x12a25e1c9a50686 0xadc14b4bc58992 0x2fc50a4bc78416 0x119c36189db03da)) (q (w 0x23ae03c88ea9793 0x19c28085d106a9 0x247427484ed0c5a 0x1f941ff8911076e) (w 0x12a423e830708e6 0x153c25787e90956 0x15bc2b88b3b0aa2 0x119c3d187df0842)))) (q (q (q (w 0x207c30086650c66 0xd560f682d70c0a 0x27841ec803b1529 0x105c26480d701b2) (w 0x151411c857b0af2 0xede3d187330fbe 0x2a5417886290749 0x117c22e80d90076)) (q (w 0x1ccc3ef8887143a 0xe9622a84670f46 0x274c2e8c5830fd1 0x165a314c20b041a) (w 0xe9623383b7074a 0x12bc264851b13c1 0x16542a28579076f 0xd543f58629074a))) (q (q (w 0x225c2338887058a 0x16e430188a5017e 0xb5c30388e70c0a 0x1cd21aac1ed04e6) (w 0x276c1aa808911d6 0x4c44eb87090d86 0x2f24097813d0276 0x22e21aac4671382)) (q (w 0x1b0c38482b303da 0x2744e9810500ca 0xe960608269044e 0x259c13482a701e5) (w 0x4bc1d28735005e 0x27041aa8775177e 0x13a21aac4670f4a 0x26aa1d2c18308ea))))) (q (q (q (q (w 0x18b6449800b002a 0x259e06380c11355 0x274a5e5c5470fd1 0x15fc2c387e9042a) (w 0x274c10b85d0979b 0x1e8c3ef81831222 0x2f3e10a89468ba3 0x1c2405f8bcd128d)) (q (w 0x161c4e989db08ce 0x2f361be836a928f 0x17440e78065072a 0x11c441489470fca) (w 0x2f2431481310276 0x276c05f82571382 0x7b416b86010bd2 0x119c1aa826f0d86))) (q (q (w 0x2b5c25281588ba3 0x11c42bf83970066 0x22c45e6897a8c53 0x18a43f2818313a6) (w 0x7440e68065020a 0x71c4e08893025e 0x25642bb462988e2 0x14cc29b854507ee)) (q (w 0x26fc4eb87e908ea 0x27439a80f311d6 0x9b410484671382 0x60c4e943f792ce) (w 0x1e444481cf044e 0x221c1fb810500ca 0x9b433c86551382 0x180441482890c52)))) (q (q (q (w 0x7b41aa826f05ae 0x17443ba89670d86 0xe1403043f788ce 0x275c56c8203038a) (w 0x19427d81d1026a 0x165c2cc854d02f2 0xb1c14b8047020a 0xacc4858089013a)) (q (w 0x161c3f489d31596 0x8241fb87e50afe 0x18b40d1862904da 0x1dd44b382870512) (w 0x224c23884550ba2 0x71c3d187330fbe 0x180441b88290e12 0x7b416b8603114a))) (q (q (w 0xd5413784670d86 0x6041fc890c826b 0x161c3ba89d30d02 0xd6c1ca8101128e) (w 0x1ccc3ef85290906 0x16e44ed87090f46 0x26241b684170c0a 0x11cc0e787a51126)) (q (w 0x20a40e8812f0952 0x7b413782d70c02 0x15d44e084670d86 0x274a1fbc355026a) (w 0x11f43f281830b06 0x15d425483f70fd2 0x74409781cf026a 0x9bc16b86011052)))))) (q (q (q (q (q (w 0x119c36181ed06aa 0x9b411389d287ef 0x1f943ba818312ce 0xfdc4eb8a3d027a) (w 0x27040e881cf025e 0x7b416b86011052 0x26241aa826f0d86 0x119c3d28893026a)) (q (w 0xe541ad87e487ef 0x274c09781cd0306 0x41404e80e904da 0x243405a80bf0eea) (w 0x27041fb806500ce 0x1c243d187330fbe 0x16e4300882913b6 0x1b0c0f682d70c0a))) (q (q (w 0xdb420b835504de 0x1e9444981351312 0x8e410d43f788ce 0x1fa423a85370a62) (w 0x41407982930b06 0x2fc05c85a30bc6 0x1f7c48680b507f2 0x6c38487a30e66)) (q (w 0x73a10dc4670e6a 0x1f9410d8067030a 0x1e447589d7147a 0x26241b683f70e6a) (w 0x27044498135082e 0x19e441489db0f4a 0xb5c30285b90c02 0x9bc23386c303da)))) (q (q (q (w 0x296c292413586aa 0x26ac1158bca830b 0x1fac255826d064e 0x86e14689c112ce) (w 0x3a42d0817b13a5 0x1a411981050b3a 0xa44044806500ce 0x5bc4d581d1039a)) (q (w 0x86c25f8155025e 0x6144f08b5313ae 0x259c2b8856f095e 0x4d43f5828d0842) (w 0x18043028829103e 0x1b0c4ed81ed05ae 0x1ccc3ef835504de 0x19e0e384670f46))) (q (q (w 0x10844e380b516d9 0x1e8c39987df0fd6 0x1c240338073007e 0xb5c30285b913b6) (w 0x119c36181ed04de 0x2f0408c41359382 0x4426281a3067e 0x168c14382890cc6)) (q (w 0x2e405e87750b4a 0x1ccc3ef89c7017e 0x9bc01f84670f46 0xe8430b421b8aca) (w 0x29c05e833f8b4a 0x130406d80d9015a 0x1ccc3ef821b02d2 0x9bc01f84670f46))))) (q (q (q (q (w 0x29c034833e8437 0x5a40b080d503a2 0x197c1d082f082c3 0x107c1fa8161098a) (w 0x4d42b2821b0836 0x1ccc3ef8893092e 0x1c24033803f0f46 0x16e4300882913b6)) (q (w 0x7b413782d70c0a 0x6d209ac4670d86 0xb040be805d09fe 0x230c1c9416183da) (w 0x224c4c4843306ba 0x86e4e08073000e 0x16940e8802101a9 0x3dc0468081010a))) (q (q (w 0x2ac15e823f01f6 0x16ec30088290b4e 0xb5c30285b90c06 0xfe44e3408183da) (w 0x185c056841b07b6 0x11c42a284550102 0x1f7c1d0821b0aee 0xfc3d287a30e66)) (q (w 0x58430285b913b6 0x19c0398b130fca 0x7b416b86031382 0x1fac23387090d86) (w 0x275c25884b50966 0x2784233826f026a 0x1f92040c1c7030a 0x2161ca836509fa)))) (q (q (q (w 0x146a06ac9c100e6 0x6144f08081010a 0x27040338073038e 0x9bc16b860711ce) (w 0x20623386c303da 0x2a2a042c4fd0a35 0x125c1ca83970686 0x2044e0806700e6)) (q (w 0xedc06a89e081f7 0x257c3f580d58992 0x20425780fb13ae 0x1814303881f11ce) (w 0x276c033826f05ae 0x20623386c303da 0x2144f084d3150d 0x1fac06a8b130fca))) (q (q (w 0x181c40f88e712be 0x1cc00382d70c0a 0x7b44ed89c100ce 0x21625784670d86) (w 0x119206ac3431185 0x15ec1f4839306ba 0x2704039821b08e2 0x3ee3d2800701aa)) (q (w 0xc144c48a0f0af5 0x3ec267839506ba 0x224c04282830fd6 0x270403380730f4a) (w 0x216040846713b6 0x15f407dc8c51311 0x1cc23387a51126 0x21404089c100ce))))))) (q (q (q (q (q (q (w 0x29c01b8a4c8103 0x35c06c89c705de 0x214449c89f1121a 0x1e8c39987df092e) (w 0x1084039803f08ce 0x139c0be8ba0826b 0x29c01b891b09d6 0x24e406b80d90156)) (q (w 0x27841ca88510692 0x2c4c25884b90fca 0xfc399813513ae 0x1c244e0806700e6) (w 0x18043328421010a 0x181440f895f0b72 0xa0c36181ed05ae 0x276c23380810fd6))) (q (q (w 0x19e1a088c2806f 0x11c44f08a510869 0xdf41bf84fd1186 0xdac27582f905fe) (w 0x7940bc84f70fca 0x17a43328259025e 0xe541a489f30c02 0x259c4488273016a)) (q (w 0x27044ec83970062 0x276c4438037110a 0x1802040c4670e12 0x2264169812f0b62) (w 0x1fa2042c2730566 0x1994276858308ea 0x79c3f282d70c02 0x7940f18179032a)))) (q (q (q (w 0x22c4475803313ae 0x1c24139808513a6 0xe541a4839713b6 0x20408280dd1382) (w 0x27644438467110a 0xa8c1364085806e 0xe5c458803303ca 0x212416940ab820a)) (q (w 0x27438489d30566 0x2143ba80ab01e6 0x221404081051382 0xdc4ec888708ce) (w 0xbec1a08a2681af 0x54446182f901b3 0x20dc14d817903ca 0xacc00480d70c02))) (q (q (w 0x1dd405589d301e6 0x20408280dd010a 0x27044ec83970e12 0x221c2338037110a) (w 0x2ee406c866e8103 0x204029835d020a 0x221c4428395072e 0x119c4e0803713b2)) (q (w 0xa0c2108a6e806f 0x38405380f68103 0x29e23a8532810b 0x1ae2055c4d30a3d) (w 0x74a06bc789073e 0x4f444e40d98bba 0x5860938198826b 0xad40c2c9530b35))))) (q (q (q (q (w 0x6242d185d48437 0x440058612857b 0x2c39042c18fea 0x77a177c78f0022) (w 0x440058111021e 0x12c525433f825a 0xbba1aac1e103be 0x160c11742ef802a)) (q (w 0x5419f422f8556 0x11241ef83cc867f 0x116c16c8964876f 0xaa40f242d9858a) (w 0x1c403b811e87b7 0xfde558832a87eb 0xfe60b9816f03bd 0xf2223ec3df0791))) (q (q (w 0x1dc08243c98826 0x13fe0a781e48983 0xa422d8c39f0c29 0x54403f45d1885a) (w 0x288c5d485768bab 0x18a606b87948bbb 0x11e2316c52309bd 0x62337c5a70ca6)) (q (w 0x2d9a340c07700e2 0x1302424c9770066 0x2a2432144c18192 0x22ba321c43b060e) (w 0x53c13648858196 0x2cbc2ba8a829113 0x22761de83049133 0x412462c2a504d9)))) (q (q (q (w 0x1f2a485c0c9005a 0x151c36749478a8e 0x271e2c18b9292a7 0x274e1558099045d) (w 0x1b8a4f8c4750ef5 0xe7c3784a0f873e 0x1ac41cf87129497 0x54c0f14a4d8e0a)) (q (w 0x120c2544a5b9762 0xb42537c5870b06 0xbc0f14a899756 0x15fc2404a8b8052) (w 0xd145204b9389f2 0x15f25d0c5790af6 0x15841f282fb1482 0xdd44334bab9742))) (q (q (w 0x164c0d681630476 0x2a52433c51b0b2a 0x9f6142827d084a 0x67a142c1d504cd) (w 0x4841fc81e3009a 0x146a5e0c17302de 0x2f360f78bc98962 0x14925e8c4c90a41)) (q (w 0x7fc2924bd389aa 0x282433384e897ab 0xd3421f4bd78306 0x2f6e55e847097b3) (w 0xcb233dc67b0931 0x2f761e68aa30012 0x8725efc34509bd 0x17342f18145022e)))))) (q (q (q (q (q (w 0xa6c00f808d0b46 0x20dc0e681cf052e 0x60c16886011052 0x73c021829a822f) (w 0x18042e6c829106e 0x45e0c182d1022e 0x13a22e6c1830b99 0xd0441345e38306)) (q (w 0x13442544827868a 0xb1c09382c897c3 0x230c1be88ca858f 0x20f435442c9865e) (w 0x108436d483d88ea 0x70c2914be38f06 0x31c0a780348387 0x43c5df403580ee))) (q (q (w 0x2f9e56b847097cb 0x2fa607580ef021d 0x21da5f5c24504cd 0xd7c2294bed915e) (w 0xd0c5104bef88c6 0x1340ef4bf1881a 0x2e0603a8b8097e7 0x14da5f9cbf303c5)) (q (w 0x19fe1d68b370cfe 0x2fd60ba817103c5 0x64c08280c316f5 0x2fb25fbc1e507b6) (w 0x32c43180ed01d2 0x2fee06a839697f3 0x4125e1c2f91785 0xaa40c9811b0186)))) (q (q (q (w 0x2fdc5fc8b4702b6 0x2fde5be807d0b16 0x2ff617c836b0729 0x2372471c0c111c5) (w 0x161c3d848dd80e2 0x43c5be872c97ff 0x8242a2824e9803 0x3dc14c8597014a)) (q (w 0xaec2dd8881114a 0x120e17584829103 0x211a01bc3ed006d 0x101c522484785d2) (w 0x300e1f48aec948b 0x144a1dbc09f076d 0x124452045138926 0x2ede0658bb69483))) (q (q (w 0x2c8a587c2e7161d 0x543944b2385d2 0x2cde2338b368e53 0x2222602c1911685) (w 0xbf456d4889819a 0x2eee4318bba95b7 0x2b321dac2e10769 0x11a43554acd8012)) (q (w 0x2e060038b808d57 0x2e8215ec1090579 0xbe434e4ba191c2 0x2a562458a948d3b) (w 0x1a2252fc48914bd 0x4b439446898912 0x2ce62338b388e53 0x271a603c42f160d))))) (q (q (q (q (w 0x11a43d449c78b12 0xb660fd82d88f53 0xdaa604c2b30d41 0xbba226c053089a) (w 0xa455042ef8f1e 0x302e0a78aca9543 0x126a606c0651271 0x1c53a4c0f88ea)) (q (w 0xcc2528b5494eb 0x304e01181429823 0x77c5f981bb033d 0x305e17c868a982b) (w 0x27aa60cc30d0939 0x13dc0f049eb8182 0x8c400481589837 0x12442498520983b))) (q (q (w 0x30861218268983f 0x148a611c32d0825 0xa41354c25982a 0x305e60b84dc984f) (w 0x230a614c8a512c9 0x30b65a88c2b97fa 0x120a617c0550729 0x2ac426f44f589ea)) (q (w 0x30408844df8952 0x30c6060826c9563 0x30ce364839f0f89 0x30d63e6839f0da1) (w 0x131261bc9eb0029 0x13242bc44c5955a 0x2cd603c8b349873 0x30ee5df814f021d)))) (q (q (q (w 0x30f606080c716f5 0x30fe2bc824504d1 0x2032620c2bb1265 0x2dea621c7ff0962) (w 0x543174c45802a 0x311e3fc800b0022 0x2ad21fbc3f70959 0x30f44548ab58182)) (q (w 0x31265be807d1876 0x22da625c0c10209 0x31360068877176e 0x1f6a627c57f0c95) (w 0x24ec1fb4c518a8e 0x31561a684ec98a7 0x148a2adc55b0a85 0x6440ef4c578a26))) (q (q (w 0x31661d685308323 0x9f262dc4230c31 0x151c3fa427d8846 0xe7c3e64c5d8ff2) (w 0x143c03081c498bf 0x1b3c1cf87ca80c3 0x452630c8090a1f 0x123c0058011002a)) (q (w 0x319610f872898c7 0x1582633c015021d 0x151c4044c6987c2 0x1c5c22d87ea98d7) (w 0x1c5422d87e898db 0x31c60d385c898df 0x93a024c1090092 0x151c3c14c738162)))))))) (q (q (q (q (q (q (q (w 0x2f8c3b94c758f02 0x31de23a8a2e97c7 0x136a63cc3e91321 0x269c55d4b119622) (w 0x31ee0eb83949577 0x9a263ec4b10ad9 0x2b0e1148ac3005e 0x52c63fcc6504d1)) (q (w 0x2c0430b402f805e 0x320e2c384829903 0x105445b834112f1 0xac61349798822) (w 0x8a410f8560984f 0x321e2868522990b 0x25c1344c899312 0x1492645c2270556))) (q (q (w 0x305c2924c8d83aa 0x323e0628268982f 0x24ca648c15104cd 0x13342924a0b9416) (w 0x15e432d857c9927 0x325e0658b78992b 0x23245a4805518a5 0x2b340a883f700fa)) (q (w 0x85412b4c538906 0x208c02786d684af 0x103404d8391072e 0xa246314c998826) (w 0x189c1c64c9b850e 0x2cbc36b4c9d90ae 0xe5c1be8073130a 0x1b8437583231096)))) (q (q (q (w 0x1d541824c9f91d6 0x327c4ed846108c6 0x1bba64fc6e10dd6 0x147c5c986f109fa) (w 0x180c452859909f6 0x7b448e82d502f2 0xd0c03286af058a 0x24ec1c883950db2)) (q (w 0x1b4c64f84550896 0x1b843758461060a 0x4041c94ca188c6 0x7ec43f4445888a) (w 0x12641838c989947 0x7b416a86010caa 0x2b5c2578bf70db2 0x1bb4375852908ea))) (q (q (w 0x13841628037193e 0x10b436986af1046 0x1b725fbcca113b6 0x180441b8b5b0b06) (w 0x326616281ed05aa 0x11341b588631701 0x1b6403e893b06fa 0x13845fb86f31932)) (q (w 0x1b9c4ed86af0da6 0x2e2c4bc444d9942 0x1bac1be8b2306ca 0x22942fe84f897ef) (w 0x2ed448e860302f2 0xe5436c806503da 0x120436e8bf71276 0x1bbc411857f0b0e))))) (q (q (q (q (w 0x2af435782c5089a 0x327c22a842d0da6 0x113665089db006e 0x1bcc36981ed1269) (w 0x2e2c36b8411078a 0xe5436c80730d5e 0x208c37380371276 0x113437a846f13b6)) (q (w 0x2e2c4b545fd9942 0x208c2fe836517ee 0x328423789db006e 0x1bc465186ae9717) (w 0x1b4c55e85fd0d22 0x2e2c3778c9f0dd6 0x113665086e7089a 0x10ac1cb81010825))) (q (q (w 0x17dc47e45fd8632 0x21f44994b8b858a 0xb140f686f505aa 0x1c435786d915ae) (w 0xd0c20586d7020a 0xc1436984550642 0x1bac231898508c2 0x1bcc1e184490dc2)) (q (w 0x11ac37289bb0782 0x2e2a190c44d0dc6 0x292a5fbc6f50a8e 0x1b6c3578bf715b6) (w 0x1bcc19084130196 0x118418286d30782 0x1bac4dd8463130a 0x1b8c23586e50dc2)))) (q (q (q (w 0x23fa190c455089a 0x15dc2be854504de 0x151c2c086f29497 0x1b6c52586f51716) (w 0x103420883430196 0x1b4c18289850642 0x11ac23084630dca 0x1bac22686e31376)) (q (w 0xb42190c4550dc2 0x2c318444d911a 0x22363f780150022 0x292e00a800b0221) (w 0x2e2e3e2813d0ee1 0x147a564c4c91591 0x1f8a5fbc4910926 0x254412a4c9988ea))) (q (q (w 0x85423a813d0bc6 0xdcc1e8866092a3 0x14cc19b8165098e 0x126c24f84ed0a6e) (w 0x11d40c18951039a 0x17bc334883b1116 0x85412a85eb1226 0x263c50c4373827a)) (q (w 0x1ac3e543d1801a 0x5400586108bd7 0xb022f7c7ed0022 0x2e642cd42c1802a) (w 0x1e0c09e88008cc3 0xdd61ba860e92a3 0x263e1a18345101d 0xb525ccc07703c9)))))) (q (q (q (q (q (w 0x17943414c9f83de 0x87611c821d0aaa 0x4e4053854d0231 0x5fc25685a30faa) (w 0x4bc010808b008e 0x2e6c12b8675052e 0x1cbc3ed8707042a 0x20b4235879f0fa2)) (q (w 0x18042f488370cf2 0xfdc19845e585a6 0x60c08289cf00ee 0xa5c09780b501ba) (w 0x20b45cd82570532 0x179430085e9106e 0x85415a838705a6 0x328613986e48bcb))) (q (q (w 0x15da2f2c7db0bca 0x1fea24ac4950922 0x744430877d027a 0x226e44d88689947) (w 0x32963be857f0f01 0x30ea653c27514d5 0x2efa654c8dd11c6 0x49c4c64cab97e6)) (q (w 0x16b62d6843e931b 0x13ec38382bb151d 0x11c422a81e7154e 0xc141a185250682) (w 0x2a9e3e987a10722 0x19ba50dc2bf1435 0x19be2ca85470aa2 0x51251cc1531471)))) (q (q (q (w 0x17140e681cf003e 0xf3c4ab41458b42 0x304c24d44398872 0x19542e284b1145e) (w 0x19a427449578b42 0x32b603a81e09827 0x180a657cbb107ed 0x53c0f14a97952e)) (q (w 0x211e1b188469963 0x148a659c0e910ed 0x5245f04cb58a16 0x14262e0850897c3) (w 0x32de33488f509d1 0x1cc265cc40f0b35 0x2a9a65dc1ff03fa 0x2a9e3d0832f05f6))) (q (q (w 0x23f465ec41715e9 0x32fe3ed8c511676 0x2d4660c0dd1151 0x17a441b82570532) (w 0x1f42fa4cc3842a 0x33160198b508beb 0x20b2663c1e71515 0x332e03e8cc99382)) (q (w 0x34427d8a710aa9 0x1f642cb859907b2 0x277c22d80f70d06 0x1b9405d87070b4a) (w 0x84c0f2812f04b2 0xa640bc81870416 0x1cbc3cf89d5125e 0x180441b85e90f9e))))) (q (q (q (q (w 0xb4c30188a50b76 0x139421f40d1856a 0x332c0684ccd8b32 0xad43b982d30c02) (w 0x160429487731942 0x3463c5857f0fae 0x16143eb84830bc9 0x77c0f38a131382)) (q (w 0xa5c3de812f02f2 0x17a441b8cc31736 0x85415a82d30c02 0x3443b98ca10fb6) (w 0xe7c3de40d18f16 0x290e22a8a428bcb 0x2d52661c58113a9 0x1940f04b558056))) (q (q (w 0x333e26985249997 0x33463ec88bf0a49 0x2482669c1ef1571 0xcdc263492189f6) (w 0x1b0266ac49b093e 0x17644344cd783da 0x23941c1830499b3 0x11e42f148e58a46)) (q (w 0x168c2d086510a06 0x2f1c10a82130b3a 0x20dc33285cd052e 0x3364300813b0262) (w 0x17360c182b510d2 0x127c25d838b0629 0x194430d847b0936 0x16742d185a50b42)))) (q (q (q (w 0x17a432a8259003a 0x5ec10a820b0426 0x2a2422686010302 0xad4509886919b2) (w 0x1f443cf8ca1027a 0x7666b84e10e5e 0xa5c10a857f0fb5 0x180441b82b50ee6)) (q (w 0x1534299420b90d2 0x168c329811908ee 0x4ec098808b0b4a 0x253410a8b9b04ae) (w 0x6040bd857f0fb6 0x17a441b86790416 0x1f443cf88690c02 0x138415a87730e5e))) (q (q (w 0x1dcc66b801d1942 0x22e6508cd8803b 0x22c09e8ca10b99 0x743eb818319ae) (w 0x1dcc39787d10f3e 0x763c580d10eb2 0x612045c4cb0609 0x175c1d940d18306)) (q (w 0x152c299413b879e 0x5ee328811908ee 0xa6a0c0c3e311c9 0x20dc31f88a5199a) (w 0x1cc20c2c6010c06 0x2b4a105c2870512 0x95e29185250a1a 0xc562bc89210a4d))))))) (q (q (q (q (q (q (w 0xe2e1318a450a85 0x15641c5822304d1 0x7840c787310b8e 0xece0c182968717) (w 0x2c2a23dc8a51501 0x23614d8297011a 0x99c5f98a8b16d1 0x2eaa25dc15116f2)) (q (w 0x14da2a5cba1048a 0x2fcc5a545cd88ea 0x186e0bb8a328baf 0x180414088370119) (w 0x45e0c182d5022e 0x23963c5858513a9 0x11d4504866709d9 0x253614186e49243))) (q (q (w 0x20b43008a1385a6 0x28ce3ee878b056a 0xb4c0f3826f0975 0x9b2540c2b515be) (w 0x24d4383453f8a7e 0x2a242c287ce9513 0x245c2bf87db0fba 0x180c452859509f6)) (q (w 0xad4509878b056a 0x1b92544c7dd0f16 0x1654415856d04fa 0x180c30288a5103e) (w 0x12c439787d10f3e 0x2b4e0fd86c084fb 0x2a243ec827d15be 0x1e2c15a857f18a2)))) (q (q (q (w 0x2c7a13ec7d50fba 0x1f4c2c089c11642 0xcd42b54a898f42 0x140c34484390932) (w 0xf3c048821106f2 0x4fc05389330b2a 0x199433c88a5103e 0x180430186050caa)) (q (w 0x3144509809188ea 0x1f443cf8a890fb6 0x1f743c582b50e5e 0x9f43eb87d51466) (w 0x239c0f38bc88873 0xb4c0bc860703c2 0x1b944ea8283125e 0x1e2c15a89c100fa))) (q (q (w 0x1a540fa89568cf3 0x16545088adf156e 0x1f6c62884750122 0x1f6427e86790b02) (w 0x1f5413e87d70872 0x94439787d10f3e 0x743ee878b056a 0x1c1a048c7591466)) (q (w 0x1f3c499827d88b6 0x10e62bf85850fb6 0x275446482831759 0x1e2c4e0807d0dca) (w 0x16046294679803a 0x229421c86791267 0x28cc0488a810c06 0xad400e87a10eb2))))) (q (q (q (q (w 0x1e2a048c7dd0f16 0x245c08b44399986 0x1f443cf84fb0a06 0xad400e82510e5e) (w 0x19bc2f141178f16 0x7ac0f486690d2a 0xa6c49585f9106e 0x45c21c8183056a)) (q (w 0x2b7c2d58bcc822f 0x2a243ec81ef09fa 0x2443ee878b0faa 0x7ae2bf87d71466) (w 0x14a439787d1022d 0x10e449541178f16 0x125c08b87d903de 0x15fc3eb818303d6))) (q (q (w 0x24604887dd0f16 0x1e2c15a894d197d 0x7ae2ec8ade822f 0x2463ee8091022d) (w 0x28f429184ef154d 0x29ec38341178f42 0x215c34a85af0c8a 0x1f3c08b8cc90b36)) (q (w 0x2ae40f387db0b0a 0x2f9a08bc78b0afe 0x1f4c08b84c9169a 0x45e2bf80910f42) (w 0x45c3ec8ad31571 0x14bc22041178f16 0x116c34c83490b2e 0x20dc31f88a5072a)))) (q (q (q (w 0xb4c30086030e0e 0xad45898c4904de 0x27543e7857f0fb6 0x45c2c289c100fa) (w 0x11322d5c78b003a 0x9fc099805f00d2 0x16dc2e085b3015e 0x280c1ab861d0c42)) (q (w 0x1040d9852f0882 0x84410c83d906f6 0x3e449585970b32 0x239422d869901ee) (w 0x18fc2dd88a50e0e 0x2b7c3008603106e 0x16143e7888719ae 0x1cbc3e8857f0fb6))) (q (q (w 0x1d64270878b056a 0x1652020c1170b56 0x13f43ec405f840a 0x2be4ea878a80d3) (w 0x45e15a827d0309 0x30ec0a380710715 0x9bc325868d1956 0x2b7c1698a8103ce)) (q (w 0x1e842c580af022e 0x74048878b056a 0x45e3e780410fae 0x335c49584390b15) (w 0x1e2c08b87590306 0x294a08bc0410fae 0x148c18a8c15095e 0x149403485948267)))))) (q (q (q (q (q (w 0x126c25785790a8a 0x4bc35386950cb2 0x1f546558475105a 0xb4c54081e704de) (w 0x16043ed847f15be 0x1e2c15a87a10eb2 0x1043eb801d0122 0x13ec5eb4069822e)) (q (w 0x1f64668852308ea 0x11fc56f81e703de 0x1f5c048878b0fb6 0x45c03485810082) (w 0x165c1ec821c80d3 0x229414c808501ee 0x180430188370b76 0x30bc62440f788b6))) (q (q (w 0xb4c0f3826f03c2 0x14a438380f715be 0x162c057807d0dca 0xad412887cf1382) (w 0x1a402085650f16 0x2eea057c01d0122 0x11c207bc07d0b3e 0x2fba08bc57b1486)) (q (w 0x262421881858796 0x45c0d9c7a10fa6 0x7fc1058c371876 0x45e3d087d303fa) (w 0x81630086650711 0x82c644897504ad 0x45c09987a10fa6 0x3dc3de82050fb2)))) (q (q (q (w 0x180c45286010caa 0x1f6c3eb87d508ea 0x21da07bc01d0b02 0x3ac0778bb71816) (w 0xad407b4117803a 0x3de2c081170f16 0x4ea099c9330039 0x4fc2cb81190432)) (q (w 0x244c45281f3014e 0x151424d86570d82 0x1f442be857b095e 0x11d43c582b50e5e) (w 0x1e840d98c3a8277 0x30dc6448baa827f 0x2bac09d813f13d6 0x32ac09781470dca))) (q (q (w 0xb4c0f3826f02c6 0x4cc3ea80f715be 0x10dc2c087db022e 0xad43d087d3015e) (w 0x1f5c00e80910f16 0x24aa048c0690082 0x11b2057ccd713aa 0x86436085a500d6)) (q (w 0x10c00f8837052e 0x24740f587db0c02 0x335c2c08adf1256 0x1d640c180af086e) (w 0x1043eb80690122 0x1e2c397879f056a 0x1061a6894e803f 0x2182034c1470e99))))) (q (q (q (w 0x1c52048c183170e 0x1ac0e740af8a8e 0x45e0f6893e81ef 0x100a099c8f51015) (w 0xb5a09dc2dd05c2 0xb14382413f83ee 0x7ae03d81e48367 0x3212102c4d10955)) (q (w 0x300c2bd420b87d2 0x20b4300828e8433 0x1adc13986ae843b 0x17dc4f786da84fb) (w 0xd5e0f786a0862b 0xdee09680111495 0xe2609e830d1079 0x147a160c7f50581))) (q (q (w 0x9d435b438b89aa 0xb4c0f683d98da2 0x13cc554443985aa 0xb14389444d80aa) (w 0x1e8c3d487ae88db 0x39c382447f85c2 0x5343a644d18f7e 0x14860b685208b57)) (w 0x4bc2d9c26f04d5 0x2dbc1d105ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80273610948624),(14,117660227911766),(15,14362820694),(23,68915671629080378624761991),(26,891813343278465159),(27,14630510679),(32,109411771653779054783848495),(36,247610677466957843638193053736),(47,14020647011080978899004),(48,594281948544548343330377121930),(51,1035947225669755014),(52,73146875104243433854066857),(64,4464621029226292051993),(66,85837127803408787347546131),(69,72846414748464776323104962),(70,52174511276858908223245567086349860904),(72,32340979549718945017839630),(83,13651113095330943262770),(85,136905372827849),(87,133049028091932),(104,3948026603128125538351),(106,1049465171377447046),(107,113262180835386),(108,423364206314962958),(123,11142189231282564972561),(125,75264044963703209294151819),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(139,1441218404903411729),(140,14905419600110310195234),(141,873791246241448070),(142,873793445264703622),(143,873797843311214726),(150,107214464712872),(153,1116989472665108589),(154,3800452647788931833870),(157,1540282755446235158),(159,175925618876433),(161,10846928735012546469894),(162,411078048925814595148352666896638757109794),(171,819750800968704134),(172,1035923583082487942),(173,1035927981128999046),(174,1035927981531652230),(176,837769048171569290),(181,127243279689435022388150280),(189,549957784193497929607120731413282958934050),(192,8892357585753643434160),(194,599229175598909293377459732619),(196,10994520702001000833034),(197,10994736874783114616842),(200,1058442681200779430),(204,837765199746654346),(205,1053944579064430763),(206,1053937981860438154),(207,1053944578930204810),(208,1053944579064422538),(212,133604085973038),(217,13825065021),(218,126034501461787381667807244),(220,103915594293390),(225,132503836164269),(245,932341341542989959),(257,16107577518),(258,1121523314097201318),(261,1103503417291497651),(268,9187568541327712297144),(269,51681006338090),(270,51680804986897),(278,837769598330101906),(279,56826413423925238221193362),(280,1089973376486105234),(287,126034796609696959604080660),(299,75264524628591470422917293),(318,12214280208),(322,6789226075725338370219),(326,16644513974),(327,175925618925585),(330,7505387856700126030729720984199195),(334,423370803921633306),(350,163425616307353245215308726278),(352,1089970077414260850),(355,1548474),(356,4746653366473757432138642799214726),(364,4169446095850024706065),(375,837768498281513018),(376,14499591248083033849922),(391,11677712430),(394,16644489273),(395,2069053393575331976329668780900358),(400,14831837208),(405,963883583378350214),(406,1035941177416278150),(407,8486466158039662133442),(408,1035945575865442438),(415,8412526042313250930856),(421,2028466290842674116885172300431366),(423,136903627784342),(426,7158129430352400441490),(427,62128715694127),(435,1053962173398221003),(436,1053955576194228362),(437,1053962173263995018),(441,163354646046384696539016463816118745096239),(442,2028471242602572963435951522136070),(444,1630361895557636173),(445,1026919682631098536),(452,284758551601764819940420280367),(453,136905372827817),(466,109412029912708484048576559),(473,11585037196439035723823),(474,282280555275775397087943393298),(475,133055739748507),(479,112163609231406),(483,1089990970954121427),(484,65894427117316265315844242),(485,1089988771796639890),(486,1089990970819895442),(488,68916926151810173283926151),(490,1035943925054292115),(492,136351656124432),(493,842269348727054478),(504,9039931538342447481026),(506,873797845257437327),(507,8523413693231168536710),(508,101716571013289),(519,1950091627960025114),(532,9187505488733838868674),(540,1441288232414707759),(546,8154447284910385840279),(550,130305953980587),(556,1121529912375042229),(566,16107044925),(571,194620672491619),(572,194621209362531),(573,1878133547576557628),(574,995415378779332754),(575,1053962165746786371),(576,16242229475),(577,16242262243),(586,16711983320),(592,1121528813870399686),(605,8523269561548874842287),(608,118209245298823),(609,2271889873848535090615370251567138),(610,2434149150677748454006948261855266),(611,13282196226605859799080),(613,132506856513737),(616,981897973699403803),(620,1117024664621465800),(621,1080992019110232232),(622,1117020816129196200),(623,9150666051479267508390),(634,16242204843),(639,824254950485901447),(644,2271899778577775211286597128749090),(647,133054732320881),(648,131957302050988),(649,130307833176236),(656,1085497268139008167),(671,1094499516303065238),(677,616567288431679170616388640935),(682,13724918087124272185396),(685,8966135550450710519986),(687,136355885498580),(688,134706416484532),(689,136355885252788),(717,3539038),(718,14351864145614343323654),(719,120410415939723),(720,14315123789751604543522),(721,14942159955973048975366),(722,15089733908562725388294),(723,15089887040847405711394),(724,4464630029828544200733),(725,73148535320217816925634729),(726,232760536037143348928926007322),(727,3547451),(728,8855094756801476419601),(729,100616455241785),(730,3481873),(731,96725208226832052948164622),(732,3449113),(733,3416349),(734,14056963983500848717912),(735,14499591230488700059682),(736,14647165183078376472610),(737,3187043),(738,3186983),(739,9187573042176412975271),(740,2028384577127457100133599765872650),(742,13651108587333000773682),(743,14647165200672710262850),(744,977399329055998120),(746,69823066965553753801965702),(747,8633913992795529773222),(748,1445681871819456550),(749,18136064235225958058344462),(750,616567892894588977933123772566),(751,3547439),(752,282280554095039643588122443794),(754,963883577538953233),(755,14942313105852063088706),(756,3383607),(757,8929151935873978343439),(758,3449143),(759,1035926881885814886),(761,3547447),(762,129207314800815),(763,16643465271),(766,14430101705),(767,80273610948675),(773,3547457),(774,80273610948709),(775,2028448957264014187361744988487686),(776,1035908187906162790),(777,1089951383434608754),(778,1080944184179867760),(779,15052993570294320398402),(780,247614002861602096447494873094),(781,1040455771153162409),(783,80273610948636),(786,3481935),(787,3514703),(788,131955221282874),(789,1711431637659377756),(790,9150648038178524889256),(791,1116972981198831736),(792,1053922586415644778),(793,3383639),(795,3449175),(797,3514711),(799,3383643),(800,3416411),(801,492728548786953075409384194062),(802,3514715),(804,125903880405126),(805,15705358563),(806,423371354281492506),(807,136355079839911),(810,3383655),(812,3449191),(813,134706416525492),(814,2941275),(816,423364756406353958),(818,3383659),(819,3416427),(820,3481963),(822,896376796195283413657660768326),(825,3088753),(826,4243016880121228533786),(827,122408203798455938494070850),(829,35063091988392191936053318),(830,3449203),(831,284755831186615783449415794710),(832,96217066496016),(834,132505983885488),(836,2454431560583041301546289728946210),(837,130307833036972),(838,133603012305043),(840,74962293200719308780036296),(841,74962293200719308780044488),(843,1121523863249158325),(846,8486488679886425268418),(848,6308724784),(849,3039553),(850,113809789468811),(851,3440734),(852,3473502),(853,4243215057748501389391),(854,8634116677871190270156),(857,4464634545524142047326),(875,80273610948632),(892,837771247530205330),(909,63777848918064),(911,819735405792378934),(912,837749804301860922),(915,824256598411174023),(916,1026919683100868776),(918,927821796849270862),(920,963869287847886934),(922,981864992377716826),(923,175937967996988),(924,409860005442240541),(926,409860005039570973),(928,175925820325917),(930,100615380738099),(932,121510733406406),(934,8929061902373466046630),(938,1040453024655990985),(939,1117024664621359281),(946,8855491099959648714766),(980,481935743771099215),(1031,1094495120471548102),(1032,11677868081),(1033,196819561537603),(1034,196819561537571),(1035,136347495833649),(1036,1445712661903589414),(1037,113813010866315),(1038,6308626461),(1039,3449209),(1040,3088705),(1041,118761685901447),(1042,175929444204561),(1043,1094503917571219657),(1044,3383599),(1045,13872496542763753201752),(1046,3383390),(1047,571996609764109550677930729494),(1048,13893189647),(1049,1896081971361808440),(1050,544998783139381304),(1051,3383611),(1052,2028448957264014187371642338213922),(1053,3481959),(1054,4243233078744483151910),(1055,69519986937908557633470598),(1056,544992735825428536),(1057,4464634545523806421080),(1058,1855549574715605048),(1059,8080624277619236724887),(1060,73148055835466941607329927),(1061,127008023109834),(1062,74962256293719262832951494),(1063,113813078196363),(1064,13892804747),(1065,1058448728514674830),(1066,175929444204591),(1067,3506270),(1068,131948912025659),(1069,13892698183),(1070,100617260548135),(1071,113811266068646),(1072,11142315338119512449038),(1073,118209782169742),(1074,1396182408629731366),(1075,4237642502641024136902981601790237691821367330),(1076,175925820325936),(1077,136355885252793),(1078,36574175489444981777039408),(1079,837771247731761298),(1080,2629947),(1081,1044962122311065775),(1082,963866537121988686),(1083,963850593868234838),(1084,819733752497750062),(1085,6715272446999947296814),(1086,3121473),(1087,508965587872251933),(1088,1032498819066746058076244385818),(1089,4280068013498871275549),(1090,968374534997622918),(1091,119861129502799),(1092,968374537145409671),(1093,3481903),(1094,1053941280395296874),(1095,279806791038641791436639821838),(1096,981902378725531702),(1097,125908712865887),(1098,544999332492312632),(1099,247725470517501974),(1100,75264155684704447117074579),(1101,3984911084076289949744),(1102,68916704768357243050016915),(1103,1117010361103884343),(1104,1117010367546572857),(1105,1040432131183337622),(1106,3416445),(1107,986407080079573139),(1108,113811198787734),(1109,113811266068650),(1110,14315123807345938333762),(1111,7932924192900087103622),(1112,102814740168794),(1113,96217603424395),(1114,102816082477195),(1115,14430003350),(1116,270242369075724302),(1117,9150283194377475915866),(1118,127008023109774),(1119,9187528005075795230806),(1120,136905573990457),(1121,1035945575462789254),(1122,842273747109200022),(1123,1044962120432017583),(1124,1040432130981970062),(1125,1053962173465329862),(1126,8929260079443331440723),(1127,126456320278589),(1128,133053390143549),(1129,842269348726947979),(1130,11677442094),(1131,15704342589),(1132,15503745190),(1133,13208413754460270542886),(1134,102816149790859),(1135,972895731307430035),(1136,16711983288),(1137,102816686727315),(1139,3481969),(1140,36574249303445074409619530),(1141,15503843463),(1142,16174678121),(1143,11585037195888474431514),(1144,252227970566242318),(1145,252227420206276622),(1146,16174678125),(1147,118211392684167),(1148,101716705263788),(1149,1695939),(1150,63777848918072),(1151,63777848885277),(1152,3800281511003024400398),(1153,4464621029226762141752),(1154,113809588076679),(1155,4464634542775094444088),(1156,270248416591085594),(1157,118210855911559),(1158,3122240455364105195389349438561857214248787978),(1159,2028404384168011861222355525255174),(1160,2170465435547780508135207559380998),(1161,3416435),(1162,3088755),(1164,11142315338119445266446),(1165,16175136877),(1166,270242369075757070),(1167,481917598875918350),(1168,4243233078744483184682),(1169,113810661818503),(1170,1666398390298755122),(1171,972895730904776839),(1172,1053944579265749130),(1173,32438814588954),(1174,270248416993689626),(1175,32439351459866),(1176,9150422825756194070571),(1178,544998782937727005),(1179,14430101639),(1180,10335928343),(1181,13893189807),(1182,13893189767),(1183,175929981067312),(1184,13872496541113814548536),(1185,13651108582383788974135),(1186,118211393175753),(1187,1089984367642452046),(1188,32644945174211963790794778),(1189,96218677321870),(1192,9150620988537844391975),(1193,133049028091920),(1194,16175136817),(1196,1612416766616289350),(1197,113261912399926),(1198,16107552817),(1199,13872496536164938219545),(1200,16106528815),(1201,1396207697464320022),(1202,1711429987989159996),(1203,8043744287073070301279),(1204,8412683686994054316182),(1205,118211393167510),(1206,1745107),(1207,1026938926433665174),(1208,120410684440718),(1209,8412710713540291920066),(1211,118211594215559),(1212,8412710711340798935190),(1213,113813010833543),(1214,118761685573767),(1215,120410952851598),(1216,131953543487656),(1217,9150670557827942875336),(1218,1026940026482163906),(1219,73148055835488931839885447),(1220,1121521666105114818),(1221,16174129201),(1222,16644513965),(1223,1094502817254269129),(1224,616567288431679170618536394952),(1225,1026942225773822146),(1226,995415928669397142),(1227,13872496542762007986201),(1228,13872496542212252172313),(1229,75264635363109006095352008),(1230,9187559531376926834827),(1231,129204361674891),(1232,13893157015),(1233,1914089222441615402),(1234,132506856521932),(1235,13893189827),(1236,113813011087535),(1237,8043744266731232739423),(1238,8486326530506415587462),(1239,125908712800351),(1240,16616688732438838669006218255830958086),(1241,1117012568180719711),(1242,8043708237934213775455),(1243,1121529363693240532),(1244,981897980679020598),(1245,119860592631832),(1246,131956025802831),(1247,1094477526070509718),(1248,119861130412127),(1249,125908444364895),(1250,7896134285344537362527),(1251,968382784086392978),(1252,117661570195551),(1253,1053959974374162527),(1254,117661569376272),(1255,963883581632667694),(1256,1080981572138434655),(1257,56826413423925238221193367),(1259,1035947775424774239),(1260,981902378188660782),(1261,119861129502744),(1262,100067235536942),(1263,14020034461607131578397),(1264,1080983771698561119),(1265,977398780709625990),(1266,129207314800838),(1267,1121530462063894697),(1268,136905573990569),(1269,101167352160403),(1270,423388948615282714),(1272,8486321992267675230262),(1273,21475295261),(1274,1630365194696540234),(1275,136905372786864),(1276,16174096433),(1277,13873036977466138624049),(1278,129206509478086),(1279,1085496168627863773),(1280,1040449725517127830),(1282,1085494518957400233),(1283,1035925232752582790),(1284,3407966),(1285,544998783139414076),(1286,63778922938460),(1287,113257281159185),(1290,247724370334785558),(1291,423369154989801494),(1292,118761685926023),(1293,1842027227269890082),(1294,1802329),(1295,1950088878576943126),(1296,69521204589670402503540930),(1297,75264635363109006095343816),(1298,16711909591),(1299,119861264679116),(1300,8486331036855090659496),(1301,1117013668229972168),(1302,15906570445),(1303,13208413754460270772294),(1304,950360688727310483),(1306,1121523315976364201),(1307,70126220951341723301773506),(1308,1040455772629491847),(1309,1121530463808970968),(1310,8671005660219421860034),(1311,1711427238203187229),(1312,1080992019110232231),(1314,119861331779735),(1315,7302553858654636807934968194465862),(1316,75264118741673954950840514),(1318,16107814940),(1319,1040450275608510671),(1320,136905372827879),(1322,544999332492058649),(1323,101167352135815),(1324,13356375032561155268650),(1325,1040455770549117063),(1326,3984920108318981578781),(1327,299615645683329272013247643682),(1328,9187573055923462799573),(1329,1855615545748684825),(1330,1053937981860438159),(1331,21476286524),(1332,238060442583100),(1333,6308692016),(1334,1094492920239800467),(1335,1044962120163614886),(1336,1085497260689260600),(1337,810743601982406702),(1338,119859250946183),(1339,29058629688),(1340,1040449725516931207),(1341,940939013525358918276846411805),(1342,6308691997),(1343,6308724792),(1345,1044962122311327951),(1346,1035945575932559499),(1347,8486466158039527440518),(1349,96768768532615),(1350,579425459663930110101102878920),(1351,486439341317906480),(1352,14020043460559512240179),(1353,14020647011079904788537),(1354,279807395206457740615961870370),(1355,176479401771068),(1356,544999332492304409),(1357,544998782736490521),(1358,73148498570860252624249006),(1359,797203662216323101),(1360,118211594018951),(1361,8929206035155875692742),(1362,8929264583050610270409),(1365,118207567044679),(1366,13318999609771288756258),(1367,208928684867637),(1368,7158160953349493571718),(1369,27649310768),(1370,101167351947411),(1372,6308716592),(1373,1035947225669820618),(1374,14832845001),(1375,14765711561),(1376,111838699131638170830815314),(1377,1094477526137757831),(1378,2150183021712667094620374800023562),(1379,75264561522081818073440455),(1380,75264524642109965081100456),(1381,8929061901822569136274),(1382,1089998115900416135),(1383,136905574121529),(1384,132506923630797),(1385,117655328178225),(1386,70126220951343373106135234),(1387,9187568547375831818456),(1388,75264561580636860640370904),(1389,1121529364297220297),(1390,21475319864),(1391,21475319856),(1392,132506721919145),(1393,14315123789751940145186),(1394,522480785271013458),(1395,13208918158718316372038),(1396,842273746773524627),(1397,175925820301337),(1398,134706416484541),(1399,1121523865061089449),(1400,1121523315305275561),(1401,97318457401512),(1402,1769565),(1403,14295613486),(1404,1121515068766748853),(1405,136903627743435),(1406,1103514961828012178),(1407,9187564044322335940742),(1408,15089945614031377539106),(1409,1666395090622799925),(1410,819754099772031030),(1411,8929206035155875651785),(1412,13208413748962376736809),(1414,819750800968704143),(1415,1026942225639629000),(1416,8855486620551492485288),(1417,129206508961931),(1418,1094493471136735379),(1419,132506856521931),(1420,9187564043225576104141),(1421,75264524655621865488351426),(1422,1094493471136465043),(1424,133606837706953),(1425,1026942225236975816),(1426,9187564043226314367183),(1427,544759813907237043329574289551),(1428,1612345298024734790),(1429,66499000698578623949652118),(1430,1089990971155439762),(1431,1040450275608486035),(1432,74962256293719262833090758),(1433,100067437764751),(1434,13893181575),(1435,12618090910408166268950),(1436,12618090910408166268998),(1437,544998782736498744),(1438,8966090515553747280019),(1439,12214313014),(1440,1666398390298886226),(1441,1085463729074946190),(1442,981904030141407378),(1443,8486322025257252274310),(1444,8633913992245169733770),(1446,75264524660127665212825794),(1447,1044962122311000233),(1448,13893157039),(1449,4464621029226359226415),(1450,1049465169229701263),(1451,1040428282691272873),(1452,74962293182703810289180872),(1453,11585037213481465929757),(1454,8117553796213210955915),(1455,7969961822627082592394),(1456,1052283189531956009201350492207),(1457,1950085030084952078),(1458,3800277003003874123790),(1459,73148055835491134084399250),(1460,873796744135131270),(1461,579425458483194356600140841094),(1462,113809520967819),(1463,8633913992245169840270),(1464,1711431637256339501),(1465,8486470663288824971407),(1466,8486470663288824971398),(1467,69521315270132641979064454),(1468,1040432681274695830),(1469,7158124910807975280774),(1470,13893132463),(1471,118211392954503),(1472,968387731553378443),(1473,981902926401323098),(1474,8523413684433464967302),(1476,175925820260381),(1477,8486430115490425069607),(1478,1040455773166624934),(1479,69823804979453883109982342),(1480,599232499111764944048062873734),(1481,1062978720112394410),(1482,837731656990597167),(1483,1878064824006098994),(1484,96218677297287),(1486,125908511481958),(1487,977399330801049742),(1489,109415424518961254791659562),(1490,8486339975326613233703),(1491,1876080),(1492,128107534688406),(1493,616567288431679170616388649127),(1495,599232499111764944048062873743),(1496,127008760782983),(1497,1693419988063158328),(1498,175925820252177),(1499,100615448510550),(1500,117659959222411),(1501,824243403734728790),(1502,14020043469356679004211),(1503,873799495061913738),(1504,1053944579802652841),(1505,1085496166949920910),(1506,1121528813870399654),(1508,13577348635934797389872),(1509,1089990964712218714),(1511,4243016879569727856662),(1512,1121528814205984944),(1513,136905372336297),(1514,132506721837225),(1516,104576031423286146071388186),(1517,14631502025),(1518,4908912642396202648349303235002568),(1519,1117024664621359272),(1520,1121523315976298665),(1521,1117010367546597430),(1522,7158165463545855164550),(1523,1121529363693338840),(1524,986394982230483078),(1525,1103483076057931942),(1526,6752183951195412414550),(1527,986403780873633931),(1528,70428415467721786926940354),(1529,96768768655499),(1530,128104850071694),(1531,1974501),(1532,7932942225440269975638),(1533,8597218683924583137414),(1534,8634058125027780444298),(1535,13087760490),(1536,6457112607209724887118),(1538,1085496714558021774),(1539,9187568539678377894089),(1540,51681006321693),(1541,73146875099735434166681735),(1542,10334953487),(1543,13208386729564038815782),(1544,128106460790951),(1545,1914089222441812010),(1546,8744810635517526139046),(1547,614091106010991057464523587752),(1548,13208337187767973437478),(1549,1058457524674879630),(1550,599232499111751435999570624679),(1551,16175112368),(1552,851281496925184150),(1553,69521204589668203077222534),(1554,8892384588107202551974),(1555,101167351849095),(1556,1878063174201868348),(1557,4746653365566915461945481910894726),(1558,4746653365566915461932287771361414),(1559,113810930253963),(1560,100617260679315),(1561,126457662546022),(1562,136353267253361),(1563,8412544060559849750675),(1564,1121530463808970936),(1565,7158165463547801387146),(1566,7158160955548516860042),(1567,9187523484988258820246),(1568,14020070494802264154141),(1569,9150675058121249792105),(1570,4624869764775942602002249773301894),(1571,1116991675178483832),(1573,100615649910926),(1574,878302542450212950),(1575,16309338339),(1576,1089988765688963158),(1577,73148646203360735290384559),(1578,13355924648408021327914),(1579,1085496167889240236),(1580,13651113095330339184727),(1581,20106601897586539520666268628722851846),(1582,136355684065397),(1583,1117005965339533329),(1584,133057014775922),(1585,124806650757288),(1586,8412557571359201657000),(1587,564559297457987292910505246854),(1588,134706416476340),(1589,1090003059340124272),(1590,136354072559709),(1591,133055537627229),(1592,2028392006581302911773276692037642),(1593,73752297262757529670533266),(1594,1117025760709615670),(1595,108203325485551235583762502),(1596,5050926655077383331691285249196232),(1597,932356185419800747),(1598,13872496542763753201720),(1599,68915671629080378624770198),(1600,2292159898610742275262896285294626),(1601,16242204859),(1602,1103498469489172659),(1603,132504909906093),(1605,6936818046012461760659),(1606,1085495065290563751),(1607,968375087236792467),(1608,1040432681274720431),(1609,132506654736553),(1610,1121529363692978356),(1611,1040449723772100783),(1612,8486484121854260568154),(1613,1121521114201645228),(1614,423381800648753166),(1615,175929444237359),(1616,117653516001335),(1617,747786514375139103323181146126),(1618,100063209406518),(1619,66526762164272),(1620,7158178974896976429231),(1621,7158165463547868733606),(1622,932341891634380939),(1623,8523413693231168536719),(1624,824255500577259655),(1625,7896048721899419648086),(1626,132506923409584),(1627,15680817926927519858730),(1628,423371354281426970),(1629,8892294512816187367510),(1630,761945),(1632,113811198754843),(1634,113811198894215),(1635,96217401974833),(1637,96768768688143),(1638,7708172336237054321208571025776666),(1639,136905372541104),(1641,62128715685935),(1642,891425031574052344718489354278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a2f1c4c90af9 0x11b22fcc2eb05ca 0x1ada30ec2d310aa 0x24c4403462183da) (w 0x19be15986b08caf 0x1c4233cc417166d 0xc3424f4699869a 0x245e4ac857c91cb)) (q (w 0x24c63e384fd0f91 0x24ce3b882750f99 0x25365828275188d 0x4400580150c3d) (w 0x2c00a8614929f 0x1e8c41c49578022 0x30e24acc7df0e66 0xea430749758ab2))) (q (q (w 0x27560db837a8753 0x1e624f7c13d181d 0x1fdc403880d06e6 0x31f440343738f72) (w 0x201a501c7fb1006 0x1faa508c7990306 0x1e64403871716b6 0x1e540c188029427)) (q (w 0x176e0c185da9467 0x2592521cb950f29 0x2c39a4a4b8d2a 0x255a529c0150022) (w 0xc343fe49578fe2 0x294e3f08a529503 0x2a263df806b0d85 0x1b0c54481f103a1)))) (q (q (q (w 0x2cc42094aa78fce 0x31406681149553 0xc8c5ce8aa8956f 0x2a94423884a9553) (w 0x2e74598884d149e 0x211e26f84970646 0x16aa554c4971551 0x13f41d245ab8246)) (q (w 0x2c1624884a6874b 0x319a585c3230825 0x2c7e008812d0016 0x212c291837f1195) (w 0x10244f14b4b8646 0x2eac3a649e38062 0x30743a64b5b91c2 0x31ac0534b879452))) (q (q (w 0x28325cac8091006 0x1c344a74b9b89fa 0x2e864b287e6929f 0x2eae5f28155177d) (w 0x22f25b6c07316d9 0x15041364bad80e6 0x240c30a4bc78056 0x1b3a5e6c6110c5e)) (q (w 0x4c62645eb8bd6 0x2fe61f68bf897af 0x28f234ec2f50d39 0xa1c61f4a3d85ea) (w 0x30761238c209807 0x1722262c4890989 0x42463845c98212 0x122e24585089843))))) (q (q (q (q (w 0x95a284c10b1361 0x11ac1c442578252 0x26c62348c9c8713 0x2f5a2a5c8e10a95) (w 0x11a45ec4bd7802e 0x226e15a889a97b3 0x602233c4670cfd 0x31c5584181983e)) (q (w 0x202c5ca87fc8cff 0x2e5603981129563 0x3fc078884917f1 0xb45b348498196) (w 0x6ec1bd4b679542 0x31260db819c987f 0x1bc2626c5e50fb1 0x1b02507c6af141e))) (q (q (w 0x82c2384c4d989a 0x28cc0f886ca8417 0x11d423341f18306 0x1e3422d86fe88cf) (w 0x2cdc18687e298cf 0x13f45e44c718802 0x327609d879e9913 0x32fe3eb84210ddd)) (q (w 0x330e38780e70fc5 0x19ce5e486731055 0x19ca415c2270225 0x137a339c4fd0a8e) (w 0x10843784cc982a2 0x1e44210867299a3 0x1b743c587970f2a 0x236425d46738f26)))) (q (q (q (w 0x305c291478b82a2 0x165422d80ae91b3 0x305e2ca8bcb0b32 0x236266bc0751625) (w 0x5c42eb4cd98386 0x186266dc52511b2 0x202a30cc49b0046 0xe7c3654cdd986a)) (q (w 0x2e1a670c7c719bf 0x18c23a6c74d02da 0xe7c27e89310b3e 0x153441c4ce39792) (w 0x28fc2ca837907ae 0x31ec5c943798576 0x1a6091806898f7 0x211a433ca9510cd))) (q (q (w 0x2a0c5c68aa902e2 0x16c62d8872c908f 0x3102554c45b0f7d 0x118c0454c4188b6) (w 0x1ff2045c58508c2 0x5e414b4ce59866 0x33a61138c8e99cf 0x2fca675c18d06f5)) (q (w 0x8ac6474ced828e 0x229e06288a699df 0xe5a678c28316a5 0x3144d64c2b9856) (w 0x22d430a4cf3844e 0xab41554cf591c6 0x1cfc3d78a9499ef 0x32066408bc8952b)))))) (q (q (q (q (q (w 0x2b2a67cc8d105a5 0x2ba267dc26d0142 0x2dea41fc227107e 0x3a430f4cfd96fa) (w 0x176416a4cff81da 0x3b407486148bb3 0x3ac5db88ae9a03 0x341603888629a07)) (q (w 0x18ba683c0c11151 0x308a684c0e901da 0x308e1e682fb07ba 0x342e085810d0a6d) (w 0x173240dc0551035 0x308c5ba45cd875a 0x343605a88b29847 0x218209fc281027d))) (q (q (w 0x7fc6764d0f83da 0x1bbc68786ae99db 0xc041bf89829a1f 0x3446465839105f2) (w 0x77a4cbc283132d 0x30f2689c1ff028e 0x2845184d158202 0x345e1ea8b909463)) (q (w 0x2d445988a906d1 0xfb40778d029a33 0x346e23a8c549a07 0xea268ecbb50da1) (w 0x1d1414c43a9875e 0xebe30485fb05a6 0x2d222fdc4170821 0x16242c28acb0052)))) (q (q (q (w 0x182600480070b02 0x182268fc1831255 0x11441cc4609829e 0x18616380609a43) (w 0x2456580331a41 0x34862c080c700f2 0x17640c185851395 0x1e2435f82b303da)) (q (w 0x7c097846b0e0a 0x273c06380091596 0x182630485811a42 0x181c452805f16c1) (w 0xb1427e82d50c06 0x3c4304405f83de 0x2d860048aca8c13 0x10b420884491449))) (q (q (w 0x9b2224c609019a 0x1e400f82a71246 0xdc00389c112ce 0xedc51246098892) (w 0x104c0198a75137e 0x1824066842d0822 0x160456544498892 0x2406381050056)) (q (w 0x8241d946098892 0x4bc300826d106e 0x26fe0c185d905aa 0x1822690c3591311) (w 0x1e45dd46098b12 0xdc22480071382 0xb45dd4d238c12 0x348c066842d0826))))) (q (q (q (q (w 0x1c2248609006e 0x182615989be8893 0x7b423587050f12 0x272c0a789cf003e) (w 0x242c085851596 0x348e2c489cd018e 0x1fec37780811005 0x2043694d25900e)) (q (w 0x233c15987170e26 0x20436e4d27937e 0x349c3cc87950f22 0x16044918b609a4f) (w 0x348c03c810501e2 0x5cc1034b61818e 0xfbc1f9867a9a47 0x53c03d8b4887df))) (q (q (w 0x7940b98cea87e7 0x3c4431467b83c6 0x240a780771596 0x113c4314ceb819a) (w 0x245658baf12ee 0x16245b08ceb019a 0xb1459d4ceb8b02 0x17ac48f86ce9a53)) (q (w 0x1bfa2f5c797100a 0x2cec695c2b5058a 0x235459d45eb8bd6 0x120c2564d2d8ece) (w 0x29e419483c11a5f 0x16145b08ceb02aa 0x126462d857094f3 0x18043028655103e)))) (q (q (q (w 0x12c441283a10746 0x2cd434843a18506 0x11d41d089e1127a 0x6c4eb85830fb6) (w 0x11243ee88871126 0x1f5c4ed86c10fa2 0x1e45dd8a750b0e 0x29e401b80071382)) (q (w 0xa9e153826c8893 0x2eec53a844902aa 0x259c4e08079006e 0x218a224ca79000e) (w 0x221e2248a7914ea 0x29d63f184690f89 0xa9a4c3c009130d 0x245b342a79092))) (q (q (w 0x2d9e2c1888696c3 0x2eee3f384690f91 0x2a8262dc4690d85 0x11240668b67178e) (w 0x251c2348bca9543 0x1a8e351892496cf 0x2d8443182a7110d 0x33453c80091542)) (q (w 0xad41d942a78892 0x1b443cc8bb510e2 0x112607786a48767 0x7a438c07d19f9) (w 0x156a443c0370b06 0x32c443455b8446 0x109c43549258b02 0x21ae6778543085a))))))) (q (q (q (q (q (q (w 0x29e611583c5162a 0x1e6440386090e2d 0x1cc42888628c13 0x15fc3258a7917da) (w 0x221c4928037054e 0x19bc35c4aa18b02 0x1772337c2d3104a 0x81c093898d0ba2)) (q (w 0x22cc5e0805103c2 0x14ec4d6826900e2 0x2fb42c1857f0a82 0x2a844d78b75078a) (w 0x160401b8887124a 0x22744b445dd854e 0x2c1a44ec96b002e 0xd2455d49258856))) (q (q (w 0x10324b4c41711d2 0x2572550c2e905ca 0x1b8a5e3c1e703c2 0x11ac3714bcb8102) (w 0x33be23587cc99d7 0x18c430889690c25 0x24724b4c6150c5e 0xa445f24cfd8306)) (q (w 0x11c25f2c11f0236 0x23a43b3496992d2 0x349c20b87610ed2 0x25741a48d2508e2) (w 0x19400f84530eca 0x3ac683810507aa 0x16242ee85850182 0x167e039859e9a63)))) (q (q (q (w 0x16141538d3112d2 0xfbc2de49698bba 0x13f42c984b108ea 0x18c430886130a8e) (w 0xfbe30a88770c5e 0x19cc69682b519f9 0x349c3b484210506 0x7c190895d1a4a)) (q (w 0x1cc03e83ef0182 0x1624225839500ca 0xa9c2c2896908aa 0x11bc59343ef8bba) (w 0x2fb41ea88a70b7b 0x340c22488a9020a 0xa9c1f783ed0196 0x1f145e587cc87df))) (q (q (w 0x27340fd85e508d6 0x2e422f2c3ef13a2 0xf0c5f28d050b12 0x32c6818bd716ea) (w 0xa9c1f785e507da 0x17c53943ef8bba 0x46c4c48d15129e 0x192447d811d023e)) (q (w 0x3004565405f854e 0x162434e805f1722 0x18c4308861308ea 0xe1c2ee82a70c2a) (w 0x17e2cf83ef0b0a 0x223417786650749 0x180416085ef14e6 0xa2434e82d700c2))))) (q (q (q (q (w 0x2d6c3b2895d04de 0x684101822100ca 0x341c41f89ad020a 0x17c00780c101d6) (w 0xfbc2c285dd054e 0x11244538bec80bf 0x17c1f680cb085a 0xde202fc3ef054e)) (q (w 0x13a428d817f096a 0xe8c33288a511ce 0x2b7c30086030c0e 0x1c143c484751262) (w 0x1e6c39587c50f96 0x7c4e5846b0f82 0x27440fd85890b0a 0x18602f85dd139a))) (q (q (w 0x104c1dc8ac70659 0x32c2168b75092a 0xa9c1f7805f00c2 0x21fc383405f8bba) (w 0x2c4c3eb86c103f6 0x278401b87cf00e6 0x341c41f406180be 0xa9c43b801f01d2)) (q (w 0x17c01b8061176e 0x80e304876880c3 0x1b4c37389350de5 0xa0c6788d2c8583) (w 0x1cf438b43a58582 0x2cea1dcc7eb0f32 0x20ca1f7c7ff119e 0xb5c1d2860518d6)))) (q (q (q (w 0xee4160828307de 0x25741048411082e 0x341c67989ad07aa 0x32c02f85dd054e) (w 0x13dc0cf42c180c2 0x263410381e1072a 0x26b4136807d028e 0xb04074809d156a)) (q (w 0x18406582a7115e 0x266c1f08990813b 0x27421684950822 0x18402f89250196) (w 0x24ec5c8409d8bba 0x1cc4318bf900a6 0x184065809d001e 0x2502030c5dd054e))) (q (q (w 0x1954258849d1556 0x276302881f0c02 0x10b45f38ba91321 0x91c155866e8583) (w 0xb044d98291013a 0x218c097814703b6 0x28c404f826d04de 0x308c1de80a107aa)) (q (w 0x29d45dd80cb16ea 0x17c03089af1382 0x2c5a02fc2a70bba 0x1a4a030c6910922) (w 0xe0c04ec9a50922 0x27e68883191306 0xd840308345162d 0x11c44c482c19576)))))) (q (q (q (q (q (w 0x3541c882e70896 0x1a742c289a50922 0x26921b0c05f054e 0x344406a88c305f2) (w 0x1c1c14185a8874b 0x7a1dcc0370f9e 0xa9c1d283e18b0e 0xe961b0803700be)) (q (w 0x2d444d58967107d 0x262455d806706ba 0xdc3d08893054e 0xb22224c3a506c2) (w 0x162c224847115b6 0x1e84443805f054e 0xf841d28361006e 0x10421b0c361006e))) (q (q (w 0x218c4548d170b7a 0xa9c68185810b12 0x162a1d2c3610196 0x1cc0898cf314f2) (w 0x192c49d8395135a 0x26144c1850b06fe 0x2fdc1d282a7085a 0xfb45eb80cb12d6)) (q (w 0x2e521d2c05f06c2 0x24ec1ca89ad07aa 0xe9423884111646 0x32c5eb896b17ee) (w 0x17c153836107da 0xe96162889486c3 0x1b8c382854714a9 0x7c23587cb0f9a)))) (q (q (q (w 0x1d32224c41707c3 0x148c4f58c3703fa 0xdfc26a8575138a 0x270c1538b1706be) (w 0x16042c485850892 0x127602f83611382 0x33ec2ba81d90a49 0x414229807f1462)) (q (w 0xa9c4e280c101d6 0x11ac3ce8305093a 0x10cc4e18431003e 0x27042c085890892) (w 0x61224ec05f06c2 0xc1424e800f01de 0x270c00f846b0f3a 0x162422484310866))) (q (q (w 0x11bc1b089c10b02 0x7c2108cee830b 0x2bbc01e43e187c2 0x2712224c4d3068e) (w 0xf8224ec013002e 0xc1422485810b12 0x11c423184610642 0xcc44e0805f030a)) (q (w 0xa9c1b0849d1386 0x7c1f08cea830b 0xf860628b768663 0x16142238bf113fd) (w 0x12d61a1832c8893 0x2fb40388589175d 0x340c1f083c110c6 0xa9c0658b7507da))))) (q (q (q (q (w 0x1e321e0c361030a 0x28fa2dec78908d2 0x1efc382878908b6 0x25640bf892a8bbb) (w 0x177423487e50f1a 0x15c425c84b70a9e 0x1814452881f0ade 0x79c11982d70c06)) (q (w 0x33b466d80dd0022 0x15044da89ad1166 0x32c5ba858b078a 0xdb420b8a75054e) (w 0x13ec4d989bb0506 0x26144c1850d0a16 0xfb45eb8a25135e 0x61402f84710856))) (q (q (w 0x33da25bc3610782 0x2ba4113889503b6 0x271c07f8b6719e6 0xa0c25b8bf90b06) (w 0x26cc20b84051376 0x32c5ba8a2508e2 0xd841e08185054e 0x1c1439c8788896f)) (q (w 0x2af419644b98f7e 0x2d644c245e58826 0x12dc2f2842d0856 0x32c5eb83c1135e) (w 0xfb41b0805f054e 0xf7421a405f830a 0xd861b18b5c830b 0x2f9406080eb1655)))) (q (q (q (w 0xb9418d818506c2 0xf065828b3086c7 0xb9c69044b786c6 0x5a402d80868c13) (w 0x153430b84c50b4a 0x165428d83a307ae 0x235405e84fd1136 0x1c6437d87530ea2)) (q (w 0x1b643b386b50eba 0x16d40e883ff0ec6 0x20a431988a511ce 0x180430186070346) (w 0xa1c09782d7002a 0x33ec1b6808904de 0x26241d383cb1462 0xc1c172876508a6))) (q (q (w 0x2574032810101fe 0x182449d83950722 0x162400f8417092e 0x12dc51a84310aca) (w 0x160424182a708e2 0x1d7a02dc05f0b0a 0x204413082b5137e 0x1e3c3f788730952)) (q (w 0x16c24887f111c2 0x16142388483096e 0x17c15385890b02 0x21e15a85da80b7) (w 0x1b740b4c28311e5 0x21e1d980870d72 0x201c37781690d95 0x2f940518209010e)))))))) (q (q (q (q (q (q (q (w 0x11440328101025e 0xbdc1f38af706c2 0x6141c88397095a 0x11c41538363086a) (w 0x1604241858918a6 0x16c02f85850996 0x14940e08200810f 0x28140438a510992)) (q (w 0x16042c28c530906 0x16e02f805b0b12 0x1c3440882bb111d 0xefc3f8878f0fde) (w 0x194172831b060a 0x112c49d83950722 0x115402f85890b0a 0x22a043c46108c6))) (q (q (w 0x21c5fb844b134e 0x1f5a02dc05f00b6 0x1b042c381fb10fe 0xdc3e78707003e) (w 0x5a60398b12810f 0x8020c2c05b010d 0x262429288730a1a 0xee43ee8a510992)) (q (w 0x161c24187db140a 0x105c4ed801f0b06 0x17c3d0889308e2 0x16c01b81850fb2) (w 0x160c62888fe8347 0x276c383801f0506 0xdc3ee8361806e 0x68c22a805b06c7)))) (q (q (q (w 0x26942bf8ad88767 0x294426483831312 0x6143ec81a30766 0x16c01b88930f42) (w 0xacc2ec405b80be 0x1c143c489cf0306 0xfdc235812f02a2 0x1614241801f1396)) (q (w 0x27340fd85810b12 0x274415389c100be 0x1624198418580b6 0xcc21d9c5810347) (w 0x11c41fb8ad515fe 0x1614045848318a6 0x12740c285810b12 0xa9c02d89c11386))) (q (q (w 0x4545c6405b80be 0x6161918b2f16be 0x120c08a8ab714d9 0x8044c68a308663) (w 0x2d2c08780c1082a 0x21345c68a0502a2 0x26141ac89fd0662 0x13c0c2842d0856)) (q (w 0x212c191839705ce 0x17c24b82a7173a 0x2f04664433180b6 0x114c027807f192e) (w 0x161424183c1080a 0x218c23885810b12 0x17c198805b1a06 0x11bc4ca43b9854e))))) (q (q (q (q (w 0xee602d80cb0772 0xc7c267880f15ad 0x2a842318461060a 0xee42168495144a) (w 0x1b0a1dcc05b00be 0x1afa24ec469073e 0x2d9c2b744b798b6 0x17722dac605103e)) (q (w 0x160c2ecc39f1262 0x180c45285b50afe 0x26ec14184b7104a 0x26cc5dd8471082e) (w 0xcc41dc805b144a 0x17562ea826c8b6b 0x17522ecc5d91775 0xf34431800f0142))) (q (q (w 0x11bc20883b707be 0xee4065805f054e 0xede2da805b0662 0x9bc34f860b0cdd) (w 0x15042c182690bb2 0x2eec23784b70822 0x15fc2da805b0196 0xede19883b9076e)) (q (w 0xee638284690e11 0x6a40a8853f10e5 0x1f9429281e7137e 0x15c42348c67095e) (w 0x207c2c185dd0b32 0x180c3028b67114a 0xee416289f3112a 0xa0c53884fb0a16)))) (q (q (q (w 0x32c19889b31376 0x26142158417144a 0x16c1f68bd708e2 0x14fe1db805f17ee) (w 0x23cc30589f30d61 0x16d62b88d2d0d1e 0x1b6410482c50bb5 0x9a436986dd0dde)) (q (w 0x32c2da826f0506 0x1da40f682028b6b 0x129c25785b50da2 0x1c45658405025e) (w 0x2894065800f17de 0x2f5c2388985082e 0x120c2c48bf707da 0xedc02f85850b02))) (q (q (w 0x14fc681886300ca 0x1742101c05b054e 0x54464b826d0482 0x218c502820300fe) (w 0x160468185850906 0xcc415384710a7e 0xedc02f805b0196 0x2d9c14188fc8407)) (q (w 0xc8456c82c51366 0xcc422a846f0772 0xedc5fb82030116 0x17c02d83ed17ae) (w 0x1504252826c854f 0x11bc198c4110826 0x80c153857f13fe 0x17c5fb805b0196)))))) (q (q (q (q (q (w 0x186c2d5405b876e 0x854351886880bf 0xd644c2420384ea 0x2ccc29142a785ce) (w 0x2e3445e86ad06fe 0xd6c4c243b79096 0x142c4c2453f85ce 0xe444c182e50b57)) (q (w 0x11c4215853f1096 0x120c1db88468b6b 0x1ab41ae8184876f 0xd940c245d19096) (w 0xc121b2c8231096 0x10b421587f90f76 0xb144a888b88bab 0x176602d87170ed2))) (q (q (w 0x176e425837d0d59 0x212c4c1409f813e 0x266a2eec37d0706 0x206c0cc461b98f2) (w 0xdf41c1858709f2 0xfa42b08305024e 0x184c54d86d68333 0x3bc45d87210707)) (q (w 0x10dc229858901d6 0x8044bf811c886f 0x2c5c291807f099a 0x101421b837f06be) (w 0x120c20b805b170a 0xa0c538435f930a 0x158602d87830db6 0x2ec406489710829)))) (q (q (q (w 0xca6241835f0652 0x1adc1afc91f0ed5 0x19402d887b0efa 0xfbe1f788008c93) (w 0x1da21b9c5eb06e5 0xfbc1b985eb9a5a 0x162432483738bee 0xf0c203844f020a)) (q (w 0x25221f7c417086e 0x1df43a7876b08ea 0x16c3c086fd0ef6 0x199606e80f106e6) (w 0x1df435b835f0e9d 0x16241b9835f80b6 0x324332810500ca 0x1844c184fb07de))) (q (q (w 0xca628a84170652 0x113c5bd89771691 0xdce082897f01de 0x105c0648407086d) (w 0x1c841c1862e87df 0x1dc03884370786 0xdce20b83ef06e6 0xe7406d80ad0c2d)) (q (w 0x16940bf85a10072 0x2dc07182970b3a 0x19d411982150176 0x20dc2dc82bb179e) (w 0x1bd440386d10f32 0x1ee43fb8717188e 0x18143e6880d0e96 0x17dc16b8a710c02))))) (q (q (q (q (w 0x158426681e703fa 0x1841bf8b170a46 0x105c194858906e6 0x2952056c98506da) (w 0x1e0c37e86db18ea 0x34a438740b780b6 0xe9435843298ffe 0xdce194890112a6)) (q (w 0xdcc40089010da1 0x114a1c1c5eb06e7 0xba417388b701fa 0xf0c5fb80ac8787) (w 0xf0e4ad877e815b 0xfbe635846d1129 0x15bc4a3839f12a5 0xfbc3378605103e))) (q (q (w 0x16241e185f719ba 0x19ba203c41700b6 0x113e1f789411042 0x1dac03582b30121) (w 0x1bf43be86b70e9e 0x2b420340918ee2 0x2d9c1d240ad8b02 0x4c00b89b4880f)) (q (w 0x101c1dc4561801a 0x26e42fb89b3082e 0x319a2d2c05b015a 0x20a454488610b06) (w 0xee422d89f30c02 0x36c01c85088bd7 0x93c48680a50176 0xa6c104818702fe)))) (q (q (q (w 0xec30740a59212 0x3d448680db0176 0x319c05280df01c6 0x7fc5298583058e) (w 0x1ccc3f285eb0352 0x79c2cc845b0f46 0x29c429284fb0a1a 0xdb425b805b1372)) (q (w 0x22542a78545091a 0x22943008837058a 0x15c425785b90c06 0xee44f98605103e) (w 0x166424e8aa88077 0x29427e8a94814b 0x12f4162854f0aa2 0x207c2b8856f097e))) (q (q (w 0x20943018605114a 0x26142d2803b1776 0x26ec25b85f70ac2 0x26e44d789b30772) (w 0x105c02d828d015a 0x2fdc2d58a708077 0x113c19440a5882e 0x36e2c2803a815b)) (q (w 0x2bc3698a990dfd 0x105c2bf840681eb 0x16c4dc89bb04ee 0x36c01d83b91366) (w 0x105c05280ac8077 0x31741d2870c814b 0x36e23487e4815b 0xe965dd893109fa))))))) (q (q (q (q (q (q (w 0xea203c47f0f35 0x36c3e3403b88de 0x11fe02d831481b7 0x23f224ec03b08e1) (w 0x1604284c2c518ba 0x118c23083050e1a 0x2a8423f849d08aa 0x1394220403b8076)) (q (w 0x214268892f076a 0x12343df87c70f12 0x16ec300863f11fa 0x27cc30188a50b32) (w 0x1672042c3b9058a 0x294c44080df01c6 0x4c409b81a903fa 0x140c08c803902d6))) (q (q (w 0x11a439987e50f1a 0x26e445685e7010a 0x1234302840700b6 0x22942cc83a511fa) (w 0xee416289f30c06 0x12bc266842503ce 0x29c44c18523058e 0xa341f685830a3e)) (q (w 0x151c5b384b70642 0x13ec47e85510a9e 0x166406d8501074a 0x9d44f98603114a) (w 0x11544d9805b1372 0x26bc1dc82c5093a 0x23f201cc57f0076 0xee4162803916ce)))) (q (q (q (w 0x26cc13a849d08aa 0xe602d803b1372 0x270201dc1fb0101 0x2702040c0390b02) (w 0xe604080390346 0xd7c6518ba503a1 0x16c2c1839500ca 0xb643bf40819276)) (q (w 0x202042c6fd0d6e 0x257416b86011052 0x27c425893b0352 0xc5401c830106fa) (w 0x214652413180b6 0x2e044ae88970eea 0x150c05a8b690412 0xfa404f83d10822))) (q (q (w 0x1194325830307be 0xc5455081310d5a 0xe402d846f0642 0xc544f940858a52) (w 0x5ae305813180b6 0x68e16289650d3e 0x20a440f89fb0101 0x1ac2040c6010c0a)) (q (w 0xd7c0408131022e 0x24ec1ca81a900ca 0x29c41bf85831096 0x261402d8315082e) (w 0xe447d808508e2 0x40429e8a008103 0xc8c1dac8bd0782 0x1740bf81b487a3))))) (q (q (q (q (w 0x1ff4344850303e6 0x1ecc40186cd0f2a 0x1fea02ec2c50e86 0x1744a087e313be) (w 0x1544452881f0ae2 0x225430186050a9e 0x21b202ec2c50262 0x1ac4388870f03f6)) (q (w 0x160c1e8805d0e26 0xdb402d8315082e 0xe404088fb130a 0x2e9a02ec08508e2) (w 0x1fbc38686c705b2 0x284c3b440818fc2 0x260c191858316a2 0x20dc452859909f6))) (q (q (w 0xb6430086031016 0x1b4422d82c50262 0x1743f588070e2e 0x16c18a80390102) (w 0x201416c87e880bb 0x2bc2a3895318d6 0x13f42588906810b 0xb1423687110e1e)) (q (w 0x27c423808511fa 0x16c18a848308aa 0x1941b980b6810b 0x18449d83951a5a) (w 0x16c18a805d0072 0x23a4367409f882e 0x24ec41283490d96 0x2d4c3478d2d0c16)))) (q (q (q (w 0xca404f83ef1282 0x2142388417076e 0x17401c805b062a 0x13ec1db8982810b) (w 0x180c40588a50b32 0x17dc162813105b2 0xe438b8c6d0da2 0x16c3c187eb00ba)) (q (w 0x20202ec085100e 0x17402d87790bee 0x22a40748b6a80bb 0x2e04192840916f6) (w 0x23ec02d807d16a2 0x50405d8a148103 0x1bac36381fb0742 0x21602d8779090a))) (q (q (w 0x1da204fc0c31639 0x2ee36888011202 0x187c2c38bcf05dd 0x184c38f811f0236) (w 0x208c20880b50186 0xc840b488fb00b6 0x13cc5a3417f88e2 0x1f45a8893b064a)) (q (w 0xb1460b41b580b6 0x180c4528593015e 0x23fc35840af822e 0x31d42c9411792a6) (w 0xa3c30188a5015e 0x260c27d81b5077e 0x23ec08b83650bba 0x115402d83150072)))))) (q (q (q (q (q (w 0x2be02e857f08e2 0x1f449d84f7168d 0x80c3a841b580b6 0x10440e783a70ece) (w 0x13e4032810102f2 0x11c41be8a2d072a 0xd9441181b50902 0x30c08e420391f6)) (q (w 0x5a447d817f0822 0x310437e417f9046 0x80c3b58775194a 0x5fc1ef84650b0e) (w 0x18043018829114a 0x208c0da895d05ae 0xd9423884e100b6 0x16c18a80af11f6))) (q (q (w 0x2be01c805d0afe 0x6d459188310bb1 0x7ec2bf882302fe 0x166427d89831016) (w 0x11540988603114a 0xd9438b82c508e2 0x2bc368803911f6 0xc0c23240af80ba)) (q (w 0x2be23880af0602 0x23ec2bf85870149 0xc5401c853f1096 0x2ec3c140a580b6) (w 0x212c02d8315014a 0x14fc1ca80651276 0x209436340a58072 0x1fb44a0868f0c16)))) (q (q (q (w 0x1bac4ab8a8304ee 0x12443fc877917ee 0x4ac24781250252 0x16c0578417014a) (w 0x142202ec03900ba 0x160438687790bee 0x16c23884551326 0x29602e803911f6)) (q (w 0xe4449e8405086d 0xa9c4b98581082e 0x29402e803911f6 0x80429287f0815f) (w 0x1fbc0408475010a 0x4a409283ed070e 0x123c2488a830fda 0x1fe42c087f50b0a))) (q (q (w 0x17401c80a5015e 0x11c422a836300bb 0x21647d80388103 0x1fe421085810159) (w 0x20404289930fa6 0x16c23883150642 0x160c00e408180ba 0x16c02e8037010b)) (q (w 0x227c2d48706814b 0x224404084170fba 0x2943ed805b0f9e 0x412052c05d006e) (w 0xdac1c788511772 0x292056c05b1196 0x5ac34740af8b02 0x105c58b84af0ae2))))) (q (q (q (q (w 0xc5404080a50b0a 0x96463a40bb80b6 0x15c425784a9025e 0x2d42f4881f0ade) (w 0x19bc08286010c0a 0x2ec42683ef071e 0xc542c4845101ea 0x10dc2c2848300b6)) (q (w 0x17421a83dd11d6 0xe447d8993015e 0x2ee0408417014a 0xb041948589089d) (w 0x20402e84170176 0xe4057805b062a 0x16243cc4039814a 0x1bd438b80bf179e))) (q (q (w 0xe43ee8783101a 0x29402e805b015e 0xe418184348073 0x137a01cc05d0102) (w 0x1fa202ec10f0236 0x2f6a040c7cb08d2 0x29601c89c10856 0xd82057c0390bfa)) (q (w 0xdc05787dd08aa 0xd042c388ca8177 0x29417c80bb08e2 0x2bc02d8039003a) (w 0x111c20640a5806e 0x165a057c42b063e 0x239c671846d18d6 0xb5c3018607114a)))) (q (q (q (w 0x20245e787948177 0x7ec05d8c5e81eb 0x1b4205dc05b062a 0x339407a80bb022e) (w 0x293405a80c30202 0x11241e189791432 0xbcc2c08589088e 0x16c18a82fd05f2)) (q (w 0x11c4057832108aa 0x2be01c80a50856 0x2ee162854711f9 0xecc0528585015d) (w 0x11ac38240af814a 0x30a430140f58e0e 0x11ac3e5411793a2 0x1604052411b8fb6))) (q (q (w 0x103422284708263 0xc6421580a512d6 0x22a20b5c039015e 0xec38742038132) (w 0x1ac4162846d0e0e 0xb144b2403b858a 0x2bc3aa8038854f 0xd0c3a442c1814a)) (q (w 0x2bc01c82fd13fe 0x310c4af42ef814a 0x151c6288c6b103e 0xec16988fd0c0a) (w 0x202a01dc05b062a 0xec38b88070346 0xc84160858505de 0x4c40b580a508aa))))))))) (q (q (q (q (q (q (q (q (w 0x1b6468786dc8077 0x120c1a284a682d7 0xe0c05b41a38682 0x2d441cb80650346) (w 0x11c420b834113ca 0x29401c81310076 0xe602d8315015e 0x10b451d857f0749)) (q (w 0x504487403b9382 0x225c50a82130272 0x17945bd80b5007e 0x204c40a8233091a) (w 0x15dc25786010caa 0x23e41fa8a7503ce 0x2af44d7899b0a46 0x180c452859909f6))) (q (q (w 0xa2c2b0812705a6 0x23f42a2857b13d2 0x26ec1398a2508aa 0x10b41dc82c51372) (w 0x29602d80391382 0x294003897d1691 0xfd406d85bd0a06 0x148c47c857f0b06)) (q (w 0x49c27d809f0ac2 0x266c2bd89e90516 0xec55e89af085a 0xb4c30188a50b32) (w 0x9cc22a88fd0a8a 0xb1402d89b91376 0xe44e08a250772 0x9bc2a288fc8077)))) (q (q (q (w 0x1dc2052c57d0aee 0x2be02d877308d6 0x2de371846b0dc9 0x150a01dc5810075) (w 0x155c1dd857b10de 0x645b286108263 0x6a403280730c92 0x119457d893b072a)) (q (w 0xc8455e805b0262 0x23ec2e8864b013e 0x11bc01c803b1046 0x16c04285830afe) (w 0x2894042403b806e 0xe402d80370076 0x49414588e08077 0x23bc3b540858256))) (q (q (w 0xea098c77d0dfa 0xc1c551403b8b02 0x292423a849907be 0x36c1d28ad914ea) (w 0x2b5c25780810ac2 0x2e4a06dc9af1382 0x10445dd8b2315b2 0x12e405a8179073e)) (q (w 0x16f410a8bcf052e 0x26bc4e080810b0e 0x166406d84fb106e 0x11541628603114a) (w 0xee44f986010caa 0x2af402d89b904e6 0x20619084b708de 0x264c267844717e1))))) (q (q (q (q (w 0x2040428ad71542 0xb4a06dc05b08de 0xb141398adb022e 0x3d405789cb1326) (w 0x11bc22a80db1392 0x16c04280810642 0xec01c80810b0a 0x36e2648ad48103)) (q (w 0x11ac05f8bcf0f11 0x1624057805b003a 0x270407a80b70236 0xec01c8081144a) (w 0x2e0457d836a8103 0x2be01c805b1276 0x13ec09388f90a45 0x22942bd85990516))) (q (q (w 0x27cc47e86030a8a 0x115401c805b058a 0x206414740b788de 0x1c3c37d8475027a) (w 0x2dc35887110e2a 0x2b5c26a8ad9095e 0xec01c805b010a 0x2dc37e40f588de)) (q (w 0x21456b84d501ea 0x11bc01d803900b6 0xb140f6871a816f 0x15ec37e86b70a8a) (w 0x2dc13789dd04e6 0x2041908455015e 0x2be237805b0072 0xa2c2c3816109f1)))) (q (q (q (w 0x664232857b145a 0x5fc0da8b2307be 0x135424080af02d2 0x301c56b882315b2) (w 0x16c042808111f6 0x2be237803b0072 0x2bc30d83650ba1 0xec47d8823180e)) (q (w 0xe4042846f0102 0xdf405640af80b6 0xec55e8ad9065e 0x161c3d0808508de) (w 0x2bc00e80390102 0x2782056c05b006e 0x21e05780ad010e 0x2c42056c8fb1635))) (q (q (w 0x264c26784d70896 0x11bc01d8ad711f6 0x16c0428585015a 0x204043846308c2) (w 0x2fdc58d40878072 0x1e4c1538794815b 0x2d444ec40af8dfe 0x126c24c813d060e)) (q (w 0x147c4eb84af08ea 0x22942cc84fb14a2 0x180430189e10caa 0x116c16289f305b2) (w 0xec3ed87cf0102 0x9cc01b86c10e0e 0x28944ed805b1122 0xdc3eb8039010e)))))) (q (q (q (q (q (w 0x2de01c8087144a 0x12a407ac16d17a5 0x5aa08bcac90992 0x20a431983ff017e) (w 0x9cc15a86dc8237 0x46c30082d705aa 0x114c1d3811712ba 0xc1c03280ff06be)) (q (w 0xcbc1c88395003a 0x182449d858911f6 0x2894040805b010a 0x21c2388433082e) (w 0x2dc01d84830072 0x2062c3801c8077 0xec2c2805b006e 0xde01c8087144a))) (q (q (w 0x10b453083bb1491 0xf7c1f485428073 0x16e0c98b468077 0x329c3cc86571255) (w 0x148c60881e703ca 0x21e01b825113fe 0x17dc0438bc714d5 0x7940484087806e)) (q (w 0x148c1988c1103ce 0x104c2c1857f13fe 0x18fc21e8aa68123 0x4bc16b86011052) (w 0x9a4136830f04de 0x2441e18bc71192 0x160c2bf8455010e 0xc042a083a70826)))) (q (q (q (w 0xdc20883df08ca 0x1f945448860810f 0x18fc452843d015e 0xdc30086031052) (w 0x215423682ce8123 0xc3c4b080918122 0x9bc1988c11133a 0x21c51d857b0aee)) (q (w 0x1c0288a2d065a 0xf7c29d80f308ca 0x104420983a7078a 0x115407f80fd157a) (w 0xdc06e85830afe 0x60c15a85ac810f 0x1b2c36186b9069a 0x78418781ed0d7e))) (q (q (w 0x1df2057c03703ce 0xdc41640b7994e 0xc3c0578d1e81fb 0x187c5bd863101ce) (w 0x3245c187210222 0x2be01b81010186 0x1cb439a87a90c61 0x4141d383c5005a)) (q (w 0x15fc05784110826 0x2be04384550b06 0x93c02b820919cd 0x2c41c2837d01ff) (w 0x3fa08dc00f08ca 0xbfc1f5836700c6 0x2fd40fe80110236 0x3fe1be836680c7))))) (q (q (q (q (w 0x8040df81b700ad 0x13ec291817500c6 0x180c41b88a50b32 0x23f416985450c02) (w 0x27fc07f8455056a 0x29f437f406397ee 0xb1c2bf831500c6 0x18e01b828d0b06)) (q (w 0x46e01b82b514fd 0x1ae437f82d90f29 0x46c0a0c78d0f26 0x32c080831500c6) (w 0x284a031c5830afe 0x20a441b8861016e 0xdc15a82cf0c02 0x1dac6538798816f))) (q (q (w 0x258205bc037016e 0xc5405b81e70a46 0x4bc4b088f0816f 0x9a413689ff04de) (w 0xc0451680b70662 0xcb403281a908ca 0x41445983df0a82 0x15fc03184110826)) (q (w 0x18e55e80070b06 0x1bfa05bc0371571 0x148c0f380b7103a 0x2af401c8465145a) (w 0x160c04380af00c6 0x6fc1034039806e 0x58602b81e11296 0x1a620b5cba10fc9)))) (q (q (q (w 0x22940b5843b01ce 0xb4c30086030c7e 0x1294268840d074e 0x56c2ac8577125a) (w 0x63c2e3816f0516 0x1c4ce816102f2 0x3e20b0c037056a 0x60c02b871100b2)) (q (w 0x16615a892d02f2 0x39c38889650e25 0x16ec452805902d6 0x6a44ae88690c06) (w 0x1660a082b502c2 0xf0c02c8273141d 0x3fc2c184550072 0x2bc0318abd0afe))) (q (q (w 0x337c5194039810e 0xad4268891d0306 0x9bc4b080910282 0x14ec196857b1476) (w 0x104420981a9074e 0xe4032810100e2 0x1c2c1857f08aa 0x21c0578063157a)) (q (w 0xcb419885768073 0x32c20884130a76 0x1c04380630072 0xe62378abd015e) (w 0xdc07382bb0b59 0x9dc4174059869a 0x18c04e8bcc80c7 0x1b84065871f04ee))))))) (q (q (q (q (q (q (w 0x175420b80b5085a 0x5c17a8aa1116e 0xbcc17282f70026 0x15fc01c82eb001a) (w 0x79c05b4039806e 0xdc09e80d880c7 0x24626a8aee810f 0x1a7a04ec0990df1)) (q (w 0x1ac00c40af881e 0x3e61a689f481b3 0x168207fc1e7183d 0xc5416b414184f6) (w 0x5ae01b86a082c3 0x327a0bfc03706ad 0x4f435b419990fa 0xe9c32141a38d92))) (q (q (w 0x6a601b84110826 0x25920dac1490409 0x64c08841998332 0xf7c1f18a20836f) (w 0x1ff409e877e840b 0xb0601b86a68427 0x27b2167c037194d 0x291413442d9806e)) (q (w 0x28841028bdc85df 0x251c3e642058072 0x222406281108643 0xdc1fd432584da) (w 0xcb601b843e8653 0x1002198c0370875 0xdc2014341806e 0xd1601b83fc8687)))) (q (q (q (w 0xe321abc0370885 0xdc40e435f806e 0xd8e01b883486c3 0x220a1b2c037142d) (w 0xdc3594367806e 0xe0e01b859a86e7 0x215a1c2c0371411 0xdc354438d806e)) (q (w 0xa7601b829c871f 0x29721d0c03714f5 0xdc18743a5806e 0x86e01b821a861f) (w 0x2b921d9c0371079 0xdc42143b7806e 0xefe01b8a0c8773 0x19321e8c0371415))) (q (q (w 0xdc66643e3806e 0x34601b80d087d7 0x24821f7c03719a5 0xdc33043fb806e) (w 0x4d601b813487fb 0x4ea1ffc0371971 0xdc604413b806e 0x100e01b89028803)) (q (w 0x31c2202c0371735 0xdc4204407806e 0x109601b8c9c881f 0x13fa01bc0370439) (w 0x3741ab421d8052 0xcbc1bf8a8c886f 0x264c102443b8a46 0x10f60f0830e840b))))) (q (q (q (q (w 0xd0221fc06500d6 0x2fdc30444418c76 0x150a221c42d1576 0xb9406d42ef85de) (w 0x264c23840db8942 0x1126015815a888b 0x782222c4430889 0x11c2227c1df16aa)) (q (w 0x1a1423242198432 0xa45b0445188e2 0x11ae124828a88d3 0x3d626480f514dd) (w 0x2c8c1ef893b1539 0xc3a237c0cb0822 0xb4c13781e70976 0x15ea23fc2d5193e))) (q (q (w 0xcaa240c28717d6 0x6d42198b790062 0x34ba0dacaf10512 0xcae0aa83270b0e) (w 0x237a110c221191d 0x3344934485818a 0x12de1628714893b 0x30e225ccba909b5)) (q (w 0x183a25dc28717d6 0x732047c3cf011e 0x7044fb44d782be 0xf545ba41c194a2) (w 0x59c26243d58012 0x512272c51b098b 0x177c2db414589ae 0x1c45a144d78c16)))) (q (q (q (w 0x13de07e869489e7 0x79c0b544ff8b32 0x14ee1628c9e8a13 0x212229ec7271359) (w 0x1d4089453f9586 0x89c087454183d6 0x15461358269029e 0x12b22abc4fd14b1)) (q (w 0xf6c082456182a2 0xc9e1938b508b27 0x166e1e380b30145 0x324074853f04d5) (w 0x16961d682d88a7f 0xd5a2d4cae10af9 0x2d3451d45ab875a 0x30ec18745ad8992))) (q (q (w 0x15d457f8bbe8b6f 0xe5c58b835d00f2 0x31122dccb510722 0x30142ddc0110016) (w 0x6745328c2e8b7b 0x294451e45c79276 0x2f622e8c0ab060a 0x13242fc45d98c8a)) (q (w 0x17960f686d08bbb 0x13242f4c5f9146d 0x4c00b80188bd7 0x181607e8ab28bfb) (w 0xeb41a1460784de 0x186e31d83428c1f 0x181227bc4f70b29 0x2e5c1c2463383de)))))) (q (q (q (q (q (w 0x192653b83828c87 0x1a5a326c9a3071d 0x32ec4fb4655848e 0x15dc235857c8caf) (w 0x1986334838e88d7 0x77a332c4fd09ed 0xe3a224c1e10892 0xd84383466f9076)) (q (w 0x19d665087728ce7 0x1812347c15303d5 0x130a33ac67515a6 0x3b465944c382ca) (w 0x90429281d50556 0x195c3ee46918caa 0xcc2bc86910caf 0x1f7426484a9094e))) (q (q (w 0x195e12486568d23 0x149458b8b330729 0x1a4432b85e315aa 0x132425487a1003a) (w 0x161c33a87d90fba 0x79c1674657803a 0x2112349c7730d23 0x1594450869781fa)) (q (w 0x1a7629284af0d33 0x1f6432b8c510d26 0x1a743ec46578cea 0x1a463b986910cea) (w 0x14cc331825319a9 0x20ec33e82711436 0xe3c160860502d6 0x1cbc3e887d708ea)))) (q (q (q (w 0x94e0f385870faa 0x19d43ec8bd30891 0x168c1a888748d27 0x140c10b81e30232) (w 0x14cc011812f0272 0x1264119849b09d2 0x1cc441d86690cfa 0xfec1c782c1095e)) (q (w 0x1f5c2928bd308ea 0x1a4c0bc8195031a 0x1e7c39787d104a6 0x1f6400e87db0ee6) (w 0x1f7432b87d50cea 0x32dc1c742538d22 0x5e40ca87d708ea 0x19d43ec801d0d26))) (q (q (w 0xd462a387dd0faa 0x163c273804909d1 0x18140b5866904e2 0x161c3eb8475071e) (w 0x94c2a6835103ce 0x1dcc3e886570faa 0x71c3ed801d0526 0x178a024c01d1906)) (q (w 0x1a62129cc390cb6 0x22fc3ee435198a2 0x1dcc257835113de 0x20ec3ac87db0cea) (w 0x19ca024c049071e 0x1f5c024852503ce 0x12633a87d90102 0x122040c0fd0d0d))))) (q (q (q (q (w 0x193200ec01d0b06 0xd341ab4049869a 0x1dd43b8877d075a 0x74c0f88a4286a3) (w 0xacc1ff41d383a2 0x151c1b341f181ce 0xfee220838c86cf 0x7ec05b4441861a)) (q (w 0x13fe15a84fe8b1f 0x5022d1c547077d 0xb5416981f303ee 0x289421682048283) (w 0x5bc012803c8c9b 0x15f41a384ab072e 0x9621984cf0636 0x9a4104854b1561))) (q (q (w 0x19f430582d304de 0x161c15682c10706 0x33d201ec1510b06 0x53c0c682ab04ba) (w 0x76c082416f807a 0x1fc40b78c650556 0x53c680803d028e 0xfe40de8956807b)) (q (w 0x19ea0b7c24703be 0x1ed42a8425d80ee 0x79c302431b916a 0x87c01e825c868f) (w 0x89c30a87f10636 0xf601e826d116a 0x30406388dd0c29 0x255c0b9825d807a)))) (q (q (q (w 0xfe61038bf28637 0xaaa219c0c10079 0x10cc08f81930096 0xf412f87b50052) (w 0x48c1fc404b848e 0x47c33f81e4823f 0x9843da831b0096 0x40c155404b807a)) (q (w 0x9843f8867b02de 0x634093803d04be 0x3404155404b8096 0xf410e81e504c6) (w 0x12c645861500e2 0x81a081c03d043a 0x99c0a3825d037a 0x12e0258103053e))) (q (q (w 0x1ed402581930cfd 0x105c48b403d807a 0x11d416084410cb2 0x116c388404b861a) (w 0x47e33084ec8207 0xe0a0b7c2750f31 0x85414e421d943e 0x7360f781cc84bb)) (q (w 0xb7c17184e70f5d 0xc6e28585d0853b 0x1ca21ebc3d70aa9 0x344c0ef83f983fa) (w 0x82c2bd4433843e 0x1cd433c857a8417 0xb0431b8589190a 0x44c17b825f016a)))))))) (q (q (q (q (q (q (w 0x2edc11482270c26 0x1f142e687bc8ba3 0x195e3df87cb0f8e 0x31a41e583dd0af5) (w 0x183e186860e8ce7 0x10ca2e8c0c70ba1 0x14340e246758326 0x1fa405387e4838b)) (q (w 0x1d84233875a814f 0x19e63b387590ec6 0x19ee36484410d81 0x1a4622088cd0689) (w 0x1a4e38381ed06c1 0x19f432b867b0d22 0x16e433c82c10c6e 0x105c009830517de))) (q (q (w 0x3b405a82090862 0x19d426982270ce6 0x32c00380d504c6 0x238464a85d10b0e) (w 0x8a412f821f04a6 0xe5a129c25f0416 0x1744003806700e6 0x1cc46944d38196)) (q (w 0xe5c06a857c8b73 0x134c039800704be 0x82a06ac5d10196 0x1cc00980fb04be) (w 0x8a424184a90922 0x3562e8826301aa 0x1b2a07dc2c50331 0x20ec1cf849908ea)))) (q (q (q (w 0x666203830d0c72 0x6643df84670f8d 0x29a0cccc330a1e 0x1efa053c535075a) (w 0x244c1c2420b880e 0x8242a280a7080f 0x105c0cc44678452 0x12bc67284670af6)) (q (w 0x94c06a821f192a 0x82411480b504be 0x200c02587c88333 0x94c06a8ce50332) (w 0x35463080b504be 0x1c1fb822904a6 0x174406580d50906 0x354626822904c6))) (q (q (w 0x16242c380cb04a6 0x35616286b08097 0x13120ccc8fb0f39 0xa1c4ba42538676) (w 0x1564177845884bf 0x1ed2177c2870446 0xa840f0433b8bba 0x119e4bd826a88b3)) (q (w 0x19c46182fb144d 0x2df466b8c3c898b 0x15fc56544d380fa 0x19e20480668ba3) (w 0xcfe19f81470bad 0xe6617282e70731 0x290458882f906d5 0x18e6025826a8baf))))) (q (q (q (q (w 0xc8c1e280c50829 0x19d626a8bd48ce7 0x41231cc63904cd 0xa2431c467980f2) (w 0x124c61f414b8296 0x109e21385d48cf7 0xf822eac00919e5 0x63c27943e18012)) (q (w 0x1a465508b5e89e7 0x16234cc009107d 0x17742d6405988b6 0x1a765fb89828b5b) (w 0xcba350caa11441 0x125456b432f91f6 0x1a9e17c8b588d47 0x2b12096c12d0b75))) (q (q (w 0x28420845bb8212 0x122624484c28d53 0x23a261c07d1859 0xb841d4408f85c2) (w 0x1ab624a89908753 0x19a102caa10409 0x177407a40678062 0x1a9e18086a681eb)) (q (w 0xf5204cc0990d51 0x2c1c23743d5818a 0x1aa6455830e88df 0x7a424446b383ce) (w 0x2e3c5d888bc8d6b 0xae615c8b708d9b 0x1be60948c871309 0x190c48980a71199)))) (q (q (q (w 0x32c1dd8410814f 0x1bee13986488777 0x324a057c0af0b31 0xa0c3cc46ff82da) (w 0x1bfc0ab47078dba 0x133429084a882af 0x2d3c0ba8b568a43 0x5be0b7876a8dff)) (q (w 0xfe238cc27515b9 0x15040f243f983fe 0x1c6e15a8a8e8a83 0x11c2393cabf0d39) (w 0x16b45a6802507e2 0x1f22012c4c915a2 0x142c1c543f19502 0x16b64ae816a8717))) (q (q (w 0x166455781af0b41 0x1ca616a82d302c6 0xa5c02381a50b75 0x213c4a242998532) (w 0x192c43543198632 0x2c5411583c50ce6 0x182c46089f2878b 0x24fc40345bb8706)) (q (w 0xc3463b472f8efa 0x1ce615987048e67 0x100239ec1830f8d 0x1084531474383da) (w 0x1d3613986e68e93 0x1b9a3a7c7330c21 0x1d463e787eb132e 0x1ff23aac66909cd)))))) (q (q (q (q (q (w 0x20243f388030b9a 0x13c0c247598fb2 0x13e411884b072e 0x12b20c2c6190931) (w 0xa0c369461989ea 0x1d762948ada8eb7 0x139a3afc18d1685 0x126a1b7c36f06ee)) (q (w 0xc6a0afc16702be 0x11d43c8431b85fe 0x27c43be43778f26 0x1d8e1998a2e8ec3) (w 0xeca10ec12f0439 0x1614056476590b6 0x19b2056c46308c2 0x31c33c44618cd2))) (q (q (w 0xe523b4c0f10cdb 0xb14387406180c2 0xe4c01884668ee7 0xcae2c1832a8727) (w 0x136c17c831d1195 0x1ef62c3836a89b7 0x1c17c831d0722 0x148c286836a863b)) (q (w 0x2c1a38007127a 0xc7426e82870b0e 0x5dc13784910ed2 0x161c26d400b8656) (w 0xcac0bb87690016 0x18e42c385d68017 0x13620bbc0070296 0x248a0bbc177166a)))) (q (q (q (w 0x1f4218ec639184e 0x121c3ef87f318b2 0x5d421d4487891a 0xc740068bfd09ba) (w 0x2c003832b02ee 0xb4688448d8ed2 0xcac0bb831d091a 0x1b02005c7690016)) (q (w 0xd8438441778d26 0x161c005431d8b56 0x12364b086048017 0x63469144d984de) (w 0x1ec0a781eb03c6 0xe1226cc4d9061e 0x322440240a7814e 0x19b226dc7ff101a))) (q (q (w 0xe5c01882650546 0x136403d814f03d6 0x9940bb830e84cb 0xe4c014846682ef) (w 0x19b406e831d0692 0x19144ae84d902ee 0x5de3b48265071a 0x1d640bb853b0e29)) (q (w 0x244c1c1860b061e 0x160c1958265070a 0x82452b41778ed2 0x5de2c384d902ee) (w 0x1ef2014c0291209 0x1c49e851f06fe 0x2e0bb800b0ed2 0x5de137895d0c09))))) (q (q (q (q (w 0x302a132c0c704d9 0x10b424e432b8012 0x1c079866c8727 0x5dc23340f38012) (w 0x110c06386091276 0xe4c00580f311d6 0x119e0fd840082ef 0x1e3c363870d0fe2)) (q (w 0x3cc475844302ee 0x25720bbc3930016 0x5aa26cc1e71962 0x2c03c84d91a56) (w 0x2b423844d98726 0x3cc006817709b2 0xfca056c3930016 0x1d402d40f3800e))) (q (q (w 0x48c4c0405b800e 0xa042b4886682ef 0x135c1c1439384f6 0x8d611a817a87e7) (w 0x12fc52f823702f5 0x141c2a3856d18fa 0x19f428285e70726 0xf442d186710d2a)) (q (w 0x1bdc38580fd0582 0x5ee2a384050e02 0xedc1d585850e11 0x297c2d3865308ee) (w 0xf442d1823b0a0e 0x1c4438086f70e16 0x15ac0b38547080a 0x2042a383b90ade)))) (q (q (w 0x108c36942378e2e 0x3f4343833902f6 0x105c57a8717046e 0x5ee38b875b06c6) (w 0x8de3ad89990da5 0x2f1219cc1fb0d95 0x23da1c9cb1f18c6 0x10165c68b8f161a)) (q (w 0x13c2ed8827161d 0x13e01c83230722 0x22f2211c4d50b51 0x2314565447780fa) (w 0x18641fb80090062 0x164c56644bf89ea 0x15841fb802d0062 0x2d82a2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(5,963884132261617799),(8,1026919682631073931),(10,1026919682631073939),(12,80273610948624),(14,14362787926),(15,14362820694),(18,75264524660127115456929986),(20,13892771975),(22,73148535500378296238399663),(23,68915671629080378624761991),(26,891813343278465159),(27,3758481425),(28,1094496220117393614),(29,1094498969097773234),(30,1080966727188471920),(32,109411771653779054783848495),(36,486447589735653418),(37,1121499123834839191),(39,73450766964293001883082946),(44,3948013102774603825181),(45,8486434621845811880075),(46,614090803558139176332473483398),(47,8929264587446643253417),(48,74962293200719307370725518),(49,1450043),(51,126458401448087),(52,8929061902373466005673),(64,377),(66,16711983286),(67,463901001343385614),(69,8892371100401084883138),(70,52174511276858908223245567086349860904),(71,2028471242300489109506482273075206),(72,1121528812863414441),(76,118761685672083),(78,102266997989527),(79,133605160050835),(82,1121523865060343868),(83,599233709661055631262449590322),(85,136905372827849),(86,136903090692231),(87,3984911084076289835034),(91,483376),(93,544998783004901405),(104,481918149437308975),(106,499728),(107,113262180835386),(108,5387070839944347246607),(109,75264524642109967430238414),(121,8634008573885799587975),(122,1121528813870080169),(123,11142189231282564972561),(124,13355951674954057736271),(125,508965587939352605),(126,413),(127,16175112241),(129,128649974751323),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(139,9187564043226314096814),(140,14905419600110310195234),(141,483384),(142,873793445264703622),(143,58830449360938),(150,8412526041763293757582),(152,94909310753744476157894682),(153,1116989472665108589),(154,463901001410535438),(157,188022327369750),(159,175929980952593),(160,117277610963816738579562513),(161,10846928735012546469894),(162,411078048925822023393198867443441444667426),(165,1121499123834757255),(171,8892371075109162901638),(172,1035923583082487942),(173,1035927981128999046),(174,1035927981531652230),(175,1612345298024603689),(176,175938504933424),(180,15772278923),(181,491568),(183,1116994974383554617),(187,16107610289),(189,136347160289308),(191,7583793199),(192,1085489020795371696),(194,59485062437019639940397353020015870024),(196,10994520702001000833034),(197,10994736874783114616842),(200,1058442681200779430),(204,1597518),(205,1053944579064430763),(206,1053937981860438154),(207,1053944578930204810),(208,1053944579064422538),(209,1035927973007777808),(212,534855082268526168386226962446),(217,13825065021),(218,75264155630656302175609001),(219,7158178969948368552070),(220,103915594293390),(224,136905372786861),(225,132503836164269),(226,72845344643625127272333452),(230,1360149213027319846),(233,91282754872004453815599118),(245,932341341542989959),(248,50031738830877),(257,932343540901691539),(258,69521647338553068435914952),(261,6937153602761000305435512970862614),(265,8855473083357954695207),(268,1121529362619277496),(269,3959832618),(270,91812912316438),(272,968375087236817043),(278,837769598330101906),(279,56826413423925238221193362),(280,1089973376486105234),(282,4505254168113135039341533031769144145050140706),(283,1693419988063019036),(287,126034796609696959604080660),(297,36271648864092855810228258),(299,9187564032778806100141),(302,517946396431958042),(303,9187573055923462529205),(306,100617260679303),(318,12214280208),(322,6789226075725338370219),(326,16644513974),(327,175925618925585),(330,7505387856700126030729720984199195),(332,52174349017582079009859655311515041832),(334,199027308986435),(339,1711429987989159965),(348,1711431637256331309),(350,163425616307353245215308726278),(352,420),(355,1548474),(356,4746653366473757432138642799214726),(359,8120623152),(364,50583642456090),(375,9187573047676252905653),(376,14499591248083033849922),(391,1425454),(394,16644489273),(395,2069053393575331976329668780900358),(396,118211393167499),(397,616566986015747811327707029698),(398,104580126695043351846453274),(400,1117025762320228430),(402,532372856547274895651708911754),(403,127007485976711),(404,1540279456911474758),(405,8929061901823173116039),(406,1558296054712582170),(407,1035945575932575944),(408,1558296054712647754),(412,128650444619825),(413,136904701403248),(415,579424854020289055635369484460),(416,1540279456911376406),(417,1540278906820018198),(418,1540279456911474710),(419,1450040),(421,2028466290842674116885172300431366),(423,136903627784342),(424,7018293144695921571928420030791706),(426,7158129430352400441490),(427,1558295504352788506),(431,1504245711217672206),(432,393245),(433,66528171720760),(434,30790016974870),(435,4464630029828141572125),(436,1053955576194228362),(437,1053962173263995018),(439,199018786078797),(441,544999334170427496),(442,2028471242602572963435951522136070),(443,8634112156672665083962),(444,284382826316084952122706882718765975769634922863804445),(445,1026919682631098536),(449,432),(450,416),(452,34760565381070958293868591),(453,1121528814138663081),(454,428),(455,424),(457,75264524642111064458494120),(460,13893132430),(464,114860719424482289627127837),(466,486438792501616669),(468,2332724718724998253256490438705158),(471,15791237168294584082458),(473,517972787932479526),(474,614091710584567811278278090950),(475,63779392733266),(476,544999334170386520),(477,1094493471136981175),(479,7785513052),(480,9150666051479267909830),(481,131955221250102),(482,8966171580347039801491),(483,1089990970954121427),(484,65894427117316265315844242),(485,1089988771796639890),(486,1089990970819895442),(488,66528171753532),(490,8486470661088258408595),(491,13724918087124272259124),(492,136351656124432),(493,842269348727054478),(496,8486488680436113793171),(497,32989308665882),(501,940939005888303287318314573850),(503,7583785007),(504,8855473096552094556231),(505,824241198402494478),(506,873797845257437327),(507,8523413693231168536710),(508,8892357563211104788655),(509,48384350666774),(510,26391433527334),(511,32989308600346),(512,3959816221),(513,544997684231733304),(514,69823804979453883109982376),(515,371),(519,66527433523256),(529,136905372663977),(530,188030850195478),(531,119311441690744),(532,9187505488733838868674),(537,596756014607177867081553363110),(539,1558330689328922698),(540,1441288232414707759),(541,4888640139939716502281388394299568),(542,96768432914478),(543,792726998207307791),(544,463919145969901590),(545,9187564042676088807631),(546,616566985831280373339390542018),(548,8486322025807343861928),(550,130305953980587),(551,8597218666330316988586),(552,1085487371460968624),(556,851283145722814606),(560,1052357241145241328294950420550),(563,62126366629905),(564,1089990971020664967),(565,1121523865061081256),(566,16107044925),(567,4908912645418701678339611441094839),(571,127008023109807),(572,194621209362531),(573,1878133547576557628),(574,995415378779332754),(575,11806956645352945360956),(576,1121515066753458342),(577,16242262243),(578,972895731307700371),(579,1666464917665529957),(580,277330306866150144393750085666),(581,277331515939561726010775109666),(582,16106586159),(586,16711983320),(590,972895730905047175),(592,1121528813870399686),(602,1049465170840576134),(603,16241279037),(604,8855486620552029077654),(605,9187564043223428407462),(607,73148535446330701119840422),(608,118209245298823),(609,579425459663930110099156189318),(610,8486484176286596522118),(611,13282196226605859799080),(613,132506856513737),(616,981897973699403803),(617,1058459724167897239),(619,15975704609030874193934),(621,911198831244134089774303420464),(623,9150666051479267508390),(626,500915584819737903047570367344312033050658),(633,132502896615563),(635,7785513020),(639,7248511035),(644,1450044),(647,133054732320881),(648,131957302050988),(649,130307833176236),(656,1085497268072366249),(669,175929444130845),(670,8486326530506415587471),(671,7932942225992777425031),(672,62569069307998211073687698),(677,75264561576132708304052391),(680,58639802162356030840946826),(682,13724918087124272185396),(683,13356375032561490812970),(685,8966135550450710536373),(687,136355885498580),(688,1040455772025577647),(689,136355885252788),(711,7583784977),(713,842269348727013518),(717,4908882930626186248010804323598483),(718,14351864145614343323654),(719,14698537099),(720,14315123789751604543522),(721,66528171884636),(722,517964540790104090),(723,15089887040847405711394),(725,12765664862997775466522),(726,16107552828),(727,3547451),(728,8855364977177434046481),(729,100616455241785),(730,74962293205221808359006415),(731,7158165463545855164462),(732,932347938948300939),(733,136905573990429),(734,596758131740044746872449204366),(735,14499591230488700059682),(736,14647165183078376472610),(737,3187043),(738,3186983),(739,1053956125815570603),(740,247605539200129040543652315146),(742,111829881547431942942285874),(743,14647165200672710262850),(744,8670807484790635413650),(746,8486470650642897944723),(748,15827788350986566361114),(750,136905372786883),(751,3547439),(752,282280554095039643588122443794),(753,1121528813870317752),(754,136347495309359),(755,14942313105852063088706),(756,8560329705974331457736),(757,75264524642109967228846280),(758,3449143),(759,1035926881885814886),(761,3547447),(762,129207314800815),(763,16643465271),(764,15571148995),(765,118211594076249),(766,13087326224),(767,80273610948675),(770,458800),(771,1515568),(772,9187505489833484738763),(773,3547457),(774,80273610948709),(775,103367400792108542871592982),(776,1035908187906162790),(777,1089951383434608754),(778,1080944184179867760),(779,15052993570294320398402),(781,1932092074401251350),(782,175937967030319),(783,80273610948636),(784,100059182407727),(786,3481935),(787,3514703),(788,131955221282874),(789,1711431637659377756),(790,9150648038178524889256),(791,1116972981198831736),(792,1053922586415644778),(793,7583760431),(795,3449175),(796,1121499123901980838),(797,3514711),(799,3383643),(800,3416411),(801,63779392602162),(802,3514715),(804,491576),(805,15705358563),(806,75264118800223498885726402),(807,136355079839911),(810,136904768463029),(811,7505090787060779112545627602010162),(812,3449191),(813,134706416525492),(814,2941275),(816,363),(818,63779258589244),(819,3416427),(820,3481963),(823,359),(825,8966158069548157690003),(826,136905372328105),(827,122408203798455938494070850),(828,113809789468807),(829,130304208887976),(830,3449203),(831,873798944500670602),(832,96217066496016),(834,132505983885488),(836,2454431560583041301546289728946210),(837,130307833036972),(838,133603012305043),(839,1040445325121503367),(840,972895730300936330),(843,66528238960696),(844,8486344547653704138899),(846,1117025214578606280),(848,8486475169637500305608),(849,1121529363693281496),(850,113809789468811),(851,1117025214175879373),(852,113811266027566),(853,4243215057748501389391),(854,75264561576132710451806408),(857,113810862383150),(858,277330306866150144393750110242),(870,8523413693780991590574),(875,80273610948632),(892,8892308042857663824045),(893,4026982425),(895,1040455770481967273),(899,136351924568121),(908,175929981100087),(909,59379802398768),(911,819735405792378934),(912,837749804301860922),(915,9150670557827942809815),(916,117279825469321911720181794),(918,927821796849270862),(919,11807033228536776048688),(920,963869287847886934),(921,886401642377635721902182555727),(922,981864992377716826),(923,175937967996988),(924,113254932652091),(926,8634004010904221769771),(928,175925820325917),(929,32438747373585),(930,100615380738099),(932,1855615545748676633),(934,119852807692343),(935,487322567697236210098364656279447784841295),(936,13873068555998300373082),(938,1914089222441812042),(939,1117024664621359281),(941,8120639516),(942,1121528812863561843),(943,1085470326278955150),(944,8634112154473641828406),(945,13208413754460270772297),(946,7637591620891941068838),(953,15435874365),(965,1040432681274704047),(980,481935743771099215),(1031,1094495120471548102),(1033,196819561537603),(1034,196819561537571),(1035,136347495833649),(1037,13892935819),(1039,3449209),(1040,3088705),(1041,118761685901447),(1045,7158178974346951868550),(1051,3383611),(1052,2028448957264014187371642338213922),(1053,3481959),(1059,74962330121229603585056975),(1061,127008023109834),(1062,74962256293719262832951494),(1064,13892804747),(1065,1058448728514674830),(1068,131948912025659),(1069,13892698183),(1070,100617260548135),(1071,113811266068646),(1073,118209782169742),(1074,1396182408629731366),(1076,175925820325936),(1080,932341339932147846),(1081,1044962122311065775),(1083,963850593868234838),(1084,819733752497750062),(1090,968374534997622918),(1093,3481903),(1094,1053941280395296874),(1100,75264155684704447117074579),(1102,8412683685344585105555),(1105,1040432131183337622),(1106,3416445),(1108,113811198787734),(1111,7932924192900087103622),(1112,102814740168794),(1113,96217603424395),(1114,102816082477195),(1115,14430003350),(1118,127008023109774),(1123,1044962120432017583),(1124,1040432130981970062),(1127,126456320278589),(1128,133053390143549),(1131,15704342589),(1132,74962293200719305290121384),(1133,13208413754460270542886),(1134,102816149790859),(1136,16711983288),(1137,102816686727315),(1138,13208332681419566997542),(1139,3481969),(1141,15503843463),(1142,16174678121),(1143,11585037195888474431514),(1146,16174678125),(1148,101716705263788),(1157,118210855911559),(1160,2170465435547780508135207559380998),(1162,3088755),(1164,11142315338119445266446),(1165,16175136877),(1172,1053944579265749130),(1176,1080992567254687822),(1177,1117005969499996217),(1178,544998782937727005),(1179,14430101639),(1180,10335928343),(1181,13893189807),(1182,13893189767),(1185,13651108582383788974135),(1190,9150404814659709632569),(1194,16175136817),(1196,539769061058762446553242501160),(1200,16106528815),(1201,1396207697464320022),(1202,1711429987989159996),(1206,1745107),(1207,1026938926433665174),(1218,1026940026482163906),(1219,8929206034605582499975),(1220,1121521666105114818),(1221,16174129201),(1222,16644513965),(1223,1094502817254269129),(1225,1026942225773822146),(1228,13872496542212252172313),(1231,129204361674891),(1232,13893157015),(1236,113813011087535),(1238,8486326530506415587462),(1240,409871001766641678),(1243,1121529363693240532),(1246,131956025802831),(1251,968382784086392978),(1257,56826413423925238221193367),(1258,1026919682966642856),(1265,119310837670039),(1267,1121530462063894697),(1271,108203104088588605979025455),(1273,21475295261),(1274,1630365194696540234),(1275,136905372786864),(1276,16174096433),(1280,1040449725517127830),(1281,931005871798913197877985361976),(1282,1085494518957400233),(1283,1035925232752582790),(1288,9150639005135377129515),(1293,1842027227269890082),(1294,1802329),(1297,75264635363109006095343816),(1298,16711909591),(1300,8486331036855090659496),(1301,1117013668229972168),(1302,15906570445),(1303,13208413754460270772294),(1304,116010826260627),(1305,8855491099955487432747),(1306,1121523315976364201),(1308,1040455772629491847),(1309,1121530463808970968),(1315,7302553858654636807934968194465862),(1317,1855545176065015868),(1319,1040450275608510671),(1320,136905372827879),(1325,1040455770549117063),(1327,299615645683329272013247643682),(1329,1855615545748684825),(1331,21476286524),(1332,238060442583100),(1335,1044962120163614886),(1345,1044962122311327951),(1346,1035945575932559499),(1347,8486466158039527440518),(1349,96768768532615),(1352,14020043460559512240179),(1353,14020647011079904788537),(1355,176479401771068),(1359,797203662216323101),(1361,8929206035155875692742),(1362,8929264583050610270409),(1366,13318999609771288756258),(1376,111838699131638170830815314),(1381,8929061901822569136274),(1382,1089998115900416135),(1383,136905574121529),(1384,132506923630797),(1388,75264561580636860640370904),(1389,1121529364297220297),(1390,21475319864),(1391,21475319856),(1393,14315123789751940145186),(1395,13208918158718316372038),(1396,842273746773524627),(1397,175925820301337),(1398,134706416484541),(1401,97318457401512),(1404,1121515068766748853),(1405,136903627743435),(1406,1103514961828012178),(1407,9187564044322335940742),(1408,15089945614031377539106),(1409,1666395090622799925),(1412,13208413748962376736809),(1413,1040450275608486038),(1417,129206508961931),(1418,1094493471136735379),(1419,132506856521931),(1420,9187564043225576104141),(1423,1026919682631073959),(1424,133606837706953),(1426,9187564043226314367183),(1428,1612345298024734790),(1430,1089990971155439762),(1433,100067437764751),(1434,13893181575),(1435,12618090910408166268950),(1436,12618090910408166268998),(1437,544998782736498744),(1438,8966090515553747280019),(1439,12214313014),(1440,1666398390298886226),(1441,1085463729074946190),(1442,981904030141407378),(1443,8486322025257252274310),(1444,8633913992245169733770),(1445,72846414748459278966317232),(1447,1044962122311000233),(1448,13893157039),(1457,1950085030084952078),(1460,873796744135131270),(1462,13892763787),(1463,8633913992245169840270),(1465,8486470663288824971407),(1466,8486470663288824971398),(1468,1040432681274695830),(1469,7158124910807975280774),(1470,13893132463),(1471,118211392954503),(1474,8523413684433464967302),(1475,599232499111769452597506064552),(1476,175925820260381),(1477,8486430115490425069607),(1478,1040455773166624934),(1479,69823804979453883109982342),(1480,599232499111764944048062873734),(1481,1062978720112394410),(1484,96218677297287),(1487,977399330801049742),(1489,109415424518961254791659562),(1493,8523269561548874596490),(1494,127008023109771),(1497,1693419988063158328),(1498,175925820252177),(1499,100615448510550),(1500,117659959222411),(1502,14020043469356679004211),(1503,873799495061913738),(1504,1053944579802652841),(1505,1085496166949920910),(1506,1121528813870399654),(1508,13577348635934797389872),(1512,1121528814205984944),(1513,136905372336297),(1515,13087727702),(1516,12765628834750780792858),(1519,1117024664621359272),(1520,1121523315976298665),(1521,1117010367546597430),(1522,9150458859502760444038),(1524,986394982230483078),(1529,96768768655499),(1530,128104850071694),(1531,1974501),(1532,968376736503939206),(1533,8597218683924583137414),(1534,8634058125027780444298),(1535,13087760490),(1537,1121523862846480534),(1539,9187568539678377894089),(1542,10334953487),(1543,13208386729564038815782),(1544,128106460790951),(1545,1914089222441812010),(1546,8744810635517526139046),(1548,13208337187767973437478),(1549,1058457524674879630),(1550,103916131229846),(1552,247606446115881703097323814922),(1553,599232500292500697545736077446),(1554,8892384588107202551974),(1557,579425459663930110096941596806),(1560,100617260679315),(1562,136353267253361),(1563,8412544060559849750675),(1564,1121530463808970936),(1566,7158160955548516860042),(1572,1053939631262097546),(1573,100615649910926),(1575,16309338339),(1578,13355924648408021327914),(1579,1085496167889240236),(1582,136355684065397),(1585,124806650757288),(1588,134706416476340),(1590,136354072559709),(1591,133055537627229),(1593,73752297262757529670533266),(1597,71335294362919492103053487),(1599,68915671629080378624770198),(1600,4103501831972760588003893858323376422833782818),(1605,6936818046012461760659),(1606,1085495065290563751),(1608,1040432681274720431),(1610,1121529363692978356),(1612,8486484121854260568154),(1613,1121521114201645228),(1620,7158178974896976429231),(1621,7158165463547868733606),(1622,932341891634380939),(1623,8523413693231168536719),(1626,132506923409584),(1630,761945),(1631,1053959968669909081),(1632,113811198754843),(1633,1035947767908229147),(1634,113811198894215),(1635,96217401974833),(1636,74962256293718160435437736),(1637,96768768688143),(1639,136905372541104),(1640,1080930438539321431),(1642,891425031574052344718489354278),(1644,74962293200719306162569384),(1645,614091105900292554434501009580),(1647,128650444619855),(1648,128656685801578),(1652,968376736571383955),(1654,1085468127255666827),(1660,1441284934148702264),(1663,102814740168732),(1664,1080966725309087856),(1665,986406528176316550),(1666,968374536943911051),(1667,932345739924947091),(1668,1116995522328051832),(1669,203417369329699),(1670,96217603334167),(1671,11142887295272121204750),(1673,1085468127255675049),(1676,8633995072432229269527),(1677,109412029908202684592807978),(1678,1441288228253949999),(1685,1523773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4240868c550e7d 0x135603a862e8213 0x4bc04684e319a9 0x32ac3cb87ff0b2a) (w 0x1a0c654878b0aaa 0x7b42d387670cc6 0x9cc3c086cf03e6 0x9bc13f828304f2)) (q (w 0x1c5422e82c513e6 0x79c3db87f30e8e 0x20ec1c185af0c16 0x1bcc1c288a5071e) (w 0x79c1c2847b08bb 0x7ec4048715058a 0xc0c5447b8d9e 0x170404685e10ba6))) (q (q (w 0x16bc13c82730532 0x1e5c1c1864902d6 0xb140e387f30e8e 0x54c5cc40038de6) (w 0x136633f826c8317 0x26412286390461 0x178c514857b02b2 0x8c630583828133)) (q (w 0x7b426ec4b702d5 0x2f12271c7670d9e 0x138a27ac4c9191a 0x79c26e450591ba) (w 0x1e02282c5050a1b 0xab406086f30df6 0x25c3db8b690556 0x10d204bc5050c26)))) (q (q (q (w 0x11c403384090992 0xdac58b82ff06fa 0x20221b5cbfd072a 0x20141cb836b0aae) (w 0x162404b81790a0a 0xdae2c3838f0cd2 0x13f4404850d0a45 0xdac3e5804909f6)) (q (w 0x1fa404b8179100a 0x25e08085870b12 0x138c1398cc70c09 0x138c01a86f30f02) (w 0x9e04b80270062 0x9d401ac78b0f01 0x2dc32481e704de 0x25e3cb82b509c6))) (q (q (w 0xb521b5c0fd1495 0x20141c1860b08f6 0x7cc0fb800286fb 0x1384367816b09c6) (w 0x1c543cb82bb06fa 0xdf612088a28007 0x286c332823d0c91 0x161c67c44359602)) (q (w 0x14360a88ae88a0b 0x15560f18c11072d 0x178a2abc2830de5 0x9bc2ab880d085a) (w 0x16a60f387db0c0a 0x13922e0c0630f2d 0xafc16185570736 0x5ac30284fd0ce2))))) (q (q (q (q (w 0x125c3a3880501fa 0x20240f387cb0b0e 0x12aa272c5a90b82 0x2c2c0ec842d0eae) (w 0x9c2728323117a 0x16a43ed84e30b82 0x13962168bde8957 0x103c13782770069)) (q (w 0x1bcc292880d095e 0x1f6c2558417085a 0xa01ac47109c6 0xc141ef8411004e) (w 0x22c3428181154a 0x1f6c3db87f5006a 0x1ea43e540358956 0x10445858805074e))) (q (q (w 0x1f6c00180270b0e 0xa0c0cc6f0fd2 0x143a0c0c1810b12 0xd44048483108e) (w 0x161c3ed8181085a 0x604216880d012e 0x161c00140358fb6 0x25e13986f28007)) (q (w 0x17cc12c80bf0de5 0x25c01a812f0706 0x1dc03e83f68303 0xfb4271818103c6) (w 0x6060018483006a 0x1e040a8885f0059 0xd41f684e30302 0x1e0201ac0030906)))) (q (q (q (w 0x9bc04b802716f2 0x138c0b5860511a2 0x181201ac03503ce 0x2014379827308f6) (w 0x166453388f48303 0x141213bc455096e 0x60407e8601012e 0x105c53186f2812f)) (q (w 0x136c0fd86ce8303 0xd440480fd0ce2 0x25941eb8664806b 0x1d1c21a82cd0d06) (w 0xf5e07e86950fe6 0x12bc0138c031929 0xf5c05b851b0f2e 0x19c4137827904fe))) (q (q (w 0x13f404b878101fa 0x27cc38a43d78aca 0x201401a86f307ae 0x202407e80030c02) (w 0x9c2ba8c7e8007 0x79c3cb852504ae 0x1fd43248605056a 0x19d404b87810f6e)) (q (w 0x148a013c43109c6 0x161c285879700c6 0x13ec22e8598806b 0x14540f382cd0a46) (w 0x201407e8695004e 0x1edc3fa8989006a 0xa013c4dd0006 0x3f4013880d0302)))))) (q (q (q (q (q (w 0x1a543008276804f 0xc013847101fa 0x1e2c11183f88007 0x151c1dc40279922) (w 0x15fc00140358dea 0x1bb401ac03500c7 0x261420b835b1096 0x1b8c21686eb0dc2)) (q (w 0xc3c07986d6812f 0xc540e48583078a 0x4642f3833311b6 0x8f42a78163034a) (w 0xee4201851b09d6 0x1b7c36a84b109fa 0x19c41b684170dd2 0xe3c334883b01fa))) (q (q (w 0xd2421686f50dde 0x1b844c286e306ba 0x1a7437841198dd6 0x10ac216837f0232) (w 0x1bb437586e1130a 0x1f4687830e8233 0xe5403285830dba 0x4641c185df0dc6)) (q (w 0x20ec3b181848233 0x12c41dc838f0a92 0xdb420b83ed0dd2 0x1bd437586e1130a) (w 0x1a220c0c003085a 0x1654274823b034e 0x1a1c34a86690ad6 0xedc07e838f079e)))) (q (q (q (w 0x13ec2a383630b46 0xdb436f86d50d3a 0x61637684750dea 0x11d40c281810de1) (w 0x105c37681190006 0x1b844c2842d0856 0xc3a08cc6ef0dd6 0x76406281e707e6)) (q (w 0x2e3436b8b4b1666 0x14a42418469108e 0x22f4032835d085a 0x1b8c08c884b06b2) (w 0x31637586e1130a 0x160c0c0c0b70db9 0x3140018b4b03ce 0x1b8c08c884b06b2))) (q (q (w 0xed437586e1130a 0x1b8c08c8323085a 0x16d2062c0c50006 0x25c37841198d4e) (w 0x3141ad884b0232 0x1b844c2842d0dc6 0x161437340978dd6 0x1bb420b8034818b)) (q (w 0x142c3934035885a 0x10b401a86f10d4e 0xd637586e1130a 0xc2a380810ad5) (w 0x10b437a84170afe 0x1b844c28ad1095e 0x170c56041198dd6 0x6c452f85a10756))))) (q (q (q (q (w 0x286c30b41858a8e 0x8ec0c285a308ae 0x19f437486df0daa 0x61625e81670582) (w 0x141c52f85e70469 0x6142cb859508ae 0x151c37486df0daa 0xb0433e80fd0d2a)) (q (w 0x15ac06284bd02ce 0x151c1b180fd0d0e 0x26141b684170006 0x125c27086eb0dc2) (w 0x1bc421686f5006a 0x1aba01ac57f0232 0x21cc18a40c580d6 0xc1c4d880c5061e))) (q (q (w 0x1a1c2b584af094e 0x151c1b1834d01fa 0x162400184830dce 0x10b437a84170b06) (w 0x31604b80350dde 0x1654257891b0de1 0xa08cc56b0cca 0x4642a381678b02)) (q (w 0x1a1c21686f5082e 0xd437780fd0d2a 0x46606286dd056a 0x25c0c180590da5) (w 0x191a02cc0350dde 0x39c19684fb14d2 0x61615a845b074a 0xd3406286dd0da6)))) (q (q (q (w 0x1bbc04b81190dce 0xaec1e841a5806a 0x13f41d286d2834f 0x1b9c1a681a50de2) (w 0x1bbc06286dd0232 0x3202062c097006a 0xe6c338823d0a9e 0x13f407e840f0772)) (q (w 0x105c37486df0daa 0x1bac370898506da 0x12c401a80970dde 0x314376842d0dea) (w 0xf3c2cb41198de2 0x14cc1088689056a 0x1a5433e856b0572 0x3f416083b70d0e))) (q (q (w 0x1b5400184750a8e 0x1bd4376836d0dbe 0xc3c37c8cda834b 0x1b9c56f805903ce) (w 0x6941c1860b0b02 0x1bbc06281190dba 0x1bac3708985006a 0x1d5202cc417085a)) (q (w 0xe3c27d8475069a 0x162434e80030dce 0x10ac37786ed0b06 0x16408c80c5012e) (w 0xa01ac42d006a 0x1bd42a380598b06 0x3160f686ae812f 0x11542cb82c50da5))))))) (q (q (q (q (q (q (w 0xd407e869508e2 0xc5456e4097812e 0x25c36e83830c16 0x2cf418c86d68233) (w 0x28b41dd8464834b 0x1b5c18c869d1326 0x127437086eb162a 0xa08cc119006a)) (q (w 0xad437a811907a2 0x46622a80970dba 0xe40f3898f0a4d 0xf4427d800302d6) (w 0x115408c820509fe 0xad437a80350dd6 0xd423880970dba 0xe208cca25012f))) (q (q (w 0x4641028adb0b02 0xe604b80350dd6 0x1b5a08cc1a515b5 0x2bec1ca8073013e) (w 0xd44118119060a 0x25c37580390dc2 0xee627803a813f 0x15ec01d85830139)) (q (w 0x27c1ef83e9069e 0xee04b803508e2 0xd423883e90b75 0x4d423786da813b) (w 0xe54032893b0db2 0xc142288afb03ce 0x1114369803b013a 0xe423888230232)))) (q (q (q (w 0x1b8437586ed012e 0x203c0274039806a 0xec0458aa28077 0xee238840d07be) (w 0x2a7c29184fb0b45 0x13c0018ad90dea 0xc7c4c986d30dce 0x1bac23884550076)) (q (w 0xe637080350072 0x7ec37086070aa1 0x22d401c86f10d5e 0x58201dc6db0196) (w 0x146c25784710d46 0x7ec357404f89fa 0x182c338804f012f 0x160c377838301fa))) (q (q (w 0xe437880350b0e 0xd8201ac03b04a2 0x1b4c01c86f103de 0x1b4a01ac0350db2) (w 0x1bc401dc6af08ce 0xd601a86dd0072 0x13e15a8a9315b9 0x86a04ec47501f1)) (q (w 0x10843f5409f842a 0xd041a183ad0dce 0x4665b9810481f3 0x1a820d2c3070959) (w 0x72617482f3085a 0x105c2168b370039 0x1a3c428862e840b 0x8f666281ea846b))))) (q (q (q (q (w 0xab403e850903c1 0x57c6108ba284ef 0x201c1d98475060e 0x322c317803f0b0e) (w 0x9bc11d883b0cd2 0x2004302816b071e 0x23240f3812f029e 0xa4c3fb81e103ca)) (q (w 0x9dc2c18003038e 0x3a411382aa807f 0xfc03a807b0c5e 0x80c155403f84ee) (w 0x8742a0407b84ee 0xfc3c187bb00f6 0x1ee13b82ab0412 0x3a41aa81d9072d))) (q (q (w 0x2d1c03d80330f76 0xd5401f81d9046a 0xfe3dd807b01d2 0xfc0f584d503c9) (w 0x41405a807b01d2 0x18ba01fc0e900fa 0x1d94400407b847a 0x32f4198415f80ea)) (q (w 0xe3431d86450652 0x1f741d683950692 0x57c1cb83070646 0x1ec03a81e5025e) (w 0x161c3f58003100e 0xfe01f85890b06 0xeda03ac8171015 0x19a427387a90b1a)))) (q (q (q (w 0x173a03dc34d071e 0xaf42e983111652 0x19641a6811f0312 0x1154393415f8582) (w 0x1f740af804717b2 0x1ec1d883ad0756 0x202c27d85010a06 0x1914334809d09ce)) (q (w 0xd341c6838f023e 0x201c2c484750fd6 0x20042c180030b0e 0x71c14987f70f72) (w 0xc5a023c03f0f9a 0x4022835f0666 0x1fac1a687f70f72 0x173c1ce86d08003))) (q (q (w 0x140400081890ba6 0x189c0e387f70f72 0xd3427381ab071a 0x1fac1c7866918aa) (w 0xab463685968003 0x13ec1fc8522808b 0x31b431583bf1016 0x57e07e86950ff2)) (q (w 0x202c29181e702c1 0xefa0c4c4fb09fa 0x57c10f818918da 0x429580450556) (w 0x182c01f87cd0526 0xeac07e86950706 0x11c24b87eb075a 0x463687a88003)))))) (q (q (q (q (q (w 0x161c00188070003 0x1fac01f87cd0b06 0x11603b8d08807f 0x1fac024839f0265) (w 0x5e43e688070b12 0x1b442c3807d03ae 0x162400087ea8267 0x201c09985830006)) (q (w 0x161c03e87cd008a 0xb6434a8a908003 0xeda022c0fd07c6 0x57e1d681338a8e) (w 0x1cb20c4c1fd0321 0x1ac5c540d981b2 0x88c00141918346 0x7662ac80028357))) (q (q (w 0x157a0f0c5430005 0x14a424141eb8a52 0x88e29c80028407 0xf1a11ac5290799) (w 0x14a41e5423d8a52 0xb66294858a84ef 0xa114c2290005 0x14a44db422b8456)) (q (w 0xc662948aa2862f 0x2b3218fc68d0005 0x14a4603432d8a52 0xd5659080028667) (w 0x2b2a1acc5291721 0x14a4356439b8a52 0xeae2948aec874b 0x196a1d8c52918b9)))) (q (q (q (w 0x14a42a543b58a52 0xeee29488468773 0x1a21dfc529170d 0x14a44c340698a52) (w 0xf2e2948c22878f 0xa02fc52900bd 0x14a419043cd8ab6 0x86629482188643)) (q (w 0x2bf21e7c5290b35 0x14a463443d78a52 0x97e12f800287bf 0x195a1f4c5291929) (w 0x14a459643f38a52 0xbbe177800287f3 0xa201c6730005 0x14a405343c5878a))) (q (q (w 0x10ae2948486814f 0xb2195c5290655 0x14a404c402d8a52 0x10d629484be8133) (w 0x1e52001c0270005 0x60c0e6402790b2 0x7363c687e70fca 0xb02228c2b30c91)) (q (w 0xcc4e344578bda 0x117606480090b26 0x117211ac96d0469 0x17641c6445d80ee) (w 0x33fc06e846588b6 0x1cb42c386311162 0x3a422e80ed10e2 0x11be320838488d3))))) (q (q (q (q (w 0x95223dc4650c3d 0x172415e8271026e 0x1534295852f023e 0x16643d485970a06) (w 0xb1422d80e501c2 0xa4c0e3847b0c3e 0x3f434a860d0bfe 0x1cb41a682c10bda)) (q (w 0x1cd2070c45d10e2 0x16422e80e10b12 0x3842c3863081c3 0x92c05940e188ba) (w 0x2ce20880a307ce 0x9cc2168b3b007d 0xfa09bc4170dde 0x1a4460880a507a2))) (q (q (w 0x22340de81df026e 0xab402c846904a2 0x16243f281030542 0x9d405d403f8b0e) (w 0x15e4272857a814b 0x91c05288071872 0x1f940818711007e 0x2cc1de83ab0b12)) (q (w 0x1bfc23480c3053e 0xa8402c85870406 0x11245e98802807f 0x9d40f38339100e) (w 0xa8401f864902d6 0x161c0708251055a 0x2f4c4f38a22807f 0x23b42b640a58fde)))) (q (q (q (w 0x413a85471406 0x48c1ef80a48167 0x12d42b98318814b 0x1f1c66f88030a4a) (w 0x9bc46b86488177 0x2941bd80bb049e 0xaac0c681d70166 0xef404a80a10d0e)) (q (w 0x41422e811901fa 0x11a406188a90fde 0x413a8bb2814b 0x12bc1cf8803178a) (w 0x16410186cb14de 0x201a059c6870b0e 0x304443283b50af2 0x95420a841104de))) (q (q (w 0xaac10482250142 0x17b4059812f03b6 0x5c12880fd0582 0x30c45487c7020a) (w 0x1642c380a508d2 0xfe070803f0b12 0x11543f382a70e11 0x1941af8a25069a)) (q (w 0x2962098307020a 0xd405281b30df5 0x3f434a8589085a 0xc62052c38d0c4e) (w 0x46425a83bd085a 0x162406180a50992 0xc842b640a580b2 0x1a1c5d940b39266)))))))) (q (q (q (q (q (q (q (w 0x413a80bb81fa 0x22a422e84af014a 0x11a40618059020a 0xafc23a8488814b) (w 0x19241db81f303f6 0xcf420883a7059e 0x204059856f082e 0x22a439586bf0642)) (q (w 0x11a412880c300b2 0xd343f340818aca 0xc1c28c835f0a4a 0x79c08280650826) (w 0x2cc20b83628167 0x2ec1c682cf0c4e 0x30c02c85890102 0xc5a040c0a508d2))) (q (q (w 0x42168411077a 0x16408280810167 0x20605284690186 0x29404082750165) (w 0x11a4061810500b2 0x1c7a01fc0e1007e 0x10b40d44081910a 0x29422a8a24814b)) (q (w 0x71c43c834d00ca 0x2963ba8469020a 0x1bf4059c2c50c91 0x1df42c480a5062a) (w 0x1922052c0c30b0e 0x76c15580bb855a 0x33a41138ae904de 0x2040618105014a)))) (q (q (q (w 0xfe234845d007e 0x29601f850911b9 0x30e418a8365167d 0x2d1c45a80b502ee) (w 0x82403888dd08ba 0x8bc120805907ae 0xab4155800f1a0a 0x11a401f8193014a)) (q (w 0xaec1f5829a807f 0x43a052c0e708b6 0x38626088b71166 0x181208cc45704b1) (w 0xe8437e4137862a 0x1dc2077c0ef0eea 0x54421a41778092 0xe3c23a8c128353))) (q (q (w 0xa9e3e287c704e3 0x19a40248c9909d1 0x5e427d82bd871e 0x86c15a8bbc857f) (w 0x1a5433484e906ee 0xafc2c480fd071e 0xa9c278817909f6 0xafe27d817909e2)) (q (w 0x168a18cc7b10c99 0x124c18c88070206 0xafc2c487e509f6 0x13c40dd868b05f2) (w 0x1aac20b8a2c8633 0x1a2c3f283190fae 0x5e415381bb0b12 0x13c415f87fb09f6))))) (q (q (q (q (w 0x1f94686860e8633 0x114c17f8276867b 0x6ec27885130d16 0xcf41bbc051001e) (w 0x67c028819b003e 0x13c41c6863b0376 0xed615a8594867b 0x86c10a8d050ef9)) (q (w 0x6ec0cf80510336 0x1fec18c833d0f26 0x113427d8179054e 0x332215fc4f1057e) (w 0x102433d851d0902 0x158402f81e30736 0x3c101815110e6 0x13c40dd819b009a))) (q (q (w 0x54419281a88633 0x1e6404f87828353 0x5bc15a84f6864b 0xcf664684a882df) (w 0xc942a3816f0d2d 0xc6427a833d095e 0x13ec16c851106ee 0xafc101844d02f2)) (q (w 0x5be27881bb0336 0xc6660a851d0951 0xc963c480490f19 0x19ec0f5828d18e5) (w 0x45c0ab84a9099a 0x3c00382bf0406 0xbfc0c982a50542 0x13c40b785110d16)))) (q (q (q (w 0x98408243778376 0x93c5fc820307ee 0x278c601426183d6 0x12842f582870132) (w 0x98204cca050992 0xa8402680510162 0x26400782ff054a 0xbe41bb8a050cf6)) (q (w 0x64c0dd85110d16 0x80c15f800702de 0x17ec2b8404d89e2 0x4140ed800107ee) (w 0xc5412780950126 0xa8452d82a5051a 0x7ac160881f0552 0xa940d484f505fe))) (q (q (w 0x147452d8111095e 0xcf4266867b05ea 0x144415f8203033a 0x13c4026819f0d16) (w 0x1243f5404d8376 0x256192879280a3 0x147446389e308e1 0x2660a888a3182a)) (q (w 0x144404c834711b1 0x2f0433d85130482 0x16427881bb0336 0xa1204cc28d009a) (w 0xc33d88d90356 0x66c0cf849319da 0x6ec278851100b2 0x5be0f38cda8163)))))) (q (q (q (q (q (w 0x7a0d4c78d10d2 0x19dc20b80b50826 0x3044328857104b2 0xc6423c84af025e) (w 0x11cc0d48497067a 0x1a1c2f9866909d2 0x3f41c1838f0c02 0x1e8c3ef87e50eea)) (q (w 0x14440cd817909f6 0x13c40dd868b06da 0x264058805902ce 0x5dc3be41a9809a) (w 0x2d41e481e082ef 0x5dc12a82590412 0x15c42f98545082e 0x3c0b383830ada))) (q (q (w 0x2fcc0978c110946 0x5e427d84af0a3a 0x1640cf85110336 0x13c40dd868b05fe) (w 0x6a402680990162 0x21a404a40998d0e 0x26429281e7012b 0x59c0bc84fb0c02)) (q (w 0x6ec278851100b2 0x25204cc0fd009a 0x2641c1860b02de 0x14440cd817909f6) (w 0x1640b381bb09e2 0x9d40bb4099809a 0x2c4278817909f6 0x5be026809904de)))) (q (q (q (w 0x2c40b782750ee9 0x1340b3809904de 0x1f3402888068133 0x13c40bc84fb0132) (w 0xbba028c04d02ce 0x25204cc25f0c96 0x30e40f3826f0462 0x19d433d81d913ee)) (q (w 0x6ec28880510336 0x13c4026805902ce 0x252058c4fb02f2 0x182c0f3851d159e) (w 0x2c40ad8383182a 0x67c003817909f6 0x19d433d809903b2 0x144402880590336))) (q (q (w 0x13c402681670376 0x1a2c1bf85c6800f 0x13600381bb09e2 0x14638883b30e1d) (w 0xc3a04ac4b1181d 0x2c60978151039a 0xe320b7c2530a35 0xc541b141778c76)) (q (w 0x6a63c184170337 0x29441e141ab885a 0x18243b884410ef6 0x1dc20ddc779082e) (w 0x6c4d483a90612 0xa6c38f830f030e 0x37407780eb0262 0xc1c38e877708a6))))) (q (q (q (q (w 0x1dac15d877d074e 0xdfc0dd401b8dfa 0x118c2c285890036 0x1dbc3bc898906da) (w 0x16bc32280fd0d2a 0x2cdc3ba83450706 0x105c1fd838d0c76 0x335200dc1ab003a)) (q (w 0x197c3bd87610286 0x16842df89f70b8a 0x7b40f982790efe 0x27cc0f381fb03ee) (w 0x1ddc2c286b706c2 0x3f430086fd0e3a 0x3be2b282c10cb2 0x3942ce82c50e51))) (q (q (w 0x3bc3ba845b0b4a 0x6c36d80b9017a 0x1bf43b6871d0eee 0x7407e86950c02) (w 0x2cda00dc1a90356 0x13241e140b982ee 0x3960328134817b 0x73a077c3ad0c85)) (q (w 0x11443c4413183da 0x63c65641878e0a 0x4840c684488353 0x6ee1ee823c8357) (w 0x73617e84910bd1 0xd020ecc1950405 0x214c101423d816a 0x73624781cc8483)))) (q (q (q (w 0xda129c283006d 0x9241c9425f84e6 0x7fc0fe85e31476 0x18c41a6872c83ff) (w 0x3a445882498b56 0xb4a130c46f01ba 0xc9c684428584ea 0x18f430581608537)) (q (w 0x1fac18383ad0686 0xa6c08280b516a2 0xc1c0bb80f882c3 0x16240b0417796a2) (w 0x79c0ba82070992 0x80c03e81e30952 0x18ec2c480f882c3 0x2d418a82590be2))) (q (q (w 0x1f43c18d09020a 0x11ac20b83fa82eb 0x186c1c6429b8292 0x41405a829a8543) (w 0x1294183807d01d2 0xa965dc88b48537 0x5d414d82bb90e2 0x4bc1018a39060e)) (q (w 0x5862c38b5102c2 0x16e433f850d036d 0x2df40a8800b1192 0x16240bb417580fa) (w 0x3a408280b50aca 0x5d400e816100fa 0x1a3c0ec8a3882c3 0x5860ba81610576))))))) (q (q (q (q (q (q (w 0x80a0bac2610209 0x151c07741778b0e 0xfda077c5890e6a 0x76603b816102ee) (w 0xaac104822501dd 0xe7c19d40ef84c2 0x894340872d021e 0x98407782ab0002)) (q (w 0x76c03880770b0e 0x1af2077c151003a 0xa6e3ce833b073e 0x2d412c80b90e99) (w 0x6ec14d810f0146 0x19542bd80bd082e 0x4bc13082c10bda 0x90c2c4824b003a))) (q (q (w 0x8da051c247049a 0xb0440f83d108b6 0xb0440f85470ea2 0x161c0518001003a) (w 0x2c7c07782ad0b12 0x7640a48151039a 0x28e0b0807700e2 0x2f6156850908b1)) (q (w 0x1c7a077c3150c91 0x17a20a4c12f0232 0x1340f582fb0c5a 0xa34155824f03aa) (w 0x2d40a482250126 0x740ba831504c2 0x54c09185870406 0x69407c4093854a)))) (q (q (q (w 0x7416086370b12 0x1faa0a4c5870406 0xb3c18e81b3069a 0x37407883510e5e) (w 0x182c1c28641020a 0x2d40a441a58706 0x79c2c3801d034a 0x1c32049c09303c6)) (q (w 0x2d3a0a4c12d058a 0x3bc049814917ea 0x58405e85870406 0x2f1410340938146) (w 0x2f61018be103c6 0x3be0a988b502e9 0x52602485910f51 0x5d63ba874d04b1))) (q (q (w 0xeb40d9814911ad 0x7416085ed02ea 0x3bc2c480b5025e 0x96c38f4149803a) (w 0x5e41558209044a 0xb042f682610292 0x3bc05a8153025e 0x36c3ae4149803a)) (q (w 0x42c41c41a58bd6 0x14d40d783d3066a 0x2e42ca85970686 0xc141b68175075a) (w 0xb0433e86370bda 0x42e0978385114a 0x42c5ff86650675 0x58c2bd85450aba))))) (q (q (q (q (w 0x8cc0b5864904de 0x105c05c81748217 0x5d605a82c10bda 0xc5a0a4c2ad0291) (w 0x52408582fb099e 0x2ee42c4842b02ea 0x4bc07780b5084a 0x18dc33e812d017a)) (q (w 0x7410182c117c2 0x24c2c38161039a 0x90401640bd8146 0x58405180bd02a2) (w 0x2e43f0402d861e 0x2f627e82708147 0x130c05180531a31 0x1f40058417072a))) (q (q (w 0xec403d87c3062e 0x17bc23a83ad076e 0xfc43987ef0e62 0x4a4092812b0b0e) (w 0x1f8424883030602 0x28a029c48f00b2 0x2c20b89ad016a 0x8243fc87c3062e)) (q (w 0x11d42e6815f00f6 0xeb424883030bde 0x1cc4160867d0fc2 0x164092812b0252) (w 0x1fe421086ea80f7 0xc1c59c8417092a 0x28e248848f094e 0x1ea077c45b0e19)))) (q (q (q (w 0x14c16086370146 0x4ac09487310fc2 0x1fba029c059024a 0xc5a029c0530b0e) (w 0xc0c18087f9084e 0x116c16283d10922 0x1643f080530e1a 0x1fc4077836a80a7)) (q (w 0x1f8403187ef17ee 0x7ec0b5407b856a 0x5aa051c2b50d8e 0xad405187f101fe) (w 0x14e02980a38f1e 0x3be0f780ff0fe1 0x4ac13788e11299 0x1e3a07fc129024a))) (q (q (w 0x46a03dc07b00b2 0x1baa085c05301fe 0xb0440f80ff1332 0x1ec02980850ff2) (w 0x49409581290e62 0x3fe085878e80f7 0xfc18780ef059d 0x2143fc877901fe)) (q (w 0x28c2c4807b00a6 0x1ee06e886280a7 0xf1a042c0cd0655 0x26c06740a3819a) (w 0x33420589a0819b 0x111c23e40cd8052 0x334065809b08e2 0xf7413b816681df)))))) (q (q (q (q (q (w 0x32c04d80ef168a 0x9bc133409b819a 0x18c409e83b2819b 0x2d8a077c71f0c22) (w 0x3fe1fe83830322 0x25ba085c0530609 0x14c426411b80a6 0x4a60298988824b)) (q (w 0x4200ac0530029 0x14c214401180a6 0x4b60298c368257 0xdea017c053005d) (w 0x14c045414980a6 0x57e029889c8117 0x264a0b0c0530c11 0x14c2de417580a6))) (q (q (w 0x6be02989d48323 0xcfa0ddc0530c99 0x14c58f41cd80a6 0x766029843283ab) (w 0x920f5c0530889 0x14c18d402580a6 0x90602983928467 0x7fa001c0530005)) (q (w 0xbc31c405380a6 0x27d2017c127050e 0xb8c5a041ff8cc2 0xb8c099424385c2) (w 0x60c08f413385c2 0x1e1417182df061e 0x293c04d8b0a848f 0x5e4665835e8497)))) (q (q (q (w 0xb741c6811f0c4e 0x1ee2126c2e305be 0x93e27d82cf14a2 0x13841c28667053a) (w 0x93a126c24d03ce 0x199c1af829d0396 0xe341c2811f0c4e 0x138417182df05ba)) (q (w 0x9363cd824d061e 0x93e58c812b0495 0xfb403e875f0059 0x9860e38059049a) (w 0x9d412189150ae1 0x2c9420b84af0f72 0x9843cf824b1506 0x138402c8203049a))) (q (q (w 0x98629084048487 0x109405fc0bf0dbd 0xa7427d82610f3e 0xe341c2863b0cce) (w 0x94402c82030486 0x1e8a121c24d09c2 0x2dbc1ab815317d2 0xb8416d82df01ba)) (q (w 0x2d24139896282a7 0x54c4548bb90dbe 0x18f431a85f30c82 0x94403e80bf0276) (w 0x934121824709c2 0x11dc3cf40bf87da 0x9341218247017e 0xb841718942817f))))) (q (q (q (q (w 0x54e03187ae8277 0x101c09d4243817e 0x1e12121c2430277 0x1ebc121824d8b0e) (w 0xb7415040bf817e 0x33041ab424385c2 0x93409d806284c3 0xb8416f82608277)) (q (w 0xe3c32c8460849b 0xb8c16f82dd0582 0x1ebc05f87ab04c3 0x2d412640bf8276) (w 0xb741c682a10c8a 0x7fc3d7426785c2 0x9de203853684e3 0xa361ab80e70e01))) (q (q (w 0x9c214dc2e105be 0x1ecc17182df0276 0x18941c740bf817e 0xb8c16f811e8277) (w 0x1d4c0c180630f5e 0x47e3c280630f5e 0x294380427180b2 0x180c41b863f114a)) (q (w 0x9bc0f382d10c02 0x9c40a88003184a 0x1db402c8785056a 0x1ebc0b387a3017e) (w 0x9840a9427180c6 0x47a0a9c2710f56 0x59c3d1805904ce 0x1e6a08fc79b0f3e)))) (q (q (q (w 0x1ec1ab426180e6 0x13b4130866b0c8a 0x1ebc1e281830bfe 0xb8417182df00c6) (w 0x59c3d180590f0a 0x2fc3b680ad023e 0xacc1d7407b8f36 0x93406e86450e02)) (q (w 0x1643c280cb1a0a 0x47c3cd81670f46 0x1d4c126c0bf0eda 0x18c1e2407b80f6) (w 0x98403d85fe84c3 0x1e6c05f876d015a 0x164123407b823e 0x91c58987ae848f))) (q (q (w 0x1e6c039824d0f36 0x8ac20189ac848f 0x32c03e80790bfe 0x47c3cd80bf0eda) (w 0x1974517422b848e 0x22f406e87ab06ae 0xb8c16f82dd10c6 0x1ecc05f876d05c2)) (q (w 0x1e6c0b387a302a6 0x8ac03d87b9023e 0x7ec3058b8880f7 0xd5c38086bb0c8e) (w 0xb8416f886301ba 0x1643c281530f66 0x2fc3b681670f46 0x190421b8104823f))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c1508385016a 0xb8416f82dd023e 0xa3208fc1670f46 0xd7c311864105c2) (w 0xb7403d811f00ca 0x1e140b387a305be 0xb8c13b407b80b2 0xd7a08fc07b05c2)) (q (w 0xb7c16e813b8276 0x54c03586ba82a7 0x2ce059870080d7 0xca405980d30dbd) (w 0xb74121838d0c76 0x8e435a40b385c2 0xedc3028633081e 0x1ee436f8283023e))) (q (q (w 0x1e7c1258417085a 0xb8c035879b0166 0x1ec17682e10e46 0x2172035c753092e) (w 0x82432c849f0196 0xb8c16e811f0582 0x2fc3b6806b0f56 0x12bc2bb87b88167)) (q (w 0xca440984170ace 0xb0431d85450cb2 0xb8c16e838d076e 0x1ac3d5807b05c2) (w 0x1ea035c0b30f3e 0x1eca059c7b90266 0x1ebc1018bc503fe 0x54403d82e305be)))) (q (q (q (w 0x34e05f876d00d6 0x11fc300863f0535 0x4ce05f876d05b6 0x132425d8c9b07d1) (w 0x4cc3d98bc50312 0xad406985850f46 0x5443c280b300f6 0x1ae03580bf0eda)) (q (w 0x15dc05a842d0849 0x204c09784af04da 0x8242a28659093e 0x47c1db82c10c76) (w 0xb7403587ab071a 0x2cc03d82e105c6 0xa72035c0bf0eda 0x190433383310b1a))) (q (q (w 0xb8c16f8385076e 0x161c2c487a305c2 0x522035c07b00d6 0x16203dc02f0296) (w 0xf43ca40b382ee 0x1bc036859c817f 0xfc187406d80d6 0xd5c021837480df)) (q (w 0x10641a589b10662 0x10e03583ad083a 0x41c08688e50e75 0x41e19183c081a7) (w 0x312a086c0270c91 0x1614401891900ca 0x47e075838f1116 0x82408f812f1861))))) (q (q (q (q (w 0xc3c51987950436 0x27c3bf411f8b0a 0x59c1878a33023e 0x2d2208fc7950b0a) (w 0x22a403e80b5043a 0x47c0758585001e 0x4ce0b38795042a 0x47c0998d070efd)) (q (w 0x200a08fc58901d6 0x9bc086413388ea 0x3c004807e8297 0x3040758105023e) (w 0x9a41dc8bbe823f 0xa0c0f3878b1016 0x1c4c0868b8904de 0x3f4300800f002e))) (q (q (w 0x1bc40b385890f2a 0x1c4a08fc0c1023e 0x47c3bf82730e82 0x1e5407e86010de2) (w 0x9cc147411f8b12 0x1d043a283e282a7 0x1c4c013817781ce 0x7fe07e86010526)) (q (w 0x7fa10dc2730e81 0x47e08f87e70182 0x1bc407e86010435 0x47c3bf81ff8e26) (w 0x1dfc05f8736823f 0x11b407e86fb0c02 0x244205fc11f0de2 0x1ac178411f80d6)))) (q (q (q (w 0x1603580048437 0x462035c06b06f1 0x4663bf830f0426 0x5720ddc1c90375) (w 0xfc049415782ae 0x56e090815a8127 0x5ac16981fb07b1 0x15a0aec3830c16)) (q (w 0x1b2202bc18f037e 0x63e36581a30766 0x68e00c81ed05a9 0x3da0dfcb49061d) (w 0x54425d40f783da 0x84e3378c0e8393 0x27da10ec26f0c91 0x242e8422b80a6))) (q (q (w 0x31c0a7807710a6 0x2a4107823e8473 0x16fc157827b0aa6 0x50c2e580050436) (w 0xcec27e8048800b 0x8b439681e10ac6 0x1cd40ed81270732 0x2e14256819f0c62)) (q (w 0x4540bc806302ce 0x44417b82e505d2 0x17b449c825a8093 0x5e412e82c101ba) (w 0x76c0978721042a 0x45408882e5095a 0xb9408a8251170a 0xd9c30f40a98222)))))) (q (q (q (q (q (w 0xeb41f7833b0f76 0x6842c2873517ae 0x2a43b78561061e 0x1c8408882e5022a) (w 0x158403181a08153 0xb9408a80a90092 0xb140d140498222 0xc3c07e86010c3e)) (q (w 0x44408a82e50ac2 0x6340b881d48153 0xb945c285f9095a 0x71c01f802c82e3) (w 0x1640b88b85024e 0x12408882e5022a 0x346c39a40498152 0x2a62c385890c62))) (q (q (w 0x2f5c1ac80b50c1d 0x5c404f871e82e3 0x1ed204fc7210c22 0x79c0f781718a46) (w 0x68e1cc8065039e 0x6842c2809f0e69 0x19a40d1872d0152 0xe341c7863b1116)) (q (w 0xc3c0888179009a 0x68204fc0490c22 0x27e04f806300b2 0x5c2054c1990221) (w 0x56c5a440bd817a 0x7c430f415b833e 0x5e402c81718e42 0x6540b8419f8e6a)))) (q (q (q (w 0xe3c3348d1b0f62 0x18440548179033e 0x44404f87350092 0x18c449480bc832b) (w 0x2f60b3804d0b0a 0x11d409788e517ad 0x18c45a4815b1076 0x2a40b38585071e)) (q (w 0x6542c480650c22 0x56e0888049013e 0x162430881790179 0x4ea05ec1110092) (w 0xfc43b4111861a 0x124308834d0222 0x161c318815b0152 0x5c405e8735013e))) (q (q (w 0xfe0bc80bd0e6a 0xdf45bc4049802e 0x2f63c5830e813f 0x105209dc17b0e25) (w 0x6ba0adc41307f2 0x5c60f181e502e6 0x79c0b9c1dd061d 0x6562a383b482f7)) (q (w 0x67e2098b9f0829 0xc3a026c04d0a45 0x63418741a183fa 0x1b60368ae2831b) (w 0x5120d1c2b50df5 0x2e410541af8562 0x73e5a1830e8173 0x6aa0eac675061d))))) (q (q (q (q (w 0x5c45bc41ab83fa 0x1d0204fc151013e 0x34ac32441718506 0xc0f0c26f03bb) (w 0x2b7c410856a8007 0x148c28f81e7095e 0x27e42b541fd8a8e 0x1a6c305881f15be)) (q (w 0x7f427d85950d3e 0x92a0fec547056a 0x114437e4107820e 0x1dfc159815c8417) (w 0x1584187420f8dfa 0x232402a8b48842b 0x79c13780bc8437 0x8b615e82a6817b))) (q (q (w 0x50c2b480210881 0x11d418683b30932 0x13ec54b82d28287 0x7f650e81fc847f) (w 0x182079c0f3061d 0x23e42f140619786 0x70406d89f70456 0x886143822081b7)) (q (w 0x1a2115c42f0eb9 0x8fc5e840698512 0x14c15a826f0a8a 0x14e00d85e31476) (w 0xbac17982e50249 0x8fe2ee824e824b 0x342047c371011d 0x112068c211056e)))) (q (q (q (w 0x294389404588b6 0x1b4c1d086e68423 0x8de11b87168487 0x29635880a50d85) (w 0x1faa120c1c10481 0x172123c7990742 0x51c187405d822a 0x51e0cb830e822b)) (q (w 0xc3a0a7c14f061d 0x71c03f407780ee 0x65e0f1830e80ff 0x8020cec1c70339) (w 0x79418741e3838e 0x64e0c9830e83cb 0xc3a0a8c151061d 0x76c187407180e2))) (q (q (w 0x1f603e830e83b7 0x5620ebc1d7061d 0x71c47c4159838e 0x6e60dc830e8403) (w 0xc3a125c99f061d 0x71c1ac424d968e 0x96e5bf830e849f 0xc3a12ecb51061d)) (q (w 0x71c5c2426796f6 0x9de0e38b8e84e3 0xc3a146cb7d061d 0x77c187429387b6) (w 0xa6e340830e83bf 0xc3a14ecbf3061d 0x30f418742a19152 0xa9e0e38afe854b))))))) (q (q (q (q (q (q (w 0xc3a158ca8b061d 0x237418742b787ea 0xaf6464830e8577 0xc3a15fc4c3061d) (w 0x32ac18742cf90e6 0xb4e0e38a2885a3 0xc3a16dc1c7077d 0x71c2ea42dd98f6)) (q (w 0xb86689830e85bf 0xc3a171c1c70d31 0x22cc18742e99836 0xbbe676830e85db) (w 0x281a178c8b5061d 0x71c08b42f5838e 0xbe60e38af2822f 0xc3a0dac1b5061d))) (q (q (w 0x113c18741918322 0xbf60e3853c85f7 0xc3a17fc1c707a9 0x228c187430189e6) (w 0xf601e830e8607 0x3122182c449061d 0x7341874309838e 0x7660ec830e839b)) (q (w 0xc3a18cc1c70d99 0x71c2d6431b89a6 0x55e0e38156863b 0xc3a02dc05b061d) (w 0x11c18743238aaa 0x6000830e808f 0xc3a0c4c189061d 0x38418741b7836e)))) (q (q (q (w 0xc960e3873681c3 0xc3a0d5c1ab061d 0x62c18741a98352 0xc9e438830e8317) (w 0xc3a049c093061d 0x71c08c432996de 0x71e0e4830e8233 0xc3a02bc057061d)) (q (w 0x17d418741c98472 0xe001830e8473 0xc3a034c069061d 0x27c187421b8436) (w 0x216042830e813f 0x122029c053061d 0x1aca024c00d0026 0xab40b5430f82f2))) (q (q (w 0xcc60fd86b88657 0x1c5a0eec27503b9 0x17dc07e86010e82 0x18120eec1dd0f32) (w 0xad418e42758662 0x9d413986dc856b 0xb7429142758f2a 0x1ae216ec50b06b6)) (q (w 0x34ac37d433183da 0x7ec30243358dba 0xcf607582a08677 0xbac173804909f1) (w 0x4ce09987fc8093 0x1b2219fc2730dd9 0x68c01d43418b1e 0xee13a81ff04ea))))) (q (q (q (q (w 0x5be27e82c302dd 0x7fe03e83290541 0x95a13acaad098d 0x13418242578342) (w 0x79c37a804d83aa 0x94438c81a3016e 0xcd407e86010076 0x68c5da86ae84a3)) (q (w 0x3f4300833504a2 0x946183825c8347 0x79c30282730301 0xec0d181dd13ee) (w 0x60640d81be8077 0xe3432282950b55 0xe1433382c10cfa 0xce405b41a3875a))) (q (q (w 0xa9419e8266837f 0x776146807d0b3e 0xc9a0d4c1a90399 0x1f4130886310a2) (w 0x1f40c081e4839b 0x1dd407380448303 0x1bf4159858500c6 0xcea022c03b0ed6)) (q (w 0xa563ca86b90e0e 0x34ac1ca850905d1 0x7ec35b42a580fa 0xba637e84010587) (w 0xc1601d876b0efe 0xe540b0844b08e1 0x5aa0b0c2a505b2 0x144159817100ea)))) (q (q (q (w 0x67c14a812f060e 0x182c065803503fe 0xa9403e81610706 0x94407c4051860a) (w 0xafc42882a1016a 0x3cc0ee8051003e 0x1f40b0838d0c76 0x1aa2028c2a5060a)) (q (w 0xe5415f80550a12 0x1f40ee8d2b039a 0xa9418280f300a2 0x1dac18a820a80a3) (w 0xc8c2be40558076 0x82c0b5826f03ce 0x1dac37e82b30036 0x1d602a803b00fa))) (q (q (w 0x116c057830f0e35 0x59c3ba84fd01ce 0xacc022877d00ea 0xec3b5877f0dfa) (w 0x5441528180808b 0x1160288045015f 0xe5437e83490309 0x1d403e81670eea)) (q (w 0x146022803b0ed6 0x8ac0958af90215 0x4ac242810a80eb 0xf9408540e78456) (w 0x2fec05585790afa 0xa1c03a839509de 0xb7405683990322 0xd6c08d84c480eb)))))) (q (q (q (q (q (w 0x8e40e4839504ba 0x18403e80510636 0xb62055c07d008a 0x2b403481dd00ea) (w 0x144022807d0156 0x440d081a880eb 0x99a055c04505de 0x46e1cc8c2b078a)) (q (w 0xd5404d83cd0215 0x21441ca82a106ba 0x192c0ee811b0156 0x1f4022806301e6) (w 0x2bc0288075051a 0x10043ad404580a2 0x14614a8961091a 0x100438b4075808a))) (q (q (w 0x1e6440581ef0157 0x1e62057c04500ea 0xa0c086405180a2 0xacc21c40f38de2) (w 0x180401d876b0dfa 0xda085c04501fa 0x43602286b90e0e 0x34ac32482830485)) (q (w 0x16bc34a838d0c8a 0x3f408680630b0a 0x43468e811b8706 0x4ae02280fd0c02) (w 0x2be0958061015d 0xa0c0b880370d61 0x1b420b0c0fd0c02 0x343a098ca110262)))) (q (q (q (w 0x2bc032813102c2 0x4ac1c185df021a 0x2db404040af808a 0x6ba0b0c2610196) (w 0x5fc31985df055e 0x74a0b8c1ef0706 0x2fa462585df00ca 0x137c02e8383025e)) (q (w 0x17c1968045024a 0x1762cf80af0406 0x2eb445e8079115d 0x1bc2092c0cb078a) (w 0x32fc210818302e2 0x1941cb83071672 0xeb4685805103a6 0x177c33e80b10856))) (q (q (w 0xb0400f812f0c76 0x41c26f838d0706 0x125c022803b00ba 0x2bc08d820300be) (w 0x22c0fe40518216 0x43405783870332 0x14608d82d900a2 0x3f40b587490189)) (q (w 0x49400f80751a56 0x114085811b00a2 0x193c5df4051815e 0x1fac13785250b3e) (w 0x10040f8874103ce 0x3f430087bb0e2e 0xe5c032813080bb 0x5c42ef880b00ba))))) (q (q (q (q (w 0x1d2c0958a110706 0x1443cc87830fee 0x2bc24b80450076 0x176101811680a3) (w 0x7aa02fc23b02dd 0x280203ac4430eba 0x2264518408b8196 0x22e092808b0406)) (q (w 0xe2c29182f91725 0x93c073835b0a16 0xfb411f80cb17ae 0x14403180ad008a) (w 0x2c60568160815f 0x3f43008d2b0649 0x18840b540e7808a 0xec3b586fd0566))) (q (q (w 0x2efa085c045020f 0x4a40488159043a 0x5a40578d2b0466 0xe1c0cc80ad008a) (w 0xb6407380510216 0x1441c3819900ea 0x15d45df407581ce 0x10ec58b847105ea)) (q (w 0x2c41978a850592 0x2b4031816706aa 0x39c0cc80750216 0x14402283870076) (w 0x17451a81e280eb 0x940e080450406 0x1d44fb83870332 0x2f12012c0e700a2)))) (q (q (q (w 0x78c61c816d0446 0x7044fb80250402 0x144022807501ce 0x53c063839a804b) (w 0x340c07040458012 0x5441e580cb07c2 0x9404280cb0736 0x1c40a3843c80a3)) (q (w 0x1760f3826f0b6e 0x2fc3da80b715ba 0x9439e878880eb 0x1dc0388112815f) (w 0x14204fc09f0606 0x18a2058c02507c2 0x24c41b940e1804a 0x20ec25887330642))) (q (q (w 0x163c36840e7871e 0x16141a081bf01ce 0x2c400f802501c2 0x7ec35840e1860a) (w 0x9bc14a86050e82 0x32c5ba83cb1462 0xe0c3058305010a 0x35a042c02501c2)) (q (w 0x22400c40d7804a 0x8409780430496 0xc3430786ab11b6 0x2dc0fd86bf0d86) (w 0xe34322863b0392 0xe3c41d84b1102a 0xd4c18980048043 0x28bc1b781b10746)))))))) (q (q (q (q (q (q (w 0x2545e4816b0346 0x1efc0fd813f08ea 0x9401d86bf0f8e 0x182c33488e7070a) (w 0x20ec25888150706 0x1ccc66f4005871e 0x20ec0128021000a 0x160128c35071e)) (q (w 0x1b240fd88cf02d5 0x10ac06b80050043 0xb0433e8085003e 0x1852002c30501c2) (w 0x2fc14e819700ee 0x79c2d986048087 0x22605f839a810b 0x22405a8cd10881))) (q (q (w 0x161440183b3025e 0xc14058801f07e2 0x202c3fe80250f92 0x33443554095800a) (w 0x2543f38051003e 0x2fc3e487fd1016 0x160128305000a 0x13a04ac1e104d5)) (q (w 0x2894300869508aa 0x10b4058876b01fa 0x5aa070c0050076 0x9435f81fb0e72) (w 0x12cc28b806a81cf 0x7ec24c86c50d62 0x5ac23a81f903ea 0x34c1868d2b037e)))) (q (q (q (w 0x7c06b858501ce 0x1a541c786691076 0x1ae01080e101fa 0x1daa069c2c302d5) (w 0x1cb2070c03b05d2 0xc5a085c7350c1e 0x14406584850972 0x5da086c069085a)) (q (w 0xe7c36186b10566 0x35c07380fd0c02 0x1c2423386c28237 0x39c08d80b50c1e) (w 0x384086801f01ae 0x1ac002838d0c76 0x52c2be40218042 0x22405a83fb082e))) (q (q (w 0xecc24c812f095e 0x1d41f888030266 0xe3c300801f1076 0x2fc3fe80fd00a2) (w 0x14010877f0f2a 0x1daa002c0250076 0x59a010c03b041e 0x7ec052406b800a)) (q (w 0x182c69581bf05aa 0x3f434a83830b5e 0x7ec35c838d0c8a 0x1f9c108880280eb) (w 0x34ac0b580750f2a 0x16bc035800500c6 0x191407e86950706 0xcc1cd4005871a))))) (q (q (q (q (w 0x32c17f815b0796 0xe7c073406b804a 0x5fc06b82b30d62 0x1418e8027000a) (w 0x3f4300847e800b 0x8400280279a56 0x84079880a8043 0x1401383048043)) (q (w 0x86c02b8206804f 0x6d4038824b0652 0x27c06380cb0c2a 0x54401380bf0086) (w 0x140128021060a 0x9c15a87948043 0xfbc10a40218042 0x1e1c3da82eb05ca))) (q (q (w 0xec00280210ede 0x192405e816a800b 0x1e2460c87908043 0x1d740dd4027804a) (w 0x11d41ce8a468087 0x1e003852280af 0x10b400280250085 0x80c0c48c6280eb)) (q (w 0xb3c0e3815100d2 0xec029876a8113 0x142648089000a 0x22618088d880a7) (w 0x27e36587430e21 0x29635f87430e09 0xacc3a08745052d 0x60c05280f70d62)))) (q (q (q (w 0x177c07e8601013e 0x29601283830b5e 0x2bc268873907fd 0x50c24540af804a) (w 0x69c2e2859508be 0x7c0a081f30a8e 0x1bb436a86e30d5e 0x1c1c3ad80b10dd2)) (q (w 0x8413d82810506 0x20ec695864902d6 0x3f41c786010d2a 0x15428a80250076) (w 0xa0c06240bd800a 0x2f4695864902d6 0x161402b8806817b 0x169c00f830d0cc6))) (q (q (w 0x7cc13c80b11002 0x1924010883b03ee 0x1fdc28a838f0802 0x1b4401287cd0e96) (w 0x15438b82b30dea 0x8605e8799000a 0x1b4401081ed0155 0x1c1a010c0bd0f32)) (q (w 0x34ac32482830486 0xe3432283830b5e 0x15e01080fd0d2a 0x1a542d78645048d) (w 0x3f41c1838d0e2e 0xa3a010c0570042 0x1ac202bc6b90e0e 0x177c07b86c303e2)))))) (q (q (q (q (q (w 0x43c1cd40ab8706 0x2f612b80148163 0x1b8c373860f0dd9 0xe3431d80b8818b) (w 0x8c185808e8173 0x14c424c84ed009e 0x16143b0877d0936 0x7c41ff877501c6)) (q (w 0x151425782fb02f2 0x19a433e857b0afa 0x9bc30086951076 0x3f41c782c103ce) (w 0xacc3bd816b0c92 0x1dc400d86fd00a6 0xec3b5871d0eee 0x3ac1cd401b804a))) (q (q (w 0x8400d804517d2 0x88424280bc8047 0x1a40028051085a 0x165a027c0210036) (w 0x161429687bf08b6 0x303c24d87c70532 0xb44292812f095e 0x5ac137827f03ce)) (q (w 0x1ce4371818715d6 0x1e243e087c50e0a 0x1804002801b004a 0xe0c2d780fd0d2a) (w 0x146010838f1076 0x114c1b483810389 0x333c0968a3102ea 0x2540f3826f03b6)))) (q (q (q (w 0x414058816b0c92 0x1a4012802305da 0x34ac1638585008a 0x8e010801b000a) (w 0x5ac0f380070879 0x9469580230202 0x30646614007800a 0x12bc104802707c6)) (q (w 0xb442928269025e 0x5ac32481e704de 0x7c002801b1a56 0x13c010838f1076) (w 0x1922011c00700a2 0x304695816b00ba 0xb64010801b0046 0x1e0108053000e))) (q (q (w 0x91416d401b820e 0x14048857b05a6 0x105c05a80b88047 0x116012802304d6) (w 0x8f2027c0750041 0x8c18680a5082e 0x9bc36486bf0d72 0x34ac0b5864903da)) (q (w 0x6c2c2804f003e 0x1c010838d0c76 0x2bc3c4404f804a 0x2940134051804a) (w 0x29c2a28579095e 0x2d41348209196a 0x105c094812f0172 0x79c1378023008a))))) (w 0x7c695816b0c92 0xe3c41d804f00d6 0x840128007000a 0x78036)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116995521522630702),(1,8892371077308789702702),(2,1966266),(3,126456857837683),(5,963884132261617799),(8,98967590600843),(10,98967590600851),(12,80273610948624),(14,14362787926),(15,14362820694),(16,16644522099),(18,1695930),(20,13892771975),(22,8523359635189950996526),(23,1121499123834855559),(26,1761304),(27,3758481425),(28,16174997528),(29,1523767),(30,1080966727187955758),(31,94018043199622),(32,109411771653779054783848495),(33,75264524637600870110445683),(35,9150620991289979502638),(36,15839617219),(37,1121499123834839191),(38,9187564042673605443630),(40,1053962172055011375),(42,16644522166),(43,1441288232683126831),(44,1532018),(45,8486434621845811585070),(47,7464223873909345674024313214599202),(48,9150670556728431075470),(49,1925234),(51,126458401448087),(54,247611886060695529794364915727),(55,14429937710),(56,9597706286),(59,9597673518),(61,9187320822454533054599),(62,13892706350),(63,927820147581829167),(64,968354193495605302),(66,100617193570454),(67,463901001343385614),(68,614091105900292548936405704750),(69,75264266387686887511220371),(70,52174511276858908223245567086349860904),(73,74961924054142260064706606),(75,7583703064),(76,75264524655616365983866994),(77,14161666199),(78,109412029935226482185691215),(79,128649974472751),(81,8043748803868984664179),(84,770195809891303502),(85,981828153435873322),(86,136903090692231),(89,1859771),(91,483376),(92,69521278336062065973321750),(93,1548344),(95,16107331696),(98,846820508149536170096906666006),(102,100617260679225),(104,517972784979550255),(105,100063141920822),(106,499728),(108,7600716159789226647567),(109,9187564043226314358990),(114,644071375254192175),(119,4746653354684074017435684610555951),(122,1121528813870080169),(124,103372308143959300899389462),(125,508965587939352605),(126,413),(127,8486430115488411803690),(129,128649974751323),(132,1630431714076123171),(133,56828918895174176700687689473816453142),(135,873790146729820294),(136,463918595677175822),(137,873796743799586950),(138,100616656707630),(139,9187564043226314096687),(140,72544035498868365467181078),(142,873793445264703622),(143,264949393471234821048244518918),(154,463901001410535438),(155,16644489264),(157,136355548913692),(162,411078048925822023393198867443441444667426),(164,98967590625448),(167,100616522227758),(168,127005875298350),(169,1441182120482643985),(171,1085467576962695215),(172,1035920284480225327),(173,8043748798918967836787),(174,136351656583228),(175,968387733029568659),(179,1794162),(181,491568),(185,792727004046802990),(189,765703205647949870),(194,1085417542941892637),(197,127005002620974),(198,102815948431406),(199,70730646769448071912087568),(201,102815813951534),(202,1711434386572673083),(205,1116992771267125336),(206,1053936882281431087),(208,132503030833198),(210,75264524642109967228846195),(213,8892366574258851520558),(217,13825065021),(219,7158178967747667476526),(220,103915459821614),(224,136905372786861),(225,132503836164269),(231,1085462629361762350),(234,136905372278830),(235,97318255845422),(236,72844680538322124657705006),(237,94019452526638),(239,96768433111086),(240,1523897),(241,97318323159087),(242,93469629595694),(256,101716705247279),(257,15705333875),(258,103372345032980684209872918),(265,517972787999858726),(266,1040455772025577518),(268,1121515067156136051),(276,102816619585650),(278,579425459663894030720105799722),(279,56826413423925238221193362),(280,321),(282,119860928594035),(283,1693489807051382812),(288,1121528813870022824),(292,57493857411620293063866376159171895322),(294,8486322022506594091054),(297,66523607801873),(301,118211392626734),(302,13893156910),(303,30239724085265),(306,100617260679303),(307,7157994304219489812526),(312,8523413684433464639535),(314,2434166482744992814041768730624034),(315,69823804979453883109654575),(318,12214280208),(322,175929981108279),(329,842264400186425390),(333,80273945772048),(336,113809789468718),(339,9187564044321865908271),(344,96767157788718),(347,873797843311255598),(348,1711431637256331309),(349,102816149495854),(350,1040432130646196270),(351,579425459663930110096673128494),(352,420),(360,7158165463547868659758),(367,8486470650642897723439),(368,1085468126920122414),(369,8486344547652093501487),(375,1085468126852767790),(376,102814404665390),(381,8597218666330316947502),(382,8486326530504804917295),(384,132502762119214),(388,1053939631060500527),(394,16644489273),(396,8523413693780991590447),(398,16106618927),(399,101167351881842),(405,1548336),(408,102258474098735),(409,9187460451637516640371),(415,126450682765367),(423,136903627784342),(424,7018293144695921571928420030791706),(431,1504245711217672206),(432,393245),(434,30790016974870),(449,432),(450,416),(452,34760565381070958293868591),(454,428),(455,424),(466,75264487744112722489966707),(469,134704403030131),(473,517972787932479526),(476,75264487744095128089059443),(477,74962256293718162583183475),(487,4422095196012588364345445438349427),(488,66528171753532),(491,1103481976277581939),(500,1121523862913581171),(505,7505070978810781986970028349177906),(507,8523413693231168536710),(510,26391433527334),(512,3959816221),(519,66527433523256),(529,136905372663977),(541,4888640139939716502281388394299568),(543,792726998207307791),(562,481935193209544730),(613,132506856513737),(619,15975704609030874193934),(620,7158160957199126675594),(623,9150666051479267508390),(639,7248511035),(644,1450044),(669,175929444130845),(671,7932942225992777425031),(722,517964540790104090),(725,12765664862997775466522),(727,3547451),(728,8855364977177434046481),(731,7158165463545855164462),(750,136905372786883),(751,3547439),(754,136347495309359),(756,8560329705974331457736),(758,3449143),(761,3547447),(764,15571148995),(766,13087326224),(770,458800),(773,3547457),(776,1035908187906162790),(778,1080944184179867760),(782,175937967030319),(787,3514703),(792,1053922586415644778),(793,7583760431),(796,1121499123901980838),(797,3514711),(802,3514715),(804,491576),(819,3416427),(820,3481963),(828,113809789468807),(830,3449203),(831,873798944500670602),(850,113809789468811),(853,4243215057748501389391),(875,80273610948632),(893,4026982425),(911,819735405792378934),(918,927821796849270862),(934,119852807692343),(935,487322567697236210098364656279447784841295),(953,15435874365),(980,481935743771099215),(1037,13892935819),(1045,7158178974346951868550),(1053,3481959),(1069,13892698183),(1073,118209782169742),(1083,963850593868234838),(1090,968374534997622918),(1111,7932924192900087103622),(1112,102814740168794),(1131,15704342589),(1137,102816686727315),(1141,15503843463),(1143,11585037195888474431514),(1157,118210855911559),(1164,11142315338119445266446),(1178,544998782937727005),(1179,14430101639),(1182,13893189767),(1194,16175136817),(1196,539769061058762446553242501160),(1200,16106528815),(1221,16174129201),(1222,16644513965),(1246,131956025802831),(1257,56826413423925238221193367),(1271,108203104088588605979025455),(1273,21475295261),(1275,136905372786864),(1282,1085494518957400233),(1301,1117013668229972168),(1302,15906570445),(1347,8486466158039527440518),(1395,13208918158718316372038),(1396,842273746773524627),(1409,1666395090622799925),(1412,13208413748962376736809),(1434,13893181575),(1445,72846414748459278966317232),(1493,8523269561548874596490),(1499,100615448510550),(1500,117659959222411),(1505,1085496166949920910),(1506,1121528813870399654),(1521,1117010367546597430),(1522,9150458859502760444038),(1542,10334953487),(1550,103916131229846),(1557,579425459663930110096941596806),(1573,100615649910926),(1579,1085496167889240236),(1623,8523413693231168536719),(1630,761945),(1644,74962293200719306162569384),(1648,128656685801578),(1652,968376736571383955),(1663,102814740168732),(1664,1080966725309087856),(1668,1116995522328051832),(1677,109412029908202684592807978),(1685,1523773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x14695850913ed 0x59c003c021000e 0x16dc08a80888037 0x79c13782d1063e) (w 0x18c695816b0c92 0x860038055000a 0x15c04f81830155 0x8e02880fd0c02)) (q (w 0x1c031801b0042 0x9e00380628043 0x1401080070005 0x59c031802300aa) (w 0x6143b54003800e 0x9c3be834d0dfa 0x943b8801b0eea 0x4200dc0050076))) (q (q (w 0x16da008c30105de 0x26400881e1063e 0x1c00d816700c6 0x232001c0050006) (w 0x7b42d781830d8a 0xe0c04f816303d2 0x5aa00dc64902d6 0x6c69580030662)) (q (w 0x1c00180630076 0x255420040039a56 0xc00287870e06 0x1c57387b0800f) (w 0x7c186858502ce 0x20ec01d876f110a 0x1eb40098017071e 0xc00680250f3a)))) (q (q (q (w 0x1aac65e84fe800f 0x1e1c024806309f6 0x3400b8885003e 0x943ce87ad0026) (w 0x1c3d2803b0ede 0x20c05b401b8006 0x6c3d8834d0222 0x1e1c2fe80070f4a)) (q (w 0xec3b78885003e 0x1eb4009800d002e 0x1e01280030f3a 0x15b40a280df00d9) (w 0x23bc0c189190572 0x1c0c3d8854701a2 0x1e9c392858502ce 0x12b409784970f0e))) (q (q (w 0x1a5434385f9095e 0xe0c2d785df01fa 0x1e7417282eb042a 0x1eec01d876f004a) (w 0xc00280070bba 0x18c27d81948037 0x3f434a87870092 0x1400385dd0f76)) (q (w 0x262c1fe401f8006 0x7c3d881830082 0xe3c334801b0f4a 0x1c10a84ad025e) (w 0xb943b787870f3a 0x94002800305d6 0x162c480038076 0xa003c21f0005))))) (q (q (q (q (w 0x161c001401b844a 0x860788002803f 0xa011c0ed0005 0xaa400140258546) (w 0xee0748002804f 0xa020c2ab0005 0x8a4001404580b2 0x13e0c680028093)) (q (w 0xa028c1930005 0xa7c0014053844e 0x15e458800280ab 0xa02ccae90005) (w 0x274c001405d8526 0x1a6117800280c7 0xa035c2bb0005 0x33a4001406d85be))) (q (q (w 0x20e171800280eb 0xa044c2f10005 0x3424001408d91c6 0x24667f8002811f) (w 0xa04acd010005 0x14fc001409981ea 0xf601e8002813f 0xa052c6390005)) (q (w 0x764001404b8096 0x16e02d8002814f 0xa005c00b0005 0x40014047808e) (w 0x2ae0db80028003 0xa057c1ab0005 0x24c001406f80de 0xb601680028127)))) (q (q (q (w 0xa017c02f0005 0x1ec00140b19056 0xe059800280f7 0x2a059c0d30efd) (w 0x45405240b784b6 0xee405240bd8512 0x1dd468d877081a3 0xbec29240d38ef6)) (q (w 0x52414380a481af 0x2f605e804f03b6 0x1ee027807b0155 0xcc018805d0541) (w 0x1f402d825d1856 0x15c232872c8067 0xec01180dd0122 0x31c03b810480bb))) (q (q (w 0x9740188c2a81bf 0x1f402d82a1003e 0x42c308403180de 0x12c04480b080b7) (w 0x2f433f810481c3 0x2342db40bd80a2 0x38e1958040811b 0x224035804b03ce)) (q (w 0x39e62b847080d7 0x3a637e82c505a9 0x3a2069c0d30ef9 0x9cc16b40eb8462) (w 0xce037803281db 0x182c18a89f30275 0x1d3c39640f18706 0x79c07340f38c62)))))) (q (q (q (q (q (w 0x39e00f80af026e 0x9c06b81e7026d 0x4140cd8000804f 0x39c20b80b9016a) (w 0x7401980f1004e 0x9e0378005003e 0x35e03b85b10535 0xc2013c0270089)) (q (w 0x2ee40444031800a 0x3b407540e780de 0x2d415880c503ce 0x18ec00e810504ce) (w 0x141c1860b071a 0x3b6073806f0062 0x35e01880e701ae 0x182c37d809705a9))) (q (q (w 0x2744de40e78706 0x2ca04ec7730366 0x338404e80e781ce 0xe3c33480d7017e) (w 0x114018801f000a 0x2ac1658068813b 0x3b6076804481af 0x3b403b82b701ad)) (q (w 0x256206bc09d015e 0x83409c81ad0a02 0x9643028d1b045a 0x235c3b981b306ca) (w 0x107c20d86fb04e6 0x5e405c80c501a6 0x74082824d016a 0xe0c2f9838d0c76)))) (q (q (q (w 0x2e6037838f0cd2 0x3b60d986fb0dc5 0x79c0eb801b01c5 0x2bc0ea804d002a) (w 0x11406b80090172 0x9c0188005013a 0x840194015803e 0x40a00dc015003e)) (q (w 0x9e2d285ab069a 0xc6384874d13e5 0xe3432280ed004e 0xd44019c3830c16) (w 0xe3432280dd003a 0x7c00a80210036 0x43a00ac04500de 0x79c66c401b829e))) (q (q (w 0x162026c2ad02d6 0x19fc055810503b6 0x14600a80df00a2 0x192416a8283012d) (w 0x182c01e8041055a 0x14402380150706 0x1c413181e4808f 0x14402380b10112)) (q (w 0x1362023c01501be 0x8c01d801b004a 0x22600a8047004b 0x8403780b7057d) (w 0x3cc43b40978046 0x27601d8023011e 0x31c03b808502e5 0xe3c41d8097013a))))) (q (q (q (q (w 0xf601e806f003e 0xf4024826517c9 0x8c01d801b0112 0x10201ec015008e) (w 0x144170801f009a 0x2c2023c015007a 0x37c02380070022 0x94003c03d002a)) (q (w 0x92443b4011802a 0x44053826500ae 0x6c04b838d0c8a 0x374011803b003e) (w 0x5401e8045000e 0x9bc046400780de 0x104156864900d6 0x4600a8007017a))) (q (q (w 0x4400380e10029 0x2eda008c01501be 0x9605a80c700b6 0x2c4302807702f5) (w 0xe3431d802504da 0x23403d801b04de 0x44011803b012e 0x1c002801f008a)) (q (w 0xa144054007802a 0x7ec49a40118efe 0x70a00ac7750d6e 0x264120401b8342) (w 0x24c0224025800e 0x11e003804f007b 0x18a024c1270079 0x13603e82a10372)))) (q (q (q (w 0x3f4300815d0021 0x412a80148023 0x82405f8105062a 0xab4020806900c6) (w 0x17b426f812f0022 0x7c10180050582 0x1bc016813b0242 0x1240228007008e)) (q (w 0x62c08e4011800e 0xec0118007009e 0x1c008803d002b 0xf621882188023) (w 0x2d412c82050e99 0xf41d583cf0af6 0x2cc038811d0516 0x1415680550372))) (q (q (w 0x18ec10183f7025e 0x7c16085ed071a 0x54008818b009a 0xb40938121009e) (w 0x1ada01ec00700de 0x11e16681fb04aa 0x1814018810900bd 0x235c0d9804701d2)) (q (w 0x1a410480bf01ce 0x19a42f6803d0082 0xb0409786010ce2 0x141fb80fd071e) (w 0x159424b801f0406 0x54026818b0022 0x1bc0168127009e 0x103a008c045000e))))))) (q (q (q (q (q (q (w 0x17a412a84af17c6 0xc5405d80410412 0x80c1c185f30996 0x4093804d003e) (w 0x6840ef812f039e 0x94037802d009e 0x1c0168127002a 0x6022801100de)) (q (w 0x7c03e8203195d 0x1bc016804f057a 0x114003800102a2 0x5940be82748003) (w 0x47a003c135010e 0x151c5848533042e 0x19f45818087000e 0x4f41d983370582))) (q (q (w 0x1e1c7883b13de 0xa9c0ac812307d1 0x14ec3694011814a 0x5630e82730de2) (w 0x9605481130081 0x22a014c0290cf1 0x1a94442806d003e 0xb605680010196)) (q (w 0xc5413b86330231 0x1a9400f80b50406 0x2e051800a807b 0x1b2a023c1170001) (w 0x7b435f86c90712 0xfda024c0d301fe 0x242c0ad404d82ae 0x2600280090192)))) (q (q (q (w 0x102027cc1d0081 0xab42bd83d71036 0x7b401b816b04de 0xc1c03380ef031e) (w 0x30c000820304ee 0x1565e18a8680a3 0xc240f181bd0081 0x7b4195405b8a46)) (q (w 0x960008019004a 0x5202fc07f0209 0x25841c180eb0c16 0x19e22d80fa80c7) (w 0x1922035c0630001 0x2f14021406d81aa 0x80c216806b02ae 0x1b2021c001003e))) (q (q (w 0x1b618a806b806e 0x3a2021c0010086 0xcfa00ac961002a 0x9f40f680e9026a) (w 0x1c61c1860b00d6 0x1c4026c04d0029 0x4141c180650c16 0x7c1018043019e)) (q (w 0x30c02f40438002 0x9cc074405f801e 0x314024806b0396 0x182c1c6863b00e2) (w 0x741c286670706 0x41405a804d0093 0x17c1c1860b00fe 0x80c021800f000a))))) (q (q (q (q (w 0x8d2021c001003e 0x136065834f000a 0x1ac26b82830bc9 0x17c032804d0706) (w 0xd601a80cb10c6 0x1f7436082530dc9 0x4140258040809b 0x7441fe806502f2)) (q (w 0xab413780a5025e 0xe0c18e86050bbe 0x9bc035404192c2 0x694008c0110097) (w 0x17e00082030082 0x7b435782830da1 0x1a1c11b806b06c2 0x17c032c04d01fa))) (q (q (w 0x400f8043006a 0x10b4028840c806b 0x10e01a809b003e 0x1cc02180610079) (w 0x418c80250d4a 0xd41c3801f0406 0x33c3528024807b 0xf601a8387007a)) (q (w 0x28b41d2842300b5 0xccc0af83bd0142 0x1b4007842d069e 0x40618319000a) (w 0xf401a801f0406 0x1540728772807b 0x9f40f680e902d6 0x400a806b022e)))) (q (q (q (w 0xe0c30580350406 0x4036803d003e 0x26341008b4a807b 0x22bc04180750776) (w 0x4065802d0d4a 0x78a016c0050406 0x444fb81c1140a 0x4600082030082)) (q (w 0x1cc05a885b01f1 0x141c380250d4a 0x44026838d0c76 0x7c01a803d005a) (w 0x67402740258002 0xbf40a6898d0522 0x312c060805904d2 0x44012800f00a6))) (q (q (w 0x3e000801f007a 0x303402440118012 0x80c03180db00e2 0x400f80050052) (w 0x40368011001e 0xac02580a48023 0x192012c0c7020a 0x3c00880250012)) (q (w 0x34413440098002 0x4602e8630801f 0xcc0a980390039 0x5413e81ed01d6) (w 0x3741c1860b00d6 0x24000801f0042 0x640668036802b 0xe7c04a4025821e)))))) (q (q (q (q (q (w 0xec011872d0032 0x8c5d5800e8053 0x31c02580090076 0x3e00080090052) (w 0x2401d80230021 0x5545e24011803e 0x1f5c10987d48053 0x1f9410987e28057)) (q (w 0x12bc1f9802b004e 0x9a41f4812f0412 0x19f413780a5013e 0xe34160806b0c8a) (w 0x8406e802f018e 0x5400780110052 0x400f82030012 0x460898024801f))) (q (q (w 0x2401d80230002 0x9bc04f8064802b 0x1b400a806d00d6 0x3e0048001001e) (w 0x1b5c38f825f0031 0x5200cc03b0046 0x19c04a400b8016 0x2b402b80910c62)) (q (w 0x8c000801f00c6 0x56004800f0076 0x182c07585ab0061 0xe341c181e70c8a) (w 0x24dc21d8349003a 0x640238b35127a 0x2401080dd0002 0x7c101800f002a)))) (q (q (q (w 0x540568010802b 0x3c01d80230002 0x2c03140118012 0x3c00480210002) (w 0x1e447580608003 0x116c16283d08017 0x2c02b8091011e 0x3c0048001003e)) (q (w 0x34000c0450022 0x2e17980008013 0x2006c2e50001 0x4c000400f85ee) (w 0x4e00b80008023 0x200ac2e70001 0x1e9c00040178e4a 0x24009803e8033))) (q (q (w 0xe7c2fe401d8022 0x24009879d0c2a 0x9c2010c0110002 0x8e00680030012) (w 0xc4428a8475000d 0x143d2834d06be 0x1eb43ce838d0c4e 0x1ec404088850046)) (q (w 0x6400b8021003e 0x2400980110002 0x11545154007808a 0x177402283ad0f52) (w 0x1c3d081110f5a 0x1ec400287a5069a 0x2c010879d003e 0x4406c8001001e))))) (q (q (w 0x1a2003c0130012 0x16ac093801b01ba 0x177410a80450126 0x1e941a681110f5a) (w 0x1e841c68645000a 0x7c3d8800700de 0x4c00e80210f3a 0xe0008003001a)) (w 0x10fc0f383610e05 0x743ce85fd0006 0x541c880090002 0x1a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4156,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1229 u72 72) u96 96),(R Z2195 u59 59),Z3614⟩,⟨(R u40 Z357 40),(R u32 Z1412 32),Z2538,Z3841⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1740 98),(R u62 Z2761 62),(R Z3947 u78 78)⟩,⟨Z1037,(R u98 Z1938 98),(R u127 (R u125 Z3162 125) 127),Z4047⟩⟩,⟨⟨(R u1 Z102 1),Z1264,Z2233,Z3670⟩,⟨(R u65 Z452 65),(R u125 Z1482 125),Z2623,Z3880⟩,⟨(R u82 Z906 82),Z1781,(R (R Z2907 u119 119) u128 128),Z3986⟩,⟨Z1075,(R u40 Z2027 40),Z3319,Z4082⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1316 82),(R Z2301 u61 61),Z3735⟩,⟨(R u79 Z550 79),(R u32 Z1514 32),Z2666,(R Z3907 u72 72)⟩,⟨Z937,(R u98 Z1827 98),(R u125 Z2957 125),Z4008⟩,⟨(R u82 Z1115 82),Z2102,Z3489,Z4106⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1375,(R u112 Z2356 112),Z3799⟩,⟨Z625,(R u34 (R u1 Z1668 1) 34),Z2700,(R Z3927 u76 76)⟩,⟨(R u18 Z974 18),Z1892,(R Z3016 u126 126),Z4028⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3553,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,Z2205,Z3618⟩,⟨Z406,Z1429,(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),Z1751,Z2776,(R Z3951 u78 78)⟩,⟨Z1044,(R u40 Z1960 40),(R u127 (R u125 Z3166 125) 127),Z4053⟩⟩,⟨⟨(R u65 Z125 65),Z1274,Z2252,Z3690⟩,⟨Z469,(R u125 Z1493 125),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u82 Z912 82),Z1792,Z2912,Z3992⟩,⟨(R u18 Z1082 18),Z2067,Z3333,Z4090⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1329 82),Z2309,Z3756⟩,⟨(R u79 Z556 79),(R (R (R Z1550 u78 78) u96 96) u126 126),Z2678,(R Z3912 u72 72)⟩,⟨Z950,Z1852,Z2968,Z4012⟩,⟨Z1130,Z2112,Z3498,Z4110⟩⟩,⟨⟨Z306,(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3806⟩,⟨(R u79 Z656 79),(R u98 (R u65 Z1694 65) 98),(R (R Z2722 u55 55) u61 61),(R Z3932 u76 76)⟩,⟨(R u18 Z986 18),Z1901,Z3091,Z4032⟩,⟨(R u32 Z1184 32),(R u98 Z2160 98),Z3572,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1242,(R (R Z2219 u111 111) u123 123),Z3633⟩,⟨(R u1 Z426 1),(R (R Z1446 u76 76) u96 96),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,(R Z2801 u126 126),(R Z3956 u78 78)⟩,⟨Z1053,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u62 Z3197 62),Z4059⟩⟩,⟨⟨(R u65 Z129 65),Z1286,(R u112 Z2261 112),Z3708⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u32 Z1502 32),Z2652,(R (R Z3896 u72 72) u78 78)⟩,⟨Z922,Z1798,(R (R Z2933 u59 59) u61 61),Z3996⟩,⟨(R u18 Z1094 18),Z2083,Z3341,Z4094⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R u125 Z2322 125),Z3773⟩,⟨Z569,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2682,(R Z3916 u72 72)⟩,⟨Z961,Z1868,(R u62 Z2978 62),Z4018⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3517,Z4116⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1399 32),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3826⟩,⟨(R u79 Z660 79),(R u34 (R Z1729 u2 2) 34),(R u125 Z2735 125),(R Z3936 u76 76)⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4038⟩,⟨Z1192,Z2172,Z3578,Z4146⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1254,Z2226,Z3644⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,(R u40 Z2878 40),Z3981⟩,⟨Z1070,(R (R Z2010 u111 111) u119 119),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4063⟩⟩,⟨⟨Z158,(R u18 Z1297 18),Z2277,Z3721⟩,⟨Z516,(R u62 Z1509 62),Z2656,(R Z3902 u72 72)⟩,⟨Z926,(R u40 (R u34 Z1810 34) 40),(R u125 Z2943 125),Z4004⟩,⟨(R u82 Z1107 82),Z2091,Z3434,Z4099⟩⟩,⟨⟨Z247,(R (R Z1366 u31 31) u59 59),Z2336,Z3787⟩,⟨(R Z590 u16 16),(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2694,(R Z3922 u76 76)⟩,⟨Z966,Z1880,Z2995,Z4023⟩,⟨Z1161,(R u34 Z2137 34),Z3536,Z4120⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1406 32),Z2512,Z3833⟩,⟨(R Z695 u16 16),(R u98 Z1735 98),(R Z2749 u119 119),(R Z3942 u78 78)⟩,⟨Z1023,(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),Z4043⟩,⟨(R u32 Z1200 32),Z2183,Z3594,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4158,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1232 u72 72) u96 96),(R Z2196 u59 59),Z3615⟩,⟨(R u40 Z363 40),(R u32 Z1413 32),Z2539,Z3849⟩,⟨(R u79 Z761 79),(R u98 Z1742 98),(R u62 Z2762 62),(R Z3948 u78 78)⟩,⟨Z1038,(R u98 Z1948 98),(R u127 (R u125 Z3163 125) 127),Z4048⟩⟩,⟨⟨(R u1 Z104 1),Z1265,Z2239,Z3682⟩,⟨Z455,Z1490,Z2624,Z3881⟩,⟨(R u82 Z907 82),Z1789,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3989⟩,⟨Z1076,(R u40 Z2030 40),Z3325,Z4083⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),(R Z2302 u61 61),Z3738⟩,⟨(R u79 Z551 79),(R u62 (R u32 Z1515 32) 62),Z2670,(R Z3908 u72 72)⟩,⟨Z938,(R u98 Z1828 98),(R Z2962 u123 123),Z4009⟩,⟨(R u82 Z1120 82),Z2103,Z3491,Z4107⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1381,(R u112 Z2357 112),Z3800⟩,⟨Z626,(R u34 (R u1 Z1669 1) 34),Z2707,(R Z3928 u76 76)⟩,⟨(R u18 Z981 18),Z1893,(R Z3017 u126 126),Z4029⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3560,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1236,Z2211,Z3619⟩,⟨(R u1 Z417 1),(R (R Z1441 u76 76) u96 96),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),Z1752,Z2782,(R Z3953 u78 78)⟩,⟨Z1046,Z1976,(R (R u125 Z3175 125) u126 126),Z4054⟩⟩,⟨⟨(R u65 Z126 65),Z1277,(R u112 Z2254 112),Z3697⟩,⟨Z471,(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R u82 Z914 82),Z1794,Z2920,Z3993⟩,⟨(R u18 Z1083 18),Z2070,Z3335,Z4091⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),(R u125 Z2310 125),Z3757⟩,⟨(R u79 Z557 79),(R (R (R Z1552 u78 78) u96 96) u126 126),Z2679,(R Z3913 u72 72)⟩,⟨Z951,Z1854,Z2969,Z4013⟩,⟨Z1132,Z2114,Z3500,Z4111⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),(R u63 Z2399 63),Z3808⟩,⟨(R u79 Z657 79),(R u98 (R u65 Z1695 65) 98),(R (R Z2724 u55 55) u61 61),(R Z3933 u76 76)⟩,⟨Z995,Z1903,(R (R Z3092 u59 59) u64 64),Z4034⟩,⟨(R u32 Z1187 32),(R u98 Z2161 98),Z3574,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1247,(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨(R u65 Z434 65),Z1447,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,(R Z2804 u126 126),(R Z3957 u78 78)⟩,⟨Z1063,(R (R Z2006 u104 104) u111 111),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u112 Z2266 112),Z3716⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u32 Z1503 32),Z2653,(R Z3899 u72 72)⟩,⟨Z923,(R u40 (R u34 Z1800 34) 40),(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨(R u18 Z1095 18),Z2086,Z3380,Z4095⟩⟩,⟨⟨(R u65 Z238 65),Z1343,(R Z2324 u111 111),Z3774⟩,⟨Z575,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2690,(R (R Z3918 u76 76) u78 78)⟩,⟨Z962,Z1872,Z2981,Z4020⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3521,Z4117⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1400 32),Z2488,Z3828⟩,⟨(R Z669 u78 78),(R u98 Z1730 98),Z2736,(R Z3937 u76 76)⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),Z3111,Z4039⟩,⟨(R u32 Z1196 32),Z2175,Z3579,Z4147⟩⟩⟩,⟨⟨⟨Z88,Z1256,Z2227,Z3651⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨(R u82 Z901 82),Z1778,(R (R Z2881 u55 55) u64 64),Z3982⟩,⟨Z1071,(R u40 Z2017 40),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4079⟩⟩,⟨⟨Z159,(R u18 Z1299 18),(R Z2297 u61 61),Z3722⟩,⟨Z520,(R u62 Z1510 62),Z2657,(R Z3904 u72 72)⟩,⟨Z934,(R u40 (R u34 Z1811 34) 40),(R u125 Z2944 125),Z4005⟩,⟨(R u82 Z1109 82),Z2093,Z3452,Z4100⟩⟩,⟨⟨Z249,(R (R Z1367 u31 31) u59 59),(R u62 Z2339 62),Z3789⟩,⟨(R Z591 u16 16),Z1659,Z2696,(R Z3923 u76 76)⟩,⟨Z967,Z1881,Z3001,Z4024⟩,⟨Z1167,Z2140,Z3538,Z4121⟩⟩,⟨⟨Z345,(R u32 Z1407 32),Z2513,Z3835⟩,⟨(R Z697 u16 16),(R u98 Z1736 98),Z2753,(R Z3943 u78 78)⟩,⟨Z1025,(R u34 Z1924 34),(R (R Z3120 u123 123) u128 128),Z4044⟩,⟨(R u32 Z1202 32),(R Z2191 u59 59),Z3595,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4159,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1233 u72 72) u96 96),Z2198,Z3616⟩,⟨(R u40 Z366 40),Z1414,Z2541,Z3854⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R u62 Z2767 62),(R Z3949 u78 78)⟩,⟨Z1039,(R u98 Z1949 98),(R u127 (R u125 Z3164 125) 127),Z4051⟩⟩,⟨⟨(R u65 Z115 65),Z1267,Z2243,Z3684⟩,⟨Z459,(R u125 Z1491 125),Z2630,Z3882⟩,⟨(R u82 Z909 82),Z1790,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3990⟩,⟨(R u18 Z1077 18),(R (R u40 Z2032 40) u48 48),Z3327,Z4084⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1323 82),Z2307,Z3739⟩,⟨Z554,(R u62 (R u32 Z1516 32) 62),Z2671,(R Z3910 u72 72)⟩,⟨Z941,(R u98 Z1839 98),Z2965,Z4010⟩,⟨Z1126,Z2106,Z3495,Z4108⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R (R Z2380 u78 78) u126 126),Z3801⟩,⟨Z627,(R u98 (R u65 Z1689 65) 98),Z2710,(R Z3929 u76 76)⟩,⟨(R u18 Z983 18),Z1894,Z3071,Z4030⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3561,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4165,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1239,(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨(R u1 Z423 1),(R (R Z1443 u76 76) u96 96),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,Z2795,(R Z3954 u78 78)⟩,⟨Z1051,(R Z1984 u55 55),(R u62 Z3194 62),Z4055⟩⟩,⟨⟨(R u65 Z127 65),Z1282,(R u112 Z2255 112),Z3703⟩,⟨Z472,Z1500,(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),Z1795,Z2921,Z3994⟩,⟨(R u18 Z1087 18),Z2076,Z3337,Z4092⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2311,Z3763⟩,⟨Z558,(R u32 Z1617 32),Z2680,(R Z3914 u72 72)⟩,⟨Z952,Z1866,(R u62 Z2972 62),Z4014⟩,⟨(R (R Z1151 u31 31) u55 55),Z2115,Z3505,Z4112⟩⟩,⟨⟨Z316,(R (R Z1393 u95 95) u123 123),(R (R Z2404 u15 15) u48 48),Z3813⟩,⟨(R u79 Z658 79),(R u34 Z1714 34),(R (R Z2726 u55 55) u61 61),(R Z3934 u76 76)⟩,⟨(R u82 Z997 82),Z1905,(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨(R u32 Z1190 32),Z2170,Z3575,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1248,(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨(R u65 Z441 65),Z1464,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),Z1768,Z2859,(R Z3958 u78 78)⟩,⟨Z1064,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4061⟩⟩,⟨⟨Z139,(R u18 Z1290 18),(R Z2273 u76 76),Z3718⟩,⟨Z512,(R u62 (R u32 Z1504 32) 62),Z2654,(R Z3900 u72 72)⟩,⟨Z924,(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),Z3998⟩,⟨Z1100,Z2088,Z3395,Z4096⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),Z2329,Z3784⟩,⟨(R Z586 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2691,(R Z3920 u76 76)⟩,⟨Z963,Z1874,Z2989,Z4021⟩,⟨Z1156,(R u34 Z2132 34),Z3524,Z4118⟩⟩,⟨⟨Z342,(R u32 Z1401 32),Z2499,Z3829⟩,⟨Z678,(R u98 Z1731 98),(R u125 Z2744 125),(R Z3938 u76 76)⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1916 34) 40),Z3117,Z4040⟩,⟨(R u32 Z1197 32),Z2177,Z3589,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1259,Z2231,Z3665⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3877⟩,⟨(R u82 Z902 82),Z1779,Z2898,Z3983⟩,⟨Z1072,(R u40 Z2018 40),Z3317,Z4080⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u18 Z1303 18),(R Z2299 u61 61),Z3724⟩,⟨Z521,(R u32 Z1512 32),Z2664,(R Z3905 u72 72)⟩,⟨Z935,(R u34 Z1813 34),(R u125 Z2955 125),Z4006⟩,⟨(R u82 Z1113 82),Z2094,Z3458,Z4103⟩⟩,⟨⟨Z261,Z1369,(R u62 Z2348 62),Z3791⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z2697,(R Z3924 u76 76)⟩,⟨Z969,Z1882,Z3007,Z4026⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),Z3540,Z4122⟩⟩,⟨⟨(R u79 Z346 79),Z1410,Z2525,Z3837⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1737 98),(R u62 Z2755 62),(R Z3944 u78 78)⟩,⟨Z1027,(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128),Z4045⟩,⟨Z1212,(R Z2193 u59 59),Z3596,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1234 u72 72) u96 96),Z2200,Z3617⟩,⟨(R Z374 u16 16),Z1424,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R u62 Z2768 62),(R Z3950 u78 78)⟩,⟨Z1043,Z1958,(R u127 (R u125 Z3165 125) 127),Z4052⟩⟩,⟨⟨(R u65 Z116 65),Z1273,(R u112 Z2250 112),Z3686⟩,⟨Z460,(R u125 Z1492 125),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u82 Z910 82),Z1791,(R (R Z2911 u104 104) u128 128),Z3991⟩,⟨(R u18 Z1081 18),Z2064,Z3328,Z4089⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R u125 Z2308 125),Z3741⟩,⟨(R u79 Z555 79),(R (R (R Z1549 u78 78) u96 96) u126 126),Z2673,(R Z3911 u72 72)⟩,⟨Z948,(R Z1850 u104 104),(R u62 Z2966 62),Z4011⟩,⟨Z1129,Z2111,Z3496,Z4109⟩⟩,⟨⟨Z303,(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3803⟩,⟨Z628,(R u98 (R u65 Z1692 65) 98),(R (R Z2721 u55 55) u61 61),(R Z3930 u76 76)⟩,⟨(R u18 Z985 18),Z1899,Z3085,Z4031⟩,⟨Z1182,(R u98 Z2158 98),Z3564,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1241,(R Z2218 u111 111),Z3632⟩,⟨(R u1 Z424 1),(R (R Z1445 u76 76) u96 96),(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),Z1764,(R Z2800 u126 126),(R Z3955 u78 78)⟩,⟨Z1052,Z1997,(R u62 Z3195 62),Z4058⟩⟩,⟨⟨(R u65 Z128 65),Z1285,Z2257,Z3704⟩,⟨(R Z483 u2 2),(R u32 Z1501 32),Z2647,(R (R Z3895 u72 72) u76 76)⟩,⟨Z917,Z1796,Z2922,Z3995⟩,⟨(R u18 Z1089 18),Z2080,Z3339,Z4093⟩⟩,⟨⟨(R u65 Z233 65),Z1337,(R u125 Z2321 125),Z3765⟩,⟨(R Z562 u76 76),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2681,(R Z3915 u72 72)⟩,⟨Z960,Z1867,(R u62 Z2977 62),Z4017⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3510,Z4114⟩⟩,⟨⟨Z319,Z1394,(R u112 (R u80 Z2474 80) 112),Z3823⟩,⟨(R u79 Z659 79),(R u34 Z1719 34),(R u125 Z2734 125),(R Z3935 u76 76)⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1906 34) 40),(R (R Z3094 u59 59) u64 64),Z4037⟩,⟨(R u32 Z1191 32),Z2171,Z3577,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1251,Z2223,Z3641⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2594,Z3874⟩,⟨(R u18 Z891 18),Z1770,Z2872,(R Z3959 u78 78)⟩,⟨Z1065,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4062⟩⟩,⟨⟨Z146,(R u18 Z1293 18),Z2276,Z3719⟩,⟨Z515,(R u62 Z1507 62),Z2655,(R Z3901 u72 72)⟩,⟨Z925,(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),Z4003⟩,⟨(R u82 Z1103 82),Z2089,Z3415,Z4098⟩⟩,⟨⟨Z244,(R (R Z1364 u31 31) u59 59),(R u62 Z2335 62),Z3786⟩,⟨(R Z588 u16 16),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2693,(R Z3921 u76 76)⟩,⟨Z964,Z1875,Z2994,Z4022⟩,⟨Z1158,(R u34 Z2134 34),Z3528,Z4119⟩⟩,⟨⟨(R u79 Z343 79),Z1404,Z2511,Z3830⟩,⟨(R Z694 u16 16),(R u98 Z1732 98),(R u125 Z2746 125),(R Z3941 u78 78)⟩,⟨(R u82 Z1011 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3118 u123 123) u128 128),Z4042⟩,⟨(R u32 Z1199 32),Z2181,Z3591,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1262,Z2232,Z3666⟩,⟨(R u65 Z450 65),(R u125 Z1480 125),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨(R u82 Z903 82),Z1780,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3984⟩,⟨Z1074,(R u40 Z2021 40),Z3318,Z4081⟩⟩,⟨⟨Z194,Z1311,(R Z2300 u61 61),Z3733⟩,⟨Z522,(R u62 (R u32 Z1513 32) 62),Z2665,(R Z3906 u72 72)⟩,⟨Z936,(R u34 Z1815 34),(R u125 Z2956 125),Z4007⟩,⟨(R u82 Z1114 82),Z2096,Z3488,Z4104⟩⟩,⟨⟨(R Z270 u2 2),Z1370,(R u62 Z2349 62),Z3794⟩,⟨Z624,(R u34 (R u1 Z1666 1) 34),Z2699,(R Z3926 u76 76)⟩,⟨(R u18 Z972 18),Z1887,(R Z3012 u126 126),Z4027⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3543,Z4125⟩⟩,⟨⟨(R Z349 u72 72),(R u32 Z1411 32),Z2537,Z3840⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1739 98),Z2757,(R Z3945 u78 78)⟩,⟨Z1032,(R u98 Z1937 98),(R u127 (R u125 Z3161 125) 127),Z4046⟩,⟨Z1215,(R Z2194 u59 59),Z3613,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
