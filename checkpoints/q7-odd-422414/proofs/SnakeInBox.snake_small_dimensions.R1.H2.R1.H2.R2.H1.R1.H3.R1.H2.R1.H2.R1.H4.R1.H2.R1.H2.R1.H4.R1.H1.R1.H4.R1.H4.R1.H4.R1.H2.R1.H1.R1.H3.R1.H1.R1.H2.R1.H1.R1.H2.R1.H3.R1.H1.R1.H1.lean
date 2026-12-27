import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2561602 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 778327) (lf 17314168838) (lf 17314168838)) (node (lf 100067236446375) (lf 208914994659388) (lf 100067236446375) (lf 100067236446375)) (node (lf 16308986035) (lf 3391869) (lf 16308986035) (lf 16308986035)) (lf 126458200129735)) (node (node (lf 1466519) (lf 127558852821190) (lf 1466519) (lf 1466519)) (node (lf 10994736881380184383498) (lf 3309861) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 101167352135846) (lf 1785946) (lf 101167352135846) (lf 101167352135846)) (lf 1654926)) (node (node (lf 7969714099905612644488) (lf 1062978719843958954) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685025453) (lf 3408193) (lf 12685025453) (lf 12685025453)) (lf 1414163272303001642) (lf 16443482325)) (node (node (lf 8117414157133615939724) (lf 134156727894226) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401449) (lf 3342697) (lf 401449) (lf 401449)) (lf 103916399665309) (lf 1794139))) (node (node (node (lf 2885804043) (lf 1585318752055656480) (lf 2885804043) (lf 2885804043)) (node (lf 3825606697) (lf 3260675) (lf 3825606697) (lf 3825606697)) (node (lf 7852236853) (lf 3408255) (lf 7852236853) (lf 7852236853)) (lf 181426532737034)) (node (node (lf 1728691) (lf 197919140266024) (lf 1728691) (lf 1728691)) (node (lf 129205167055019) (lf 3309867) (lf 129205167055019) (lf 129205167055019)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (lf 14430150867)) (node (node (lf 1269787) (lf 892973) (lf 1269787) (lf 1269787)) (node (lf 1360113478899417126) (lf 3260741) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 103366643826858) (lf 118761685926038)) (node (node (lf 10805813401) (lf 2007157) (lf 10805813401) (lf 10805813401)) (node (lf 32439284441139) (lf 3285391) (lf 32439284441139) (lf 32439284441139)) (lf 3825606689) (lf 120960977617098))) (node (node (node (lf 112161730035853) (lf 15705358563) (lf 112161730035853) (lf 112161730035853)) (node (lf 11342766217) (lf 3482023) (lf 11342766217) (lf 11342766217)) (node (lf 16443220149) (lf 3539327) (lf 16443220149) (lf 16443220149)) (lf 128657491853515)) (node (node (lf 99516339658901) (lf 1630362445917470794) (lf 99516339658901) (lf 99516339658901)) (node (lf 1417261) (lf 3162419) (lf 1417261) (lf 1417261)) (node (lf 101717107974297) (lf 117660227125306) (lf 101717107974297) (lf 101717107974297)) (lf 14698602707)) (node (node (lf 14698127515) (lf 202317388120112) (lf 14698127515) (lf 14698127515)) (node (lf 96218744414351) (lf 3490135) (lf 96218744414351) (lf 96218744414351)) (lf 102816283967642) (lf 5973401625)) (node (node (lf 1482921) (lf 16443662549) (lf 1482921) (lf 1482921)) (node (lf 12282405043) (lf 3424627) (lf 12282405043) (lf 12282405043)) (lf 175925618933792) (lf 1810525))) (node (node (node (lf 96767761825932) (lf 1612345848116297766) (lf 96767761825932) (lf 96767761825932)) (node (lf 58827831877675) (lf 3277083) (lf 58827831877675) (lf 58827831877675)) (node (lf 1396146674501828646) (lf 1425454) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 15906611405)) (node (node (lf 12282175639) (lf 129758144512202) (lf 12282175639) (lf 12282175639)) (node (lf 3288702989) (lf 3391803) (lf 3288702989) (lf 3288702989)) (lf 12416622745) (lf 5973385237)) (node (node (lf 85837127663781805736280084) (lf 1666395641519816754) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96218677297294) (lf 3375457) (lf 96218677297294) (lf 96218677297294)) (lf 4094124061) (lf 119311441666201)) (node (node (lf 56628540203047) (lf 134155989614776) (lf 56628540203047) (lf 56628540203047)) (node (lf 16308936883) (lf 3449251) (lf 16308936883) (lf 16308936883)) (lf 1630279) (lf 761885)))) (node (node (node (node (lf 1543626759) (lf 6376087639) (lf 1543626759) (lf 1543626759)) (node (lf 126455515512999) (lf 208914457788476) (lf 126455515512999) (lf 126455515512999)) (node (lf 3825639475) (lf 3416479) (lf 3825639475) (lf 3825639475)) (lf 14564270279)) (node (node (lf 1728663) (lf 127558852821158) (lf 1728663) (lf 1728663)) (node (lf 102816082665643) (lf 3326245) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352135830) (lf 1884262) (lf 101167352135830) (lf 101167352135830)) (lf 1622158)) (node (node (lf 7969822190145161576596) (lf 129207784521898) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15906349229) (lf 3522881) (lf 15906349229) (lf 15906349229)) (lf 1414163272303001626) (lf 12617996333166656897094)) (node (node (lf 1318945) (lf 134156727894194) (lf 1318945) (lf 1318945)) (node (lf 11879702701) (lf 3359083) (lf 11879702701) (lf 11879702701)) (lf 103916399599773) (lf 12765570287955625001034))) (node (node (node (lf 2885902347) (lf 1859683) (lf 2885902347) (lf 2885902347)) (node (lf 7046897705) (lf 3293443) (lf 7046897705) (lf 7046897705)) (node (lf 12416622771) (lf 3441023) (lf 12416622771) (lf 12416622771)) (lf 14698520779)) (node (node (lf 945853788618670228) (lf 15638257865) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 102266259734699) (lf 3359023) (lf 102266259734699) (lf 102266259734699)) (node (lf 3825655861) (lf 102266795671606) (lf 3825655861) (lf 3825655861)) (lf 133605361361107)) (node (node (lf 50031738707979) (lf 130307900154029) (lf 50031738707979) (lf 50031738707979)) (node (lf 1360113478899417102) (lf 3293509) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 103366643826842) (lf 118761685827734)) (node (node (lf 10805805208) (lf 7852679253) (lf 10805805208) (lf 10805805208)) (node (lf 63225610018867) (lf 3375473) (lf 63225610018867) (lf 63225610018867)) (lf 175925887434800) (lf 120960977617050))) (node (node (node (lf 1171471) (lf 16242229475) (lf 1171471) (lf 1171471)) (node (lf 15637749927) (lf 3547567) (lf 15637749927) (lf 15637749927)) (node (lf 9002857885867424759956) (lf 1245208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832738507)) (node (node (lf 117108525703317) (lf 1630362445917470762) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703019) (lf 3424567) (lf 3288703019) (lf 3288703019)) (node (lf 12416639157) (lf 119859250413626) (lf 12416639157) (lf 12416639157)) (lf 16309215443)) (node (node (lf 120409073885339) (lf 1990771) (lf 120409073885339) (lf 120409073885339)) (node (lf 96768768688294) (lf 3391835) (lf 96768768688294) (lf 96768768688294)) (lf 1548349) (lf 14564384981)) (node (node (lf 12081004712) (lf 16443662517) (lf 12081004712) (lf 12081004712)) (node (lf 133602945179827) (lf 3277173) (lf 133602945179827) (lf 133602945179827)) (lf 2654292) (lf 761947))) (node (node (node (lf 96767761825928) (lf 1612345298024710182) (lf 96767761825928) (lf 96767761825928)) (node (lf 32438747488267) (lf 3490077) (lf 32438747488267) (lf 32438747488267)) (node (lf 1396146674501828630) (lf 1490998) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 15906480269)) (node (node (lf 14429659287) (lf 129758144512170) (lf 14429659287) (lf 14429659287)) (node (lf 11879686315) (lf 3473723) (lf 11879686315) (lf 11879686315)) (lf 12416524441) (lf 7852499029)) (node (node (lf 85837127663781805736280076) (lf 1666395641519685682) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450033) (lf 3514795) (lf 1450033) (lf 1450033)) (lf 499765) (lf 14564384921)) (node (node (lf 100617059377319) (lf 7852630077) (lf 100617059377319) (lf 100617059377319)) (node (lf 12550856883) (lf 3187075) (lf 12550856883) (lf 12550856883)) (lf 14430052551) (lf 121510733455517)))) (node (node (node (node (lf 11342651529) (lf 761889) (lf 11342651529) (lf 11342651529)) (node (lf 126456052383911) (lf 3129438) (lf 126456052383911) (lf 126456052383911)) (node (lf 3825639445) (lf 3359103) (lf 3825639445) (lf 3825639445)) (lf 13490512009)) (node (node (lf 1466523) (lf 127008761233574) (lf 1466523) (lf 1466523)) (node (lf 129204361732267) (lf 3162411) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167352037526) (lf 1917034) (lf 101167352037526) (lf 101167352037526)) (lf 1728595)) (node (node (lf 7969822186296669536392) (lf 1941613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15906218125) (lf 3547567) (lf 15906218125) (lf 15906218125)) (lf 1414163272302936090) (lf 12617996333166656897046)) (node (node (lf 270365) (lf 134156727763122) (lf 270365) (lf 270365)) (node (lf 11879702697) (lf 3391851) (lf 11879702697) (lf 11879702697)) (lf 4094107697) (lf 12765570287955625000986))) (node (node (node (lf 11611119757) (lf 63229100089443) (lf 11611119757) (lf 11611119757)) (node (lf 11879653543) (lf 3350935) (lf 11879653543) (lf 11879653543)) (node (lf 12685058227) (lf 3473791) (lf 12685058227) (lf 12685058227)) (lf 15772262603)) (node (node (lf 10537345173) (lf 15638257833) (lf 10537345173) (lf 10537345173)) (node (lf 128654538801323) (lf 3457327) (lf 128654538801323) (lf 128654538801323)) (node (lf 3825655849) (lf 119858981978166) (lf 3825655849) (lf 3825655849)) (lf 14698586323)) (node (node (lf 1270064574820999178) (lf 15906472108) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1360113478899384334) (lf 3342661) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 103366643761306) (lf 118211594469526)) (node (node (lf 160532187676712) (lf 7852679221) (lf 160532187676712) (lf 160532187676712)) (node (lf 63225878470707) (lf 3482023) (lf 63225878470707) (lf 63225878470707)) (lf 175925887434784) (lf 120960977551514))) (node (node (node (lf 148435076464646) (lf 16242262243) (lf 148435076464646) (lf 148435076464646)) (node (lf 12416589993) (lf 3383707) (lf 12416589993) (lf 12416589993)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (lf 15906480331)) (node (node (lf 47832447000599) (lf 1630361895557480490) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009387) (lf 3522871) (lf 4094009387) (lf 4094009387)) (node (lf 12416639145) (lf 126456320278586) (lf 12416639145) (lf 12416639145)) (lf 16309248211)) (node (node (lf 14698373275) (lf 64329148555315) (lf 14698373275) (lf 14698373275)) (node (lf 96768768688270) (lf 3490139) (lf 96768768688270) (lf 96768768688270)) (lf 499771) (lf 119311441764505)) (node (node (lf 1368103) (lf 2007225) (lf 1368103) (lf 1368103)) (node (lf 12550840499) (lf 3342709) (lf 12550840499) (lf 12550840499)) (lf 1679561) (lf 6241869853))) (node (node (node (lf 96767761809544) (lf 128108608643271) (lf 96767761809544) (lf 96767761809544)) (node (lf 58827831894059) (lf 3178789) (lf 58827831894059) (lf 58827831894059)) (node (lf 1396146674501730326) (lf 1523770) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1654982)) (node (node (lf 14429905047) (lf 1062978719843958954) (lf 14429905047) (lf 14429905047)) (node (lf 12684992683) (lf 3522875) (lf 12684992683) (lf 12684992683)) (lf 1531963) (lf 16443416787)) (node (node (lf 6936696433977169445004) (lf 1666395090623021106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 401455) (lf 3424615) (lf 401455) (lf 401455)) (lf 499757) (lf 14564368537)) (node (node (lf 127005338443943) (lf 208914994790492) (lf 127005338443943) (lf 127005338443943)) (node (lf 133603213631667) (lf 3219847) (lf 133603213631667) (lf 133603213631667)) (lf 15503794375) (lf 121510733389981)))) (node (node (node (node (lf 13490135177) (lf 729121) (lf 13490135177) (lf 13490135177)) (node (lf 3825541159) (lf 3195139) (lf 3825541159) (lf 3825541159)) (node (lf 7852204085) (lf 3383707) (lf 7852204085) (lf 7852204085)) (lf 1663051)) (node (node (lf 1728667) (lf 1908841) (lf 1728667) (lf 1728667)) (node (lf 129205167038635) (lf 3244331) (lf 129205167038635) (lf 129205167038635)) (node (lf 100617260679318) (lf 1982578) (lf 100617260679318) (lf 100617260679318)) (lf 63228026216531)) (node (node (lf 7969822190145161576584) (lf 893035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1433647) (lf 3178821) (lf 1433647) (lf 1433647)) (lf 1414162721943142426) (lf 118761685926086)) (node (node (lf 270361) (lf 133605831098546) (lf 270361) (lf 270361)) (node (lf 1466419) (lf 3457387) (lf 1466419) (lf 1466419)) (lf 4094107681) (lf 12765570287955624935450))) (node (node (node (lf 13758603405) (lf 133606435250403) (lf 13758603405) (lf 13758603405)) (node (lf 12416524455) (lf 3449251) (lf 12416524455) (lf 12416524455)) (node (lf 12685090997) (lf 3506559) (lf 12685090997) (lf 12685090997)) (lf 15772377291)) (node (node (lf 14295441557) (lf 1925227) (lf 14295441557) (lf 14295441557)) (node (lf 128655344107691) (lf 3522863) (lf 128655344107691) (lf 128655344107691)) (node (lf 3825655833) (lf 128655075131446) (lf 3825655833) (lf 3825655833)) (lf 16309199059)) (node (node (lf 12550643867) (lf 892977) (lf 12550643867) (lf 12550643867)) (node (lf 97318524510375) (lf 3162443) (lf 97318524510375) (lf 97318524510375)) (lf 846779546229620890) (lf 1777753)) (node (node (lf 1417385) (lf 1675403390463148084) (lf 1417385) (lf 1417385)) (node (lf 1378164161762459699) (lf 3391859) (lf 1378164161762459699) (lf 1378164161762459699)) (lf 175925887369248) (lf 120410617757850))) (node (node (node (lf 1433743) (lf 1892455) (lf 1433743) (lf 1433743)) (node (lf 1400875) (lf 3211535) (lf 1400875) (lf 1400875)) (node (lf 31339772796967) (lf 1277980) (lf 31339772796967) (lf 31339772796967)) (lf 13758980237)) (node (node (lf 47832446984199) (lf 129207851638955) (lf 47832446984199) (lf 47832446984199)) (node (lf 7315234859) (lf 3359035) (lf 7315234859) (lf 7315234859)) (node (lf 12416639129) (lf 128655343566906) (lf 12416639129) (lf 12416639129)) (lf 7852466261)) (node (node (lf 1286173) (lf 1666395641519816786) (lf 1286173) (lf 1286173)) (node (lf 96768768655502) (lf 3318163) (lf 96768768655502) (lf 96768768655502)) (lf 4094124085) (lf 14564384969)) (node (node (lf 30239724216359) (lf 16443580601) (lf 30239724216359) (lf 30239724216359)) (node (lf 133603213615283) (lf 3252619) (lf 133603213615283) (lf 133603213615283)) (lf 14228750536) (lf 761941))) (node (node (node (lf 1269911) (lf 128108608413863) (lf 1269911) (lf 1269911)) (node (lf 10994736874783114616842) (lf 3227941) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1396146124410372118) (lf 1753174) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 13557612686)) (node (node (lf 6789122479188201341064) (lf 129758144315562) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15906218155) (lf 3375425) (lf 15906218155) (lf 15906218155)) (lf 32439015923739) (lf 14832836821)) (node (node (lf 8117288054694580748428) (lf 134706483585203) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 401453) (lf 3457383) (lf 401453) (lf 401453)) (lf 499741) (lf 14564270233)) (node (node (lf 127005875364007) (lf 208914994790460) (lf 127005875364007) (lf 127005875364007)) (node (lf 16308953267) (lf 3375485) (lf 16308953267) (lf 16308953267)) (lf 15503909063) (lf 778331)))))
set_option maxRecDepth 65536 in
private def p2561602 : Prog := (q (q (q (q (q (q (q (q (w 0x52a19cc307057d 0x5c0d0433b803e 0xb0e14982c2867b 0x5da19fc20f0441) (w 0xc3c142434183b2 0xa541828284861f 0xd0e00981a0852b 0xa1416c83070609)) (q (w 0xade18382b685b3 0x1b416582d70541 0xb7a165c1730543 0xaaa16fc21b0522) (w 0x63c0f442ab8672 0xd1e0bf819c868b 0x3221a4c18d0341 0x3740b8434b80f2))) (q (q (w 0xd3e0ff8320869b 0x3bc14e82fb0561 0x5540b540ef80da 0xa3e14782b28563) (w 0xace18083030581 0xa12160c3030571 0x7541a0430b8616 0xa4614882ac8683)) (q (w 0xa1415682ed0619 0xa4c15742ad819a 0xd461818300855f 0xa8a163c2c702e5) (w 0xa82146c06d051a 0x522082c173020a 0x28c150c14d004a 0xb4e18182d28547)))) (q (q (q (w 0xc121a9c07f01b1 0xc16142816f0672 0xc9219cc201063d 0xd5e1938355841a) (w 0x634052824b0479 0x7540d481c8847b 0xe407d812283ab 0xb8e18382e286b3)) (q (w 0xbc20d2c1a503dd 0xb8c17f42f185f2 0x43c0a542e38462 0xc0c177410b8216) (w 0x32c155816e821f 0x2be05d80ae8557 0xbfa149c2930579 0x63c0d042b7856e))) (q (q (w 0xbbe0c7834e857b 0xb9a183c17b0339 0xaee15d82e785da 0x30605e80c101a9) (w 0xb92176c08d01a9 0xaec11942e58606 0xa4c0a042bb828a 0xb3e17d82ce86b7)) (q (w 0xb721aec2470505 0x23c09142dd85f2 0x6fc0bb40838106 0xb8e171828285f3) (w 0xaea041c083024d 0x3f40a842bb813a 0x7ac0e0826086bf 0x63c0ce41ab8356))))) (q (q (q (q (w 0xd8607e82668383 0x8221b1c0f10245 0xb4c184420985b2 0x7cc14281e305a7) (w 0x91c11841e383fe 0x7360bf81cc85b3 0x67a176c2ed01b1 0x7cc104419f8026)) (q (w 0xd9e184828486cb 0xc221b4c1f90411 0xc0614283010606 0xb340b9430984fa) (w 0xdae17f827e859b 0xa121b6c0210391 0xb6c168430d861a 0x51c149831085a3))) (q (q (w 0x9c41304147850a 0xad616282b486df 0x46e142811b0622 0xd9a01ec03d0245) (w 0x6bc0bb42c58606 0xdc601181228607 0x5ca1b9c02904c5 0x9bc17982e90592)) (q (w 0xae616282b882e7 0x7a2162c2db05a9 0xae40a141bf837e 0xa1416981e48573) (w 0xade15b828083cb 0xd920eac03b03a9 0xa2c00042c983fe 0xa1e14380008517)))) (q (q (q (w 0x1b2000c2890001 0xa7c0364289853a 0xa16188828480db 0xa9214dc2db0535) (w 0xbf4143429d85f6 0x1b617b806c850f 0xa2a000c2e90001 0x6f4133428b85ae)) (q (w 0x57414641bd84c6 0x26604c82ca853f 0x932152c2c302d9 0xd40e242d3817e) (w 0x7160d681ea806b 0x71a124c2490595 0x48a0e5c1cb0046 0x83c11c42cb8262))) (q (q (w 0xb5e02881ea85ab 0x54216dc28d05c1 0xafc0b842e18202 0xbce016802a85d3) (w 0xa0217bc02703d9 0x55418242fb8602 0xc0607e812085fb 0x7ee0fe81fb02ed)) (q (w 0x8e4121819905a5 0x1b4153809e83fb 0x75c0e9817680db 0x74e1158220813f) (w 0x75e0ef81dd02ed 0x5b20efc2f703d1 0xbc412b416d82aa 0x1402342578616)))))) (q (q (q (q (q (w 0x82c11d40478276 0xb4e0da8266854f 0x992188c0fd0295 0x9821b2c27301ee) (w 0x6340ce437586e6 0xde60fe81de86ef 0x622055c0bf0155 0xd20c4c2c7059e)) (q (w 0x5fc0e5403583a2 0xb1e0c783788397 0x6720f6c1fb03d9 0xbdc1a242cf82fa) (w 0xbc01542f7831e 0x37c070828c8057 0x3be08180ee805f 0x5ca081c19305f1))) (q (q (w 0xa0c13e8109036e 0x6d402a81ee84fb 0x9c00f81cc851b 0x74e0be81d2839b) (w 0x52a0e1c1a70385 0xa7405042f98202 0x6e408243458512 0x16c02c80890172)) (q (w 0x16e054815080b3 0x54205cc18d0679 0xca2082c14d021a 0x61c0cf410d802e) (w 0xbb404280d8833f 0x35c05780d88373 0x36608082d2815f 0x7241a7801f03dd)))) (q (q (q (w 0xd3c0bb81bf0672 0x7a60f4834e837f 0x99c1ab81590575 0xd3c02a8025063a) (w 0x91c108822f0092 0xada15dc323045e 0x9940ac814504d2 0x25c02a8025063a)) (q (w 0xc940fe823f0426 0xc5c0f780490576 0x7a40f881fb0332 0xd3c0df833d0632) (w 0xce41838339068e 0x9619c834f0362 0x6c400f809f0391 0x56604f81c6828b))) (q (q (w 0x7ec171815f062d 0x6ac1ab81eb03e2 0x8440bb81b1028a 0xce40bf817b0646) (w 0x91c1a7818b030e 0x51601282ef064a 0x62c19c81b102b1 0x960a28025069e)) (q (w 0x2020a2c07f0249 0x20611082250126 0x2ae12180ab0471 0x8fa0acc1790435) (w 0xa220bdc187048a 0x91412041ab853a 0x43e087825a8363 0x4620dfc2af0191))))) (q (q (q (q (w 0x54c15541c781da 0x7ae010812083d3 0x8c1324125824a 0x3a40ab814083fb) (w 0x8ec0ca824281d3 0x86e1ad828482af 0xa8c039424182aa 0x28c060814c8487)) (q (w 0x6e002801a8183 0x10212dc2470649 0x7cc19042a3800e 0x1cc03e80aa8557) (w 0x98413382730202 0x18c0f442b7841e 0x7401382f901ba 0x24400980ab0632))) (q (q (w 0x66c0d0808d00fa 0x63411682d50446 0x9c4139817700e6 0x5f41078373041e) (w 0x6341814013812e 0x5f400980bf05aa 0x4c0ab83028027 0x88a009c17d041e)) (q (w 0xadc039808d845a 0x5dc0c682d50496 0x4c130827104e6 0xdd2009c17d041e) (w 0x48c040409184e6 0x2461078090817f 0x29412f8277017d 0xcfc049809100e6)))) (q (q (q (w 0x83c00982250046 0x2fe107802904c6 0x99a040c0ff0101 0x1cc0528081017e) (w 0x83c11280930122 0x5da040c013067e 0x98413880918456 0x55c009833f0052)) (q (w 0x242049c20f0102 0x2040ab8093037a 0x4e1078013067e 0x20610682df0619) (w 0x682009c013064d 0xd2048c1750322 0x80c0e140358402 0x2fe0c7833c8127))) (q (q (w 0x8a2048c0910301 0x55c126417585b6 0x7c0a841578476 0x4860788120803f) (w 0xd820bec1bf0509 0xa340da8151046e 0x3740b7419180aa 0x3fc0fe8122837b)) (q (w 0x70e01081fc837f 0x9920cdc19b0499 0xa41b641e981fa 0x806012829483fb) (w 0xa82101c15b053d 0x2a411d81570186 0x8ae01782f48453 0xb32116c0090141))))))) (q (q (q (q (q (q (w 0x8ac137423783ee 0x7ac0a2422b820e 0x8b4066414580fe 0x22c0ba41eb8192) (w 0x3d40a5422d84a2 0x5c057424b809e 0xb9c11940af80fe 0x23603e808c84bf)) (q (w 0x63c0554261841e 0x86e04e821a84c7 0x8d2077c0ef0281 0x8d6106836705ca) (w 0xb4a133c0dd05f9 0x1ec092427181fe 0xa060f9828084ef 0x35214ac1f305f5))) (q (q (w 0xa86051829f81c6 0x1ee072807b01ad 0xab215bc0dd0609 0x5e404942ad80f2) (w 0xb3610182368577 0x10a02fc00f00bd 0x3b415c42d38062 0x58c0b0807285ab)) (q (w 0x774019804285b7 0x3b40d3825c8067 0x2ee05d807283bb 0xd8a033c0670625) (w 0x91c18442df8072 0xc540e8833085c7 0x316062819a83a3 0xcea0cdc1610495)))) (q (q (q (w 0x4040c840218042 0x7fe0ff82948323 0x1ca061c0c302ad 0x37406441578146) (w 0x24604881a28193 0xfe0168069007d 0x13c032c065062d 0xa601483708497)) (q (w 0x6040c181850089 0x6060ca81de808b 0x942041c1fd0105 0x9417e418581ba) (w 0xb401d8040832b 0x5ae06e816a8083 0x5340a580f702ad 0x53601281e481ef))) (q (q (w 0x8220abc02503cd 0x9408d41df804a 0x79601282848237 0xd9a0f3c0250615) (w 0x9418741fd804a 0xa16012830c8413 0x9020a3c025028d 0x940404241804a)) (q (w 0x95e01282568103 0x86a14ac0250571 0x94133421b804a 0xae6012830484cf) (w 0x5f211ac0250469 0x94156417d804a 0xade01282b6855b 0xb8a16ac02505a9))))) (q (q (q (q (w 0x941b442e3804a 0x35606a8318804b 0xbbe1ba827300e5 0x7f20a2c1450631) (w 0x3ec00f42f986a2 0x5360d3814c803f 0x4ee09d813900e5 0xa7a174c20105d1)) (q (w 0x43c0fe429f814a 0xa940f2410f834e 0x7604a801c854b 0xdaa04ac02706c9) (w 0x34a17dc2470402 0xbe41414085810a 0x60c08140d382aa 0xd82081c1a10346))) (q (q (w 0xc0403f80230422 0xb4410440238152 0x24e04983208307 0x9ba0a3c0ed028d) (w 0x554069827f0376 0xa8a13fc20105fe 0x13c02e406980d2 0xbf60a982b88547)) (q (w 0x5be0b782b30501 0x42128c25b04a1 0x3740b74011832e 0xbe41ae416f8642) (w 0x23c0858072832f 0x3f40e181bf024e 0x9c188835f017a 0x2f401041bf83d2)))) (q (q (q (w 0x9d40df40bd803e 0x5ba07ec0fd0246 0xc64056819100ce 0x9a401c81530046) (w 0x840df80bd003e 0x7e0df827501fa 0x602010c13105bd 0x29404240238332)) (q (w 0x18c0308064810b 0x2b601d803e80c3 0x1b2020c3410081 0x50c0a0800b0166) (w 0x38c072807280db 0x1c403180170036 0xb4151401b80ce 0xb6c0cd82428167))) (q (q (w 0x16a00dc01b00ca 0x21c10c405b8202 0x83419a40878116 0xaa4050408b866e) (w 0x2ae0c680aa817b 0x3f60ca824f01a5 0x5be06d80dd01a9 0x8ea0c0c0dd05d1)) (q (w 0xbd413f40c38186 0x9540b9418d805e 0xb9c07482330482 0x6ec0f28293050a) (w 0x91c069815505f6 0xb0c158812d0132 0x55417d81bb03ca 0x16204cc24701a6)))))) (q (q (q (q (q (w 0x82401282a50536 0x4e4089402583f2 0x41c15240598062 0xbe017820305f6) (w 0x1b2074c2e1064d 0x41e04480ed0256 0xc9a079c0f3064d 0x9cc19340f981f2)) (q (w 0x5ce13283268227 0xc9a0c8c20f064d 0x94c10a41018202 0x6be0d783268333) (w 0xc9a0dac1b5064d 0x3fc19341b38366 0x6fe129821281ff 0xc9a0f4c28d064d))) (q (q (w 0x70c19340d981b2 0x7e613083268387 0xc9a107c271064d 0xd7c19340f781ee) (w 0x85617783268427 0xc9a04ac095064d 0xdbc193401f803e 0x16e02d83268433)) (q (w 0x836142820d04bd 0x962119c1550549 0x91c1064243822e 0x93e05b80a0841b) (w 0x8aa129c2ab05c5 0x65c15282b90376 0x27c0e541bb85f6 0x8ae05a8344813f)))) (q (q (q (w 0xaa0f6c2cf03d9 0x1bc042402b8352 0x2160d981c880df 0x84a0d4c1550435) (w 0x2c0a141b3809e 0x9415c400b8282 0x5c18c402582be 0x1e40e38084802f)) (q (w 0x20c021831b0252 0xc64031803b005a 0x5dc013805e8087 0xec01681d50392) (w 0x79415a8042804f 0x5dc0138193067a 0xec01681d500d2 0x19418e832303b6))) (q (q (w 0xd1a021c06300ce 0x10c0ea81770326 0x17e0ec80688087 0x17c02181db004d) (w 0x194016803b00c6 0x58402e402780ce 0x58c05940318062 0x19c0138063001a)) (q (w 0x74056400d80ca 0x13c0188073000a 0x194033802700c6 0x3d4015401d801a) (w 0x1a4002817700e6 0x104027803b005a 0x3400e800f0682 0x9c031806700ca))))) (q (q (q (q (w 0x360518318800b 0xcca007c0c10631 0x41a00ec0ed034e 0x4e4169402782ca) (w 0x654013816c8057 0x7f41608201057e 0xc60aa81ba804f 0x65a01dc0e300dd)) (q (w 0x3f2020c2ab02aa 0xc419740438556 0x14417940318656 0x1460da80ff0072) (w 0x33202ec0e70231 0xaec0ce405f81ba 0x1be07f812680d3 0x63c16781fb05ed))) (q (q (w 0x21609f811e8107 0xb2a017c02f046d 0x1ec03940a381e6 0x5ec14140ad853e) (w 0x2ce0cb832502ae 0x5c205fc0bf0631 0x9da060c12d01c2 0xa2c05e40e7826a)) (q (w 0x541438296817b 0x69c0f140158006 0x296052831881e7 0xc62054c0a90631) (w 0x1fc18c40d781ae 0x346068831880ff 0xc6203ec07d0631 0x33c18c40e581ca)))) (q (q (q (w 0x41e11e8318819f 0xc6208fc33d0631 0x2e418c412785da 0x4d60dc83188173) (w 0xc6209cc3530631 0x1ec18c413f83f2 0x506150831880f7 0xc620a1c0c704c5)) (q (w 0x23418c40f781ee 0x16e02d8318811b 0x2aa0abc2290631 0x6c18c40ab818e) (w 0x31e07183188037 0xc62056c0ad0631 0xec18c40e381ce 0x2be05783188077))) (q (q (w 0x642073c005063d 0x68a0afc20b03ba 0x11c0394163843e 0x24115402b8056) (w 0x11e19a82ad0696 0x2400180b50179 0xab41a581c7023a 0xe06e816b00f2)) (q (w 0xadc060812b008d 0x80415f818101ba 0x9a023c1e5055e 0x59618e80bd845e) (w 0x5941178267008d 0x25c0c381b0808f 0xaac12081e301a6 0x3b40738321034e)))))))) (q (q (q (q (q (q (q (w 0x34c0f8806082d7 0x8ec0618245018a 0x90416a80970092 0x6fc18e80ed02aa) (w 0x5640e04047808e 0x1b408b832300c3 0x6540b680890256 0x8bc163820b02aa)) (q (w 0x7941498201057e 0xc7402181e705ba 0x226133831c80db 0x70c015406d80da) (w 0x5540ff82690076 0xc8400b834903ae 0x18c032831d00ce 0x454023806d017e))) (q (q (w 0x50c10580608057 0x5404280b28077 0x32415680970136 0xc8403c82ab01ba) (w 0xc7403c803b02aa 0xabc10082ff0646 0x82416281e5056a 0xae01581e705ba)) (q (w 0xdc02680010531 0xa4c08d82950016 0x23c039400183ca 0x96400e82568017) (w 0x69200ec1e705e2 0x3b40a3825d0092 0x25c18e81e705e2 0xb1c105818f047e)))) (q (q (q (w 0xee0418064806f 0xda023c24d006d 0xcca011c0470046 0x57c190403781e6) (w 0xac05e804782d6 0x672026c1e705e2 0x741348279043a 0xc5410581d70276)) (q (w 0x69c0c380350472 0xb440268333006e 0xc7c12680230412 0x39a00ec02b013e) (w 0xd60f382f1008e 0xc7200ec0b90039 0xd6044802b006a 0x90a00ec023003a))) (q (q (w 0xa7411681eb04f6 0xa2417582af05e2 0x4b410081e503ce 0x60406e82b70256) (w 0x99c0158217045e 0x59401a81430416 0xac01d801d0162 0x31c00b80d48047)) (q (w 0x8c01a801d014a 0x8e0d78218803b 0x8c10a810702ed 0xd60c881d3027e) (w 0x76015801d0025 0x8e01180ab02ed 0xb64015c187023d 0x7f4172808b066e))))) (q (q (q (q (w 0x65401780d2806f 0xafc01380c1048e 0x5e40cf40278402 0xc72023c2d900be) (w 0x7840204027804e 0x9b404c81690002 0x19402b80e705f6 0x7419280ed02aa)) (q (w 0xc92000c027063a 0x3b4000801d0352 0x6dc1374001863a 0xbd416682e303be) (w 0x3040dd815b0406 0x8b2013c201057e 0x804095815d05d6 0x13606e8181056e))) (q (q (w 0x3f40c681f70491 0x5b4096812b032a 0xc740008201057e 0x55410281968003) (w 0xc7400e8001064a 0x76021831c8003 0xcac19681f301f9 0xf40e840438002)) (q (w 0x2b4010813301e2 0xf619982c9002e 0x15e0df82c70039 0x65407e8087005d) (w 0xc8c19283550466 0x15c0f382dd006e 0xc415e8042805f 0x40868001005e)))) (q (q (q (w 0x5bc04b80ee8063 0x6540b680e101be 0x79415f829302aa 0x63c01e80010402) (w 0xde018802f0342 0xdc108820f0039 0x7600b802f0062 0x512017c0010635)) (q (w 0x4e406b80bb0266 0xbc00b807f01c6 0x84056401d803a 0x7418d8067002e) (w 0x31c03940318002 0x8d404b80d50042 0xc8c00b81a1030e 0x83c048403780ce))) (q (q (w 0x84400b807b006e 0xc6c0028031064a 0x512018c001003a 0x19c00b80ad0262) (w 0xc4000831b015e 0xc741338001803a 0x6440e98022803b 0x1141bb81768047)) (q (w 0xfc0168033000e 0x19400280630072 0xec002c067026e 0x12c0c44007805e) (w 0x7fc0f1814d04d6 0x8bc0d381550556 0x1c190831d01ce 0x40028023003a)))))) (q (q (q (q (q (w 0x832002c01d005e 0x1418e8325013a 0x14403340078002 0x1e00383228047) (w 0x1c111822704a1 0x8040be82eb00ea 0xc9404e80dd0332 0x618e8001000a)) (q (w 0x19401180410649 0x1400e802f0002 0x1609e8001863a 0x1e000818f03d1) (w 0x7600081bf02ad 0x7402a805b0001 0x834191401d8002 0x8e04b801d064a))) (q (q (w 0x2016c0f50001 0x29c000402f82c2 0xce05480008063 0x201bc1010001) (w 0x14c000403b80aa 0xfe0278000807b 0x2020c1490001 0x52c0004043829e)) (q (w 0x12e0a88000808b 0x2027c0050141 0x3ec000400d801a 0x14e1ac800080a3) (w 0x202ac0e90001 0x3c000405781b2 0x16e0858000801f 0x202fc00503d5)))) (q (q (q (w 0x50400040618336 0x1b6125800080c7 0x203dc0f70001 0x7c000407f812a) (w 0x2160ab8000803f 0x93a043c1050001 0x6c0004005800a 0x60d980008037)) (q (w 0x3c044c12700e5 0x5c09a400f810e 0x84402b40238046 0xc9200ec023003a) (w 0xec02540238376 0x7bc00880188097 0xa403580cf01a2 0x4cc03080210242))) (q (q (w 0x38c006803b00e6 0x74028804b003a 0x19c09b80528023 0x7617e80448033) (w 0x96c1aa802b0461 0xa141738323064a 0xc5a010c1bf010a 0x1540248025007e)) (q (w 0x9f2012c0210066 0x96c0fe81df06a2 0x4401080250556 0x5c03140118036) (w 0x860b180d68037 0x9619081f50299 0x88411280d10041 0xa601981990022))))) (q (q (q (q (w 0x9e40bb81030389 0x35c0d0821f0316 0x44402d80170022 0x234039802d008a) (w 0xae00881d3001a 0xc7c0e781830125 0x9e400b80208097 0x5e40bf802b0096)) (q (w 0x114088805b0052 0x6640468073005a 0x8600680110066 0x234039802d0039) (w 0x66401080db001a 0x19200ec0110066 0x664046807300c2 0x7400680110066))) (q (q (w 0xc7a010c03b003b 0x9618b81cd004a 0x740248021007e 0x5c007401d8022) (w 0xec012400f803a 0x3c0248011007e 0x6c00b8088801f 0x5c07280d68037)) (q (w 0x34039801100fa 0xd4011400d8036 0x34038807b02a6 0x3403f8011001e) (w 0xbc02c4011801e 0x44c008806500ce 0x36007800d01f2 0x3e05a81ab00bd)))) (q (q (q (w 0x1605b81ab0009 0xa24004829d009d 0x324066815d02b6 0x1e406e82b70182) (w 0xafc14883230636 0x8bc008c201050a 0xd540238080802f 0xc6c00dc32500f2)) (q (w 0xa1417282910646 0x46200bc01703fa 0x3200ec0eb0256 0x8141414017802e) (w 0x59c0968009000a 0x37400e80c9019a 0x8bc19180790006 0xafc0fe83510636))) (q (q (w 0xa3c14282910402 0xc8a001c00d03ce 0xb9414880030036 0xc6c00681fd050a) (w 0x3c0644003802e 0x37415b834d025a 0xa1414880ca801f 0x25c1538258802f)) (q (w 0x9ec00b80cd022e 0x3740c082b7048a 0xbc40f282af009a 0x96c026401783ce) (w 0x704190401b842e 0x5fc0e581cf0592 0x85c1a18016803b 0x5e0c78003001a))))))) (q (q (q (q (w 0x9ec0078117021d 0x1340de818102b6 0xc840f282af0586 0x3400e831f002e) (w 0x3e1178003042e 0x34007801b0005 0x144020400f8636 0x49403a80c9012e)) (q (w 0x60415b812902a6 0x3c0f282af001a 0x5e01e81ec801f 0x7ec0bb81ad05ad) (w 0x62c0cc81d300ca 0x3c03280170106 0x61c1038068802f 0x69c10482d103c6))) (q (q (w 0x3c07380170642 0xe00780190006 0x4bc0c0400f803e 0xc00f83130636) (w 0xc0094017801a 0x1e00180068033 0x4200bc067002d 0x3c117800d0032)) (q (w 0x59c00282828023 0x472002c12d0256 0xab40048005002a 0x3403c80dd0192) (w 0xa141a8828f0522 0x1c15581fd03ce 0xc8c008831b045e 0x5a002c0030026)))) (q (q (q (w 0x28c00540078072 0xc4003806f0246 0x5c00180ff0002 0x60088065000a) (w 0xc9418d8003004d 0x5ca002c00f0002 0xb8c01b8269036a 0x41928003040a)) (q (w 0x1740214007800a 0x25c0cb815302ce 0x1b400680c9040a 0x5740ba80770013) (w 0x94c0cb81850212 0x804175821704b6 0xa440f3828f064a 0xaac000800d050a))) (q (w 0x1e002831b000e 0x79c14780090649 0x400282850522 0x1c191800d00f2) (w 0x1801f0636 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2561602 : (runProg 5 (evenMask 217) (s2561602,get4 s2561602 0) p2561602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  intro h15 h31 h32 h40 h55 h59 h60 h61 h62 h67 h69 h73 h79 h95 h96 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u124 := (R (R (R Z3979 u15 15) u60 60) u79 79)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u39 := (R u56 (R u48 (R u40 Z2019 40) 48) 56)
  have u38 := (R u56 (R u48 (R u40 Z2025 40) 48) 56)
  have u36 := (R u56 (R u48 (R u40 Z2028 40) 48) 56)
  have u8 := (R u56 (R u48 (R u40 Z2031 40) 48) 56)
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u103 := (R (R (R Z3969 u15 15) u39 39) u79 79)
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u63 (R u48 Z2388 48) 63),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1280 73),Z3874,(R u73 Z1280 73),(R u73 Z1280 73)⟩,(R (R Z1796 u67 67) u97 97)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z2641 u119 119) u123 123),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R Z1048 u17 17),Z3495,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3971 u15 15) u79 79),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119)⟩,⟨⟨Z613,(R Z2751 u125 125),Z613,Z613⟩,⟨(R u82 Z1113 82),Z3615,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R (R Z1469 u31 31) u61 61),(R u98 Z2160 98)⟩,⟨⟨Z721,(R (R Z2959 u123 123) u125 125),Z721,Z721⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3800,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,Z1532,Z2276⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R u48 Z2458 48) u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z981 18),Z3323,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),Z3882,(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R (R (R Z1875 u33 33) u38 38) u39 39)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R (R Z2671 u36 36) u50 50) u60 60),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨Z1064,Z3524,Z1064,Z1064⟩,⟨Z1394,Z4017,Z1394,Z1394⟩,(R u73 Z2094 73)⟩,⟨⟨Z618,(R u62 (R u56 Z2768 56) 62),Z618,Z618⟩,⟨(R (R Z1151 u31 31) u55 55),Z3637,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R u72 Z814 72),Z2965,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1236,Z3823,Z1236,Z1236⟩,(R u32 Z1623 32),(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u82 Z999 82),Z3335,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1332 82),Z3886,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R Z1903 u69 69) u97 97)⟩,⟨⟨Z497,(R (R Z2721 u55 55) u61 61),Z497,Z497⟩,⟨Z1076,Z3553,Z1076,Z1076⟩,⟨Z1423,Z4054,Z1423,Z1423⟩,(R u73 Z2103 73)⟩,⟨⟨(R u73 Z651 73),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨Z1167,Z3722,Z1167,Z1167⟩,(R (R Z1499 u95 95) u125 125),(R u48 Z2230 48)⟩,⟨⟨(R u82 Z907 82),(R u124 Z2994 124),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u73 Z1264 73),Z3837,(R u73 Z1264 73),(R u73 Z1264 73)⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2329⟩⟩,⟨⟨⟨(R (R u72 Z403 72) u104 104),(R (R Z2616 u55 55) u59 59),(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1032,Z3446,Z1032,Z1032⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3963 u15 15) u79 79),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,(R u98 Z1948 98)⟩,⟨⟨(R u73 Z541 73),(R (R Z2747 u119 119) u125 125),(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R u18 Z1088 18),Z3591,(R u18 Z1088 18),(R u18 Z1088 18)⟩,(R u124 Z1436 124),(R u34 Z2132 34)⟩,⟨⟨Z694,(R (R Z2934 u59 59) u61 61),Z694,Z694⟩,⟨(R (R Z1181 u95 95) u119 119),Z3758,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u62 Z1510 62),Z2258⟩,⟨⟨Z935,(R u124 (R Z3121 u123 123) 124),Z935,Z935⟩,⟨(R u73 Z1271 73),Z3861,(R u73 Z1271 73),(R u73 Z1271 73)⟩,Z1746,(R u62 (R u48 Z2345 48) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u63 Z2394 63),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u18 Z1290 18),Z3875,(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u98 Z1827 98)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z2642 u119 119) u123 123),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨Z1051,Z3496,Z1051,Z1051⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3975 u15 15) u79 79),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119)⟩,⟨⟨Z614,(R (R Z2752 u119 119) u125 125),Z614,Z614⟩,⟨(R u82 Z1120 82),Z3619,(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R (R Z1470 u31 31) u61 61),(R Z2191 u59 59)⟩,⟨⟨Z777,(R (R Z2960 u123 123) u125 125),Z777,Z777⟩,⟨(R u72 Z1211 72),Z3801,(R u72 Z1211 72),(R u72 Z1211 72)⟩,Z1534,(R Z2297 u61 61)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2488,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u18 Z985 18),Z3325,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),Z3883,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u103 Z1880 103)⟩,⟨⟨(R u73 Z455 73),(R u124 Z2681 124),(R u73 Z455 73),(R u73 Z455 73)⟩,⟨(R (R Z1070 u69 69) u81 81),Z3536,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u32 Z1395 32),Z4034,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2096⟩,⟨⟨Z638,Z2789,Z638,Z638⟩,⟨(R (R Z1153 u31 31) u55 55),Z3639,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u62 Z2971 62),(R (R (R Z826 u79 79) u96 96) u112 112),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨Z1239,Z3826,Z1239,Z1239⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨⟨Z300,(R (R (R Z2538 u81 81) u97 97) u114 114),Z300,Z300⟩,⟨(R u82 Z1000 82),Z3339,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1337,(R (R Z3919 u15 15) u79 79),Z1337,Z1337⟩,(R u98 Z1936 98)⟩,⟨⟨Z498,(R (R Z2722 u55 55) u61 61),Z498,Z498⟩,⟨(R u18 Z1077 18),Z3575,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u124 Z1424 124),Z4055,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u73 Z2106 73)⟩,⟨⟨Z654,Z2912,Z654,Z654⟩,⟨(R (R Z1177 u95 95) u119 119),Z3735,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1500,(R u124 Z2252 124)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u124 Z2995 124),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1265,Z3847,Z1265,Z1265⟩,(R (R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u38 38) u50 50),(R u62 (R u48 Z2332 48) 62)⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u104 104),(R (R Z2620 u55 55) u59 59),(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1037,Z3456,Z1037,Z1037⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3964 u15 15) u79 79),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u98 Z1950 98)⟩,⟨⟨(R u73 Z542 73),(R (R Z2748 u119 119) u125 125),(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u82 Z1103 82),Z3594,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u124 Z1440 124),(R u34 Z2134 34)⟩,⟨⟨Z695,(R (R Z2935 u59 59) u61 61),Z695,Z695⟩,⟨Z1182,Z3763,Z1182,Z1182⟩,(R u62 (R u32 Z1513 32) 62),(R u124 Z2259 124)⟩,⟨⟨Z948,(R u62 Z3195 62),Z948,Z948⟩,⟨(R u73 Z1273 73),Z3866,(R u73 Z1273 73),(R u73 Z1273 73)⟩,(R u103 Z1777 103),Z2362⟩⟩⟩,⟨⟨⟨⟨(R u72 Z184 72),(R u48 (R u40 Z2450 40) 48),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1302 18),Z3880,(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R u98 Z1829 98)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z2646 u119 119) u123 123),(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨Z1053,Z3517,Z1053,Z1053⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3976 u15 15) u79 79),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2064⟩,⟨⟨Z615,Z2753,Z615,Z615⟩,⟨(R u82 Z1121 82),Z3620,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R (R Z1471 u31 31) u61 61),(R Z2193 u59 59)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z2961 u123 123) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u72 Z1214 72),Z3803,(R u72 Z1214 72),(R u72 Z1214 72)⟩,(R u32 Z1617 32),(R Z2299 u61 61)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z2499,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u82 Z997 82),Z3328,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z3884,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u103 Z1881 103)⟩,⟨⟨(R u73 Z486 73),(R u124 Z2682 124),(R u73 Z486 73),(R u73 Z486 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3540,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u32 Z1399 32),Z4040,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u73 Z2097 73)⟩,⟨⟨(R (R Z640 u9 9) u15 15),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z640 u9 9) u15 15),(R (R Z640 u9 9) u15 15)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3641,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u62 Z2972 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1248,Z3830,Z1248,Z1248⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2326 u111 111) u125 125)⟩⟩,⟨⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u82 Z1007 82),Z3341,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1341,Z3924,Z1341,Z1341⟩,(R u98 Z1937 98)⟩,⟨⟨Z522,(R (R Z2726 u55 55) u61 61),Z522,Z522⟩,⟨(R u18 Z1081 18),Z3579,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u124 Z1429 124),Z4059,(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u73 Z2109 73)⟩,⟨⟨(R u73 Z663 73),Z2921,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3739,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u62 (R u32 Z1504 32) 62),Z2253⟩,⟨⟨Z917,(R u128 (R u124 Z3110 124) 128),Z917,Z917⟩,⟨(R u73 Z1267 73),Z3849,(R u73 Z1267 73),(R u73 Z1267 73)⟩,(R u98 Z1735 98),(R u62 Z2339 62)⟩⟩,⟨⟨⟨(R (R u72 Z405 72) u104 104),Z2623,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1038,Z3488,Z1038,Z1038⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3965 u15 15) u79 79),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119)⟩,⟨⟨(R u73 Z554 73),(R Z2749 u119 119),(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u82 Z1107 82),Z3596,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1447,(R u98 Z2151 98)⟩,⟨⟨Z718,(R (R Z2938 u59 59) u61 61),Z718,Z718⟩,⟨(R u56 (R u32 Z1191 32) 56),Z3787,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,(R u62 (R u32 Z1515 32) 62),(R u124 Z2265 124)⟩,⟨⟨Z950,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z950,Z950⟩,⟨Z1274,Z3868,Z1274,Z1274⟩,(R u103 Z1778 103),Z2364⟩⟩⟩,⟨⟨⟨⟨(R u72 Z185 72),(R u48 (R u40 Z2453 40) 48),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u18 Z972 18),Z3319,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z3881,(R u18 Z1303 18),(R u18 Z1303 18)⟩,Z1852⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z2647,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨Z1058,Z3521,Z1058,Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3978 u15 15) u79 79),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2076⟩,⟨⟨Z616,(R u62 (R u56 Z2755 56) 62),Z616,Z616⟩,⟨Z1129,Z3632,Z1129,Z1129⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2217 u111 111) u123 123)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z2964 u123 123) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1235,Z3806,Z1235,Z1235⟩,(R u32 Z1618 32),(R Z2300 u61 61)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z2525,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u82 Z998 82),Z3333,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z3885,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u103 Z1892 103)⟩,⟨⟨(R u73 Z489 73),Z2700,(R u73 Z489 73),(R u73 Z489 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3543,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 Z1400 32),Z4045,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u73 Z2100 73)⟩,⟨⟨(R u73 Z650 73),(R u56 (R u40 Z2875 40) 56),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨Z1156,Z3661,Z1156,Z1156⟩,(R Z1498 u125 125),Z2223⟩,⟨⟨(R u82 Z906 82),(R (R Z2989 u50 50) u60 60),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1259 u9 9) u17 17),Z3835,(R (R Z1259 u9 9) u17 17),(R (R Z1259 u9 9) u17 17)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u103 (R u72 Z336 72) 103),Z2594,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1023,Z3384,Z1023,Z1023⟩,⟨Z1343,(R (R Z3940 u15 15) u79 79),Z1343,Z1343⟩,(R u98 Z1938 98)⟩,⟨⟨Z532,Z2745,Z532,Z532⟩,⟨(R u18 Z1083 18),Z3589,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u124 Z1430 124),Z4060,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u34 Z2131 34)⟩,⟨⟨Z671,(R (R Z2933 u59 59) u61 61),Z671,Z671⟩,⟨(R (R Z1180 u95 95) u119 119),Z3756,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u62 Z1507 62),(R u124 Z2257 124)⟩,⟨⟨Z922,(R u124 Z3112 124),Z922,Z922⟩,⟨Z1268,Z3854,Z1268,Z1268⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 (R u48 Z2341 48) 62)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z2630,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R Z1046 u17 17),Z3491,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3970 u15 15) u79 79),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R (R (R u103 Z2007 103) u104 104) u119 119)⟩,⟨⟨Z612,(R (R Z2750 u119 119) u125 125),Z612,Z612⟩,⟨(R u82 Z1109 82),Z3614,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z1464,(R u98 Z2154 98)⟩,⟨⟨Z719,Z2948,Z719,Z719⟩,⟨(R u56 (R u32 Z1197 32) 56),Z3789,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,(R u62 (R u32 Z1516 32) 62),(R u124 Z2269 124)⟩,⟨⟨Z961,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z961,Z961⟩,⟨(R u73 Z1277 73),Z3873,(R u73 Z1277 73),(R u73 Z1277 73)⟩,(R u103 Z1789 103),(R u63 (R u48 Z2385 48) 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2561602 ok2561602)
