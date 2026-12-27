import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2460170 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214362166) (lf 90119) (lf 90119)) (lf 12282405043) (lf 118211661586583) (lf 3244303)) (node (node (lf 30238650343447) (lf 15704342629) (lf 30238650343447) (lf 30238650343447)) (lf 172627285393434) (lf 53332555816989) (lf 3227973)) (node (lf 10671595665) (lf 15638077641) (lf 1612345848116297766) (lf 3539307)) (node (lf 58827831877675) (lf 6510223433) (lf 1666395090623021106) (lf 123155503644696))) (node (node (node (lf 5033287691) (lf 12483076154) (lf 5033287691) (lf 5033287691)) (lf 12416622771) (lf 66526426865689) (lf 3522847)) (node (lf 14429905047) (lf 2621496) (lf 121510733389981) (lf 3490127)) (node (lf 811043) (lf 119860593524939) (lf 66527500754985) (lf 3408249)) (node (lf 7315234859) (lf 63228026216531) (lf 136905641320661) (lf 123155772080156))) (node (node (node (lf 81605370651179753903570950) (lf 117661569302606) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1396146124410372118) (lf 136904298930389) (lf 3359023)) (node (lf 50029859659787) (lf 125358554317000) (lf 53332555800657) (lf 3440987)) (node (lf 56628540137479) (lf 15906513101) (lf 130307900137643) (lf 3383707)) (node (lf 1360113478899384334) (lf 7852433491) (lf 16712114393) (lf 10604027934))) (node (node (node (lf 1237141) (lf 136353804124246) (lf 1237141) (lf 1237141)) (lf 8120639513) (lf 12765570287955625000986) (lf 3359035)) (node (lf 1279072873654468620) (lf 117661570236615) (lf 128658297356515) (lf 3309923)) (node (lf 7046832169) (lf 114363102478534) (lf 7315726417) (lf 123154966773776)) (node (lf 401453) (lf 52232775721043) (lf 3162371) (lf 16241279011)))) (node (node (node (node (lf 1543626759) (lf 123157516910646) (lf 1543626759) (lf 1543626759)) (lf 16308936883) (lf 118761685827734) (lf 3375385)) (node (node (lf 47830836371463) (lf 16643981413) (lf 47830836371463) (lf 47830836371463)) (lf 103916399583387) (lf 6510321749) (lf 3162439)) (node (lf 15100797073) (lf 58829174317131) (lf 128108608643239) (lf 3441009)) (node (lf 90067113590792198824411146) (lf 123709085573325) (lf 134156727894194) (lf 128653061865496))) (node (node (node (lf 112161730035853) (lf 133053390143546) (lf 112161730035853) (lf 112161730035853)) (lf 16443187381) (lf 66526426767385) (lf 3260709)) (node (lf 48932092846101) (lf 581699) (lf 6510338135) (lf 3195219)) (node (lf 1482921) (lf 1679437) (lf 136904835915977) (lf 3506553)) (node (lf 11879686315) (lf 133605092925651) (lf 1103514964915290292) (lf 128653330300956))) (node (node (node (lf 113811198713999) (lf 15369617486) (lf 113811198713999) (lf 113811198713999)) (lf 101167352135830) (lf 136903761928345) (lf 3522863)) (node (lf 10671595675) (lf 56630687899719) (lf 1585320401457315920) (lf 3244381)) (node (lf 100617059377319) (lf 52232238784587) (lf 1062978719843958954) (lf 3506559)) (node (lf 792729753094504590) (lf 7852499029) (lf 16712016057) (lf 133051511095326))) (node (node (node (lf 1466519) (lf 126458467762266) (lf 1466519) (lf 1466519)) (lf 136901614297269) (lf 121510733373595) (lf 3506491)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 827491) (lf 3424615)) (node (lf 12416524455) (lf 1712209) (lf 202317388120144) (lf 133050571571216)) (node (lf 97318524526737) (lf 52232775720983) (lf 3260675) (lf 11677491246)))) (node (node (node (node (lf 4764917767) (lf 128655075131446) (lf 4764917767) (lf 4764917767)) (lf 16308986035) (lf 66526426882133) (lf 3375389)) (node (node (lf 10671562903) (lf 136354877866086) (lf 10671562903) (lf 10671562903)) (lf 103366643761306) (lf 6510321693) (lf 3162443)) (node (lf 15100747921) (lf 58829174300683) (lf 127558852821158) (lf 3539313)) (node (lf 129204361732267) (lf 123709085573265) (lf 133605831098546) (lf 10469269532))) (node (node (node (lf 25840603766799) (lf 14630469699) (lf 25840603766799) (lf 25840603766799)) (lf 1499191) (lf 136903762043093) (lf 3211559)) (node (lf 14564139161) (lf 630857) (lf 6376087631) (lf 3424599)) (node (lf 1876149) (lf 7315529805) (lf 1925227) (lf 3375485)) (node (lf 15906250925) (lf 16309199059) (lf 66528306077753) (lf 95668115193886))) (node (node (node (lf 113261375783055) (lf 136353267253326) (lf 113261375783055) (lf 113261375783055)) (lf 3825655861) (lf 9150593986187708924056) (lf 3391797)) (node (lf 14698127515) (lf 56630151012359) (lf 1843417) (lf 3375457)) (node (lf 100067236446375) (lf 43435743043599) (lf 893035) (lf 86871082516496)) (node (lf 96218677297294) (lf 16443416787) (lf 7852630109) (lf 12482723875))) (node (node (node (lf 1728691) (lf 15033213024) (lf 1728691) (lf 1728691)) (lf 136901614280857) (lf 120960977617050) (lf 3408193)) (node (lf 1288081172555055118) (lf 7047094345) (lf 1876195) (lf 3178857)) (node (lf 15637815465) (lf 53331750412361) (lf 1990771) (lf 10200834072)) (node (lf 32439284441139) (lf 47834326425623) (lf 3416479) (lf 123156980039726)))) (node (node (node (node (lf 109962438246537) (lf 113262180548666) (lf 109962438246537) (lf 109962438246537)) (lf 3825639445) (lf 66526426882121) (lf 3408159)) (node (lf 118208171548823) (lf 103916332548252) (lf 123709890978005) (lf 3342667)) (node (lf 123155772539024) (lf 120410416455883) (lf 8121032807) (lf 3309941)) (node (lf 128654538801323) (lf 1728595) (lf 7852679221) (lf 10469531676))) (node (node (node (lf 43432789794827) (lf 15435874371) (lf 43432789794827) (lf 43432789794827)) (lf 30239992635415) (lf 123709622509721) (lf 3162411)) (node (lf 32437673631771) (lf 1876169) (lf 6375989279) (lf 3178841)) (node (lf 56628003282983) (lf 14832738507) (lf 1630362445917470762) (lf 3473789)) (node (lf 26941189349391) (lf 16309248211) (lf 1693419988130267192) (lf 113260301500446))) (node (node (node (lf 9731956873) (lf 15369683030) (lf 9731956873) (lf 9731956873)) (lf 66524279136281) (lf 51133398278219) (lf 3473719)) (node (lf 120409073901723) (lf 118211393167559) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 1384489) (lf 12322848423038629232654) (lf 893005) (lf 9664225296)) (node (lf 3288719401) (lf 16443482325) (lf 25502253148) (lf 15033172003))) (node (node (node (lf 117108525703317) (lf 133055940280416) (lf 117108525703317) (lf 117108525703317)) (lf 1116994424494424216) (lf 1810525) (lf 3522881)) (node (lf 10671579279) (lf 14564270279) (lf 1892455) (lf 3359083)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 63228563054643) (lf 10201096216)) (node (lf 11289668611578937106466) (lf 12617996333166656798742) (lf 3547567) (lf 128654538260526))))) (node (node (node (node (node (lf 548871) (lf 113261912113206) (lf 548871) (lf 548871)) (lf 133602945179827) (lf 118761685926086) (lf 3522833)) (node (node (lf 47830836387863) (lf 15705350250) (lf 47830836387863) (lf 47830836387863)) (lf 172627285327898) (lf 6241869909) (lf 3260741)) (node (lf 15100797085) (lf 15638143177) (lf 1612345848116068390) (lf 3285391)) (node (lf 58827831894059) (lf 5436416017) (lf 134706483716307) (lf 10201374744))) (node (node (node (lf 2885902347) (lf 15369453626) (lf 2885902347) (lf 2885902347)) (lf 12685058227) (lf 66526963769417) (lf 3178789)) (node (lf 118209782210711) (lf 2621488) (lf 123709890863261) (lf 3539279)) (node (lf 434217) (lf 128656686547147) (lf 8121032777) (lf 3424633)) (node (lf 3288702989) (lf 12470404365078758056002) (lf 136905641320629) (lf 10469810204))) (node (node (node (lf 81605370723237347941498886) (lf 119860592590926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 101717107859607) (lf 136903762026649) (lf 3408175)) (node (lf 50031738740763) (lf 1630279) (lf 12986944728738600517712) (lf 3473755)) (node (lf 88858040197222780681601030) (lf 15906611405) (lf 129207851638955) (lf 3408255)) (node (lf 1360112928808026126) (lf 6241853525) (lf 16712114361) (lf 15369224222))) (node (node (node (lf 1466517) (lf 123159932829786) (lf 1466517) (lf 1466517)) (lf 66524279021593) (lf 12765570287955624935450) (lf 3391803)) (node (lf 12684861595) (lf 126457663258823) (lf 133056343867619) (lf 3342691)) (node (lf 7046897705) (lf 114363102478478) (lf 7315726385) (lf 15369109520)) (node (lf 3288670225) (lf 48934106587207) (lf 3187075) (lf 16643981347)))) (node (node (node (node (lf 2617368583) (lf 12214640694) (lf 2617368583) (lf 2617368583)) (lf 12550856883) (lf 118211594469526) (lf 3244315)) (node (node (lf 47832447049751) (lf 16644874360) (lf 47832447049751) (lf 47832447049751)) (lf 102816351084699) (lf 53332555767837) (lf 3211591)) (node (lf 10537345169) (lf 58829979623499) (lf 128108608413863) (lf 3457393)) (node (lf 90068884478223274941366282) (lf 114912858316945) (lf 134156727763122) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 12685058197) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 48932092846089) (lf 614467) (lf 6510338127) (lf 3277139)) (node (lf 1876137) (lf 5436448843) (lf 136904835915945) (lf 3539321)) (node (lf 12684992683) (lf 14430150867) (lf 1117027413064843444) (lf 133051376877596))) (node (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (lf 101167352037526) (lf 9150593986187843240136) (lf 3162419)) (node (lf 102815008792731) (lf 56629748359175) (lf 1585320401323098192) (lf 3342685)) (node (lf 127005338443943) (lf 44535523139599) (lf 129758144315562) (lf 3539327)) (node (lf 96768768688294) (lf 7852433429) (lf 16711884985) (lf 136350046027806))) (node (node (node (lf 1728663) (lf 128657491050586) (lf 1728663) (lf 1728663)) (lf 101717107875993) (lf 120410684874907) (lf 3522875)) (node (lf 1302559) (lf 5973286983) (lf 860261) (lf 3457383)) (node (lf 11342766217) (lf 53331750412365) (lf 202317388120112) (lf 136349106503696)) (node (lf 97318524493969) (lf 48934106488855) (lf 3293443) (lf 113261375242286)))) (node (node (node (node (lf 4765048839) (lf 133053121708086) (lf 4765048839) (lf 4765048839)) (lf 1482805) (lf 53332287348809) (lf 3490077)) (node (node (lf 12282175639) (lf 133056611369066) (lf 12282175639) (lf 12282175639)) (lf 102816283967642) (lf 6241820701) (lf 3195211)) (node (lf 123155906789528) (lf 99739700883462732043010058) (lf 127558852591782) (lf 3359091)) (node (lf 129205167038635) (lf 123709085556881) (lf 2007157) (lf 95667980976156))) (node (node (node (lf 43432789811215) (lf 15033172035) (lf 43432789811215) (lf 43432789811215)) (lf 31339772796967) (lf 119311441764505) (lf 3309863)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 6376087583) (lf 3473751)) (node (lf 125356406571176) (lf 5436448781) (lf 59930565173323) (lf 3391869)) (node (lf 15906349229) (lf 133605361377491) (lf 66528305946681) (lf 100066161770526))) (node (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 3825655849) (lf 1794139) (lf 3359031)) (node (lf 120409073885339) (lf 98530627489893313900199942) (lf 1843409) (lf 3408225)) (node (lf 126455515512999) (lf 12322848423588720623686) (lf 7315742765) (lf 95667175669776)) (node (lf 1450033) (lf 14832836821) (lf 208914994790492) (lf 13825064995))) (node (node (node (lf 945853788618670228) (lf 15369764960) (lf 945853788618670228) (lf 945853788618670228)) (lf 136901614182553) (lf 120960977551514) (lf 3440961)) (node (lf 1288081172555022350) (lf 7047159881) (lf 1908965) (lf 3211625)) (node (lf 12416524425) (lf 5436465225) (lf 64329148555347) (lf 95667712540696)) (node (lf 63225610018867) (lf 12617996333166656897094) (lf 3449251) (lf 11677769774)))) (node (node (node (node (lf 109962438312073) (lf 117660227125306) (lf 109962438312073) (lf 109962438312073)) (lf 7852204085) (lf 66526426882073) (lf 3440927)) (node (lf 118209782161559) (lf 103916332482716) (lf 123709890977997) (lf 3359055)) (node (lf 319523) (lf 129206509478091) (lf 7047274569) (lf 3342709)) (node (lf 128655344107691) (lf 50033618231379) (lf 8121131093) (lf 113260167282716))) (node (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 1396146674501828646) (lf 136903762043081) (lf 3244331)) (node (lf 50029859676187) (lf 1745101) (lf 105784551419033653416149022) (lf 3211609)) (node (lf 56628540153895) (lf 15906480331) (lf 1630362445917274154) (lf 3506557)) (node (lf 26941189316623) (lf 1744981) (lf 1693419988130136120) (lf 117658348077086))) (node (node (node (lf 14026940559) (lf 126458199326806) (lf 14026940559) (lf 14026940559)) (lf 3825639449) (lf 51133398212635) (lf 3506487)) (node (lf 14698373275) (lf 127007486189767) (lf 106994141352965631956762658) (lf 3514795)) (node (lf 3825541159) (lf 114912858300615) (lf 892973) (lf 113259361976336)) (node (lf 3288719377) (lf 16443416725) (lf 3129438) (lf 1876003))) (node (node (node (lf 954862087519273109) (lf 136354475212896) (lf 954862087519273109) (lf 954862087519273109)) (lf 1531963) (lf 53332555817045) (lf 3547567)) (node (lf 10671546511) (lf 15638012103) (lf 57731273482311) (lf 3391851)) (node (lf 1400875) (lf 5436465169) (lf 1666395641519816786) (lf 113259898847256)) (node (lf 11289920813158069854242) (lf 12617996332616565440534) (lf 3383707) (lf 133052584837166))))) (node (node (node (node (node (lf 548875) (lf 117659958689846) (lf 548875) (lf 548875)) (lf 12550840499) (lf 118761685926038) (lf 3277077)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 1414162721943142426) (lf 6241869901) (lf 3293509)) (node (lf 10671562897) (lf 1663051) (lf 1612345298024710182) (lf 3375473)) (node (lf 58827026554891) (lf 6510223377) (lf 134706483585203) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 16443154611) (lf 53332287234073) (lf 3195173)) (node (lf 1253401) (lf 21475295280) (lf 1008927826794610844) (lf 3244369)) (node (lf 10773348927599370633250) (lf 128657491853515) (lf 8121032745) (lf 3449251)) (node (lf 7315267629) (lf 12470512453668838203458) (lf 134706483601589) (lf 15369207836))) (node (node (node (lf 96217938927759) (lf 123159127523406) (lf 96217938927759) (lf 96217938927759)) (lf 828762948696850582) (lf 136904298930377) (lf 3457327)) (node (lf 10404368998033204142090) (lf 47834058006599) (lf 1585320401457348696) (lf 3490139)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 129758144512202) (lf 3441023)) (node (lf 97318524510375) (lf 7852466261) (lf 136905641238713) (lf 126454441230366))) (node (node (node (lf 1728661) (lf 14630559834) (lf 1728661) (lf 1728661)) (lf 94300641405253634983526424) (lf 12765570287405265141786) (lf 3440955)) (node (lf 12684861589) (lf 126458200129735) (lf 133056612303075) (lf 3359079)) (node (lf 89464347826477860678582280) (lf 114363102445710) (lf 7315529777) (lf 126453501706256)) (node (lf 401449) (lf 48934106587159) (lf 3195139) (lf 100067235512366)))) (node (node (node (node (lf 4764852231) (lf 15369420854) (lf 4764852231) (lf 4764852231)) (lf 133603213631667) (lf 1777753) (lf 3277083)) (node (node (lf 47832446984199) (lf 128658296356966) (lf 47832446984199) (lf 47832446984199)) (lf 103366643826858) (lf 6510321741) (lf 3342663)) (node (lf 15100780697) (lf 58829979639883) (lf 127008828350631) (lf 3482023)) (node (lf 90068884532266470469812234) (lf 123709085573321) (lf 1099011914909499570) (lf 136349643374616))) (node (node (node (lf 25839664226315) (lf 13825065027) (lf 25839664226315) (lf 25839664226315)) (lf 16443220149) (lf 103972048137830297449857048) (lf 3326245)) (node (lf 10330573028832560988168) (lf 680003) (lf 6510338079) (lf 3342675)) (node (lf 1482925) (lf 6241755211) (lf 1049465172316979368) (lf 3187075)) (node (lf 15906218155) (lf 133605361361107) (lf 2039929) (lf 136349911810076))) (node (node (node (lf 95668115996815) (lf 128656685744206) (lf 95668115996815) (lf 95668115996815)) (lf 100617260679318) (lf 9150593986187843240088) (lf 3277107)) (node (lf 120407194837147) (lf 56630687948871) (lf 15101305049) (lf 3211615)) (node (lf 127005875314855) (lf 52232238784583) (lf 129207784521898) (lf 83572547584016)) (node (lf 96768768688270) (lf 14564368595) (lf 136904835801273) (lf 11677319203))) (node (node (node (lf 1466523) (lf 133055537627226) (lf 1466523) (lf 1466523)) (lf 136901614297257) (lf 120960977617098) (lf 3350935)) (node (lf 17044242358287) (lf 7047028807) (lf 893029) (lf 3506535)) (node (lf 15637749927) (lf 5436465229) (lf 202317387923504) (lf 85772107743256)) (node (lf 97318323159184) (lf 52232641470535) (lf 3326211) (lf 117659421818926)))) (node (node (node (node (lf 22541666230281) (lf 136351656640566) (lf 22541666230281) (lf 22541666230281)) (lf 3825639475) (lf 66526963769431) (lf 3522845)) (node (node (lf 14429659287) (lf 136355146301546) (lf 14429659287) (lf 14429659287)) (lf 103916399665309) (lf 6241755165) (lf 3244363)) (node (lf 123155906789520) (lf 99740291179273090748661770) (lf 127008761233574) (lf 3391859)) (node (lf 129205167055019) (lf 123709085524113) (lf 8121131123) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 827459) (lf 43433863553039) (lf 43433863553039)) (lf 31339772796951) (lf 123709622509769) (lf 3326247)) (node (lf 1269787) (lf 1679561) (lf 6376054863) (lf 3490135)) (node (lf 1368103) (lf 7315628109) (lf 58830516477995) (lf 3416479)) (node (lf 15906218125) (lf 14698602707) (lf 66527500640313) (lf 102265185058846))) (node (node (node (lf 44533509398543) (lf 123159664394326) (lf 44533509398543) (lf 44533509398543)) (lf 3825655833) (lf 52233044189267) (lf 3408183)) (node (lf 12550660251) (lf 98531217785703672605851654) (lf 1859683) (lf 3440993)) (node (lf 126456052383911) (lf 12322848423588720623630) (lf 7315742797) (lf 100065222246416)) (node (lf 3288719405) (lf 16443449557) (lf 25502318700) (lf 14362001443))) (node (node (node (lf 29139004497941) (lf 126458870415456) (lf 29139004497941) (lf 29139004497941)) (lf 1116994424628740248) (lf 990912328639266970) (lf 3473729)) (node (lf 10551960965571011592206) (lf 99135754527527676485877768) (lf 1941733) (lf 3309929)) (node (lf 15637881001) (lf 44535523123217) (lf 64329148555315) (lf 100065759117336)) (node (lf 63225878454323) (lf 12617996333166656897046) (lf 3482023) (lf 15369355310)))) (node (node (node (node (lf 1812062219) (lf 119859250413626) (lf 1812062219) (lf 1812062219)) (lf 7852171285) (lf 66526963769429) (lf 3473695)) (node (lf 12282224791) (lf 103915929829532) (lf 123709890977949) (lf 3408207)) (node (lf 352291) (lf 129207314784459) (lf 7047274537) (lf 3252619)) (node (lf 1417261) (lf 63227757764691) (lf 8121131061) (lf 117658213859356))) (node (node (node (lf 43432789794823) (lf 16241279043) (lf 43432789794823) (lf 43432789794823)) (lf 1396146674501828630) (lf 119311441666201) (lf 3309867)) (node (lf 50031738724379) (lf 1876173) (lf 1843297) (lf 3359067)) (node (lf 30239724199943) (lf 13758980237) (lf 1630361895557480490) (lf 3539325)) (node (lf 1360113478899417126) (lf 5973385299) (lf 1693419987324829752) (lf 119857371365406))) (node (node (node (lf 14027202705) (lf 128657222615126) (lf 14027202705) (lf 14027202705)) (lf 8120639541) (lf 52232909905995) (lf 3522871)) (node (lf 1286173) (lf 127008023060679) (lf 106994141370980030466244642) (lf 3539297)) (node (lf 7046766631) (lf 114912858300559) (lf 130307900154029) (lf 117657408552976)) (node (lf 401455) (lf 9003002018649834406036) (lf 2040033) (lf 15435874339))) (node (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 32439015923739) (lf 53332555817037) (lf 3178821)) (node (lf 87421510402190) (lf 13490512009) (lf 57731273482279) (lf 3441003)) (node (lf 32438747504683) (lf 6510223437) (lf 1666395641519816754) (lf 117657945423896)) (node (lf 11289920815357093109794) (lf 119311441748167) (lf 3178761) (lf 136351119769646))))) (node (node (node (node (node (lf 1161964990027087878) (lf 119858981978166) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 133603213615283) (lf 972895731106496662) (lf 3211543)) (node (node (lf 30238650327047) (lf 16242221170) (lf 30238650327047) (lf 30238650327047)) (lf 103916399648939) (lf 6241869853) (lf 3342661)) (node (lf 15100797081) (lf 50033081294923) (lf 128108608643271) (lf 3408241)) (node (lf 58827831861259) (lf 101553310987325458780586000) (lf 134156727894226) (lf 126454038577176))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 12685090997) (lf 66526963769369) (lf 3227941)) (node (lf 31337759301653) (lf 21475295280) (lf 6510338139) (lf 3162451)) (node (lf 1417385) (lf 128657491869899) (lf 108807751456828358694338600) (lf 3473785)) (node (lf 7315234829) (lf 120410953392339) (lf 136905641074869) (lf 126454307012636))) (node (node (node (lf 113810124972175) (lf 13825253454) (lf 113810124972175) (lf 113810124972175)) (lf 101167352135846) (lf 136904298930329) (lf 3506479)) (node (lf 10404369013426366930954) (lf 56630151028807) (lf 1585320401457348688) (lf 3539291)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 129758144512170) (lf 3473791)) (node (lf 96218744414351) (lf 5973385237) (lf 16712016089) (lf 128653464518686))) (node (node (node (lf 1269911) (lf 15369715802) (lf 1269911) (lf 1269911)) (lf 101717107974297) (lf 121510733439179) (lf 3473723)) (node (lf 14832607389) (lf 1646665) (lf 1876069) (lf 3408231)) (node (lf 11879653543) (lf 113813011087502) (lf 7047094321) (lf 128652524994576)) (node (lf 401425) (lf 52232775721031) (lf 3227907) (lf 102266258800686)))) (node (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 16308953267) (lf 53332287348821) (lf 3293467)) (node (node (lf 10256777044238889312262) (lf 133056342933606) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 103366643826842) (lf 53332555702301) (lf 3424585)) (node (lf 15100780689) (lf 50033081278475) (lf 127558852821190) (lf 3506545)) (node (lf 102816082665643) (lf 114912858284177) (lf 1099011914909499570) (lf 86871887822876))) (node (node (node (lf 25839664226311) (lf 14362001475) (lf 25839664226311) (lf 25839664226311)) (lf 9002857885867424759956) (lf 123709622509781) (lf 3162407)) (node (lf 14563877013) (lf 811075) (lf 6376087639) (lf 3359063)) (node (lf 1876141) (lf 6241787981) (lf 1117020815994978472) (lf 3219847)) (node (lf 12685025453) (lf 14698586323) (lf 66528306077785) (lf 10603487262))) (node (node (node (lf 113260302041231) (lf 133054732320846) (lf 113260302041231) (lf 113260302041231)) (lf 1515577) (lf 9150593986187843141784) (lf 3309875)) (node (lf 12550643867) (lf 47834057990151) (lf 1843421) (lf 3318163)) (node (lf 127005875364007) (lf 44535523106831) (lf 1941613) (lf 85771570872336)) (node (lf 96768768655502) (lf 14832804051) (lf 1121530463204868280) (lf 12214255651))) (node (node (node (lf 1728667) (lf 136354072559706) (lf 1728667) (lf 1728667)) (lf 136901614297241) (lf 990912328639266970) (lf 3375425)) (node (lf 1288081172555055126) (lf 5973352521) (lf 958565) (lf 3539303)) (node (lf 12416589993) (lf 44535523155985) (lf 202317119488048) (lf 86871619387416)) (node (lf 1466419) (lf 52232641470487) (lf 3350935) (lf 119858445107246)))) (node (node (node (node (lf 9740061028098951421958) (lf 12482797626) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 7852171315) (lf 53332287348761) (lf 3359007)) (node (node (lf 100615985504407) (lf 136355683172466) (lf 100615985504407) (lf 100615985504407)) (lf 103916399599773) (lf 105180088500219139439820828) (lf 3260747)) (node (lf 123155906756752) (lf 99740291233316286277107722) (lf 1908841) (lf 3424627)) (node (lf 102266259734699) (lf 1008921229187940496) (lf 7852679253) (lf 102265050841116))) (node (node (node (lf 25840603750411) (lf 1876035) (lf 25840603750411) (lf 25840603750411)) (lf 31339772698647) (lf 136904298930391) (lf 3424553)) (node (lf 17044376608779) (lf 1745097) (lf 6376054815) (lf 3539287)) (node (lf 30239724216359) (lf 14027432139) (lf 1630362445917470794) (lf 3441021)) (node (lf 1433647) (lf 16309215443) (lf 1693419988130267224) (lf 10603749406))) (node (node (node (lf 10035389090457605750792) (lf 14362124374) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8120639543) (lf 52233044189259) (lf 3424567)) (node (lf 14698143899) (lf 98531217821732469624815622) (lf 63229100089443) (lf 3473761)) (node (lf 126456052433063) (lf 12322848423588720590862) (lf 7315742765) (lf 102264245534736)) (node (lf 3288719401) (lf 14564368533) (lf 25502318684) (lf 14630469667))) (node (node (node (lf 1243039680132481045) (lf 128657893703776) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1116994424628641944) (lf 120410617757850) (lf 3506497)) (node (lf 10671579287) (lf 14027399367) (lf 2007269) (lf 3342697)) (node (lf 15637749897) (lf 6510223439) (lf 64329148424243) (lf 102264782405656)) (node (lf 63225878470707) (lf 12617969311018801217558) (lf 3514795) (lf 126455514972206)))) (node (node (node (node (lf 2885804043) (lf 123157785346106) (lf 2885804043) (lf 2885804043)) (lf 11363716797751741530132) (lf 53332287332377) (lf 3490079)) (node (lf 14429708439) (lf 21475295280) (lf 121510733455517) (lf 3457359)) (node (lf 417827) (lf 129207314800843) (lf 66527500755017) (lf 3375481)) (node (lf 3288703019) (lf 63228026200147) (lf 112434528969722038816768052) (lf 119857237147676))) (node (node (node (lf 43433863667727) (lf 16643981379) (lf 43433863667727) (lf 43433863667727)) (lf 1396146674501730326) (lf 136903762043033) (lf 3326251)) (node (lf 32437673615371) (lf 1876181) (lf 53332690018385) (lf 3391835)) (node (lf 56628540203047) (lf 14832771277) (lf 130307900334283) (lf 3359103)) (node (lf 1360113478899417102) (lf 6241820755) (lf 16712114409) (lf 123155906297886))) (node (node (node (lf 7674638247921714299016) (lf 133055269191766) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8120639529) (lf 12765570287955625001034) (lf 3211577)) (node (lf 1279072873654468628) (lf 127008023109831) (lf 133606435250403) (lf 3162467)) (node (lf 3825606697) (lf 113813078204559) (lf 130307430383788) (lf 119856431841296)) (node (lf 3288719377) (lf 1761367) (lf 2031840) (lf 15704342563))) (node (node (node (lf 17044108140551) (lf 15436914790) (lf 17044108140551) (lf 17044108140551)) (lf 172627285393450) (lf 6510321755) (lf 3195205)) (node (lf 10671595673) (lf 14564335817) (lf 1612345848116297798) (lf 3457387)) (node (lf 58827026571307) (lf 5436448785) (lf 1666395641519685682) (lf 119856968712216)) (node (lf 102816619602099) (lf 119311441649815) (lf 3211535) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a44cc3b30805 0xd4a44dc1e703ba 0x140244ec3770956 0xb0244fc11b0242) (w 0xbdc1b148a185fe 0xc40df48a386ce 0x22963a086e48063 0x19bc30bc7410c2d)) (q (w 0x21ea454c0ef114f 0x19ba455c8750a32 0x30c07748ad8e82 0x22c6033828e915f) (w 0x22ce024838b06c5 0x1bac2dc85f50e4d 0x22de2fc8678916b 0x17dc33b48b9854a))) (q (q (w 0x1c8a45dc61f054a 0x22fe33988bd8e4a 0x1c9438448c18b72 0x79c15248c38e46) (w 0x231e061881e918b 0xb02464c4df0a1d 0x1d04320443d887a 0x1c8c39286d49197)) (q (w 0x233e25684c8919b 0x2092468c5190b6d 0x1b42469c8690186 0x1d242ed48d58c2e) (w 0x236630f85f711af 0x1cfc2ed48db81e6 0x237e38f88dd8bf6 0x233a470c7410e3d)))) (q (q (q (w 0x1d0439f48e391aa 0x239e2ed86d111cb 0x229438f48e98992 0x146446884ff11d7) (w 0x23be3a0866091db 0x18aa478c3850ea1 0x23ce09286850d9e 0x17d437548f58566)) (q (w 0x92247cc50511ef 0x238c07748fb82d2 0x23f646f88d091c7 0x16e247fc8e50e3d) (w 0x22b432049018e3e 0x238647086528c83 0x16e2481c31f08d9 0x22d4280490591be))) (q (q (w 0x24261278248920f 0x11b2485c16d0a5d 0xcdc450490d8766 0x1c12488c365121f) (w 0x15bc39f89138e82 0xb0248ac5190bb6 0x92248bc38b071e 0x164248cc093041e)) (q (w 0x17e4310491b80da 0x247e0ca81d0923b 0xa32490c8cb0e09 0x7741524923841a) (w 0x249e25485da924b 0x16ec38f85fb0e7e 0x6543da4929882a 0x1f4124492b8f62))))) (q (q (q (q (w 0x141409a824c925b 0x24c61c284c8925f 0x24ce25384a910a5 0x218a49ac0d708e1) (w 0x24ce4998855095e 0xd9a49bc0c301e1 0x5d412349119222 0x1ef249cc14d0a26)) (q (w 0x1efa49dc4a7095a 0x24ee49d88630966 0xa9426485b50add 0x16d633786d10e0a) (w 0x24f642982df10d1 0x192a49fc39106c9 0x7ec311864b8e5a 0x28c07e4941824a))) (q (q (w 0x251612b823a9287 0x17524a3c2290b55 0x14942b549498b3a 0xbfc20441d983b2) (w 0x244c372494b85ee 0x15aa4a6c5691227 0x14644a7c5bd1186 0x20407949518aa2)) (q (w 0x2556477866e92a7 0x255e2fa86450381 0xacc364871d0d01 0x53c28846c9892e) (w 0x1ccc39a86d292b3 0x257608687be92b7 0x257e3f2804b1005 0x1b624b0c5fb0e61)))) (q (q (q (w 0x259633b89638db6 0x1a824b3c70d0d3d 0x17cc32b46a18db6 0x195e46a84c68be7) (w 0x25a639987350ce1 0x12bc3de496b8546 0x1af63a086bc92db 0x20724b7c7350cc5)) (q (w 0x1cc24b8c0cf01a2 0x1c0c31449738d7a 0x1de03b81250c0a 0xb02302c5ef0d0d) (w 0xb7c1b04975871a 0x25d624d897492ef 0x10f24bcc7450bb5 0x12c421443d8866))) (q (q (w 0x12d4429497b8fde 0x17d4322497d8962 0x255e4ab86748c8b 0x25fe25584b510a9) (w 0x2606422804b0fe1 0x12a4420804b0fd9 0x12a43f849839302 0xe2416049858fda)) (q (w 0x1ee425b8840930f 0x12e425a87ba9313 0x12bc40349899312 0x1d04329498b900a) (w 0x263e470823e931b 0xa8a4c8c8bf0b75 0x26343374993916e 0xa024cbc23f132b)))))) (q (q (q (q (q (w 0x17dc32d499983de 0x267639286b09337 0x1d04357461b8c36 0x1c424d0c71f133f) (w 0x19e633c856f0bf2 0x266e30f899b0481 0xa8c4d1c8dd0cdd 0x269e3868746934b)) (q (w 0x2182324c5f90c91 0x9324d4c80504ae 0x105440a49ab829e 0x1b424d6c809100a) (w 0x1cd439949af933e 0x17de2fb861e9363 0x19bc2fd86610501 0x202412b887a8c3f))) (q (q (w 0x197c39786249367 0x9bc12449b5824a 0x26e602581cc936f 0xaca4ddc8590265) (w 0x17bc31649bd8cfa 0x86447945ef824a 0x1a6c1ab462d8566 0x12dc25487be91e7)) (q (w 0x270627b8588937f 0x239c26349c389e2 0x25964b282a2938b 0x271e40f84a91035) (w 0x23ca4e4c3b50809 0x6542a548f38bf6 0x23ce47986d09397 0x19524e6c04b01f9)))) (q (q (q (w 0x90414089cf92de 0x256e4ad84ca93a3 0xa8a4e9c4df0a8d 0x12a426349d592ae) (w 0x27663a0869a93af 0x1cd435f49db8da2 0x277e26f859093bb 0x14124f0c2d906c9)) (q (w 0x259c30e45798af2 0x1ec425b87ec8c3b 0x2796026836493c7 0x279e3e184b710b1) (w 0x214a4b6c96d0f75 0x25b64b684b70966 0x21ba4f4c14f03a1 0x140a4f5c7cb0966))) (q (q (w 0x12e442849ed8a32 0x12dc43049ef8f96 0x22ec07949f18f96 0x22244da826493e7) (w 0x215425687ba936b 0x12b43e249bf937e 0x135c3e349f590ea 0x21da4fcc7c913ef)) (q (w 0x12b443c89fb89ae 0x12b443949fd93f2 0x2ec43149ff8f86 0x13dc2c34a018f42) (w 0x15742a44a0389e2 0x10122a4c31b0322 0x1e9a502c4330756 0x281e41287c50172))))) (q (q (q (q (w 0x9223a4c6db0e91 0x282e0498a098416 0x1ff2506c5f50e15 0x218a507c7ed082a) (w 0x152a508c7a1090e 0xe5a509c1ab0366 0x1be250ac2b70576 0x286638f8a178e82)) (q (w 0x9d613b812904e9 0x9de0ed89570549 0x15aa50dc39908ed 0x1c9438b49219242) (w 0x28763a087128e2f 0x22b437c4a1f8cde 0xa3a456c5390542 0x25a41504a218416))) (q (q (w 0x1244512c5d71447 0x28a650b8730944f 0x28743824a2b8a6e 0x25864b08712945b) (w 0xa3a517c8ef0e3d 0x1c82518c221044e 0x19bc15047219362 0x187e30f82a09467)) (q (w 0xa4c51ac1ab0331 0x218a51cc28f146f 0x178251dc8450962 0x1c3118a3d8e5a) (w 0x5fc0c28a3f824a 0x61621385ba82ff 0x1c52520c5950f95 0xfa411e4a438e6a)))) (q (q (q (w 0x17c438f86550b76 0xfa638987150bf6 0xf8411e88e10b75 0xfa61f4857f07de) (w 0xfbe38a87350dcd 0x22522f8c66f0545 0x1904151465584ae 0x1c560ed8713837e)) (q (w 0x1a522c1ef0489 0xb922f0c5e30bc2 0x1be429c45e385ee 0x16542bf46f98bf6) (w 0x9fc4e78240948f 0x292643c81f7139f 0x238611f88e10b79 0x178e1b385e306c5))) (q (q (w 0x194e32985fb1465 0x6a40cd4a33847e 0x29361e784a49497 0x293e12a82570f19) (w 0x1f924aac9550505 0x95c5134a5184ae 0x294e2ca84ab0f36 0x295643c84ab109d)) (q (w 0x295e40484ab1005 0x296643d84ab10a1 0x210a52dc0d908e1 0x28ee51d84a70956) (w 0xa1252ec2590edd 0x17e43354a5f83ee 0x29862ca85d68bf3 0x1df2531c4910bad))))))) (q (q (q (q (q (q (w 0x9640c24a6584aa 0x8fc03e80fc830b 0x29a609f850494cf 0x1cc2271c4f109c5) (w 0x29b61408a6b91de 0x175a537c5f50cb1 0x7dc0648a1114da 0x2d449d80d5103e)) (q (w 0x19840bd828294db 0xd9a2fdc5fb03a2 0x16541f44661863e 0x2102538c1f707d3) (w 0xc7c539c8450952 0x16f253ac97f1266 0x17d433a4a778a32 0x12ac25687b88beb))) (q (q (w 0x211425c87be94f3 0x24ec18f8a7994f2 0x29f60ca81cc94f7 0x187a2fac5f50e15) (w 0x12b43c0461f83ee 0xac0df4a7f8ede 0x202425687b29503 0x2a160fb85809507)) (q (w 0x29ca543c0d708ed 0x24840df4a7392fe 0x36c1da84769243 0xa844ca823c9513) (w 0x1fc425687b09517 0x2a3e06d8470951b 0x2a4643b84ad0f8d 0x199c37fc70d0dfd)))) (q (q (q (w 0x60c52f853d1527 0x73254ac879103e 0x73254bc1ab035e 0x29bc3754a9982ce) (w 0x2a6e282823b14df 0xa0a54ec1f70501 0x2a7e0c1853b1526 0x14e237dc7350df5)) (q (w 0x14f2549c2831526 0x17e413f4aa189ae 0x2a9606c82929547 0x2a9e40e84a7103d) (w 0x21a2554c0d701aa 0x21aa555c875094e 0x1a9a556c877094e 0x2abe33e86a78e5a))) (q (q (w 0x1a42558c2b30746 0xc4c33e86918e5a 0x35c4374ab38566 0x25d624c8974956b) (w 0x5e255bc31f08ed 0x16f255cc2fd05f6 0x15442ec4abb8836 0x2afe4cf8704957b)) (q (w 0xb02560c4cf08e5 0x102c20282d9085e 0x10d416c84089587 0x2b1e1148278958b) (w 0x15b2564c3b308ed 0x1c943744acb8aa2 0x2b3e2688404959b 0xd9a47dc8fb02a5))))) (q (q (q (q (w 0x126c1604ad185be 0x2b5624d846c95a7 0x101456bc3d30581 0xd8a4a5c33f1296) (w 0xce42384ad98096 0x2b7606b80fc95b7 0x7b256fc06708e1 0x10d41604ae1825a)) (q (w 0xf4c2384ae3885e 0xbe4573c2c115cb 0xb02574c40b080a 0x49c13c4445888a) (w 0x2bb6023889a95d7 0x16ea577c49915a5 0xd6c2014af18836 0x140c537823e95e7))) (q (q (w 0x15bc489850294df 0x28ae51585d89227 0x11c257ac6ff0a75 0x5442884af7899e) (w 0xe361c6898695f3 0x9324c3c04b06cd 0x28f433e4afb91f6 0x28fa51ec2b3000e)) (q (w 0x12c44374afd83e2 0x12c44014aff90a2 0x60c5494b01900e 0x1dec258877e9527) (w 0x2c16106824c9607 0x25f442184af1081 0x2c261068292960f 0x2172517ca2f14ed)))) (q (q (q (w 0x1d6a585c84d096a 0x1fb2586c75d096a 0x2072587c7eb096a 0x21a2588c81b095e) (w 0x1fba589c85b095e 0x1dfa58ac7ed095e 0x138258bc77d095e 0x12ac3f844e189e2)) (q (w 0xbe41704b198fd6 0x2c764b284c49637 0x101258fc6db0e1d 0xf642c34b218766) (w 0x2c961d684711647 0xa92593c31f06c1 0x13124cac23d132a 0x2d423c80ef11aa))) (q (q (w 0x2ca61d98ac908da 0x3ba56dcadb08ed 0x1642595c4b70106 0x14342714b2d841a) (w 0x2cc61008248965f 0x1312599c7350c31 0x27743a14b3591ce 0x2ce62ed845f166f)) (q (w 0x2b259dc4a708fe 0x28f2056c01504c6 0x161a59ec307061e 0xc8c2364b3f89be) (w 0x26464c882a09683 0x6a5a1c5510a6d 0x13220b9c17305fa 0x2d161fc89af935e)))))) (q (q (q (q (q (w 0x28f2599cb330d7d 0x14740a1439b8736 0x11125a3c50509fe 0x2ec23144418882) (w 0x8b41464445861a 0x2e40774b49844a 0xb041d383209697 0x2d3e16f840a969b)) (q (w 0x1a6254cca9903a1 0x1c18a85ed0cda 0x2d4e023836496a3 0x1b6246fc8df0b79) (w 0x7942b54b1f963e 0x2d5e39885d896ab 0xa825acc20d0b11 0x27c07e4b5b8436))) (q (q (w 0x2d6c2ea4b5d81ae 0x146c1c0856896bf 0x2d562928b5496c3 0xd4a5b1c5a10a5d) (w 0x1e4a5b2c4c913b6 0x23640774b678902 0x2da601988da91b3 0x13225b5c3770ad1)) (q (w 0x1d043688b6d86ee 0x23625b7c5db0e7e 0x1d2435a4b718186 0x2dce1fc87498bb6) (w 0x2cd25bac7430bb5 0x11fc59a4b778922 0x131458f856896f3 0x1ccc39a874296f7)))) (q (q (q (w 0x2df62e987338bb6 0x1d4a343c6870565 0x2842024b7f8222 0x1baa5c1c3d51703) (w 0x13fc4d3c5db134e 0x1dca5c3c519170b 0x83c2c54b898136 0x129c5bc4b839706)) (q (w 0x2e3603484049717 0x16842188b8f8b16 0x2e4e52885b89723 0x13fc37287410e3e) (w 0x14640d6854d09aa 0xf5420182c30abe 0x1fdc15d87f50b26 0x13fc47585bc972b))) (q (q (w 0xb0c5cbc7f70a32 0x1dcc03482590816 0x162c3f2840d0866 0x2e665ca858709aa) (w 0x1c345cdc7470bb5 0x2e1e5c387f6973b 0x2e6420182c3094e 0x1ff45ca858709aa)) (q (w 0x2e663f78b831722 0x1c3432c8a510479 0x1f9428c84ff0dd6 0x13fa5cfc07d0fee) (w 0xb0c5cf494d929a 0x1fc45718ac30806 0x162c26a81ef1732 0x2e443fe8b950b0e))))) (q (q (q (q (w 0x2e0e15d87f51706 0x11c3d8808b11b5 0xaec25e802b072e 0x1fc410787e50fda) (w 0xd9c2d0858b0bba 0x3ca5c8c2e506c2 0x2e743854b958116 0x1ff428c8b998ad2)) (q (w 0xb941b083691722 0x1fdc2a78b83162a 0x2e462588b6e9707 0x100c2068ae30fe2) (w 0x2d5a5cfc2bb0fea 0x1b4426348e591ca 0x27125d0c73f0e82 0x2e961bb8ba388fe))) (q (q (w 0x17743f84ba78962 0x1ad25d3cba71753 0x22c5b94bab8db6 0x239647285da96e7) (w 0x161c5d6c4d5170d 0x153426a8b84975f 0x1fd42af8519035a 0x2ec63f584b10576)) (q (w 0x2ec25bfc37b16fd 0x1fb45d387fd059a 0x2e0c3f582e3173e 0x1d2a5c1c7f70fde) (w 0xa162ed82850bf2 0xf645cfc06d0b15 0x2e0e5c1847708da 0x174a5d3c8fd0fed)))) (q (q (q (w 0x1cfc24387410e62 0x6d407485db0f26 0x1fd42af806d0366 0x1cd45ba4bb18a9e) (w 0x1fbc58a8bb09767 0xf6c2c985910576 0x2ec629f858707b2 0x2ec45dac06d08e1)) (q (w 0x16441ea83d9171a 0x14fe5c1853f0b0e 0x230e46888c30ad1 0x19725c1c8b70541) (w 0x8f43a58bb18cf6 0x9bc2e74bb78bb6 0x2eee47384c29773 0x153c4724bbd86d2))) (q (q (w 0x24165288904977f 0x2f06288820f02a1 0x157c26f812716c6 0x161c2c887f50576) (w 0x100a29fc53f09be 0xddc2634b6385c6 0x2f1620684029787 0x23925e3c2e506c1)) (q (w 0x2df25e4c47f094e 0x153c5e44bcb8b26 0x2f361bb856c9793 0x1ec25e7c211032d) (w 0x15ac2ed84b315da 0x1d0438687050e8e 0x146427f86e50dd6 0x153426a85dd0ffa)))))))) (q (q (q (q (q (q (q (w 0x2e4a576c7f7179e 0x1b943a0871f048e 0x146409484ff02a6 0x17743fe89470b56) (w 0x162c2c8859309aa 0xd841b182c315da 0x1ec2372c7f70fea 0x16aa576c7930206)) (q (w 0x2e4e3fa82250bba 0x103416684050fd9 0x1c7c37485bd09fe 0x1d1403e87410e4a) (w 0x29442ed8bb70e7e 0x1ec25dbc5190fca 0x121c06187930202 0x15ac2ec82811136))) (q (q (w 0x19ec38287310cd6 0x176c39f874b0e82 0x14645db820d0fce 0x161c26a85dd0ffa) (w 0x12c43fb81ef1726 0x2f243f886e50fd6 0xb0419d83410aba 0x2e4e2a7853f0fea)) (q (w 0x241628c85931209 0x4a44828153048d 0x17743fe89470b56 0x1fac2588b930b16) (w 0xd0419d854f0dca 0x14fc16087f70aba 0x1b965e487f10fea 0xcec372846d0fdd)))) (q (q (q (w 0x1fd429f82c10686 0x16445e7854c8dcb 0xcec2ae86e509be 0x14fe3fa853f0582) (w 0xfca372cbc90fe1 0xddc1668569157e 0x1c3436b84c8920b 0x1b5e1b485690e16)) (q (w 0xddc25489af07e5 0x1e4c2488bbe8e17 0x160c2a6819701a6 0x15741a184730952) (w 0x1fd41d682c10676 0x1b943f783b30fda 0x3ba4d7c7f10a7e 0x18843d88abf8116))) (q (q (w 0x1d2c3c9867b019a 0x1f945df85db0922 0xd0c23980b50952 0x1fc41d987ed0676) (w 0x1b943f783ad0582 0x26bc5dc87f50a7e 0x145c20b8773081a 0x1b3c37084dd129a)) (q (w 0x104c20782b30d0a 0x14c43f483990e16 0xb343f987cd0ae2 0xca45e387eb06ee) (w 0xb043f8833b0682 0xecc3f687f5075a 0x1fdc29f86e50fde 0x2f1c3f546218a9e))))) (q (q (q (q (w 0x1ff45078519120a 0x12a419d83410c42 0xecc1d687ed0582 0x1fd43f886e50fde) (w 0x1fdc29f83990a9e 0x237a372c5dd0c43 0x1dca385c7e504b2 0x1cb433e49058222)) (q (w 0x13744d7c2b30dbe 0x234427f83730b36 0x1c1438f86ed0ad2 0x1abc35a87410db6) (w 0x1abe166851907e6 0xdec37084dd1299 0x44434287530d9e 0x104420d82b30ee6))) (q (q (w 0x2c3c16686af0832 0xedc3f68bc70fd6 0x1fa4194833b0682 0x14c42b887f30f9a) (w 0x188429f83990a9e 0x1fdc37287fd0a32 0x1abe1d882c08c43 0x18863fa86210a7e)) (q (w 0x92235ac51909fd 0x65c2a646e580d6 0x2e4e160833b0aba 0x16225dbc3b90fdd) (w 0x1a041594bb980e2 0x129c2a78bca8d03 0xddc4e24bbf88fe 0x1624038853e9793)))) (q (q (q (w 0x2ea431084df177e 0x143a5dbc53f176e 0x242c28a4bbf85c2 0x2ecc331490b8a1e) (w 0xa3a5d9c2830cc7 0x1c42c485ab045a 0x137c29f8b9300de 0xec45db86210fea)) (q (w 0x1704202453f8a7e 0x188610780a10b16 0xac02388db0f61 0xda41c283630ea6) (w 0x1cfc3a086d1098e 0xc6c253847f0bb6 0x2e2c206840500fa 0x10345c887ea9727))) (q (q (w 0x1fd41608b9316c6 0x2ca404087729723 0x1884206843f0fca 0x19c3d88a8d080a) (w 0x2b6c18e84bd01ae 0x1fd41608b910fde 0xb0c20346219752 0x1d0436889d6880f)) (q (w 0x176c1b489d78e7e 0x1fb4254831b178e 0x14140a08b3c9653 0x1a1436786e109ba) (w 0x2274209840f0566 0x1b44374869f0986 0x1d1c3a087250e1a 0xb34254873f0e8a)))))) (q (q (q (q (q (w 0x1fac5c8c5db06ee 0x1fcc3e687e91652 0x1fd416083290a62 0x1fb425487e50fee) (w 0x275c2ed4b9388fe 0xcfc5e387eb06ee 0x1fbc18e846d08f2 0x1fd416084a91726)) (q (w 0xc6c5e349d78fda 0x2ea25c9c2c1071a 0x275e310857113ae 0x1fbc5dbc31d15a9) (w 0x2d1c00585049797 0x1b3c370863309ba 0x104c20782b30d0a 0x1ba434f84c306ae))) (q (q (w 0x1d04392870d0da2 0x1fa439f87450e8e 0xb3425487f30f9a 0x1fac2ed8b4786ee) (w 0xca429885711652 0x1fb425482310fee 0x249c3f64b2988fe 0xcfc5e387eb168e)) (q (w 0x1fbc18e846d08f2 0xca429885711652 0x18843f687f50582 0x2ea44eb82310fee) (w 0x1fa45c887e48c43 0x132493c7f30f9a 0x100c48883610716 0x1c9437484ff0586)))) (q (q (q (w 0x275e3fa85db0e8a 0x100c205809908a1 0x1c9437484ff0586 0x13544eb85db0e8a) (w 0x1fd4160831b0a8a 0x1ff428c84a70a7e 0x4b42d549d78fe2 0x36c03681970b16)) (q (w 0x152c4eb87ef15b6 0x1fd4160853f0636 0x1a1634282b293af 0x18ac27f86cf058e) (w 0x57c2c3812509aa 0x15bc2c9859b0b3a 0x1bb438788d10b7a 0x156c36c86db0e52))) (q (q (w 0xddc28c8b7b0986 0x1fbc18e846c8db3 0x103436c847908fe 0x275c3f58b1916c6) (w 0x1fcc3e687e90fe2 0x1fd416083290fee 0x1dca387c6210ffa 0x103421c8b9704c2)) (q (w 0x1ca63d8809f080a 0x1fba4ebc4b30bb5 0x1d1c39489d715aa 0xb0c27f86eb0e1a) (w 0xe242a2836109aa 0x1bae3fb85190636 0x9644eb88ff0b79 0x164411285aa8e53))))) (q (q (q (q (w 0x9845cb48ff8b0e 0x1fd447f84d50ffa 0xacc302863495ab 0x14042cd82630286) (w 0x1c7c37488d10b7a 0x1cfc3a287410e4a 0x1fa43d8872913ae 0x1ff428c87f30f9a)) (q (w 0x98e3fa88ff09aa 0x102c13180a30e15 0x2b5416182c705a2 0x1fdc3fe85190962) (w 0x103421c87731796 0x1c3c37587eb16c6 0x1fd416083290a7e 0x2f1a131c6210ffa))) (q (q (w 0x1b643f5831b177a 0x1f343f48a0f08fe 0x1fdc3fe83290fe6 0x2e12302c7ed095e) (w 0x1fc45c987eb059a 0x146416084af0c0a 0x23fc26a87f70ffa 0x98c3f687f50c42)) (q (w 0x2c3c50786d88c0b 0x126c5e387f10fd6 0xc742368479067e 0x1fa413186050fde) (w 0xca43fb87f30f9a 0x18843fe87f50582 0x181613082a084c7 0x1dca310c8cd0b6d)))) (q (q (q (w 0x10342138405012a 0xe9455782b28c6b 0x1bae47984c88db3 0x1b12385c4311719) (w 0xda45d146c58db6 0x1fc42298b15178e 0x227418389268e1f 0x83438787eb059a)) (q (w 0x152c0bd827f0fce 0x7bc29f85310ae2 0x19ec33587f108fe 0x1d1c386869f0e96) (w 0x2c543fb87ed0bb6 0x15845ab470f88a6 0x2cd426383e309fe 0x1ba439f87410da2))) (q (q (w 0x117c2ed87450e4a 0x1cd435f870f060a 0x1fc423f85db0e86 0x1fdc3f68453162a) (w 0x161c26a870b0bba 0x1afe13185a10b16 0x1f9a387c3d308d9 0x2d4394c28b050a)) (q (w 0x7bc2a5847702f6 0x23365ce869e8e87 0xc7c3f582cd113a 0x16842c58743060a) (w 0x1fc438587ed0952 0x14fc35f87ef0bba 0x98c2d0858b0fee 0x1c2e045823c8d7f))))))) (q (q (q (q (q (q (w 0xa0203cc07907b9 0x10bc5b143dd8cc6 0x16f2479cb19161e 0x1f94528823d07d6) (w 0x2f40618aec924f 0x249c10687e70502 0x19ec38f865d0cd6 0x176c39f874b0e82)) (q (w 0x7bc3fb8b870a32 0x1fc45078b788cbb 0x1afc3fe865d0cd7 0x161c26a858b0fda) (w 0x2abe1908544924f 0xacc2ac84850ba5 0x1d0439687310cfa 0x137420c873f0dbe))) (q (q (w 0x1fa432e8ba70bb6 0x14c42b887f30f9a 0x294409a82468cbb 0x1ba42dc8501049e) (w 0x1d143a087250e3e 0x164426a85db0e7e 0x1ff41dd85190cba 0x98c2c987f70d7e)) (q (w 0x11fc36a84c48cbb 0x249c32e866a8cfb 0x164232ec7ed0d7e 0x100c1618b8d175a) (w 0x1ff4131842f0cd7 0x10345bc46d58d7e 0x197436a87f1171e 0x29441308b888dab)))) (q (q (q (w 0x1b541ea866a8e7f 0x197435f87fd04c6 0x1fac1668bae8cbb 0x19ae3fb84991206) (w 0xd4c28f836b0db1 0x1ba434f83f309fe 0x1d1c392870d0d62 0x1ac62ed82cd0e8a)) (q (w 0x1fcc3f48743060a 0x1b563f783bb0ae2 0x1fac36cc31f0e85 0x19ac3f88a0f0daa) (w 0x14fc2c3858b09aa 0x1fdc35f87fd04c6 0x19ae3f6865d0fde 0x264236ac8cd06a5))) (q (q (w 0x1dcc20d86e984c2 0x1fdc16686d516fe 0x1fcc3f486b08dab 0x1ff413183bb0ae2) (w 0x19743fb83050d7e 0x7bc0bd87288d63 0x1ac426a85910a8e 0x1fac36a87f1141e)) (q (w 0x11c44818305016a 0x19ac2c983d908da 0x1afc3fe82630a7e 0x19ae3f6865d0fde) (w 0x2ed2358c90316c5 0x1fbc3358b6307a6 0x1b642c582630cba 0x162c32e87ef0a7e))))) (q (q (q (q (w 0xf541ec86b08dab 0x19743f7866b0daa 0x12643f8465d84c6 0x1fb458a84a91206) (w 0x1fd40348ac28cd7 0x1ac6479866b0576 0x129c3f7831f150d 0x13fa36ac7f1151a)) (q (w 0x1b662c984d5116a 0x162c2c885190586 0x2b0c35884030e7e 0x23cc33586d5085e) (w 0x98c15d87f50cba 0x98e3fb86bf0ffa 0x197623f8ba113ad 0x1182335c4791389))) (q (q (w 0x2272358c5db166e 0x14bc57c46bf859a 0x8440cb820f024e 0x1b562c885870b42) (w 0xa1e14381ab032d 0x23fa36ac7f50da9 0x137c3fa86d50bba 0x1b5629f826313a6)) (q (w 0x2efc50785170b6d 0x1b459247298ffa 0xaec190873f8b22 0x16ec1078a508e87) (w 0x283c33e87250e46 0x1ff42c385930b22 0xb7c201467d894e 0xc7c3f7867d0e47)))) (q (q (q (w 0x161c1ea85a10e86 0x98c29f84df0a8a 0x2d9a33ec6d50fe2 0x1b403184c301d2) (w 0x1b4438f87290c6a 0xb0c44e869b0e82 0xddc3fa87fd1216 0x2e345df46358fd6)) (q (w 0x164c31a85c10b7e 0xa1e2c882870b0e 0xa1a2dfca6b0bad 0xc6c19e87ef1632) (w 0x19f4160831d0672 0xc143fa86d50fe2 0x98c4e984df0a8a 0xcc07842638a7e))) (q (q (w 0x1a7c1618356850f 0x1d1c03e870d0812 0xa9231ac5db11b6 0x5ac00d467d84aa) (w 0x16a627b85a88037 0x16aa34dc4f7128d 0x13cc29645ab89ee 0x14be279852e8a5b)) (q (w 0x62a2afc4f50abd 0xaa416b418b823a 0xc5e155831685af 0xc4a18ac2ab0629) (w 0x4740c643138556 0x149e2758526831b 0x7f22cfc4ef0b3d 0x47c0fd41fd823e)))))) (q (q (q (q (q (w 0x7e608f81f883f7 0xe920a1c11b0285 0xab41d143a5855a 0x62608e81888747) (w 0x5120a3c11b028d 0xaa416a41458236 0xb4e15482d285ab 0x136226dc12109b5)) (q (w 0x48426e44d98242 0x1a7e256895289bb 0x281236ac983137d 0x12cc457470d812a) (w 0x1d0608f89408e53 0x2d423a1c7e31369 0x4740bf47458556 0x1d1e2548b4482ff))) (q (q (w 0x2d92457c2ab1679 0xab41cd48b58956 0x238e25688e28737 0x1a32ec4ad0cb9) (w 0x17b400345eb8bd6 0x17962f280068bdb 0x1a2f3c5e7000d 0x188c09240078bd2)) (q (w 0x188e31281248bd3 0x492312c6270249 0x18ac09246278c52 0x59631b8164824b) (w 0xaca10fc651043d 0x1a0c15946298cfe 0xbd634782f48567 0x176a25dc6cd0975)))) (q (q (q (w 0x1cd410f45db8e96 0x5963928164843f 0x184a17ac72505e9 0x19ec30146138db6) (w 0x185633d86148c07 0x1a22315c72d0dbd 0x1cb431746378e5a 0x18e639686388c5f)) (q (w 0x1aa2328c72f0d25 0x1cbc2f2467b8e5e 0x188e39786228bcb 0x179a314c72f0c51) (w 0x1c7431245e78e3a 0x19fe38e86808c4b 0x1a340c7030d2d 0x1c0c31340078e06))) (q (q (w 0xace38182b28c4f 0x17aa307c6cf0c1d 0x1b3c34245eb8d9e 0x18fe336863e8d07) (w 0x136a2f6c66d0bd9 0xabc26c44db855e 0x137615784dc89b3 0x136226dc4e909b5)) (q (w 0x13a426e44d989d2 0x139627884e489bb 0x2afa336c97f0da9 0x12dc5b94685896e) (w 0x106420886828d13 0x1a4e16183608d1f 0x175234bc0bd0501 0x1cfa354cb751362))))) (q (q (q (q (w 0xc3459c46cd875a 0x147c29088f48d9f 0x1b6e0358afa8dab 0x15b236fc06f1471) (w 0x17ac32747038bea 0x16ec4d083f48e3b 0x1cb618c8bc68e4b 0x2c8a397c0bb0d09)) (q (w 0xf442c84735879e 0x1874078473f8b12 0xc941b0474b86b2 0x2d0c37f8b9a91e7) (w 0x2242f649278ff2 0xa8a4a3c0f31283 0x25cc23149539136 0x25ce24380bd0bb2))) (q (q (w 0x260e16782c51479 0x11124d0c5f50545 0x28342b64445890e 0x275e4d182a4936b) (w 0xa8a466c8cd06a9 0x74c15147038e06 0xa9445f85bc940b 0x29462f686ac917f)) (q (w 0x144a543c3990b15 0x60447a4abf826a 0x23962a888e495ab 0x922535ca6b0505) (w 0xc4a576c20f013a 0x14dc29c8b0f804e 0x2c8e1cc84709633 0x102a594c3c911e9)))) (q (q (q (w 0x26c42eb4b37876e 0x2cf64d886e69673 0x1bb2392c0850e49 0x268c15046ed8d8a) (w 0x22e645c873c968b 0x175c34b857708c1 0x121c4b585d6968f 0x6b42af4b518b2a)) (q (w 0x15145b3c54d16cb 0x2de603e840896e7 0x24b25bdc08507e9 0x9643924b7f83de) (w 0x2e1634186f48e4b 0x135c4688a191685 0x19c2024a198b2a 0xe9c5c4c471170f))) (q (q (w 0x156c2ac88f4971f 0x2e4e2a885689723 0xb525cbc5f90d2d 0x2dca5cec5ed0d1a) (w 0xe642024b73863e 0x121c05e8b469743 0x2e8e33c82a4968f 0x118233cc6790545)) (q (w 0x1b6a5d3c0bb090e 0xb0c20546db80e2 0x2eb600682d69753 0x2eea5d7c1350a21) (w 0x2642024bbb86ee 0xd4c3458bac8133 0x108c260862906aa 0x2ef62a885d2975b))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc085889b0b69 0x132424084270f26 0x235c46e8963098e 0x100a5e5c7fd06ee) (w 0x143a5e8c40900d6 0x137c47f4bd385ba 0x2f5e26f854497ab 0xd4a5ecc09b0811)) (q (w 0x17b25edc32f065a 0xd5c1a980210012 0x2f7e1d283f297bb 0xfe41d28bdd0d59) (w 0xdc41628be187e6 0x98c17382b297c7 0xfcc5ef83990d56 0x2f7e3fd87e90fe6))) (q (q (w 0x1fd416083ad04c5 0x2f9e5078b6e97cb 0x28745f4c3a30af5 0xc7421e8b8697d7) (w 0x2fb63fa846d08e2 0xc5a5f7c3b508d9 0x2fc61ab83530042 0xecc5f9c0d108e1)) (q (w 0x2fd6248879308f2 0x1fcc5d6830517dd 0x11e420e83df0fd2 0x1fe41da8bec975b) (w 0x109c3b98bad09ae 0x2fa424687ef08f2 0x25e446b87170d42 0x12342ca89bd0d4e)))) (q (q (q (w 0x108c1ef87e90fe6 0xb0c2044bad883a 0xcd4196853697db 0x2f2c5d68be697ef) (w 0x2e225d6c7fd16de 0x2eb43fd4bf98766 0x2f9c5b7840d17f2 0x2eb65e587ef08f2)) (q (w 0x2f9237bc5ef0ded 0x29445f44bcb863a 0x2ef62ca8bbc97cf 0x157a5d6cbad1791) (w 0x153429f81ad056a 0x14425fdc4df17ae 0x16aa5fec51505f6 0x12442624bff845a))) (q (q (w 0x3ba600c0d30f26 0x230415046578cae 0x300e33782a49183 0x2edc602c06f08e5) (w 0x922603c49b063a 0x302e0338c0980da 0x30360f2825f053d 0xfca607c5630b71)) (q (w 0x1c436f4c11859a 0x254c30289048dbf 0x254e46487f6920b 0x2e42609c1e5053d) (w 0x175c2ce859b181a 0x24143fe4c158bb2 0x176c45b8bad0fe2 0xdb42ac8568975b))))) (q (q (q (q (w 0x176c45b8904982f 0x306616e8bd0920b 0x2e82482c9050ff9 0x8341234ba180fa) (w 0x1dcc07f87929837 0x132426384170922 0x1fc41bb88d712c6 0x127c1604c1d8f62)) (q (w 0xd0c5b24c1f8942 0x62a5b2c5450a9a 0x11c2610c6250c76 0x1e4c0668c23876a) (w 0x235c4b184c70922 0x2f22612c7b106ee 0x1fb46128bc988f2 0x26f260ec7f1183a))) (q (q (w 0xcb4612cbf10d22 0xddc35f8413059a 0x30743f74c278786 0x2e165c28526983b) (w 0x5841798489091a 0x15a42b684c70992 0x2e6c46b8a0d12c6 0x13e41bb85511853)) (q (w 0x2eb42d687e90fe6 0x10342644c2b8ff2 0x243e1e6890e985b 0x10ee21d84310581) (w 0x14c42648c27098d 0x235c4b18b9b12ce 0xed42014c2f86ee 0xf8c2bd4c318586)))) (q (q (q (w 0x18ac34884d917e2 0x103c20985d1137a 0x258c2ac88cf098e 0x235c614871712ce) (w 0xf8e1bb89791736 0xb0c619c5290a1d 0xc1418e889d0582 0x13545f34c358a8a)) (q (w 0x131c24485d1186a 0x258c2a78039007a 0x30a431a871712ce 0x16b44bc8b9b11ae) (w 0x2f4a31ac37709f2 0x2e3c31a4bd38a52 0x1f343f487f30fea 0x2eb43f78c1d0ff6))) (q (q (w 0x2fba31ac7ed0fe2 0x1fb431a843b063a 0x1fa43f987f507c6 0x30743f887fb0b5a) (w 0x2eb427c87ef0a62 0x122420784c287c7 0x143c17c8bbe8987 0x112422182c08c6b)) (q (w 0x1fa43f98c2e8893 0xc146188352971f 0x14740f085ee97cf 0x2d7c2b4856d0d0e) (w 0x1f343f487f316c2 0x153c5f3854496bf 0x131c244848d16be 0x28344b38b751362)))))) (q (q (q (q (q (w 0x22dc46b89631736 0xddc61683770bb6 0x1fbc3f88b8f0fda 0x1fdc46b896309c6) (w 0xcfc45043e387c6 0x2f243f848a187a6 0x301423643e387c6 0x1fa43f98c28971f)) (q (w 0x2e125e4c4f90b5a 0x15b4179816182c2 0x7d42be4b858ad2 0x18fc2f781890b32) (w 0x174a5f3c7cd0fe6 0x2f9c34384890b2e 0x15a42b6819f0a3a 0xc441848b610a72))) (q (q (w 0x1fcc49383770aa2 0x1cc438284d70fd2 0x1bec4bc871711ba 0x30ac3fb87f916ea) (w 0xf8e1f187f10ff6 0xa425f3c02900bd 0x176260ec28d00da 0x17b434c4c2b8aca)) (q (w 0xd5c5f88039007a 0x18e40c44c2d859a 0x1c5c2bd4c2f8bd2 0x17741f14c3192f2) (w 0xf8e3f88ba5175a 0x16a261ac20b0499 0x4043a94c37845a 0xf8c2ee8bac8ea7)))) (q (q (q (w 0x30e650b8b4287c7 0x30ee2e685090495 0x1fc2608c3a11821 0x1d246084c3d9716) (w 0x18d41fe82628e93 0x304646484df05f2 0x30fe10681930519 0x2f2e2948bcb17f5)) (q (w 0x11b25fdc3b90b21 0x136a620c3430676 0xcfc1604c43935e 0x311e106828e988b) (w 0x2cd261ec40d1879 0x1fbc20687f117ea 0x15125fac3e3187a 0x1acc47b84ff09aa))) (q (q (w 0x2f5c3fb82cd07e6 0x14fc5f28399063a 0x2e4a131c7ef04c6 0x2374382853f86ee) (w 0x145c18182630ff2 0xf8c61e840d0fe2 0x2f82131cbf50fda 0x2eec3508bab0912)) (q (w 0x1ace1bb82cd11ae 0x1fc42b887cd0fd2 0x30443fb8c3d081a 0x1fb41a383e304c6) (w 0x81c2c5426397ea 0x2f8c0b04be18b46 0x2eec261856d091a 0xddc2a8853f0d66))))) (q (q (q (q (w 0x1a8446e87050da2 0x1fe40b0c8d71756 0x30f45fa87ed04c6 0x16b43e687e90fe6) (w 0x1fc45d683e30ae2 0x2e943f84263881a 0x1b445e187f08987 0xb344a94ba591ba)) (q (w 0x309c35949538586 0x14fc3fc8bcb0fee 0x15c43e687e90fe6 0x1a8446e87050fe2) (w 0x11e45fc87ed11ae 0x130c3f78bad174a 0x1ace28b826307c6 0x2f7c34a84130cfd))) (q (q (w 0x1fcc298895317e2 0x2e124a9c5710fd2 0x1fe42a8816116be 0x1fa43f9837712a6) (w 0x19bc2b885ad0f9a 0x1a8446e87310e0a 0x123424488d71756 0x11e45fc87ed0fe2)) (q (w 0x130c3f78bad174a 0x586359826307c6 0x161a131c9af09b9 0x18ac2f443e39772) (w 0x17740b044c389ba 0xc143494161975a 0x1ace5b28b8e8d27 0x2aca4a9c2df0a1d)))) (q (q (q (w 0xf3448149af804e 0x2e1618c8b8e96bf 0x2f425d2c1ad032d 0x1a4418a4bad85be) (w 0x105c5bd4315937a 0x2eee034828e96f7 0x131c5ab85650545 0x176c46e88b70da2)) (q (w 0x9418a4b578fe2 0x2f2e12785ce862b 0x2dc4a34bdf8b26 0xc7c35940b781e2) (w 0x2f9660f847297c7 0xfd41f9801105a9 0x2d7e1e98b5e97eb 0x5441d380a1169d))) (q (q (w 0x25dc18183190582 0x1fd60b687f5175a 0x1a2a608c35b08d9 0x7942f7468b8c52) (w 0x4ec2804c2783c2 0x8543a045218a42 0x31261828362987b 0x1c6634187190b3d)) (q (w 0x2b5a625c00d05a9 0x2ed42c54ad78672 0x2e061db8b80976b 0x11da626c5a10b0d) (w 0x175a627c3b901b6 0xc6c1b04c518b26 0x31561db840498a7 0x11c262bc08b0e51))))))) (q (q (q (q (q (q (w 0x164c2c54c59983e 0x3176108829298b7 0x1622628cc510b15 0x1b5c3fa4c5f83de) (w 0xb7c4a985150a2e 0x14e45b089ae8daf 0x2e6c49386fb141a 0x1fa43f984d716ea)) (q (w 0x1fd63fc855102c2 0x26741fc8c4b11b5 0x84078492792f2 0x26be0c380bf0a76) (w 0x26f431b8941124d 0x122426083810d0e 0xd7c2374927891a 0xc7c5f749418816))) (q (q (w 0x11fc3f7847917df 0x5843f587f116ae 0x154436b87f69897 0x312c3fc84e50fea) (w 0x123424481610fd6 0x1fc45ab847f0fde 0x2eb43fb46d78ff6 0x1b5c2068bef0fea)) (q (w 0x1fbc246848908f2 0x1fac3f88b5708fe 0x301236bc7fb02c2 0x2c8a5f7c903063e) (w 0xb543f383f31802 0x26f400089af0c6e 0x1fcc2648381124e 0x122423c87cd0fd2)))) (q (q (q (w 0x2d5c23f87ef091a 0x1b442a881610fe2 0x235c5d585f711ba 0x283a000cb750df6) (w 0x1fdc00084c11792 0x2fbc3fc87f50aa2 0x5843f586d70fda 0x1fbc246848908f2)) (q (w 0x1fec3f88b5708fe 0xb561d784708003 0x30a23e6c1f71515 0x1b441c28931082a) (w 0x1fcc3fa855111ba 0x1fb43a987f90fd2 0x334239831f0dae 0x5843f587ef08f2))) (q (q (w 0x1e4c3fd80010f62 0x11fc244848d0922 0x2fca000c7f116ae 0x1e4c00081618772) (w 0x1fc423f84910fde 0x1c8a000cb5708f2 0x19c5a746d780d6 0xc0c485475380de)) (q (w 0x188426447e78a1e 0x1fae16d8c328c43 0x13242de85670549 0x23744b188bd0cde) (w 0xfd23f9c8d712f2 0xe841f947f58742 0x1fe62ca89908fef 0x2412493c211051d))))) (q (q (q (q (w 0x100a000c0010bba 0x2ec411f490585b2 0x283e18286be935f 0x2c8e2ce859b1721) (w 0x242a5abc0bd08c1 0x4b42af4bc989be 0x86403b4c018b56 0x57c0d180a9078e)) (q (w 0xa8415180e101be 0x1de36e88b70c2a 0x2892054c3771005 0xe840fd8215042e) (w 0x26415988050c9a 0x11841958399077a 0x23bc35e828108c6 0xbbc206880b1002))) (q (q (w 0xccc1e3862c8433 0x38406f815f0346 0x184415082a30347 0x200405e82190cde) (w 0x866177880b0f9e 0x153c2a8854b1021 0x18460bd81be878f 0x14c0db834700a1)) (q (w 0x35c4c589a48c2b 0x30161dc84768c5b 0x145c28c850f101d 0x154429b856b09aa) (w 0xc1418f835f1022 0x1c442ed898b1582 0x205431689930e02 0x200c0ed83df0bba)))) (q (q (q (w 0x76c4d246158c2a 0x185440484a90c5b 0x2b0625a89a48c2b 0x1dd420b89650991) (w 0x77425a8377020a 0x18543aa80471006 0x30ce2c588129853 0x4244044c4b8b26)) (q (w 0x185630a87551852 0x2b02614c4911639 0x1143aa895f03ce 0x204230ac6150fca) (w 0xd7c23b4ac1832a 0x35c630c3b50816 0x18b4253880718c7 0x27c0db805300a2))) (q (q (w 0x2052632c615100a 0x77458e4c6784c2 0x295c08087950922 0x12f46328755008e) (w 0x129c316875498cb 0x103420283b5100e 0x319430a8805013e 0x264c36e84c68c5b)) (q (w 0x12040ee837718d3 0x11c08088030f2a 0xed440384a70c5a 0x27c632840d080a) (w 0x201a316c615100a 0xedc1da881316a2 0x134408184050f2a 0x31962ee8815013e)))))) (q (q (q (q (q (w 0x9845a88c4b1449 0x7746324c4b8eea 0x1854402862d1012 0x103416186ea8c5b) (w 0x1bae25584050816 0x239a635c1950525 0x239e316895f0956 0x239c636c47f098d)) (q (w 0xde437583b5100e 0x1d544af802b0956 0x18b43f2809f008a 0x2012473c615100a) (w 0x20240f3861518ca 0x1f94022875511ce 0x11fc63446158c5a 0xa0c0bd81cc8c5b))) (q (q (w 0x17e40ee88e78fca 0x18543ff81d3016a 0x319624884c692bf 0x31a62b284910bb1) (w 0x4043ca81091012 0x31944af873d0eaa 0x129c06a895f0dba 0x42440480d7100e)) (q (w 0x257e3aa81010f2a 0x103420b84051009 0x201c2538487163a 0x42440480d700de) (w 0x4043ca81050eea 0x257e4af875501ee 0x1f942a88ac1078d 0x129c06b8806878f)))) (q (q (q (w 0x76c2fc88e69583 0x131458e86dd03a6 0x86403b84c691cf 0x201c3ff848711ce) (w 0x35c06a87950232 0x185440587cf0192 0x12f44af8053016a 0x14945c840779582)) (q (w 0x41c62542198a46 0x1e54243806d00de 0x79c2ee88150192 0x201c03b880912be) (w 0x1654619407781ae 0x27c40248e78b26 0x239c2dd495f8952 0x201420d806b00d2))) (q (q (w 0xa9c33988bd01fa 0x1dd42ee881504c2 0x4243aa81e7020e 0x3f404f861500ee) (w 0x201a153c61500ee 0x11e423f88e7926a 0x3f403582a71012 0x239a560c61500ee)) (q (w 0x13143ca84790902 0x267c3aa86d10202 0x105c3a383f9070a 0x27c3ba88050952) (w 0x3f403e809100d6 0xb0c153880900ee 0x2042473c61506ca 0x201c18f8b1d957a))))) (q (q (q (q (w 0xfd416183a106ce 0x26c462888130e8e 0x1b443698805133e 0x1ac034809f1582) (w 0x1dc07e807d0992 0xda415388090c2a 0x105c402474791ce 0x239e048809f0eea)) (q (w 0x185403b80fd0e8e 0x3f23a3c2a71012 0x202430a807712be 0x1d1e3a3895f854e) (w 0x1d1c401895f16dd 0x3f4153880911ce 0x2b2a03bc61500ee 0x2fc2f647478bea))) (q (q (w 0x257e12e82a091cf 0x2b06150821b0bad 0x7560ea81d70bd1 0xa820ebc0c10bd5) (w 0xc6c4594c3384b6 0xa4411182929897 0x3196406813298a3 0xf4c1ea83cd1769)) (q (w 0xedc5a74bb591e6 0x112e228844b012a 0x112c5dac2bb1769 0xf541e685868897) (w 0x31c60ca829098df 0x3f2639c4df18dd 0x74263ac0d70122 0x1d1263bca9902aa)))) (q (q (q (w 0x15c45974c798042 0x2b4e1e98ad298f7 0x292e0e78a4b03a1 0xd9263ec14b0a21) (w 0xcdc1924c7f8096 0x151c19d83209903 0x276c1aa4c838a9a 0x113415b844e990b)) (q (w 0x113e28c88be889b 0x16f4475c8eb0a05 0x2d9a643c2610a32 0x2fea5b3cbd709be) (w 0x168c2c44c898422 0x52c0e54c8b840e 0x2ec25980f0991b 0x324616d82c0991f))) (q (q (w 0xb040bd83430a95 0xf54141890314f6 0x16442c588ef09c2 0x187c15088790cde) (w 0x1d4c03680b513fe 0x19c20582d9080a 0x207c4df8a79076a 0x1e0230fc93b01b6)) (q (w 0x324e12a89b3087e 0xed403384050c3e 0x187e54189bf1276 0x152c2eb817b14d5) (w 0x2a32535c4e10b26 0x2a6c09a813f1496 0x19c20582c306be 0x24ec2358a79137e)))))))) (q (q (q (q (q (q (q (w 0x9ec53d8a9109ae 0x10ec3e5825903ee 0x29e418c843d14fe 0x12b44ff89bf1276) (w 0x2a6c54787b49537 0x12b449d846b08d2 0x2a6c48d87c89537 0x11ac53d84f909c2)) (q (w 0x1f1254dc4ad1276 0x29e44df8a9b0ea6 0x1d4c4df4a9b895a 0x252c6084c9594f2) (w 0x19c23b4c118816 0xb041d38c11192f 0x27fc4df8a791276 0x100c4508ade9933))) (q (q (w 0x29e46088c9906b6 0x26fc4ff82c1074e 0x29e41c5838f1276 0xe3e033846e8717) (w 0x26fc2028c971275 0x23b425f894c95bf 0x1f2c28c84d71482 0xb043878ade897f)) (q (w 0x24ea387c9ff1276 0x27f4549494d88da 0x36c03687b50b22 0x138429880b51276) (w 0x2a4e4fa85310aa2 0x162c14185930b7d 0x5ec06d806d0f6a 0x2a445b2854b09c6)))) (q (q (q (w 0xd0c23b80b51526 0x22cc546894d08f2 0xe2c4bb893b0e1e 0x102a2dfc9bf14f2) (w 0x26fc2df82d9192e 0x298a2dfc93b14f2 0xa0c2c988ef0e62 0x152c271817b0b16)) (q (w 0x24ec1da85be8e1f 0x93c51345bf937e 0x16aa513ca410492 0x13940a8858b0252) (w 0x612531c50f0a26 0x16443e441858e3e 0x2b7e05089be9527 0x100c2058a9b1506))) (q (q (w 0x242453b4c11937e 0x146427f88a50e3e 0x10ec25f87c89933 0x19c03684050b22) (w 0x28aa25fc3b50aa2 0x2c944fe847108f2 0x138416083b5097e 0xb0c16f82d913ea)) (q (w 0xc143df89bf13fe 0x154453c893b0632 0x12fe2df8a7b1522 0x1a43e58a191525) (w 0x100c205840d0876 0x27fc27c84e1076a 0x24ec18c8305137e 0x16fc53d8a9114f2))))) (q (q (q (q (w 0xc0c5314a93897e 0x1f9c2728bb50896 0x102c21d8adf00d2 0xd9402483b5175a) (w 0x24ec53c89bf13fe 0x112c54989f48897 0x16fc53d8319097e 0xe2e49d8a790716)) (q (w 0x13842c887f90f91 0x100c21d87cb081a 0x96403489ff137e 0x29fc2058adf1506) (w 0x100c21d87cb087a 0x24ea225c9ff137e 0x13e4225438f871e 0xe3e450838e8897))) (q (q (w 0x112c18c84bf86c2 0x26fc4ff84030816 0x2af2225c93b14f2 0x11e4548838512b6) (w 0x25341c587510f7e 0x325c202438b881a 0x26fc49d838b0b7f 0x253619f83968717)) (q (w 0x27f44adc5511455 0x138454884790e6a 0xc64160830509f2 0x24ec1c589ff05b2) (w 0x298e53c89bf0896 0x2a6c3e48a271505 0x1e3c202873f0876 0x11c4068806700da)))) (q (q (q (w 0x13e427087bf14c6 0x27fc16c83190582 0x26fc225893b0716 0x7dc2be438b94f2) (w 0x289e51685688897 0x173a1f7c3ef0af5 0xed449d4a2d8b26 0xe2e1c58a63937e)) (q (w 0x240c59388a10805 0x310438785449527 0x10143da83d30582 0x1e3c03380db00da) (w 0x2d454982d9183e 0x29ec531890308ee 0x29e44df89ff0716 0xe2e27c87bf1276))) (q (q (w 0xc64272843b0fcd 0x1f1416f89ff14f6 0x26fc1d98a790716 0x9644d7470f9276) (w 0x2b7c2db8a830e56 0x1f2c5208a7f00fa 0x1c3c21d843d169e 0x145c09a8bd1081a)) (q (w 0x1f24272850f0a2a 0xe2c3e282df13fe 0x24ec18c8a7b137e 0x164c0c2470f94f2) (w 0x1a411f858b131a 0x9641818513026a 0x29fc1e98a830582 0x11c403e8adf0f96)))))) (q (q (q (q (q (w 0x2d3c608843b087a 0xc6438783b31132 0xb7c3df893b13fe 0x26fc53c838b0f8a) (w 0x22841da846e830b 0x25dc49d89ff17a2 0x325453c89bf05be 0x6161c587c5030a)) (q (w 0x145428b813511c1 0x1a42c5438b8a1e 0x9641c584e50e1f 0xf542188a7f10f6) (w 0x103403e8a930866 0xb7c3918adf1506 0x27fc49d8185095a 0xe2e53c89bf169e))) (q (q (w 0x9642dd8135131d 0x10ec181887b0a26 0x162c18c85930582 0x2a0c206807d1592) (w 0x29fc034875315be 0xb7c391838b012a 0x27fc49d8185095a 0x238653c89bf169e)) (q (w 0xb0418c838f12ed 0x2384272850f0606 0x2d3c3918a930716 0x29e44df89ff05be) (w 0x12fc205438b9276 0x27fc53c89bf0806 0x27d450c8878871f 0x10345498a910716)))) (q (q (q (w 0xc6421d887b060a 0x100c49d8a79071e 0x61425689ff137e 0xe3c0348590871f) (w 0x27fc549840b09c2 0xe2c49d8a79137e 0x1644535858a871f 0x11e406d806d103e)) (q (w 0x2b6c620846d016a 0xe2c0c284ad0632 0x2b2225fc93b14f2 0x24ec53d8b5f170e) (w 0xe3c16c84bf0582 0x23864ff89bf14f2 0x263e6378b8d0e7d 0x12fc16088e109c2))) (q (q (w 0xe3c16c838b13fe 0x101225fc9bf14f2 0x2386034806d15ca 0x2e454a8c771519) (w 0x27d44fe8a91103e 0xa4c5418185095a 0x2a3450281ce935f 0x2b342828135027e)) (q (w 0x14f438086fd116e 0xc141af89af02f6 0x19c56f84771506 0xf4c24f84050f42) (w 0x2a440c284ad0586 0xe2c4fa84bf13fa 0x24ec53c838f11c2 0x326443d49af937e))))) (q (q (q (q (w 0x1014206843b14c7 0x26bc23880670c3e 0xb0c49d89ff11c2 0x27f415d8185095a) (w 0xe3c1c589f5097e 0x2d7c2df48e1937e 0x26fc49d88e114f6 0x2d9448145bf94f2)) (q (w 0x229449748e18632 0x1b430f8abd0e62 0x11dc236847900ce 0x23844fe8a910586) (w 0xb642df82c10632 0x12b44ff89bf071e 0x29e449d84e3030a 0xed41c589f5097e))) (q (q (w 0x1c520c2c9bf1276 0x2b6c573438b8306 0x102c20282f9071f 0x27c1da80d7097f) (w 0x6dc025866d1476 0xa8a2dfc873030a 0x7440e9817b12aa 0x2d74539461f839e)) (q (w 0x19b60c285bf1476 0xa72470c2551515 0x24ee0d782238446 0xc144d7c5510a75) (w 0x5ec43b806b08ee 0x19bc1498c6b142e 0x95447082a103de 0x3f4048878100fa)))) (q (q (q (w 0x6142df881f01b2 0x26fc04e8076937f 0x207c2df80d901fa 0x27c0c249bf830a) (w 0x27d455480fc93eb 0x6142df89bf1266 0x265612a8994937f 0xa924fecbbb01f9)) (q (w 0xf3c6224997932e 0xbde17b847708e6 0x1761b2805d1429 0x11c41ec858b1491) (w 0x1f402e81cd02f6 0x2024033806b00d2 0x29d45258135013a 0x19b44df827b013e))) (q (q (w 0x66a02ec1850b7e 0x31dc0aa83cf824e 0x11e44ad49ff9496 0xc0428784d508e2) (w 0x21cc1b2805d0582 0xc64182806700d6 0x27c53a89ff10ee 0x19b44df827b013a)) (q (w 0x73202ec1850b7e 0x154429d817b140a 0x19644c686ff0cde 0x2c9443c81f70482) (w 0x17416d850d0582 0x21dc525813513fe 0x21cc1828a750632 0x274404809f00fa))))))) (q (q (q (q (q (w 0x19b44df827b00ce 0x1ac23b85bf030a 0x16fc0c28add00ce 0x13841db891a80bb) (w 0x174499818501fa 0x103453146598b7e 0x102c20285cb0586 0x135c036806f0492)) (q (w 0x2aac4ff865910f2 0x3f44df827b0ea6 0x1744998877030a 0xd9232cc5bf0cda) (w 0x28564c3891b9902 0x10ec524cc8710f5 0x2c43c081191896 0x102c20282c3081a))) (q (q (w 0x1bc5558c770492 0x21cc3a980c900da 0x3f402e89330cda 0x16fc0c281350cb2) (w 0xd94487840894c7 0x10c45248780921f 0x103416181350e1a 0x10fc45589128e1b)) (q (w 0x312c3b0811903ce 0x19641b4870d0582 0x1d4c55580c9026a 0x102c16c82c3080a) (w 0x61407e887300de 0x174499866d0b7e 0x6c02f81188e1b 0xd8c18d843d0052)))) (q (q (q (w 0x102c20282d90e1a 0x32403781c50322 0x24cc32c80fd14c6 0x21cc2df866d00ba) (w 0x3f405a861f030a 0x6e4df85bf030a 0x24ca014c5570ba9 0x6e00d805d13ea)) (q (w 0xb8a02ec2551465 0x17e205840505f2 0x22f42dc42e3876a 0x19661d985908b7f) (w 0x12ac4208b5d0309 0x19b651d801b0952 0x464529843f14b1 0x316425484ab1082))) (q (q (w 0x12ac4248a3b14aa 0xed4205840505f2 0x19b402280f901f6 0x12a42558841030a) (w 0x12fa336ca3b0036 0x27c574470d876a 0x19b41d9884915b6 0x12a425588411476)) (q (w 0x612336c1850036 0xa8a489ca3b01ae 0x29260f389bf8e8e 0x1c32336c9130cd9) (w 0x28c51d88491226 0x21040c2866d14ae 0x19b600d84a90956 0x3f2386c14f0495))))) (q (q (q (q (w 0x29560258a53813a 0x14f252bc1850cda 0xc142eb885d0aea 0x11dc23c817b032a) (w 0x285c4d88a8f0526 0x7dc33786711036 0x1f453288e10542 0x1ac0348a57100a)) (q (w 0x12c07e80910efa 0x12a442f81850cda 0x29945124a598036 0x162c238859308f2) (w 0x1a4035809114b2 0x3f400d84a9100a 0x295c0c2866d0096 0x614336804b16ba))) (q (q (w 0x1dfa52bc18501ae 0x172c0588ab5190e 0x2aac0368c770492 0x103420582c30ea6) (w 0x187c09a806f080a 0x12a442980d5103a 0x2d400d84a714ae 0x614336804b01fa)) (q (w 0xaec0968be694b3 0x5cc22882790232 0x9240a485cb0162 0x9645178a5e82e7) (w 0x16443bf8ab510da 0xc6c2a1843d0876 0x7140b9880713fe 0x2d430f8a5902f6)))) (q (q (q (w 0x2aac03680d5103a 0xb641ad80c90ea6 0x1bc202840d0816 0x19b402580fd10ce) (w 0x129c52b8853030a 0x321a0b9c01b0952 0x5cc4c3893d0586 0x3f40378405081a)) (q (w 0x214c0c2866d0096 0x6c253877f0952 0x146455a41c594ae 0xd04506843b0ad2) (w 0x297c2a286670a9e 0x2d4433886d09c6 0x11461b480d5103a 0x28be1ea85c10b55))) (q (q (w 0x55409484510b16 0x354025880713fe 0x1b44c382df15b2 0x71455a445180de) (w 0x114412485cb0162 0x187c52c813502f6 0x2d4036806f080a 0x12c07e80d5103a)) (w 0x5cc4c3893d10a6 0x129c52b84a9030a 0x58c66d0036 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(3,1805979736741068806),(13,123157047148639),(20,208914994782253),(24,11142049619144025038865),(46,30239120105494),(47,1035946125889749142),(59,12215115830),(60,73752592536779443454320793),(76,972895731106177177),(84,927841585306673206),(86,84629271881429188815798289),(88,123157047591007),(91,8296213658008971232580548327350286),(146,14905419600110310195234),(161,10846928735012546469894),(162,10847144907794660253702),(163,10847144912192706764806),(176,133605428519069),(178,127243279689435022388150280),(191,264949393987766175309473579014),(194,15033679967),(196,10994520702001000833034),(197,10994736874783114616842),(198,10994736881380184383498),(209,3166841946426044148032764345832170247262806042),(234,14315123789751940145186),(235,122407096840658888262115334),(236,1657391190573965353),(252,1378133375436881971),(253,1378164161762459699),(254,1378164162030895155),(268,299614436609913186796259672098),(271,15385107005820423782420),(273,103915862720668),(305,282282369181081207639739269186),(314,136351858475160),(315,252227420206276622),(322,423370803921633306),(323,10551960991959626235921),(339,123707273240630),(345,14794739153262386675778),(361,12027664488512367419398),(362,120960977641626),(363,12027736550504451858438),(369,1035948325248549014),(378,127243279833567804797796360),(379,8412701700842472399002),(393,12175256455500821782538),(394,2150183031385254387290908018622491),(395,12175328519691929477130),(453,481917598875918350),(454,1026944424327389391),(455,8412701705241055789210),(461,2028466291749516060052333485178886),(465,1522266157846528083),(466,1522279352254496851),(483,7453326878971850571822),(487,128655344099497),(494,51681006338074),(497,16376553698),(500,36574249222369282846285874),(503,1616856045618741330),(515,972895731106103367),(541,1121521666105204940),(542,1026940026482163865),(544,1121521666642092236),(546,104576031423285595509874717),(548,1121521666105114777),(549,13651113095330338922551),(550,1117015867454570648),(551,544992185666699312),(605,118478272524987259750563870),(607,8412701704141543784598),(609,282282369181081190045405478946),(620,194620672491619),(621,194621209362531),(622,194621209395299),(624,15705358563),(625,16242229475),(626,16242262243),(656,13208413748962376736809),(659,13282196222757367775272),(662,128108541313192),(663,136355079848104),(671,1657383493724545103),(676,8670987641972487217325),(687,15906472108),(700,108203104070562660382826534),(719,13724918087124272185396),(724,134706416484532),(725,136355885252788),(730,15200662105624205197360),(735,1896081971361939512),(749,3539038),(752,1751936541212622854),(753,1035945575932575886),(754,1769950939722104838),(755,1787965338231586822),(756,14315123789751604543522),(757,1823994135250550790),(758,1842008533760032774),(759,15089887040847405711394),(760,3375152),(761,3449143),(762,3023169),(763,3514655),(764,3547451),(765,15237798826087874519066),(769,3547409),(770,21475827737),(775,3318043),(776,1360181098931675150),(777,3514653),(778,100066229608502),(779,3383583),(781,2810143),(782,2744607),(784,36574286156395327020269648),(785,14499591230488700059682),(786,14647165183078376472610),(787,14794739135668052885538),(788,14499591248083033849922),(789,3187043),(790,436900847009005616),(791,3186983),(794,8560329705974532849870),(795,3187015),(796,3186987),(799,3350827),(800,2629935),(802,3481903),(804,3547439),(805,3186995),(808,3219787),(809,2547768),(810,1117021357562339383),(811,29319919527915763146113046),(812,1094498968963571890),(814,53332421509151),(816,1058466322848465038),(817,2580574),(821,121502545199184),(828,6979977264),(829,3219795),(830,175925551824921),(831,14647165200672710262850),(832,3285323),(833,14942313105852063088706),(834,1288077325875011610),(835,15052993570294320398402),(836,396364600662482975),(837,12064621030353373036610),(839,122408203798455938494070850),(840,3187019),(841,114363101438023),(843,1414180314733232157),(845,136355885252793),(847,10551974489564368805902),(848,3514703),(851,3187027),(852,7785513054),(855,1094500067938238664),(856,423388948615282714),(857,129207784661194),(858,1612355193965133894),(862,3383643),(863,12322888965331752706122),(866,3514715),(868,2028478672963555933725056765018140),(870,133605831172309),(871,3948026620722459328591),(874,20106703344301110340738612848971055138),(875,1040450275608486039),(876,74055081818198237516447800),(877,126457998663854),(879,128657021952174),(882,116010826260658),(884,66528238829593),(885,64987511112390551941013518),(886,2941275),(891,13318999609771288756258),(892,1860046026913366058),(893,3416427),(895,3481963),(897,7248412720),(901,11437373169657520209951),(902,1040432681274695830),(903,134156727763095),(905,26391433527310),(906,25841341964302),(907,3449203),(908,2434178864865468816033824912195636),(910,1382641371768242182),(912,3121529),(913,1040450275608510671),(914,299616551824215101230518034457),(916,1288079525166702614),(918,69521315265630145689002184),(919,10551947485560401289245),(921,3121246),(922,133605831188693),(927,133605831123122),(928,34458075451054643992690728),(929,614054529363309102598229131288),(930,32039412254177977467748358),(931,176478797561904),(932,34760417766588171598618703),(933,28412671679812289127727118),(937,127008023109787),(998,517946396499173398),(1011,9150625517433354133702),(1013,1121523315976560841),(1017,544988887534731320),(1018,103367400751576146292432918),(1019,103367400751576146292432966),(1020,66528171720760),(1100,1094495120471548102),(1101,11678122033),(1102,1504255607157899334),(1103,196819561537571),(1104,125359158403281),(1105,113813011112078),(1106,3383655),(1107,2629919),(1108,1445707159513022486),(1109,1117019166458323040),(1110,486447590205227050),(1111,247615514018881117783834509318),(1112,103366643826839),(1113,932357836364963985),(1114,3579064711052628934726),(1115,3547457),(1116,25568935984),(1117,19260702768),(1118,3449209),(1119,544992735422513200),(1120,66528238960696),(1121,36574286174413574424428624),(1122,21475295249),(1123,8264979067335235330075),(1124,1094503917638443206),(1125,3383599),(1126,423382350740144142),(1127,1585320401054597151),(1128,1693419988130259032),(1129,8486484160886587252763),(1130,2892063),(1131,3506270),(1132,51679127093270),(1133,51679127060494),(1134,3383390),(1135,544992735825428536),(1136,30239925411862),(1137,3579064711049407315990),(1138,7181418588),(1139,123615100291544634567647238),(1140,53332622901328),(1141,1697914241036107814),(1142,4464634540025912688710),(1143,3383611),(1144,711647912471961630),(1145,8634058125577939419334),(1146,2028448957264014187371642338213922),(1147,3481959),(1148,1914086473058533414),(1149,8486326530506415726742),(1150,544999333499224152),(1151,9150679560628882538706),(1152,1855549574715605048),(1153,1058466873409683663),(1154,972895731106570441),(1155,36574286156398625823326246),(1156,100617260548153),(1157,9150625517433353994438),(1158,1094495670428688586),(1159,564565645462396047514156581006),(1160,8412692695292820635790),(1161,123159128006751),(1162,544992186069549104),(1163,1026937277300465809),(1164,133603012305049),(1165,8634058125027915120782),(1166,3547423),(1167,1058448728514674830),(1168,3984965120673943207950),(1169,1094478076094898346),(1170,21475295279),(1171,133603280773274),(1172,544999333096513592),(1173,8670739917045080899614),(1174,101167352135703),(1175,108205613165563492789141574),(1176,1585320401457315857),(1177,123159933796447),(1178,120960977617055),(1179,10551960998558575091726),(1180,1040440377856114857),(1181,103915862761628),(1183,1013423728900579470),(1184,544759813907237043329574289551),(1185,968374535870169230),(1186,1396182408629731366),(1187,8296213658008971232580548327227402),(1188,208915330334773),(1189,8412710711340798976150),(1190,1008927826593251472),(1191,4464598511777978187824),(1192,4464594007628595003440),(1193,1044962122311327951),(1194,176475576025114),(1195,1445681871819423758),(1196,1044962122311065775),(1197,58830449508426),(1198,711655063055761438),(1199,21475827765),(1200,3121523),(1201,3514721),(1202,2891824),(1203,3481935),(1204,3121473),(1205,3121200),(1206,119861130018911),(1207,3416379),(1208,86322065391674),(1209,3984920108318981578781),(1210,8412728729038447321295),(1211,1040449725382910154),(1212,3440734),(1213,8043496567099238236206),(1214,119861129502799),(1215,123159664386127),(1216,8264857495984155508782),(1217,2028456387322359838346025126608906),(1218,1008923975952883758),(1220,117661569892447),(1221,981902378725531702),(1222,3383607),(1223,1094498968695120082),(1224,66528238829624),(1225,3547184),(1226,247725470517501974),(1227,252231818924048406),(1228,172635338530842),(1229,1292563332980850710),(1230,3449175),(1231,3383639),(1232,3022896),(1233,2629726),(1234,770096),(1235,2941022),(1236,1117010367546572857),(1237,1040432131183337622),(1238,9150593984536427307062),(1239,199018785882154),(1240,3416445),(1241,1117015865104793657),(1242,233653469315120),(1243,1121496924475826326),(1244,932341891634380959),(1245,963869287847886934),(1246,14315123807345938333762),(1247,7181303856),(1248,133606032556210),(1249,16309330098),(1250,53332622934096),(1251,1008923976758190138),(1252,120411020517526),(1253,1062978718233223343),(1254,932341340804694166),(1255,2176963526167842045974),(1256,2176963526167573512214),(1257,1094504467595583658),(1258,26391433494542),(1259,6308692016),(1260,3383631),(1261,2892111),(1262,3416411),(1263,1094503917571162290),(1264,968388282987126926),(1265,963865988372881454),(1266,7674777888649368551568),(1267,125908443971679),(1268,1040432130981970062),(1269,1117012564959494239),(1270,1612355193964904486),(1271,1117005967889727583),(1272,1117010365936238687),(1273,3468240113826888073230),(1274,123159731953759),(1275,8633787858466026315806),(1276,8929278060856559296542),(1277,8634085096041432768608),(1278,846779544954421390),(1280,8265123215508995563547),(1281,16309330130),(1282,2621617),(1283,8486340030308973068315),(1284,102816686727318),(1285,102816686727321),(1286,3481969),(1287,12323339328593695793231),(1288,1008926173768187997),(1289,129206173802669),(1290,70730204160225930347012238),(1291,3383659),(1292,4464630038625644118090),(1293,120410080493651),(1294,3383667),(1295,3039553),(1296,103366643867802),(1297,3121208),(1298,7785381944),(1299,203966655561808),(1300,3121515),(1301,486447590205521994),(1302,1121523865061097589),(1303,16443449524),(1304,102816753819802),(1305,30790016876566),(1306,128655545450667),(1307,8633927509641927180442),(1308,1053945129088696474),(1309,123159933730911),(1310,247613398103517356855681695750),(1311,247607957051759260403119505414),(1312,1116979576859156510),(1313,3416435),(1314,828762947891413043),(1315,1666398390298755122),(1316,7181303825),(1317,1053944579131490446),(1318,1008927826727501980),(1319,136349642858551),(1320,1526756559844098054),(1321,100615985512590),(1322,932345739924988058),(1323,123160000585823),(1325,990912328639144095),(1326,5829855740959857762334),(1328,208915330392156),(1331,93697617778381612376317990),(1332,13208332681418425950255),(1334,554663029776032504079926943799),(1335,31435871654542306642804758),(1336,36574249222369283047620663),(1337,123159665295455),(1338,1058469072097337439),(1339,1693419987257720888),(1342,1058448728581857422),(1344,1360165705768886314),(1346,13651108582383788974135),(1347,134156727500883),(1348,120410953302203),(1349,30790016974870),(1351,120960977617083),(1355,103915594293390),(1356,96218677321870),(1358,1414193508872806426),(1359,3984978645767281827866),(1360,13355960682153647882282),(1361,238048227246122),(1362,986391134678106271),(1363,1008926175781445690),(1364,1008893738108051514),(1365,1035951074228093023),(1366,1053965472737607775),(1367,8707921672962785788108),(1368,247615211861235712817831149634),(1369,2028463814962558657141726528421898),(1371,1058466323049865370),(1372,7416487435123968778406),(1373,13872496536164938219545),(1374,25502244956),(1375,127558852591655),(1376,208928684867637),(1377,68917073721256414755258518),(1378,1013428127551529110),(1379,1117027410178801816),(1380,1094495120404332698),(1381,202317320814640),(1382,3449191),(1383,123709488251030),(1384,1040449725315760270),(1385,8412728729038447386824),(1386,145657470096019569166547312004427082432546),(1387,1026942225639629000),(1388,936862535503962271),(1389,120410617782426),(1392,99517681959056),(1393,1026944424662982860),(1397,1116994424494465176),(1398,133603012305055),(1399,1026944424931451080),(1400,13872496542762007986201),(1401,7969961829225159319755),(1402,1914089222441615402),(1403,123709756686490),(1404,8560329705972183711912),(1405,1035928531555958934),(1406,16616688732438838669006218255830958086),(1407,1117012568180719711),(1408,981897980679020598),(1409,981897978665754648),(1410,1094477526070509718),(1411,119861130412127),(1412,1094477526070542490),(1413,1053959974374162527),(1414,963883579619401744),(1415,12175256455500821782571),(1416,981902378993967162),(1417,1035947775424774239),(1418,981902378188660782),(1419,981902376712265752),(1420,896368328807712184897381187660),(1421,119311374598343),(1422,1711496513475805238),(1423,3023201),(1424,1094495120471548054),(1425,299616854609126362047215632418),(1426,1094498968963555482),(1427,1058466322915647686),(1428,19441987909594579362542394847122489378),(1429,1288077324264357913),(1430,1094498968359362743),(1431,133056142303399),(1432,101167352160406),(1433,2842911),(1434,53332622934104),(1435,133605092802710),(1436,27985346652),(1437,53332421525578),(1438,3121511),(1439,1099011915513651410),(1440,8634067138824709456076),(1441,199018786078794),(1442,770104),(1443,940939013525358918276846411805),(1444,134702725243050),(1445,10551960980964509982742),(1446,68916704768358342830153928),(1447,1040449725517127830),(1448,544998782937727005),(1449,936862535235395729),(1450,202318260568105),(1451,104575551798932480008347677),(1452,1099011914909311159),(1453,21475794997),(1454,120410952949902),(1455,1058466323519676623),(1456,1657384043413250121),(1457,8486475169637500305608),(1459,1094503917571113162),(1460,423381797762678801),(1461,1657384043480358991),(1462,1585320401457315919),(1463,53332622901327),(1464,423388396711567382),(1465,1058470171944542412),(1466,3407966),(1467,53332622901277),(1468,118761685827607),(1469,103366736668787293322403865),(1470,63778922938460),(1471,101167351095319),(1472,133605160050871),(1473,3547192),(1474,120960977592525),(1476,990912329042026706),(1477,6510305368),(1478,118761685926067),(1479,14765744330),(1480,269901154809080565501125787682),(1481,202317321011280),(1482,10551960996359283400718),(1483,1950108670390321181),(1484,59380607991888),(1485,3473502),(1486,252563344724350999822212349958),(1487,134156727763099),(1488,118761684885527),(1489,57179973812272),(1490,130304611565739),(1491,12765570287405264789533),(1492,118211594076231),(1493,3514711),(1494,127008090284239),(1495,127558852821031),(1496,3547447),(1497,51681006272538),(1499,1058469622188753101),(1500,134156727894227),(1501,103366643630231),(1502,1711434386572664924),(1503,8560329705974331457736),(1504,73450803871294694345785512),(1505,1585320401457348687),(1506,118211594469465),(1507,8486466158589753508040),(1508,74962366992199753001402566),(1509,1121530463204868153),(1510,1657384043010449456),(1511,1094473127420068011),(1512,14497276102),(1513,1121523315976626377),(1514,74962366992199753001500882),(1515,1094504467595583690),(1516,972895730301067417),(1517,12322848430735546228806),(1518,8296332500252484433236495423520791),(1519,1121523865060548665),(1520,1121529911972421813),(1521,129207784661199),(1522,8412701696994047139994),(1524,916177787583101432530488442964),(1525,1022640630961644136171813126228),(1526,118761685434439),(1527,129207382008015),(1528,6775141880085588885621298107613254),(1529,120960977617053),(1530,6937391252185562137352696987500616),(1531,1630361895557636173),(1532,1094495670428696791),(1533,133605831172274),(1534,127008761258150),(1535,136355885252797),(1536,1117027413668823244),(1537,27649310768),(1538,133605361270938),(1539,129207717552333),(1540,101167351947414),(1541,12349530267),(1542,21475827753),(1543,13872496542763484381233),(1545,21475295273),(1546,940931148387020655640126701602),(1547,202317119479885),(1548,127008090284233),(1549,1094477526137757862),(1550,12617998506),(1551,1026942225773822109),(1552,2150183021712667094620374800023562),(1553,120960977658010),(1554,3724368744495445259213762556098501381221564482),(1555,1842027226665984034),(1556,436900846807416861),(1557,208913383956529),(1558,3724368744993905757634012702802140000304775199),(1559,2028384577127457100133599765872650),(1560,522480785271013458),(1561,21475270681),(1562,102816619479190),(1563,134706416484541),(1564,227056332587082),(1565,75264229494205337832972438),(1566,34458075464566542386429992),(1567,8966176069101918019757),(1569,282281160255261593010564563010),(1571,1094478076094898330),(1572,114363101986891),(1573,1058459725644292241),(1574,1121529913046376658),(1575,133605361270971),(1576,102816485294234),(1577,1058460275534569670),(1578,133605160050838),(1579,10551947485560669921311),(1581,133604757094517),(1582,133603213525146),(1583,134156727894067),(1584,8080642292014457733263),(1585,8080642292014793277583),(1586,819754099772031030),(1587,1116992766971658265),(1588,1711421190150955037),(1589,1058448728716075162),(1590,1585320401457340496),(1592,1058449279075868826),(1593,1094503917571219669),(1594,120407194804366),(1595,1035927981598785678),(1596,32039412254177977467789318),(1597,124807925784691),(1598,1044962122311000233),(1599,936862535235526815),(1601,1058470171877425322),(1602,13023824698389683585038),(1604,133605831172283),(1605,1121529913046163637),(1606,1040428282691272873),(1607,1288079523287638030),(1608,8523422699330979070151),(1609,67707852753721205614649399),(1611,120410617757847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460170,get4 s2460170 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460170 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c20b9c255132d 0x295c2548853013e 0x6e0c2801b094e 0x143c28a816d02a1) (w 0x54664988088163 0x151202ec08500b9 0x14520e2c54d174a 0xb0c282445185be)) (q (w 0xd9c17b83628c3f 0x19b616e82c085ef 0x1fc249ec2df0161 0x175a4c3c01b03ba) (w 0x13542c98505167a 0x8ea4cbc5910b16 0x17cc3c080df014e 0x19a4332843f0c26))) (q (q (w 0x165434b89d110f6 0x265c43c8a6d03ee 0xb0c20280b5090e 0x218c0c280f70816) (w 0x202400d87f1027e 0x6c57d8aab0f42 0x23d2053c18501ee 0xccc0d382f102c6)) (q (w 0x175c2ec821d0796 0x37c07084cb0476 0x258c2f987310a06 0x199447788f70c26) (w 0x7dc14086670cd2 0x2d4248899710da 0x4fc41887d710ca 0x201c00d84a70fde)))) (q (q (q (w 0x103405384a70f3e 0x2bec20584050586 0x324036806f1556 0x6c06b87531552) (w 0x15ea053c18501ee 0x153c2a540df89ae 0xb4a0d3c30501c3 0x46210ec2a90d16)) (q (w 0x290c2bf40dd81ba 0x1d84253875e85a7 0x1fc425387ee8667 0x132e0fb823a8797) (w 0x29c0c289f501f9 0x13cc4a9887e814f 0x77433e466589e2 0x202425388068cd3))) (q (q (w 0xf2e00d83ca8cfb 0xb7c568890f169d 0xf341fe89108d17 0x190632081bc8d2f) (w 0x1fc643c84a710d9 0x23d615784e9147d 0x21ca487c2df0a25 0x10224cbc8490956)) (q (w 0x3f2181c30305f6 0x27c05381851226 0x11e455e40a7830a 0x61407d82e29227) (w 0x157a4e8ca3b014e 0x10345f649f58366 0x101416e838e93ff 0x171c2ef438f8816))))) (q (q (q (q (w 0xed41c74a578a26 0x28ec4cb89d114b3 0x61405380fb01f2 0x27460bd8712932f) (w 0x318a51dc3b709c9 0x614053899701f6 0x298e0ed83ca94bf 0xf2c015813f13a9)) (q (w 0x265c023833314c6 0x299652f8185014e 0x138c205835f0389 0x2bec105820f00e2) (w 0x6c5558a650c2a 0x297c0c2899701f6 0x295c5d64a6b814e 0x295e4cb8a6b05be))) (q (q (w 0xb7c5a78a3b0a29 0x82c1c58aa69477 0x2aac532861515f6 0xccc52b8aad1476) (w 0xac00d8a5f0796 0x29c4cb804701f6 0x76c151438b830a 0x11c53183328c2b)) (q (w 0x28ee4cb8185014e 0x2a9c4e8c9d10525 0x2c426a858103ee 0xb7c07c801b0462) (w 0xedc3f880710732 0x61407d8997169e 0x28ec0e086431486 0xac1e5838b026a)))) (q (q (q (w 0x93c13b4643814e 0x1c4321867d0492 0xe2c09a802b169e 0x11c19983cb01f6) (w 0x190e0c280a7132e 0x141426b81c51559 0x138c1058aab026a 0xd7c161820f0fe2)) (q (w 0x55c57d80710816 0x3ec1c5801b0c86 0x55e0538997030a 0x1bbc3248a630381) (w 0xac1e5833302ae 0x265c1c58135008e 0x265c6308185014e 0x61405380f901f6))) (q (q (w 0x29c00d8984814f 0x29d4070856c82af 0x19d40bd885d141a 0x29c30a87151492) (w 0xe14254815703be 0x35c03580fc81c3 0xe2e03482928667 0x934127813504ed)) (q (w 0x9de23b80710492 0x153c1e5c3690ad9 0x217453a854b06c6 0x19d40bd8183141a) (w 0x29c53982a30e26 0xbda30ac15703ba 0x2164321ca7314ea 0x29c499818501b2)))))) (q (q (q (q (q (w 0x232c30882928cfb 0x19a44ca866f03de 0x274402471583ba 0x36407e807d0e2a) (w 0x4143be86151036 0x614070875d008e 0x55c053893314e6 0x28d45dd40e18952)) (q (w 0x3f41c580d901fa 0x12a433e801b01b2 0x24cc0c280e10056 0xe145654615814e) (w 0x61406b89328cfb 0x190c4994715814e 0x154c47a4643814e 0x2c09b801d03e2))) (q (q (w 0xa0c13f853b0a7a 0x232c4778a17037a 0x294c40282a30cde 0x24cc53982f7060a) (w 0x190c42e81830faa 0x2164070802b0e2a 0x12a40ee8615138e 0x386053818502ae)) (q (w 0x104062805301b9 0x1c04b85ff0c1a 0xda462440418bca 0x61406b82f680a7) (w 0x21cc053893314e6 0x17fe0bd8a8081bb 0x21dc53a854b01ba 0x55c053854f0aa2)))) (q (q (q (w 0x1c6206ec0e1130e 0x48c12981370996 0xbc434186f50a4e 0x15b42b583c9065e) (w 0x13e406e85d90baa 0x232c438883302ae 0x19c44d8866f131a 0x261c1518675141a)) (q (w 0x35c32140dd81c2 0x7040c1802b10ee 0x29c4998185037a 0x19bc465887302ae) (w 0x48e07089870546 0x48c09f80dd10e9 0x177c2d680e102ae 0x3f206ec0e11012))) (q (q (w 0x7400580b50082 0x6fc0de82830056 0x24cc229897f01d6 0x1f644198157014e) (w 0x23bc465818501ba 0x3844c382a30cde 0x11c13b87608083 0xd8c01580f901f6)) (q (w 0x152c2a7856d06d2 0x5ec0c1887714ea 0xa8c33a8a0d0082 0x55c053893314e6) (w 0x61406e80e1130e 0x37603482468083 0x1c842ea40fb8496 0xac32181988247))))) (q (q (q (q (w 0xa4c0bd81ab0e26 0x55c00d820b051e 0x364070898710e6 0x24cc02089c7030a) (w 0x135c4ad4277814e 0x21dc27280b110ea 0xc1418f835f08f2 0x1c443c847708e2)) (q (w 0x271c06c801b0422 0x29cc13b89330082 0x274407080a7030a 0x3844c381570056) (w 0x1044e3818501b2 0x28da0abc0a71266 0x190c00d806901b2 0x55c07e80e110e6))) (q (q (w 0x61402089c701b2 0x3f45dd80a71266 0x1044e380d902ae 0x6e0538933030a) (w 0x9fa020c06b0b15 0x2140b940a783e2 0x41c3af8b1703b6 0x12bc4b6801b0212)) (q (w 0x1554340831281c3 0x14e429e86ab005a 0xfdc0bf83a50e26 0x137c16184d510d6) (w 0x145c43685130a22 0x16f43fc859d0b36 0x20c4432841b0b76 0x19bc50b899f095e)))) (q (q (q (w 0x76c1528673117a 0x55c2ee886e82af 0x214257897d0036 0x41c3af8b1704aa) (w 0x4f409b8b130212 0x6c0708135027e 0x2752070c4af12da 0xac023875f03b6)) (q (w 0x274124806d01fa 0x3ec09a896d160e 0x38625780e1100e 0x21b209ec09d12d9) (w 0x177400d41578b2a 0x934107815682e7 0x5fe13a813d10de 0x3542f4817d1621))) (q (q (w 0xbc10980fd0bc2 0x6f413c802b005a 0x149409a81690382 0x4f42de85bb02fe) (w 0x5cc43782750836 0x19bc33988cb117a 0x1d7c58b81db054a 0x3841278109020e)) (q (w 0x1f5c432896d0036 0x1752016c4af1062 0x316c436402f8aa2 0x21bc20d87f91322) (w 0x386257801b0bba 0x1a44c5806b04aa 0x6c0838b17027a 0x17ec337413d92da))))))) (q (q (q (q (q (q (w 0x95402e82a1026a 0x17406a8b1080bb 0x2d400d8107162e 0x12bc4bd813d01fa) (w 0x25b40168b1512fa 0x5ce06a80fc80bb 0x1b4037890901c1 0x4f407e805d100e)) (q (w 0x25ec00d8107162e 0x25f4257896d005a 0x98420d844e805b 0x38626b857c80bb) (w 0x4f62a3833b0a99 0xd5a0bec1dd1241 0xddc3ad417f859a 0x9d61bd856e830b))) (q (q (w 0x132213bc03f11b5 0xd5213cc377190a 0x27d414843f786ee 0x176a227c13d0a8e) (w 0x17ac31e45559546 0x63c60e45fb8312 0x18563e181328c1b 0x190e24388b91579)) (q (w 0x1a6a091c1230b71 0x5ca340c5890e7e 0x2ff417046f58122 0x1fc626f85108e2b) (w 0x162a45cc2270519 0x5a40e548f580de 0x2a5c148490982de 0x88445c4921831e)))) (q (q (q (w 0x24ce06a881e9173 0x17c028c14f00a1 0x25f637184da92b7 0xc341a9497f8bde) (w 0x261e1db805e930b 0x262e23b8adb0645 0x15fa4cac3ab0581 0x12443cf457f943a)) (q (w 0x1654427499788fe 0x27d62ca8892938f 0x203a51ac5950ed1 0xc1c1cd4a3789ae) (w 0x6546414307861e 0xe6e0ca854c861f 0x284251dc593150d 0x23d44934a11932e))) (q (q (w 0x29262a887c691eb 0x294e093819b1211 0x77452bc5190ad5 0x12c418688cc94bf) (w 0x12f400d8b34919b 0x2dd437d853894c7 0x29ae186846294cb 0x13fa536c0d308e1)) (q (w 0x15445cc43ef87de 0x29d60c1853894e7 0x23fa53cc47f0f79 0x29ee26f8c730f86) (w 0x84430a814b0389 0x137c2c385910b46 0x1ec40ee871294ff 0xd041b1814b0056))))) (q (q (q (q (w 0xc6c2958bd70a22 0x16842d182c10c2a 0x137c5dc84df0f86 0x1aba1a0c17b05b6) (w 0xd040d68bd70636 0x1aba1a0c2db0f86 0x137c3e18341027a 0x14ac288434185b6)) (q (w 0x1c4e53f86150d5f 0xb0418d8bd70aba 0xd042c385a10b46 0xd0616d84df0f86) (w 0x118420884190629 0x267c35e83f308be 0x1e3c24385d30e62 0x1bc3de896d01d2))) (q (q (w 0x1eec3e087b70772 0x164c2d5822d0732 0xd1447f806507c6 0xc6c5eb854f0686) (w 0x14c43e182bb0652 0xc563e5834709be 0x6d40d980e90f1d 0x6d62a7855f12e6)) (q (w 0x49c0c8852f15f1 0x14440b881ce868b 0xd1430a81970296 0x1b43da81b513a6) (w 0xc141af8211041e 0xf6c3de896d16ce 0xec42c389030b4a 0xc5416087350e7e)))) (q (q (q (w 0x1f0c16f82db0682 0x16e20dac2c309be 0x29ec38f80b314ba 0x6d43dc84b111ba) (w 0x1f2c26f85870b26 0xc541c787bc862b 0x145c0ba817705c2 0x65c0a5851117fa)) (q (w 0x6d426f87c30c2a 0x2be417d834482ef 0x1ecc0bb81270322 0x83c036806300d2) (w 0x84426f80710412 0xad41dc8aae82ef 0x5dc2c883b705c2 0x5de0da84df0a82))) (q (q (w 0x23fc17dc3b90641 0x4f40da87c3056e 0xb8218ac4df02ee 0xeb40368069071e) (w 0xc54160873f036a 0x137c3e18177027a 0x137c0bb813d0642 0xaec5b34177836a)) (q (w 0xd063408248862b 0x1f0c1db831511fd 0x6d4170817709be 0xc5620d872482ef) (w 0x106c39282490f65 0x1ac03280b30ede 0x23fc34d839900e2 0x1eec4c483e30b26)))))) (q (q (q (q (q (w 0xadc17c82dd05fa 0x137c3e187cb02ee 0xbec5b34177836a 0xedc17081b5056a) (w 0x6b438942fb836a 0xd160bb84df17ae 0x14ac288814b179d 0xf6e0bb84df0c2a)) (q (w 0x22743c78b970d45 0x1b403187bf01d2 0x7bc3dc82c30bba 0xf6c0d581930f6a) (w 0xc7419c833d0f7a 0xb0409e8345060a 0x168c2d081b50f86 0x3a626f859102ee))) (q (q (w 0x23742a787310ba9 0x49c5e081910a8e 0x157c2a3433989be 0xb744c4833907b6) (w 0x164407482b50a52 0x137c2c985a305f6 0x137c1f18177036a 0x14bc15a8b6681d3)) (q (w 0x6d62d183e282ef 0x6b42a0861502ee 0x232426f851502da 0x924058417781d2) (w 0x169447f806b05f7 0xf8c11282290f86 0xce626f80e9036a 0x2f423f895d0f1d)))) (q (q (q (w 0x16e219ec46508be 0xcf436088bd04ae 0x1eec4b683150ede 0x24ac1dc83b70f7a) (w 0x9243d98339036e 0x8a447f839900d6 0x1f2c2c985a5044a 0x137c3e181b507c6)) (q (w 0xc1407488c90a2e 0xbea0bbc17717ae 0xf442c285ab0b8a 0x5b40bb86150322) (w 0x3a428a806b1192 0x137c038858909be 0xbee10780b0836b 0x64417d81b50b21))) (q (q (w 0x14540b681770c2a 0x5de07488c909be 0x6d615b85a11791 0x6d447f85290581) (w 0x23243e180710b0e 0x137c0bb813d01d2 0xb042948c00836b 0x4f40da85890e7e)) (q (w 0x3a446481770a8e 0xd8a074c7c309be 0x1241b14177863e 0x4b414d41b58722) (w 0x23e45cd42998532 0x106c3bb429b89ae 0x105c42042fb9056 0x1bc20243398ef6))))) (q (q (q (q (w 0xd164b085d4867b 0xf6e43b84170f11 0x1f222a0c4e10b21 0x5b40e7455d81d2) (w 0xc94451416d82e2 0x2745044585856a 0x1716102828e8b4b 0x1b0623c84711421)) (q (w 0x18bc3148003028d 0x57429386f10de6 0xfc401400389d6 0x57621a8ad2828f) (w 0x30da016c3df0059 0x12bc3fa43d987b2 0x1bce2598ba68de3 0x1112143c4b9050d))) (q (q (w 0x12cc49b44458962 0x1c9625b8b948e27 0x23fa39ac4ad11ad 0x13bc38c47f59406) (w 0x1d2625887488e33 0x1cb22fdc11d0bf5 0x13b45c8472d856a 0x18b6253862c9193)) (q (w 0x2c8a10cc4eb0431 0x13ac36a48f989da 0x23fe25b89468dab 0x30b2495c4ab16d9) (w 0x12a45bd49378972 0x12be25787f68953 0x2f0a1fbc4ab07ed 0x84447a47f78956)))) (q (q (q (w 0x9e6255827891eb 0x2852367c4b10d9d 0x79c32149478096 0x179c30080428c87) (w 0x1cfc2d5858892bb 0x25ce033833c92c3 0x11c24cfc31f0369 0x135c2804a0988f2)) (q (w 0x29760098142942b 0x29ee3a783790f35 0x29fe36989b11579 0x2a0604e820f0499) (w 0x251c541c58505c9 0x14445fe852e928f 0x2a360248364950f 0x50a548c1970a8d))) (q (q (w 0x1bdc29341438c62 0x1d841bd88448a4f 0x151c09e855e8def 0x223c28c88969527) (w 0x223428c8894952b 0x2a8e44581329537 0x302238ac7150a29 0x2744e68aa7813a)) (q (w 0x218c37888549553 0x165442f4aab90f2 0x2ad6186853c955b 0x9222c6c5930b19) (w 0x8343404ad18136 0x2b4e1d0857a8d03 0x2b764458595110d 0x13c40994adf8266)))))))) (q (q (q (q (q (q (q (w 0x7fe0ff813295cb 0x213a1e8c3d10b51 0x21ba573c76906f6 0x21b2574c7ad090e) (w 0x2052588c7ab090e 0x14642dc4b138b2a 0x2c5e0ca8c1c962b 0x161a591c06f0b21)) (q (w 0x29fc3fb4b3d8766 0x2d96069847294ff 0xa4c0ff82970521 0x2db6033829296cf) (w 0x1dba5bdcc270d0d 0x290c2be4b878136 0x2a4c0d885469723 0x2e560ef87508363))) (q (q (w 0x9225cbc30508ed 0x53c1234b998142 0x28261cc8a08974b 0x924125814d03fd) (w 0x1cce3998a6083ff 0x28ee2308a3b0bad 0x1f1a5d3c2cd0f71 0x16da074c7c901d2)) (q (w 0x2ed646482190832 0x283435a834d0ad1 0x17543988739114a 0x1c3239cc5950a32) (w 0x7dc11e4bb98146 0xd161a2857c9777 0x22e645c890915c9 0x7fa1a2c1f70689)))) (q (q (q (w 0x534288817501ba 0x2f06267801a83ff 0x4ca5e1c1e70cf1 0x21240994bc99106) (w 0x212c09f8802979f 0x2f9e05c879e97af 0x2fb6422830d10c5 0x1df25f3c0c317cd)) (q (w 0x29ba600c08b0102 0x30c3c74a6f827e 0x12cc3dc4c09817a 0x20c40d4c118962) (w 0x2012616c7770f6a 0x310660087750106 0x4ca622c8730265 0xc1429d4c5990fe))) (q (q (w 0x205409f889098b7 0x12fe1d984be98c7 0x8fa3a5c4b90e95 0x22c4cd4c6f8116) (w 0xa4c2a18b2c9337 0x31ce06d8c4f0772 0x1a0634085c316b1 0x1a6a640c5c30b15)) (q (w 0x5ec0de4c8387aa 0x321e0ee82a2990b 0x1752649c2550541 0x1b8c2c985ef0ab6) (w 0x325626a84dd0b12 0x9fc14080230315 0x83c02082489933 0x10603480409937))))) (q (q (q (q (w 0x13bc0ad821b0249 0x327e01f80f2993b 0x29d2555cbab1555 0x95c4eb4a758aa2) (w 0x3286106858a93af 0x2baa5c6c0711719 0x4d4543412d825a 0x5ec0cb81bd024e)) (q (w 0x2bae00d88dc832f 0x153c299854510b9 0x2dca299c30509aa 0xda41bb88410e5a) (w 0x16542ce84c28e5b 0x328e24486828987 0x166c177855904c5 0x16e42b7856b0b2a))) (q (q (w 0x19cc33a88bd141a 0xbbc4644263853e 0x175c2ea856f0786 0x19c433a89b1141a) (w 0x97c2d9825d0546 0x1f5442b882f04c6 0x156c2614ca590c2 0x22f450688d10ad6)) (q (w 0xa8c28c86730cea 0x215c65288bf04be 0x329643085190faa 0x1df2653c01b1349) (w 0x93c4d482611416 0x98e13188be9953 0x1f5442b84c31181 0x2f8c4c448bf90c2)))) (q (q (q (w 0x4442ef4cab92da 0x1d7445f82610efa 0x14640f081e503ce 0x307245fcca510c2) (w 0x6542a38a930366 0x164c5ac8aac994b 0x32be0358b2c995b 0xf8a4d0c9a10ad5)) (q (w 0x14640918cb18b26 0x4244c44cb38aa2 0x7340bd853a996b 0x6d40248a17060a) (w 0x15a44c48705196f 0x1df265cc55114e6 0x32cc65dc2610222 0x14644d081e70eba))) (q (q (w 0x32ce2ef855110c2 0x22fc26b885f09aa 0xd8c0bd8c5a917f 0x1c6a62dc049039a) (w 0x6c2ed4cbd984e 0x32fe45b88bf0bba 0xa8a660c01b1345 0x30ac4e24cc3997e)) (q (w 0x331646e87311857 0xbac2aa81f51191 0x14cc2a3889d02f6 0x13543ea882f0a9e) (w 0x6c5cd896710aa 0x3092299c8bf0bba 0x14cc2b48b6109f6 0x20bc42f8be31082)))))) (q (q (q (q (q (w 0x2e6c4b38a0d10ae 0x2174429872d0036 0x13e445f85dd10aa 0x85464c453389aa) (w 0x1374371863f184e 0x1cb447485330ae2 0x11fc246848910a6 0x215c2ed85f9198a)) (q (w 0x78400d84f90faa 0xa84652881b03ca 0x1fb42ee8855197e 0x217445f8cc303ba) (w 0x11fc2ec453389aa 0x1774653472d8aa2 0x122410d8718997f 0x2af42ea82a1091a))) (q (q (w 0x12243434cc38aa2 0x2d846614cc7891a 0x237433787050e62 0x32f42cf4cc38aa2) (w 0x135c6614cbd8436 0x6c2d6882f0a66 0x14ce45f85dd10aa 0x2a4a45fc25f0b71)) (q (w 0x9fc0ce8cc382f6 0x3743864cc99932 0x26a4665c14f01bb 0x216c14f8ccd849e) (w 0x932667c5dd0a66 0x32ac402814f013a 0x14cc42d84d503ee 0x149445f4cd183de)))) (q (q (q (w 0x25842c98213192a 0x2374668885f0b12 0x26c445e8cc903de 0x19bc338867311de) (w 0x1f5442b81b7199e 0x1b8c31f885d09aa 0x1774430853309b2 0x65c2a348bf9036)) (q (w 0xcbc34141978bba 0x15ac2b6859b0a46 0x65c2a785d50bb2 0x19d446589b1141a) (w 0xa8c0cbc66f0ce2 0x215c41788bf0fda 0x1b8442e885b09aa 0x1774430853309b2))) (q (q (w 0x7fc4d485b8917f 0x4d42888a870a2e 0x151c0bd8193037a 0x14cc42d84d510b2) (w 0x19bc46585dd10c2 0x17524b0c673117a 0x32943f689610a9e 0x26c426a885d117e)) (q (w 0x145c13149618ce2 0x7bc11d81350a22 0x32b42c488051352 0x215c4178593155a) (w 0x1774430853310b6 0x26344b084d5117e 0x32a443042638cde 0x22fc131829f0bba))))) (q (q (q (q (w 0x22fe2468ca284c7 0x2522131c263194d 0x309c261825d181e 0x177443081e103ca) (w 0x1b8c3ea88571982 0x26c4131853309b2 0x130e33988bd0ce2 0x258665281dd0fd9)) (q (w 0xa8410a86631931 0x6c0ee81e1184e 0x18fc3ea88570bba 0x1fb466682a08cc7) (w 0x98c261866310b6 0x325629984d90dc6 0x218464a895f03a9 0x1b8c3ea88570cc6))) (q (q (w 0x98c29984d90c56 0x258440d44c38986 0x98c42e84d50986 0x130e2ee8aea84c7) (w 0xcbc1e485951885 0x2af42ea856b05e2 0x25f24b0c5511596 0x25242ea8c270b2a)) (q (w 0x20bc2a8896112fb 0x26c429987d510ae 0x218433a8a0d0ce2 0x2586131866f0986) (w 0xa8a4bec55112f9 0xbcc4744c4392c2 0x309c663838114e6 0x2af42ea82a10436)))) (q (q (q (w 0x130c00d88550e62 0x1f5442b882f0bba 0xf3c0e54c958aa2 0x309c37143cf950e) (w 0x132c4a284db03e2 0x4d40a788051352 0x25f439e8bb1079e 0x7743f68c9510c2)) (q (w 0x1f5442b8c4303a6 0x14c4299885b09aa 0x7c640d896104c6 0xa8a1e7c9a90541) (w 0x49c0ff497d992a 0x1fb41e7814f150e 0x135442c8c4303ba 0x7c44be853310b6))) (q (q (w 0x17120f8c26312c2 0x3c0a241ff819e 0x3e4a2823d0c5e 0x5b6288816d150d) (w 0x1444543817501f5 0xf3e0138c2e84c7 0x53c543817501b9 0x27465540dd92b2)) (q (w 0x14040f78135049a 0x23bc45288dd04fe 0x5d62a3817b03e2 0x37442d85190be2) (w 0x329440d8cbf10c2 0x14cc2a789a08a67 0x218406e885b0a32 0x11b44294533997e))))))) (q (q (q (q (q (q (w 0xe6422e830508f2 0x26c406f8b43177a 0x1c1c3548a17143a 0x15ac42f8aad0e0a) (w 0x14cc42e85511966 0x37442d851903e2 0x2ab222eccbf10c2 0x29a299c59307c6)) (q (w 0xf0c464854702f6 0x16ec29185250a9e 0x14cc2dc85d50bae 0x19cc47789b1117a) (w 0x206c14f866f0ce2 0x20143ea882f194a 0x2aca2e2ccbf10c2 0xcb42cd83490a46))) (q (q (w 0x2b2c2b5802708ae 0x2d0c29c8abd0baa 0x285c46e89b1141a 0xa7c33786710cea) (w 0xf3c29c43498aa2 0x21721e7c5511686 0x215c41785c50692 0x26a465f886103e2)) (q (w 0x23e222bc45d197e 0x4e42dc85bd05d6 0x98c42d85190d6a 0x20bc14f8673117a) (w 0x4d443081f10faa 0x117412780fa88bb 0x151c0bd81bd026a 0x117645288cb0a9e)))) (q (q (q (w 0x9ec4a481970249 0x28340ec86711362 0x307440d41978cea 0x2a4c0ce81b3032e) (w 0x4d40de817b0a8e 0x283452f885b04c6 0x1f5442b882f0cea 0x117415188610fda)) (q (w 0x65e65f87ed1196 0x17c20ecc5b10ba9 0x115c65f85df032e 0x4d46428a92832f) (w 0x98e57c8511024e 0x16f42b782ef11f1 0x216c13185170b72 0x5ec0de813f026e))) (q (q (w 0x1f54417854f0a8e 0x19cc45e88050fda 0x98a09bc675141a 0x297c2b5885b0a2e) (w 0x1fb433a8a0d026e 0x26a460188cb053e 0x21740cb8cbf10c2 0x25ac2ea413788ae)) (q (w 0x29d440d8cad0aa2 0x32fc43081f1142e 0x15440ec8348832f 0x65c38287310ad6) (w 0x215c4178cbf10c2 0x154422b87ed03e2 0x19bc4be4197826e 0x26a41a441bd8986))))) (q (q (q (q (w 0x215c41781bd10c2 0x4de0cb813703e2 0x14020cbc3ad0581 0x76642d8519027e) (w 0x30d4131c06718d5 0xefc10c44578416 0x298422ec5d50b72 0x19c433989b1117a)) (q (w 0x7d4123824f053e 0x2ab42bd857d03de 0x20bc26f814f10be 0x25b22d8c1f10faa) (w 0xd344208c7f164e 0x19e42e2c2c306d2 0x16c442d85190d6a 0x287445281f111ba))) (q (q (w 0x115a2d8c4c310c2 0x4d422b4707829e 0x1c1c42d85190a02 0x130c43088a503e2) (w 0x1fb442e85b11036 0x217c556844a88af 0x1d7402481768897 0xda41bb83851082)) (q (w 0x22f422e85d68b63 0xa7c33886731362 0x2ab42bd857d03e6 0x7c43ea882f10be) (w 0x1ad42e28ba288bb 0x117426f885b0a32 0x287445281f111ba 0x26a457585dd10c2)))) (q (q (q (w 0x201409b8aeb0bba 0x217409b87ed08ae 0x21041b982b288af 0x86448186ab0ade) (w 0x11541df88530746 0x17542eb855908f2 0x19c433a89b1141a 0xe643ea8857105e)) (q (w 0x15f40fa82a30567 0x7c442f8aad0af6 0x6c2ee8861143a 0xf0c2eb445d91ba) (w 0xd3447c821d0b6e 0x297c2b7855905d2 0x19d44d888bd141a 0x215c41786710ce6))) (q (q (w 0x177443085190faa 0x4e4151834d8036 0x146435a85010026 0x7c422e84df10b6) (w 0x6c2ee8861114a 0xefc558445d91ba 0x1564530845588aa 0x26c42b7856d0a46)) (q (w 0x1aae33a8a0d0ce2 0xbbc12e825f1191 0x16dc2dc856b077a 0x174c19784548e0f) (w 0x1aac38385230ac2 0x19d44d888bd141a 0x1df222ac6710ce6 0x93c13082490126)))))) (q (q (q (q (q (w 0xa7c00d85dd10c2 0x15ec2be81ef08aa 0x215c417885f155a 0x177443081f10faa) (w 0x93c14f44558036 0x4d409c8c1b069a 0x146435a85010026 0x206c22a84df10b6)) (q (w 0x6c2ee886108ba 0x287445281f111ba 0x7cc159829e8273 0x217c556857b0afa) (w 0x6c2ee886103e2 0xacc26f81d88567 0x6c2ee88611352 0x287445281f111ba))) (q (q (w 0x115c09b8139100a 0x20bc1a4413990ba 0x130c43081f110ae 0x29d4505881a83b3) (w 0x9843be8ccb0fda 0x21840ec824f1352 0x138450b81f10986 0x4de09b81390a62)) (q (w 0x17c209cc3b9151d 0x65c42f4137826e 0x21045f48c4b1206 0xbac2b48bf10ba2) (w 0x16c417388e905e6 0x214c34386990d5a 0x11fc24684890cc6 0x259c45b8a4308f2)))) (q (q (q (w 0x176c5ba8cc5141a 0x216442b882f1736 0x6c0f3875d03e2 0x7743f685dd10aa) (w 0x33120cbc85d026e 0xa4c0388a8f08f2 0xddc32e885301b6 0x12402288410f76)) (q (w 0x65c40d8195039a 0x74c2ee801b10aa 0x79c3ae81dd0fda 0x24020cbc85d026e) (w 0x112c1a28a1d0ac6 0x217c0f888051352 0x1c7a0ecc861155a 0x48c2dc854f02ea))) (q (q (w 0x14640baccbb10c2 0x2ab40ec80dd10b6 0x79c3ae81dd0fda 0xace2ef8861026e) (w 0x16242f481ef001d 0x17cc2dc85930b3a 0x19cc150400f917a 0x13e43ea8857001e)) (q (w 0x288c2ea4345900a 0xd142b185330693 0x7940f080dd1352 0x218409b81dd0fda) (w 0x14021a2c81b0566 0x23dc1a6c6b514ba 0x18ec3178c990cce 0x162431285e903de))))) (q (q (q (q (w 0x112e28c85930b3a 0x5d21a6c5190699 0x1f5442b82310896 0x7740f281e103e2) (w 0x177c09b81e70eba 0x218428c885d0566 0x32c44604175832e 0x216c28c81751352)) (q (w 0x218442e82b3068a 0x214a0bac81b032e 0x11e41418b8f0186 0x26242ed87330bf2) (w 0x150c02480450f76 0x72c0e7885f02f6 0x1bba159c14f09be 0x17a4317834d1706))) (q (q (w 0x7740f2819710c2 0x1f540f8813703c2 0x1674460434590ae 0x65c4308519068a) (w 0x8c4159885b1976 0x1d740ee87ed03a6 0x218442e813703ce 0x5d440d81970bbe)) (q (w 0x1a1c19785688567 0xbac61388f9182a 0x16e42de859d0b36 0x22dc4d888bd0d6a) (w 0x2dd44bc8a0d11ee 0x14640f28b9b0bb6 0xbac47c8568868b 0x283435a8a770b8a)))) (q (q (q (w 0x19cc33a88a5117a 0x7c43ea882f0cde 0x1144c4434d8a32 0x7941a682a08897) (w 0x216c1a281dd0fda 0x5d442e81d909be 0x218440d82b31352 0x1f540f88137032e)) (q (w 0x1464460882f10ae 0x26a40ec84df10b6 0x4dc40d81750566 0x5d60cb886110ba) (w 0x26c445e8c0f0ba9 0x26a45568b7512f2 0x7743f6814f09be 0x269c28042b390c2))) (q (q (w 0x2624159885b0a32 0x73409a8049008a 0x5d465281950396 0x7743f681d303e2) (w 0x217409b81e70eba 0xb820bac19710c2 0x73c5fe85150092 0x6f60de8174832f)) (q (w 0x1ce43988cb71081 0x217c55686a90baa 0x7c42a885df1966 0x1d740ee87ed03a6) (w 0x6f4430813703ce 0x37442d82b382ea 0x6f409b81dd0fda 0x148c1968b28868b))))))))) (q (q (q (q (q (q (q (q (w 0x2d0c2ec89490baa 0x25e437f89b1001e 0x3e2a88b9b16ea 0x22b21a6c0490895) (w 0x3c1a681cd02f6 0x215c417855103b2 0x7840e981f10faa 0x1d740ee87ed03ca)) (q (w 0x2014430813703ce 0x5d40de83451352 0x25241e7400f8566 0x2e6c5ba86ff1362) (w 0x16542ea41d98aa2 0x189c4a2864d03fa 0x285c1098bb10e62 0x63c29c89bb0e02))) (q (q (w 0x7641a681cd02f6 0x7c43ea88570aa2 0x21840ba81e503c2 0x206c0de8345100a) (w 0x65c0a58135001e 0x1fb40e981e70eba 0x1c7a0cbc13703ba 0x7342dc817b0df2)) (q (w 0x764659834d155a 0x7c43ea88570aa2 0x1fb40f281e103a6 0x4dc0f3875d03ba) (w 0x3c1a289a902ea 0x21840cb885b0a32 0xdcc65c400f837a 0x1a1c42080450a46)))) (q (q (q (w 0x309c1e481b5039a 0x1754182832d02f6 0x2d0c29c89490bb2 0x2e6c5ba86ff1362) (w 0x7c43ea8857105e 0x1d740ee87ed03a6 0x1544430813703ce 0x65e0de85df02ea)) (q (w 0x73c286893f1969 0x74c2ef8197069a 0x79c3ae81dd0fda 0x3c27081bd026e) (w 0x14e2007c1750a62 0x1a3416b41378dfe 0x108c46441758bda 0x2fc2f04197883a))) (q (q (w 0x7660a586ae837b 0x2e43ce41f189be 0xd162a88a648567 0x2d121a6ca290ba9) (w 0xbac27f43cf895a 0x262418f896c883b 0x112e05a89cc8847 0x28ea22ac1e704e9)) (q (w 0x73a22bc9b113ba 0x4d40e4445d8056 0x273a261c02b0393 0x7340e7817b026a) (w 0x15861c28c6c8a67 0x17822d8c0870bc1 0x195a2e2c0bf007a 0x189625680c308fe))))) (q (q (q (q (w 0x2d5a313c37d16f5 0x7dc1ee462f8902 0x228c4a683628cc7 0x1a360ee89a48ccf) (w 0x175a355c4dd0a01 0xdc2f546af88fe 0x31043dd403b8076 0x11fc06184568df3)) (q (w 0x10aa383c0c31332 0x9fa39cc6290d76 0x30f413f475d8306 0xb1c1b883528fab) (w 0x1fb634c8687062e 0x326242cc07d0e51 0x18fc61388a383ea 0x240626b8580915b))) (q (q (w 0x14f24a6c9a31249 0x258626b8b750df6 0x3ea4b5c20f17f5 0x16543d5497d8292) (w 0x268612b87949333 0x7f24d1c3a1148d 0x11fc43741fd8e3a 0xa4c0d5829c8e3b)) (q (w 0x182c06349a7851e 0xab41fd40c78bce 0x73c000460b8552 0x74c01581350376) (w 0x7f608f81fc9353 0x31a4e7c2510bd1 0xa4a505c039007a 0x88e0ca82910446)))) (q (q (q (w 0x1bca0c2c3850309 0x14ac2894a238742 0x28ee08587609453 0x63c52ec1e90399) (w 0x51e0a387b294c3 0x29965278c670ee9 0x1dba063c7d7018d 0x29d61ef8c41010a)) (q (w 0x2a1e0f58149039d 0x236436283e508c1 0x1d521f2cb3511ae 0x2d12558c76b04ae) (w 0x7745e64ab384ae 0x2ca623f875e95d7 0x122e247848b0d0d 0x123e3d98ab30f95))) (q (q (w 0x201a1f2c0c307c9 0x323a429c8530116 0xcac2314ab38bee 0x11f45ba89c513ba) (w 0x2d5e06187fe966b 0x1c62047c607011d 0x7744eb460785e2 0x2fee1668504979b)) (q (w 0x1eb2607c5511099 0x95c42849a19342 0x95c5514c159006 0x11fc4354c4398ca) (w 0x2abe26f8aae98cb 0x28f223ac39908e9 0x6a40994c67873a 0x209458a882a8353)))))) (q (q (q (q (q (w 0xace159881a98db 0x20aa642c8670265 0x1d8c0994427884e 0x109e2138776992b) (w 0x1e1a651c4910f35 0x303c2ec4ca7882e 0x32ae18f81c49953 0x1022656c50d0815)) (q (w 0xfc13c4cb18fce 0xb7c3328cb084f3 0x19943f386d69963 0x32c236bc4f905be) (w 0x13cc2874cb189f2 0x32d628c88de9967 0x2cc265bc2df1221 0x154452b4b318126))) (q (q (w 0x27d62a889f49973 0x1d3a53dc49114f5 0xf6c42e4cbb870a 0x1ddc20b881a87b7) (w 0x1db420b879c997f 0x327608d8c9c9983 0x29d20ffc29503fd 0x12d40bf4a758462)) (q (w 0x2616258898482ff 0x22c2317c4a70c5d 0x84463948b180d2 0x1586253856098e7) (w 0x30ba293c4eb0a4d 0x20c40634c2f823a 0x12b62568656818f 0x9da32bc11f15f9)))) (q (q (q (w 0x12dc05b42778972 0x129e2538706816f 0x1fb2383c4b114d5 0xde40bf44ab8956) (w 0x1d7c240874e8fdb 0x6b60d6813294d7 0x1f1257ec55110ed 0xb344344ba7974e)) (q (w 0x5fa662c3f90de2 0x182c4174cc986f6 0x2a4e0d98a928c17 0x333640d8415103d) (w 0x8721c1c3830d05 0x16da10ec5010026 0x22f402b85b90156 0x9d438887090c06))) (q (q (w 0x146462c405786f6 0x2de2055cadf0b72 0x116c29d42758586 0xdfe1bf83828c07) (w 0x32c21c1c8c90ba9 0x2e414046d78dae 0x2de6243884295bf 0x26ec55184151889)) (q (w 0x32c6666882a988b 0x2e62666c075043d 0x63c0994ccf8416 0x334e1078b9899a3) (w 0x2c1266ac0a11391 0x2bea47dc20d11f6 0x232266bc20b0142 0x93266cc7df1076))))) (q (q (q (q (w 0x12f42ef4cdb80e2 0x337e022811899bb 0x11c2670c3770f71 0x190415146db8db6) (w 0x338e0508c348c83 0x4d412784d5120d 0x93412485910b26 0x30aa483c5190b16)) (q (w 0x237439889a508fe 0x339618f85e29857 0x339e08f81210b01 0x1b92480c3a11201) (w 0x67c3a046e580e2 0x2c8e0368b2299d3 0x1ee2675c47908d9 0x11ba676c7c70e0e))) (q (q (w 0x28425f4cef8632 0x23bc0f7875c99e3 0xa8c09a866f049a 0x21723aec1830c82) (w 0x210a679c7c7096e 0x304660887bd0972 0xfba67ac31f05ed 0x24e21f0c3e107ce)) (q (w 0x12e442443e7841a 0x5bc66843ef8f86 0x6a49cc1cf03a2 0x12e43bd4cf789a2) (w 0xb40074cf98ede 0x21a425987c499f7 0x1f0c259886699fb 0x21a4258884a8f87)))) (q (q (q (w 0x3406258875e99ff 0x55e4e384b102ad 0x3012681c4e112d5 0x3016681831f00ce) (w 0x241a682c20f15f5 0x12dc3e2820f0772 0x12c2ee800f13e2 0x6c6818ce51a0a)) (q (w 0x35c57b4907980a 0x2624602c01b0772 0x2b8c5c04907920e 0x6c4b584e1176e) (w 0x241e48383b31406 0x1ec63f784b30f61 0x1fbe3bf84b30edd 0x340e48380a119f5))) (q (q (w 0x135416188ed13d5 0x102c20684370b26 0xedc5c0858b0b22 0xd82682c01b041e) (w 0xea45614d0787fa 0x33f2684c389071a 0x241c67d8d031a0a 0x3416217869a9a07)) (q (w 0x2252269c4d30035 0x162a3aec82b0eba 0xedc5c08aed1a0a 0x6c2ee801b041e) (w 0x241e681890719f6 0x340e3e28a190f91 0x342e42d84b70f89 0x1c7c1f68a1d01bd))))))) (q (q (q (q (q (q (w 0x29041f088d111da 0x12dc28c87c913f2 0x6c2ee800f13e2 0x2f8c6798d0b120e) (w 0x26244b6890709c6 0x2b144ca8ac287db 0xb0c1cc8bc4932b 0x22f435a80df0b6e)) (q (w 0x1cc439b88a5143a 0x11b239bc51909ae 0x28644454ac395e6 0x265443f88871106) (w 0x2e3a562c3050632 0x103421b8ac5099a 0x2841da8cd500be 0x13361f689070036))) (q (q (w 0x286468184b310d9 0x135c3b44ac599fa 0x285c3d886b518b6 0x74c0ee81e7114a) (w 0x29dc4a882c30e3e 0x1fbc182826106c2 0x33f42068439158a 0x254600d85511822)) (q (w 0x16e40e98c5b1469 0x1bec38f88c5054a 0x1bbc37388a5116e 0xb0c09a824f0a06) (w 0x2f441268afb0492 0x241c2a88951171a 0x1f0c05089950712 0x146400d8c1107da)))) (q (q (q (w 0x12cc3e346e799fa 0x133437386ef90d6 0x1b9c2ee89ea8dcf 0x17a266c01b099a) (w 0x2841da8bb716e6 0xfb448384e30036 0x12cc3af46e7899a 0x71c66d8ace92a3)) (q (w 0x27ac28c817d0f62 0x5ec015854f0bba 0xc6c09e83630a8a 0x1f0c05089950712) (w 0x13343738cfd1822 0xfb448384e30036 0x222c39b85d2827b 0x5f62a8888715ba))) (q (q (w 0x21321f6c4b9109d 0x1f22266c7c70972 0x12cc3e443ed87da 0x1a4c47645d390da) (w 0x220c56e84d71432 0x15444614693910e 0x1b9e28c888315ba 0x37e2a88a2701bd)) (q (w 0x230e0ef89511729 0x2e3a4a8c0d705a9 0x1743bd433b8676 0x289e25a877a9433) (w 0x2184562c4b510a1 0x2e5605182e295e7 0x4f406b8a550db5 0x286442846db9782))))) (q (q (q (q (w 0x15a50cc4b51096 0x21043be8519155a 0x79c50c885b10c2 0x41c084802b161a) (w 0x6c04e80d701fa 0x2e5436d813d120e 0x6c2ee813d0db6 0x2bea36dccfb00af)) (q (w 0x28c52a84d1171a 0x1df40378ace8efb 0x1ff23bec0a30036 0x1df436d475d8eba) (w 0x23ac2dc46db827a 0x10240ab85190586 0x6c2ee84d115fe 0x9341278135160e))) (q (q (w 0x28c02f80710dca 0x15c36d8b0719fe 0x1ba202bc907027a 0x213c428877b0b2a) (w 0x6c083800f096a 0x106c562413d9312 0x3c513813d001e 0x4f600d8989020e)) (q (w 0x206a171c0a105c5 0xace25b82b3153e 0x60c520834d0a75 0xace15987b50f92) (w 0xd3649281dd12ad 0x93454f814f13c5 0x1ed405a806700da 0xc1402b8a8f08e2)))) (q (q (q (w 0x25b45c7842319e6 0x279408782b28db7 0x37416d89e30dbe 0xee41d784e50582) (w 0xc6467985510db6 0x12dc5c783050846 0x25b400d85dd001e 0xace02b898913ce)) (q (w 0x278c09a81dd0381 0x1cf406e8bfd0c92 0x177451585d909aa 0x33cc182802b0aa2) (w 0xb6c593836106ca 0x11e424d84990582 0x279c4b6801b0566 0x1f9a159c0571312))) (q (q (w 0x2aec3b946db9966 0x19cc46588bd0382 0x4d415285170cde 0x934127850f0eba) (w 0xac1af86df09ca 0xc7c1dc80710dca 0x3f408381091136 0x35c52a8b8f126a)) (q (w 0x6c2ee800f013a 0x33ec5e080570566 0x1a5426d8b188dbf 0x12541bf867f0dc2) (w 0x26c45068ca91596 0x19d4291859b142e 0x253c4c8866f0ce2 0x106c0f388c50ff2)))))) (q (q (q (q (q (w 0x1dec3cd8b0d04c2 0x6c08381030212 0x20b44238b0708a6 0x125625a8c0f1616) (w 0x1fe442784df12d5 0x12543bd82610836 0x15c27c801b020e 0x12d442884b5160e)) (q (w 0xacc00d85dd001e 0x28459b42b38dbe 0x314c48584e50a47 0x2eb421b843515c6) (w 0x13e400d866505be 0x2a3a36fc2b300ae 0x12e43da46e9876a 0x134466a473d9032))) (q (q (w 0x1d7a3aec01b0566 0x1d6a3b9c4b106f6 0x144126477d9a02 0x28c0378b8d1286) (w 0x6c08484d1080a 0x1d7460880a300ae 0x1e7a028c2b30dbe 0x14202bc79b0962)) (q (w 0x12dc3da405189a6 0x12e440142b39036 0x262225cc0510f66 0xd2236fc73d0dd2) (w 0x27bc12b873d8b2a 0x154425c801b0bba 0x15fa3aec3ed099a 0x16ec5db871f0732)))) (q (q (q (w 0x15fe00d840d15c6 0x101450e8399148d 0x1f34150807d0cde 0x95c2ca81f70afe) (w 0x1f9e50f857a8aff 0x27bc3ae857f0dbd 0xfbc4c4801b0bba 0x26221f6c4b907da)) (q (w 0xc6457143ef9712 0x1ecc12b8a708aff 0x21fa36fc051096e 0x1a4c44546e78dce) (w 0x6c206857f10fe 0x11b23aec4e50dae 0x17743ae881b9a0e 0x240a3aec3ed0036))) (q (q (w 0xfb43ae8b2707fa 0x1d741da8b888ebb 0x1ecc25b88048ebb 0x1b7c3e4480580a2) (w 0xace00782b3096e 0x104433982190b7d 0x7cc1a489910542 0x1ebc3e48a4107d2)) (q (w 0x27c425b82570f6e 0x1d7440285dd001e 0x1b5c37343e98036 0x2b8c278888b16e6) (w 0x12de00d840d086e 0x220c43f851901bd 0xe34443888b15ba 0xe3206fc399074e))))) (q (q (q (q (w 0x240c5b983a709e2 0x37c56145bf8712 0x16fc27285dd0dae 0xfa41c48369096e) (w 0x2a3a06fc01b07da 0xfa44f3838d075e 0xacc1f680df0036 0x2e8a06fc0df13e2)) (q (w 0x177406f42b383ce 0x12cc40340df8036 0x17521f4c0510f66 0x1b5c2a88cfd0e6e) (w 0x27ac2ca8c1112da 0x139406f86ef0ba6 0x12de18d8ae287db 0x16fe00d8977175a))) (q (q (w 0x1ed236fc1d30395 0x2302373c81d0966 0x33f428c873784ae 0x1f0c608896d0b7e) (w 0x174c4f5859507d2 0x6a2dfc0df07da 0x1d763e1896d15c6 0x1d744b68bad1821)) (q (w 0x95c1f448c181be 0x4d426586e69197 0xd742a38195039e 0x74c46187b10a8a) (w 0x28342b4856f0a9e 0x16e439587271762 0x146427183e91196 0xe441c488c119fa)))) (q (q (q (w 0x174c2ca83ed06d2 0x304400d85bf13d6 0x12cc3a840df81be 0x177406f435d8ebe) (w 0x164c5cf40df8036 0x103437e88bd0b76 0x6c21c8cf904b2 0x11b41828b430972)) (q (w 0x2e2406f83b308e2 0x2d0415d87f509aa 0x37c1d984cd13de 0xfb42bf8b8887db) (w 0xecc2368a030036 0xee43fa43ed81be 0x2d0c26a84b38d9a 0xc14150866f142e))) (q (q (w 0x27c412b80df171e 0xfb61f68cf3100a 0xfb225cca750df1 0xfba1f6c01b0bba) (w 0x280c4818bb715c6 0xfb406f801b0766 0xfbc2118b8e87df 0x1f45a743ed87da)) (q (w 0x144c09a823f076e 0x2ec445e85bd0a2e 0x2d0c16f87010dfa 0xb7c36d830509aa) (w 0x1fd21f7c40d12ee 0x9641f784e1076e 0x304421c842f0fde 0x27ac37780df07d2)))))))) (q (q (q (q (q (q (w 0xfb44b6801b0bba 0xedc5c6859087df 0x30441f78bad09c2 0xfbe1f680df12da) (w 0x8f42dc81ef0b19 0x1c245d888bd1196 0x27ac28c85690e22 0x33f427085dd0aa2)) (q (w 0x2b8c1d4807d0e46 0xda41c4838d1a12 0x304400d86ef07de 0xfb44b683e90f86) (w 0x13543fa423d81be 0x29dc38f88a50d6a 0x96467e82c307fa 0x12dc3f7897706c2))) (q (q (w 0xfa42068439085e 0x177411e89eb01be 0x6c4b68c110f86 0x1b642c843ef87da) (w 0x232c20280690082 0xfbc5d68cfd0a32 0x25b42ee89eb01be 0x30441b082c30036)) (q (w 0x25b406f83b707da 0x31dc3d843fd87da 0xb0c1af854314de 0x2e3403e84030b22) (w 0xff418d8995076e 0x232c5d68cfd0a32 0x6c2ee89eb07de 0x25b41f487c300a2)))) (q (q (q (w 0xfb4608823d01be 0x177446589ea847b 0xd721f4c3ed0036 0x304400d823d0722) (w 0x14641f482b307da 0x1c8c67e85dd13d6 0xe241c6875d0752 0x30443e1823d06d2)) (q (w 0x6c06f83ed12da 0x1ff463189d481bf 0x1c845de423d80a2 0x221c44588830156) (w 0xace098812b025e 0x37e00d84cf01bd 0x26421aec7f9111d 0x1dcc5bc438d82ae))) (q (q (w 0x33621f4c56d0bb2 0x79c4da43ed8aa2 0x271c51a867506f6 0x21aa1f7c9910542) (w 0xff660785510962 0x6c211c10714c9 0xfba25bc0df00a2 0x37c084899113ea)) (q (w 0x2fa444943ef8036 0x18ac353855109b2 0x16bc28c89bd0692 0x2b9c2b444cd89d6) (w 0x13662dc89f50b2a 0x15442ac883b0999 0x283426c85af0692 0x19cc33a8a1d117a))))) (q (q (q (q (w 0x114c1ef82a10cde 0x4241f784210852 0x1cf21a4c01b01be 0xfbe3c4878b0aa2) (w 0x6c06f81070692 0x23141bd87468693 0x3dc23844cd83ce 0xd241d98b2101ef)) (q (w 0xd2667b84b701be 0x2cf426ccadd1449 0x126416084f109ee 0x6c1a484790936) (w 0x13343b54349896e 0x12dc06f801b0212 0xd261a48851112a 0xed406f80f70809))) (q (q (w 0xb02266ccf701ef 0x2f545b144d989b2 0x126426c83b31406 0x6c26684790936) (w 0xd2667b84b70692 0x21b446481f31999 0x121c29288310fae 0x175c2dc84210852)) (q (w 0x19c44d88157071a 0x95c1508673117a 0x317a0abc0511602 0x16ac10f838d89be) (w 0x1464109807519fe 0x20c43eb85b90432 0x2bfc24384930ba2 0x4d43f88cfe80eb)))) (q (q (q (w 0x137429781650a42 0x23243708159002a 0x16f45e1842906fe 0x95c41687d30432) (w 0x22f40f380511602 0x15c41fe855109da 0x56657f859d0b36 0x115441887d70431)) (q (w 0x166c2ce81590962 0x2abc67f415995fe 0x16e403a85190576 0xff40ab81590bae) (w 0x22f450683e90a9e 0x19cc33a88a51362 0xa840f3866f0ce2 0x42402b8b030efa))) (q (q (w 0x37c00d8103020e 0x2bfc0288b0104ae 0x79c02e40758692 0x12543bd8b0d00bb) (w 0x37c00d81070212 0x1d40abc00f096a 0x28642c9838c82b3 0x106c0f3899111c2)) (q (w 0x4243bd8b0d010a 0x12d406f801b020e 0x866007807704ae 0x1d406f805102b2) (w 0x1dea0acc07515e6 0x271c08389910836 0x3c03b84b504ae 0x6c03a8af302b2)))))) (q (q (q (q (q (w 0x1d9203ac0df00a2 0x299415041598c86 0x37c028801b020e 0x224c321886c843f) (w 0xd264cc8595146a 0x5643d3437f944a 0x27c62a415990d2 0x13441fec0df071b)) (q (w 0x121c1bf44218036 0x15441a4812286ff 0x21aa091c1590a32 0x48e09187a906fe) (w 0x22543d686430ed5 0x2eb4210812310de 0x41c08484d1149e 0x37c03b80750206))) (q (q (w 0x2652091c01b00a2 0x2b6418d8159813e 0x1fea1a4c0df0036 0x35444d89d10e7a) (w 0xac023854f171a 0xc6c1b18545038a 0x7165d684e301be 0x56606f81590035)) (q (w 0x226c52781c50479 0xd8c0158047020e 0x1dc1a481590636 0x37c5d683fd00a2) (w 0x226c5a841598036 0x1e94433888b110e 0x40c0ac89cd0212 0xff404f840500de)))) (q (q (q (w 0x48c268801b01be 0x3da091c01b00ea 0x71600d812315de 0x1c7c1e184d717d5) (w 0x5f4349888715ba 0x2cf45e489530156 0x222c3328b731886 0x13dc09782bd09e6)) (q (w 0x14409884f10256 0xd1c22984bb0cf6 0x3ac1ef801b097a 0x15fc40d40ab81be) (w 0x48c0558aef038a 0x592055c0750036 0xd8a00ac0150276 0x3e606f847301f2))) (q (q (w 0x3e418c89510581 0x3c016801b15de 0x48e06f80750156 0x11c209dc3b91269) (w 0x35c4e684cf00d6 0x6c06f805115f2 0x2ac007802d00ea 0x48c279812b09e2)) (q (w 0x119c50182b282cb 0x4ec06f417d88f2 0x1a4c26b83e08277 0x5f409d888715ba) (w 0x59443f8bc70a32 0x222c5b98c431106 0x13c4095812f057a 0x3c01681230262))))) (q (q (w 0x1d602880750156 0x1d458384351831 0x5447c40ab8036 0x20b43e985b907d2) (w 0x1dcc4d888bd141a 0x79c33886730cea 0x2c0c3be82a11786 0x40c083810900ae)) (q (w 0x14458080df0036 0xb9c0558cff0a32 0x5603a8aff096e 0x10d416c815911e5) (w 0xae415a801b001e 0x5600a802d00ea 0x10d400a84cf01ed 0x16c01b00ea)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,297137347494770285183347638311),(3,1805979736741068806),(7,1753174),(10,136354073280607),(13,1835103),(20,208914994782253),(22,136353871954015),(23,25502318699),(24,11142049619144025038865),(29,14942159963120948469775),(32,16376553623),(40,1499231),(41,113808983597131),(46,544992185599336465),(47,1035946125889749142),(58,136353402126431),(59,12215115830),(60,73752592536779443454320793),(71,14462634693044667080710),(76,972895731106177177),(83,1414162722278776874),(84,927841585306673206),(86,84629271881429188815798289),(88,1040455772025569454),(91,1012721393541574235948121825294),(99,65889777844154731103076358),(110,1117019716348993711),(111,1294431),(112,13651113095330943262770),(116,1040418382992457758),(124,8117553795113699328095),(125,12349530278),(146,14905419600110310195234),(150,136351858401432),(155,1914089222441812010),(156,133605428519099),(158,1117025762857828447),(161,14462490573459618586630),(162,10847144907794660253702),(163,7600878300365559554063),(168,8265118744350733107257),(171,1053959974374285407),(174,8412728729038447386839),(176,133605428519069),(182,9150625516330419536014),(185,102815008735374),(186,252565762575990229080561762310),(187,1058466322915647630),(191,12322888959833724805134),(194,113259362132049),(196,10994520702001000833034),(197,10994736874783114616842),(198,10994736881380184383498),(203,299614436314715732124461498402),(209,3166841946426044148032764345832170247262806042),(211,129204025663563),(212,1026919682966642856),(214,1067478468093370536),(216,129207784317098),(218,1013423729169260689),(222,117570471193471488694116358),(228,792729753094307879),(234,14315123789751940145186),(235,122407096840658888262115334),(236,1121523315976298665),(248,9187573052624927580329),(252,1378133375436881971),(253,1378164161762459699),(254,34456821090472030252384262),(255,12550840477),(268,5030639291596994996617120463134815),(270,487301631484064890391735115939970007236679),(271,21476868191),(273,8670811983992618975386),(305,1058448728716075159),(314,118761684787223),(315,43433863667734),(316,3579064710502537355295),(322,423370803921633306),(323,1288072926217846801),(332,12685099164),(333,4243233078744483151910),(339,123707273240630),(361,1878064824006098994),(362,120960977641626),(363,12027736550504451858438),(369,1035948325248549047),(378,127243279833567804797796360),(379,8412701699742960402574),(381,9150422813659485626426),(385,128107534688406),(387,2028466291749516073564784185065478),(391,8670987648019868377263),(393,12175256455500821782538),(394,36574286111353832382849049),(395,12175328519691929477130),(409,120410684514446),(412,7896134288640320413774),(413,130306893635789),(414,118761685475478),(416,9150679559526484951190),(418,58830449524778),(422,30789480005646),(430,8929260026117017501752),(449,940869491805035133013149941794),(453,102815746965655),(454,133605160050847),(455,69823878784448976383066262),(461,1058470170803527855),(465,1522266157846528083),(466,1522279352254496851),(483,7453326878971850571822),(485,202324166148144),(487,6510018591),(488,134706416476340),(492,134706416558269),(493,8634085150470546735193),(494,51681006338074),(497,16376553698),(498,29319919527921814218432543),(499,8966158060200966676649),(502,8633567165039774171176),(503,8929278057559232020504),(507,1504255607157899278),(515,972895731106103367),(526,13208337187768711716937),(529,1117016414861123641),(531,9150422813660022513722),(541,1121521666105204940),(542,1026940026482163865),(544,1121521666642092236),(546,12765628834200219279389),(548,1121521666105114777),(549,932341340804661275),(550,1117015867454570648),(551,1058470169796755610),(552,1040455773166624934),(554,202317119479825),(555,126039482614137331198418970),(558,96768768655375),(570,990912328102002771),(581,123314123386407213708361757),(583,1116992773749981214),(595,126042102344531422933901343),(596,12618009843415447429145),(597,4549806655356813774617112663118893514687528970),(598,3579082725447916797974),(599,12618090910408166268998),(601,136355751149787),(604,7896026205551489114135),(607,8966144560948835467414),(609,792729753093464079),(613,11437499272096421175334),(617,1712223),(621,194621209362531),(622,194621209395299),(624,15705358563),(625,16242229475),(626,16242262243),(657,133605092802743),(659,297137347494716228791800496162),(662,128108541313192),(665,53199193063013068401164310),(671,1657383493724545103),(672,1094503367748239538),(676,8670987641972487217325),(682,51681006338090),(686,1058472916629209118),(687,15906472108),(688,193520556793873),(700,108203104070562660382826534),(706,1053962173465305230),(719,13724918087124272185396),(722,102816686727327),(724,134706416484532),(725,136355885252788),(728,117570471175457090184601610),(730,15200662105624205197360),(738,963141229284199191599173033999),(749,3539038),(752,1751936541212622854),(753,1035945575932575886),(754,1769950939722104838),(755,1787965338231586822),(756,14315123789751604543522),(757,1823994135250550790),(758,1842008533760032774),(759,15089887040847405711394),(760,3375152),(761,3449143),(762,3023169),(763,3514655),(764,3547451),(765,19949416053143706691256326),(767,1360181105307025455),(769,109411771653780155100643355),(770,21475827737),(771,2434178864865653283477311055216692),(773,1540348726613663766),(774,103366643802285),(775,3318043),(776,1360181098931675150),(777,3514653),(778,810742502202261534),(779,3383583),(781,2810143),(782,2744607),(783,1612398074918617126),(784,36574286156395327020269648),(785,14499591230488700059682),(786,3579078221850168516630),(787,2028481146123219314910669719347234),(788,14499591248083033849922),(790,53332421509168),(791,12765583798204147130397),(794,8560329705974532849870),(795,3187015),(796,3186987),(799,3350827),(800,26391433527334),(802,3481903),(804,3547439),(805,3186995),(808,3219787),(809,2547768),(810,1117021357562339383),(811,2028404386284037923462673126735878),(812,1094498968963571890),(814,53332421509151),(816,1058466322848465038),(817,517965638153986074),(818,125908511481958),(819,8265136754352538648718),(820,175925551816729),(821,121502545199184),(822,8523422700980582056135),(828,6979977264),(829,3219795),(830,1657383493254381585),(831,14647165200672710262850),(832,1094498966815842487),(833,14942313105852063088706),(834,1288077325875011610),(835,15052993570294320398402),(836,396364600662482975),(837,8523422700980246069390),(838,770095),(839,122408203798455938494070850),(840,3187019),(843,8412692696942356586638),(845,136355885252793),(847,10551974489564368805902),(848,3514703),(851,3187027),(852,7785513054),(853,108211921663782136115421222),(855,208914994700379),(856,423388948615282714),(857,129207784661194),(858,1612355193965133894),(862,3383643),(863,12322888965331752706122),(864,1008921775722152029),(866,3514715),(868,2028478672963555933725056765018140),(871,481935743771099215),(874,2454431560583041301546289728946210),(875,1117019716349255887),(877,1117019716349272262),(879,96218677297201),(882,14161477815),(884,120960977658043),(885,64987511112390551941013518),(886,2941275),(888,12618090910408166268950),(889,1558295504352436253),(890,102815008759950),(891,1008919575893114961),(893,3416427),(895,3481963),(897,7248412720),(899,12765628834750780792858),(901,11437373169657520209951),(902,1040432681274695830),(903,134156727763095),(905,1288079525166702606),(906,1040455773099507878),(907,3449203),(908,297140974714950986839901093940),(910,1117012562409168989),(913,1040450275608510671),(914,1288077325875011598),(916,1288079525166702614),(918,208914390720603),(919,10551947485560401289245),(921,66528171769948),(922,28723388447),(923,66528238960695),(924,2434136767347830231678982132613144),(927,133605831123122),(928,34458075451054643992690728),(929,614054529363309102598229131288),(930,32039412254177977467748358),(932,4243215057748501389391),(933,2914918868503522131982),(937,127008023109787),(998,517946396499173398),(1002,6368958896100904042723409526079528),(1011,1445719259778662482),(1013,1121523315976560841),(1014,100949106403997718168084494),(1016,1094503917638443174),(1017,544988887534731320),(1018,1117026313418997970),(1019,193520556802127),(1020,66528171720760),(1065,8043744286519219970071),(1068,1288112512663248927),(1100,1094495120471548102),(1101,11678122033),(1102,1504255607157899334),(1103,196819561537571),(1104,125359158403281),(1105,777516413888008653463013933100),(1107,2629919),(1108,1445707159513022486),(1109,1117019166458323040),(1110,67963150245877619886192060354712141858),(1111,247615514018881117783834509318),(1112,12617998487),(1113,932357836364963985),(1114,3579064711052628934726),(1115,3547457),(1116,8375664084311025746090),(1117,19260702768),(1118,3449209),(1119,14942313113000029519938),(1123,8264979067335235330075),(1124,32946327961798488759795746),(1126,481935193277063182),(1127,1585320401054597151),(1128,1693419988130259032),(1129,8486484160886587252763),(1130,2892063),(1131,3506270),(1132,51679127093270),(1133,51679127060494),(1134,3383390),(1135,544992735825428536),(1137,3579064711049407315990),(1138,7181418588),(1139,123615100291544634567647238),(1140,53332622901328),(1142,4464634540025912688710),(1143,3383611),(1144,711647912471961630),(1146,134156727582907),(1147,3481959),(1149,8966153550553756844182),(1150,544999333499224152),(1151,1012721393541574235948121702410),(1152,111829881547431942942285874),(1153,1058466873409683663),(1154,972895731106570441),(1156,101716571013289),(1158,1094495670428688586),(1159,1044962121573064870),(1160,8412692695292820635790),(1161,25503178859),(1162,544992186069549104),(1163,1026937277300465809),(1164,133603012305049),(1165,8634058125027915120782),(1166,3547423),(1167,1058448728514674830),(1168,842269349196808334),(1169,1094478076094898346),(1171,133603280773274),(1172,544999333096513592),(1173,193520556769359),(1174,101167352135703),(1175,108205613165563492789141574),(1176,1585320401457315857),(1177,1008893738108059706),(1179,454634856566628982002666284584574281596959),(1180,68915671633582329186009230),(1181,103915862761628),(1182,8523413693780991590574),(1183,1013423728900579470),(1184,544759813907237043329574289551),(1185,968374535870169230),(1186,1396182408629731366),(1187,579425459663930110099156361358),(1188,208915330334773),(1189,8412710711340798976150),(1190,6308692015),(1193,1044962122311327951),(1194,176475576025114),(1196,1044962122311065775),(1197,532377693099126095157727985807),(1198,193138595101796550231355113478),(1199,21475827765),(1200,4243233078744483184682),(1201,3514721),(1202,2891824),(1203,3481935),(1204,3121473),(1205,133605831172279),(1207,3416379),(1208,86322065391674),(1209,14497276059),(1210,8412728729038447321295),(1211,1040449725382910154),(1212,3440734),(1213,8043496567099238236206),(1214,101167352111273),(1215,282281160255261575416230772770),(1216,8264857495984155508782),(1217,2028456387322359838346025126608906),(1218,12322906976431257542726),(1219,1094501167718318230),(1221,1053962723422486682),(1222,3383607),(1223,1094498968695120082),(1224,66528238829624),(1225,3547184),(1227,119857237205085),(1228,1089956879851757596),(1229,10588822941716789379103),(1230,3449175),(1231,8670983144970063831185),(1232,1116992773615460380),(1233,13651135613328006242354),(1234,770096),(1235,842272098311438490),(1236,51680335159311),(1237,1040432131183337622),(1238,9150593984536427307062),(1239,199018785882154),(1240,3416445),(1241,1117015865104793657),(1243,1121496924475826326),(1244,932341891634380959),(1245,963869287847886934),(1246,14315123807345938333762),(1247,7181303856),(1248,133606032556210),(1249,16309330098),(1250,53332622934096),(1252,120411020517526),(1253,1062978718233223343),(1254,932341340804694166),(1255,117269494108169190139822114),(1256,6899884008966661201934),(1257,1094504467595583658),(1258,26391433494542),(1259,66526762164272),(1260,3383631),(1261,2892111),(1262,3416411),(1263,1094503917571162290),(1264,968388282987126926),(1268,1040432130981970062),(1270,1612355193964904486),(1273,3468240113826888073230),(1275,8633787858466026315806),(1276,8929278060856559296542),(1277,8634085096041432768608),(1278,846779544954421390),(1279,118207567044679),(1280,8265123215508995563547),(1282,2621617),(1283,8486340030308973068315),(1284,120406858768467),(1285,1825612478804273427332050008104975),(1286,3481969),(1287,12323339328593695793231),(1288,123159933321309),(1289,129206173802669),(1290,13208386729564038815782),(1293,120410080493651),(1295,3039553),(1296,103366643867802),(1297,12765664862997775114269),(1298,7785381944),(1300,1121523314097201318),(1302,1121523865061097589),(1303,16443449524),(1304,102816753819802),(1305,30790016876566),(1306,1089950282781990928),(1307,8486321992267675230262),(1308,1053945129088696474),(1309,1008892638462214160),(1310,247613398103517356855681695750),(1311,247607957051759260403119505414),(1312,1116979576859156510),(1313,3416435),(1314,828762947891413043),(1315,1666398390298755122),(1316,128653464543262),(1317,1053944579131490446),(1318,1008927826727501980),(1319,136349642858551),(1320,1526756559844098054),(1321,1053944579802652841),(1323,1657391190574424112),(1324,8523422703179806228630),(1325,990912328639144095),(1326,788225053955334286),(1327,1657391190574424111),(1328,842269349196734606),(1329,6510313560),(1330,136351656902713),(1331,93697617778381612376317990),(1332,13208332681418425950255),(1333,8043483056850581823504),(1334,990912328639144093),(1337,58830852178000),(1340,981871586695684126),(1341,7600761199081552584785),(1342,1058448728581857422),(1343,58830382399567),(1344,133602945056927),(1345,70730646931632093518160014),(1346,13651108582383788974135),(1347,824254950418817166),(1348,120410953302203),(1349,30790016974870),(1350,936862535235526801),(1351,120960977617083),(1352,8707921672960638042284),(1353,1067482319471222954),(1354,1117025763930816617),(1355,103915594293390),(1356,96218677321870),(1357,1117021365884239977),(1358,1414193508872806426),(1360,13355960682153647882282),(1361,1116991675178483832),(1362,986391134678106271),(1363,101167351980187),(1364,932346290217803935),(1365,1062225701984066208323351543830),(1368,1116992772810154000),(1369,1932094270001618958),(1370,13355924648408021327914),(1371,1058466323049865370),(1372,7416487435123968778406),(1374,25502244956),(1375,127558852591655),(1376,208928684867637),(1379,1117027410178801816),(1380,1094495120404332698),(1381,202317320814640),(1382,3449191),(1384,968375087236792473),(1385,13651113095330339184727),(1386,145657470096019569166547312004427082432546),(1387,1026942225639629000),(1389,120410617782426),(1391,1414162721943052317),(1392,99517681959056),(1393,1026944424662982860),(1394,124806650757288),(1395,1089984369185931345),(1396,1117012564825276509),(1397,1657384043010449455),(1398,133603012305055),(1399,1026944424931451080),(1400,13872496542762007986201),(1401,1117010369157464159),(1402,1914089222441615402),(1403,123709756686490),(1404,8560329705972183711912),(1405,1035928531555958934),(1406,128657893728352),(1410,1094477526070509718),(1412,1094477526070542490),(1415,12175256455500821782571),(1416,1089990967061004381),(1417,1116992770998689846),(1418,1693419988130259000),(1419,129205234262191),(1421,119311374598343),(1422,1711496513475805238),(1423,3023201),(1424,1094495120471548054),(1425,16309305499),(1426,1094498968963555482),(1427,1058466322915647686),(1428,981863890114289680),(1429,1288077324264357913),(1430,1094498968359362743),(1431,133056142303399),(1432,101167352160409),(1433,2842911),(1434,436900847008981018),(1436,27985346652),(1437,53332421525578),(1438,1099011914909573335),(1439,1099011915513651410),(1441,199018786078794),(1442,770104),(1443,940939013525358918276846411805),(1444,134702725243050),(1445,10551960980964509982742),(1446,68916704768358342830153928),(1447,1040449725517127830),(1448,544998782937727005),(1449,936862535235395729),(1450,202318260568105),(1451,6863008500583537827867),(1452,1099011914909311159),(1453,21475794997),(1454,120410952949902),(1455,1058466323519676623),(1456,1657384043413250121),(1457,8486475169637500305608),(1458,990912328102273181),(1459,68915671624569631903293594),(1460,423381797762678801),(1461,1657384043480358991),(1462,102816283967639),(1463,53332622901327),(1464,423388396711567382),(1465,1058470171944542412),(1466,3407966),(1467,53332622901277),(1469,247613398103517356856889974818),(1470,63778922938460),(1471,101167351095319),(1472,133605160050871),(1473,3547192),(1474,120960977592525),(1475,7932924197298468274200),(1477,6510305368),(1478,14497276083),(1479,14765744330),(1480,1878064824006230066),(1481,202317321011280),(1483,120410617364555),(1484,118209849516210),(1485,3473502),(1486,252563344724350999822212349958),(1488,118761684885527),(1490,1040432681274720431),(1491,8486430102296889712670),(1492,118211594076231),(1493,3514711),(1494,127008090284239),(1495,127558852821031),(1496,3547447),(1497,51681006272538),(1498,62476170260688123431504759353724174370),(1500,8523364137141049614495),(1501,11437499272096421175318),(1502,1711434386572664924),(1503,8560329705974331457736),(1507,8486466158589753508040),(1508,1053941280395296874),(1509,1121530463204868153),(1510,66526762164271),(1511,927840490828922958),(1512,14497276102),(1513,1121523315976626377),(1514,74962366992199753001500882),(1515,8486430115490425069607),(1516,972895730301067417),(1517,12322848430735546228806),(1518,8296332500252484433236495423520791),(1519,1121523865060548665),(1520,1121529911972421813),(1521,129207784661199),(1522,8412701696994047139994),(1523,981870484633411611),(1526,8265123242997524987979),(1527,129207382008015),(1528,6775141880085588885621298107613254),(1529,120960977617053),(1530,6937391252185562137352696987500616),(1531,1630361895557636173),(1532,1094495670428696791),(1533,13208332681419566997542),(1534,127008761258150),(1535,136355885252797),(1536,963853886832238615),(1537,27649310768),(1538,133605360918623),(1539,129207717552333),(1540,711654509138894875),(1541,12349530267),(1542,21475827753),(1543,128656685768782),(1545,21475295273),(1546,1117005969499996217),(1547,202317119479885),(1549,1094477526137757862),(1550,12617998506),(1551,1026942225773822109),(1552,2150183021712667094620374800023562),(1553,120960977658010),(1554,3724368744495445259213762556098501381221564482),(1555,1842027226665984034),(1556,436900846807416861),(1557,6510329947),(1558,7896044219949998620695),(1559,247605539200129040543652315146),(1560,522480785271013458),(1561,21475270681),(1562,102816619479190),(1563,134706416484541),(1564,227056332587082),(1565,75264229494205337832972438),(1566,34458075464566542386429992),(1567,8966176069101918019757),(1568,963870386016215063),(1569,9150404814659709632569),(1570,74961665921321318558793817),(1571,1094478076094898330),(1572,114363101986891),(1573,1058459725644292241),(1574,1121529913046376658),(1575,133605361270971),(1576,102816485294234),(1577,1058460275534569670),(1579,10551947485560669921311),(1580,1035926881885814886),(1581,896331460222980056011221336171),(1582,133603213525146),(1584,8080642292014457733263),(1586,1053962166686457949),(1587,19109680895795185690677187267669344262),(1588,1711421190150955037),(1589,1058448728716075162),(1590,113648177664765879021682744),(1591,11437373169657520111647),(1592,1058449279075868826),(1593,1094503916765667511),(1594,120407194804366),(1595,1035927981598785678),(1596,32039412254177977467789318),(1597,124807925784691),(1598,1044962122311000233),(1599,936862535235526815),(1600,1121529911972405426),(1601,136355885293753),(1602,981883686357368922),(1603,2621487),(1604,133605831172283),(1605,1121529913046163637),(1606,1040428282691272873),(1607,1288079523287638030),(1608,8523422699330979070151),(1609,21475287065),(1610,810742502202146832),(1611,120410617757847),(1612,94911671576630320557309996),(1613,134156727550135),(1614,1819518574713471015),(1615,10551960991960700018710),(1616,1099011913835569335),(1617,927827291655610446),(1618,129207784399023),(1619,8486186877131357364311),(1620,1711496515086417998),(1621,8670987648569691291822),(1622,8523418197380820164758),(1623,1094498966815826071),(1624,9150593984536695742522),(1626,544992186069614648),(1627,69823878775441777262977166),(1628,1657391190507315248),(1629,702640713217220636),(1630,297140974715023048830978760738),(1631,7896044216647773003834),(1632,7895909108658951888924),(1633,129207784276011),(1634,6937153602757642903437406078885910),(1635,15052993577442286829634),(1636,12322888959833657188366),(1637,127005942538415),(1639,118210050850999),(1640,8412557569709665771688),(1641,133605092688055),(1642,120411020517559),(1643,1035946124346056878),(1645,116010759012502),(1646,2031713),(1647,8264929562378313597071),(1648,927828391167139870),(1649,118210050842790),(1650,8671005662968670707854),(1651,203417369329699),(1652,282280554095039643588458012712),(1653,120410617757789),(1654,856725236946700783730016108570),(1655,8117553796213210980506),(1656,8966144560948835704986),(1658,8670996655768945770638),(1666,9150688566178265882809),(1668,73450656270314461604733078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460170 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c57980510431 0x4f40168af302ae 0x301400a4057805a 0x31fc05840ab81be) (w 0x1d406f805105b6 0x17451a407580ae 0x42420d899106ba 0x41c1f7801b01be)) (q (w 0x19ba02ec01b01be 0x225410f84d71872 0x1d402e88971122 0xc1418f80ab09ca) (w 0x5400784cf01f2 0x41c532802d00ae 0x56028801b01be 0x52016c66d1131))) (q (q (w 0x56269801b0bba 0x1d5a00dc32506cd 0x2af4435405183ce 0x17600a848e80af) (w 0x239203ac015098d 0x40402840ab802a 0x324c04088a880a3 0x544d240b1802a)) (q (w 0x30aa07bc1d301bf 0x258c3fb40f9802a 0x4ee4b784a68247 0xddc09ec0150cd5) (w 0x56600a89c482af 0x2d0a0b2c3771085 0x11e4531417d861a 0x5446e41c5881a)))) (q (q (q (w 0x87e35a87c48433 0x2d1211ec0150989 0x5434642b3802a 0xa3c1038cd085b7) (w 0xe6420342078522 0xd7626785de8693 0xdfe4268c0f0a71 0x249a1f0c14b1451)) (q (w 0xddc1ab43e9819e 0x2e2c40443ef802a 0x101e00a894c87fb 0x275a210c01512f1) (w 0x545e64429802a 0x119e00a86b0886b 0x130a247ccdf01f9 0xa94079823f03a6))) (q (q (w 0x5445b891d1762 0x1256050824c8927 0x3ca077c01501dd 0x541f940f3802a) (w 0x129e00a84c887e7 0x3d2078c01501e1 0x5449840f5802a 0x118e00a84628963)) (q (w 0x117a230c01508c1 0x541fc445f802a 0xfee00a83fa87f3 0x11921fac01507e9) (w 0x542da4465802a 0xd5600a8354896b 0xd4a1abc01506ad 0x541ac4353802a))))) (q (q (q (q (w 0x12de00a88da86b3 0x2d2a25dc01513e5 0x5435444c3802a 0x131e00a85da898b) (w 0x235a264c01516e9 0x545cd44cd802a 0x134e00a8bf0899f 0x2f7218ac0150629)) (q (w 0x5414244d9802a 0x148600a88d8850b 0x2f6a297c015168d 0x54612457f802a) (w 0x600a80008b1b 0x23a22dac01517e9 0x542aa45bb802a 0x16fe00a8c288aab))) (q (q (w 0xa6a2e9c01514e5 0x54618429b802a 0x188600a86208bb7 0x2df2315c01511f9) (w 0x543994643802a 0xf7600a83dc8cd7 0x115a1a2c0150689 0x544b04457802a)) (q (w 0xf9600a83e48cdb 0x2cd2339c0151351 0x545d94675802a 0x1a4e00a8b688d1b) (w 0x32d2331c0150cc5 0x5466246a9802a 0x1b3600a88de8d63 0x182a36cc01516ed)))) (q (q (q (w 0x545b7460b802a 0x1bbe00a87f28dcf 0x2dc237cc0151229 0x5464f46fd802a) (w 0x1c0605a8464802b 0x1332384cab30999 0x73400047118d8a 0x1c9e5d583f88e43)) (q (w 0x12e662084b90f65 0x1cae1f185a30265 0xfea399c1cf0001 0xcc079461b8c36) (w 0x1d1e21d8bac8e7b 0x1d213ac27506ad 0x1094343475d91aa 0xb0c1ab441f883e))) (q (q (w 0x1dce6658000884b 0x1df664382a1049e 0x72c38a819109c9 0x8045cc47b183d2) (w 0x1fbe01f83568f87 0x1fce1b5847d00e9 0x924202822507a1 0xc0e181852c844b)) (q (w 0xf4633b89630479 0x129a296c0b901e1 0xddc3fec6170da2 0xefc51e4805802a) (w 0x21fe4ed80749037 0x173a443c1630a4d 0x24742634225844a 0x22a64d884c8914b)))))) (q (q (q (q (q (w 0x125a460c10310f1 0x276c1ab48c38d96 0x1fea462c377094e 0x12dc3e448cb85b6) (w 0xbfc17c8b2691ab 0xc60ef803085ff 0x2db20efc47f08bd 0x246c1b348d78416)) (q (w 0x236e035898a91b3 0x65463b48dd81b6 0x23860a7851491bf 0x1192472c3a108cd) (w 0x2ccc23248e98742 0x1a8c48e80f091d7 0x9cc13881328d47 0x9ce00e85e084e3))) (q (q (w 0xfea351c6a306a9 0x23ac38948f381da 0x86460148eb8186 0x23f61d0846091f3) (w 0x23e2483c3a107f5 0xda40ac490b849e 0x246e38b8420922b 0xa8a492c47900e9)) (q (w 0x2834267493183ce 0x25365d584cc926b 0x115a4a7c10d0f35 0x64452e4457890e) (w 0x255e4a683fa92a3 0x3c24b0c08b0a41 0xfc4b6c4cd0bee 0xb4e16984c892f3)))) (q (q (q (w 0x262608e81210a79 0x133a4cac967099d 0x11fc11e49a595ea 0x26d60378be09353) (w 0x13124e2c6ff099d 0x109428949c78aa2 0x32340e881710056 0x5540e549d78296)) (q (w 0x278e47b84ce93b7 0xc6464849e58a02 0x279e48b836306ca 0x12e24f5c38500e9) (w 0x79c33e49ef8222 0x27c612b82b28cfb 0x26924f9c3690b75 0x13544f249a5861a))) (q (q (w 0x280e23f815893eb 0x285e14b82950265 0x28661d0830d08c9 0x287640388031022) (w 0x1ef43e38a190f91 0x22a42ec4a198f72 0x289e07987b29153 0x7c0048181147d)) (q (w 0x17dc29080f10506 0x28a6264896f099a 0x28ae20784130d0d 0xdb61b9836d0d0d) (w 0x12c21b9c06918d5 0xac4b64a358da2 0x28f6248815892db 0x133251fc1e701bd))))) (q (q (q (q (w 0x295616687278e4e 0x2b5a52ec5950c85 0x29be1b1836505f2 0x2cb2538c4d70bb5) (w 0x306c0a7806b09c2 0x271429e4a73832a 0xfe442987bc8a7b 0x95c41549c5895e)) (q (w 0x29de16d800094eb 0x19cc1204a9f98d6 0x2a7c40f80df03ee 0x1f42638bb1096e) (w 0x2ab643c806700d2 0x9543b0810b0f01 0x2af415081e70d82 0x1ac03388770546))) (q (q (w 0x13244d884c7116e 0x19c0348a9e955f 0xec00f8c20953f 0x218c06180f50506) (w 0x11e42ad8471024a 0x162c2c985d70baa 0x1e0404887bf155a 0x20cc129825504a2)) (q (w 0x1a403e88710fb2 0x2474298806b00ce 0x13244d884c70bf2 0x22dc1508a9f103e) (w 0xf42f5403b898e 0x79455b8125108a 0x12dc619886303c2 0x2cac06180bf0546)))) (q (q (q (w 0x2843c087bf001e 0xec4048093013a 0x207c26388b7123a 0x21c43ec8833153e) (w 0xee035806700fa 0x1ca423c847110c5 0x7fc09940f59152 0x6ac08b8113150e)) (q (w 0x207c14782931472 0x12dc48e802b01ea 0x24c04e87bf098e 0xec57e8aaf1012) (w 0x19c034807d10e6 0x2554150403b80d6 0x45e0fb828481eb 0xaac15785371075))) (q (q (w 0x17541e4859e850b 0x167e10c87311152 0x1c4a2fac5f515d5 0x3b41404955914a) (w 0x2a2c0de89ce9473 0x17e432b8a390a42 0x109420449cf898e 0x28e604086fc884b)) (q (w 0x247a2fac5f5190d 0x2a7e0ca81cd02ce 0x12464684e3061d 0x2ab654f819503d6) (w 0x1cca557c03f06b1 0x1c92559c1d303ba 0x11da30dc08b0c36 0xf72526c473149a))))))) (q (q (q (q (q (q (w 0x26fa55dc24903de 0x27ec43a4ac386ee 0xa8c4b486ae93f7 0x1f1c29f87b88d5f) (w 0x298c50483f492d3 0x2b2a504c421133a 0xb344834ac583ba 0x386070886a959f)) (q (w 0x210a56bc553185d 0x29e43df46b18d62 0x5430e8aae94f3 0x1ef40ee86ae802b) (w 0x61437b461d8f7e 0x1abe53c8158830b 0x2e4426446f78f7e 0x27e63e487c513f2))) (q (q (w 0xce256cc1950a8d 0x1f455d4add86ee 0xe4442482c09577 0x11fc1f24395872a) (w 0x2bce1bd835695d7 0x4ca57ac1dd0c81 0x2d0a57fc1691462 0x1b7c0004b01860a)) (q (w 0x1c5236fcac51596 0x17142904b03829e 0xbb42b445c5896e 0xbc3e34b0785d2) (w 0xbe10c84b70e62 0xcde1b3833706c9 0x148a55dcabb0a41 0x2bfc126452385be)))) (q (q (q (w 0x6ac10680411936 0x32840378c471612 0x14644fa86809617 0x2c2a4fac84b10a2) (w 0x4d442489f50b86 0x2c36203800093eb 0x90c4fa820d1356 0x6ac45849f5849e)) (q (w 0x2bd40004b1991ae 0x4d446b817b14e6 0x27d610689f50492 0x164c420841b1321) (w 0x21444248b0b0142 0x2f3c135826d0ef6 0x22c411388d70356 0x27d45828c1b049e))) (q (q (w 0x2bfc57289c084d7 0x5a41068b090356 0x143400d41ab844e 0x160c54b88fb13be) (w 0x36c0b4822915ca 0x1a6c15d824d0356 0x9242788b0b0b86 0x115c3c7401b841a)) (q (w 0x19c430b80f10f7a 0x6c01582a10cde 0xa5c05a80db01aa 0x8a4572824f0356) (w 0x9240b484f11616 0xd3200dc20d049a 0x143446c824f0056 0x30fc06d800111f6))))) (q (q (q (q (w 0x2b9400d8c470c1a 0x4d42788b0b0452 0x834126824902d2 0x6e10682490d02) (w 0x16ac2ee80f30c39 0x17dc02d8bc7056e 0xac02681c30c8e 0x66463985430bc6)) (q (w 0x29cc09a814d0002 0x274050807d1836 0x2b9446b817b0b26 0x13c4585822d1632) (w 0x16e00d88b1195e 0x178c5e383910099 0x1360cc84df0a86 0x24e40ca802b005d))) (q (q (w 0x16ac2ef82b7009a 0x8b402d82430b86 0x235c04e8b190b26 0x32bc27880a11616) (w 0x9ac00d807d1162 0x9340d58c468037 0x8f2017c20d0492 0x13d40d6404d882a)) (q (w 0xecc65684e080b7 0xe4c1ca414d8cb2 0x6ae1338b308333 0x30820d6c3430675) (w 0x12c4a341c3823a 0x90e156881a844f 0x319a133c3df1389 0x16b466e426b855a)))) (q (q (q (w 0xd0e0ca844e8677 0x21a6c1050ead 0xe4e0e983919372 0x11721cac2570f65) (w 0x20c3bf445d83a6 0x1f145d389ec8b07 0x1f2a2d5c7bb0f96 0x3302306c7bd1346)) (q (w 0x332230ec5bb147a 0x25c43cb4647932a 0x114c23c849108e6 0x21e44fd89e48d03) (w 0x29ec531469b90ea 0x11fc3bf481b8b76 0x21062538075082e 0x3c2458c2550565))) (q (q (w 0x118246bc4611666 0x1b4403a44618732 0x1ddc130882a91f7 0x31f40b88c8c9273) (w 0x25c65308000928f 0x20624c8c62d0f79 0x268e3dc88430186 0x20243c08a39103d)) (q (w 0x276a4e0c7bf10c6 0x8442c849c58322 0x2bf44d249df876e 0x2796431884510ee) (w 0x1f2a4fac21503f9 0x29d43ff4a39872a 0x1f1458a87ca94c3 0x29d61288c2694e7)))))) (q (q (q (q (q (w 0x21bc53dc2570541 0x2c2e12782b295eb 0x264458cc1e70ea1 0x1ff63fe80f09323) (w 0x210a598c02b0d3d 0xb341f94b3388fe 0x10845668504966b 0x151402d854c966f)) (q (w 0x153635e88fa80b7 0x23ee407808b0f89 0xd4c19682ab0b19 0x226e44d80de8b1b) (w 0x8f42538371198d 0x2b040d285e89683 0xa8c150815f0bb2 0x2d1e0cf81c2968b))) (q (q (w 0x2d2e140827f0046 0x2da63b782610f95 0x93c1248ad10146 0x2dbe0518b8696db) (w 0x29520d1c2ef0345 0x1dbc3dd84b90836 0xedc291854096e3 0x2c6406f4541841e)) (q (w 0x1c1e388870696eb 0x1ad25bbc30d06a9 0x1e5a5bcc2cd09ae 0x2f9c40e80bb1812) (w 0x200c143875496fb 0x1484266808b0bee 0x2e260c1868c970f 0x241a5abcb57100d)))) (q (q (q (w 0x241e3de87c9174e 0x2e463d6862b0f4d 0x87e3e58ba7043d 0x1dbe3e5841b0edd) (w 0x122a10ec21d09fd 0x122e03a88cf0826 0x14da467c2610ed9 0x14025cac32b0662)) (q (w 0x26aa0b1c16302b6 0x10125cdc20f00ce 0x263a5cfc3a90866 0x293c15043a98752) (w 0x209c26b8824931f 0x28de51b8810949f 0x31da5d1c4150b75 0xbfc1604bb38096))) (q (q (w 0x1a841ac42ff96be 0x2f061088c6a976f 0x1b6a30dc02b0c35 0x2fca2e3c50f0b8e) (w 0x11925e1c3af183e 0x2f1e1d08bc58186 0x264a5e6c91b0b01 0x27ec5a141db83b6)) (q (w 0x2b4c42b4bdb90ee 0x13bc2748865110a 0x2b4e20a83f290af 0x2f763c3810d0f4d) (w 0x224a539ca4114e5 0x2f8644788971972 0x2aae26685bb1555 0xba0edc1db098d))))) (q (q (q (q (w 0x2cb6596806f00d6 0x2f9e0358067156d 0x172e66985cb1701 0x37c0ac85651151) (w 0x1b042ee87a117d3 0x2fae60586e50bba 0x13225f8c4d70689 0x2df433187ab0276)) (q (w 0x1e542ee87a10f3e 0x4ee075827b17d6 0x2fd604a843f1641 0x1db45fa89610f39) (w 0x4ec5f587950162 0x2d43608be88163 0x17743d083b90162 0x12429940b18276))) (q (q (w 0x9442f485c50f36 0x1e643c887a30f9a 0x2fac3ca87ab03ee 0x3c21f89c88a67) (w 0x1f4040808b0eda 0x2fac3ca80b10a66 0x40f081e503a6 0x4ec0f3874f03ba)) (q (w 0x2d453340b181be 0x19bc4c688ef0506 0x4143b682550542 0x73c0e6813502f6) (w 0x79c000874f008a 0x2fac3ca81d303ba 0x2c606f80b10f1e 0x1ac15086c107a1)))) (q (q (q (w 0x4ec2478b0c8277 0x9543d080d51982 0x17745f587950eda 0x274403886ea8277) (w 0x43cd81dd06ee 0x3f4247802b008e 0x35408c813b013e 0x1d3a023c5dd0f42)) (q (w 0x1e5c0238105147e 0x177408a40478162 0x7940f085268277 0x26fc3368a0905e6) (w 0x463587a90ba6 0x22c109817b05b6 0x1eac3ce89a70526 0x4e43748071060a))) (q (q (w 0x11e44cb86c1171e 0x1e543d085ad0f22 0x5642ee878f17d6 0x1e5c02385dd0f42) (w 0x2ac3d442838162 0x4ec02489210446 0x1ba4344879c87a3 0x11e44cb84c10586)) (q (w 0x402483d106ca 0x1e3c5f5879505b6 0xddc3cd83690276 0x1e5c14185dd0f42) (w 0x118a09dc0470162 0xd8c18284cd0d8a 0xddc65d879b0092 0xb6c000865d06d2)))))))) (q (q (q (q (q (q (q (w 0x1e7c50885dd0f42 0x1e3c09d80b501b6 0x2c43cb85dd008e 0x74c0ee8720808f) (w 0x4ee0f388f88163 0x131c023824f1705 0xa0e4d082b2808f 0x186a1e8c12915c1)) (q (w 0x24a43d0448f8586 0x2682299c0470f5a 0x1716023824f0dca 0x185c0838c570f1d) (w 0x1e5c3b682a10cde 0x2ffc3ca828f062a 0x1e7c59187ad0682 0xec403583990966))) (q (q (w 0x164c02383b70f3a 0x14cc2e280710b12 0x16242c983b70f3a 0xa0a18ac5c500e2) (w 0xc542c88047041e 0x12ce024879a862b 0x1e3c04386570bf5 0x26840228945047e)) (q (w 0x2c40a7874f0f2a 0x4d43c981e103ce 0x1e8c36f8ac5137e 0x5ec02387ad0f32) (w 0x233c48c89a08a67 0x11c3d685c5849e 0x16741778b7a8c37 0x159c26286cd0b36)))) (q (q (q (w 0x1e8c2998b9511f2 0x11c3d687990f22 0x10842f982190e0a 0x1bfc29c8b43004e) (w 0x186c5aa8551099e 0x154427082190e0a 0x135402387ad0a62 0xdb42594533862a)) (q (w 0x2acc61387930e9e 0x15ac52f856903ce 0x14643cc87910f46 0x2322259c0470f5a) (w 0xbac2ce84b31826 0x1e443548b15078a 0x19bc02387ad0f32 0x171410c871f0e0a))) (q (q (w 0x2b3435a8501026a 0x137c3d385190842 0x11c3d685330f52 0x2e6218ac31509aa) (w 0x11c1418b8d1616 0x1e446068382878b 0x11c3d689990f32 0x19bc398895f062a)) (q (w 0x1e7420884190432 0x11c3d6840d078a 0xf162b185d48707 0x1fe43d544b3853e) (w 0xe0c02387ad062a 0x1c344cc8b908a67 0x93c46789a10126 0xc5402387ad0a66))))) (q (q (q (q (w 0xb6c3c940478706 0x2a4c2a34047808e 0x202c4008a28862b 0x78c10a811d046a) (w 0xacc34683dd0a42 0x4243b541e381be 0x14ce2e08b3e8707 0xb022e2c1e70ecd)) (q (w 0x10fc04c461b866e 0x197604087288133 0x1a26332804b196d 0x186e16f86650c35) (w 0xd5a366cca710e9 0xac53e46df8056 0x48455a87de8dd7 0x1c1c422474f823a))) (q (q (w 0x1c6c2cf476d90ee 0x155461385750b3f 0x1bfc2a880a70a72 0x271c26385f9099e) (w 0x167e613859e8e37 0x22dc3c9c2510541 0x30c24b479d898e 0x7dc54e838115be)) (q (w 0x309c2cf86cb0d0e 0x22a419784c70bf2 0x181c2b5479d8f3a 0x14e42aa871b0aea) (w 0x133c37f8a0d014e 0x271c1e484c70bf2 0x29e2a888a9065e 0xcbc05382f115a9)))) (q (q (q (w 0xa7c4df856b04a6 0x131c45b84cf141a 0x154445489c70792 0x214436b800e814f) (w 0x14d42b9835307e6 0xfe214fcbab0d42 0xe8c2f583570012 0x16045a184590626)) (q (w 0xbcc28d8891053e 0x20fc3f1868705da 0x13345d586a11112 0x132452184cf0dfe) (w 0x154445489c70792 0x1ab434c882b030e 0x2fdc26b8526853f 0x1bfc2b3829f0562))) (q (q (w 0x167c61388a9099e 0x1f8c0f081250aa2 0x214214fc88903ca 0x1e741b687cb1372) (w 0x7dc272829f0ba6 0x167c000817b0ae2 0x74c0ee871b184e 0x222441f87e3014e)) (q (w 0x154445489c70792 0x22dc3c9882b112a 0x65c310429f898e 0x204a0cbc5630aca) (w 0x2a543fd895913e2 0x26fc2e981dd0a2e 0xac644b853109ca 0x316c2cd836d109d)))))) (q (q (q (q (q (w 0x309c3fd8769098a 0x1f840e981dd03ce 0xda42a88885107a 0xdb63a08b4a85e3) (w 0x2afa22cc02b0e11 0x177444b45278586 0x11e443f83548a6b 0x15d623b8471060a)) (q (w 0xc14368892508d9 0x2d407886a30c2e 0x184c0d1446d8aea 0x133436c8a3d0566) (w 0x1a413145758922 0x22c440942639196 0x181e048809d0f16 0x2af21c5c0670715))) (q (q (w 0x86439885510c06 0x11c2301c4cf0dfe 0x3bc301886d1226 0x17dc39886070f92) (w 0x224c03e84cd0432 0xe2c0bd806b04c6 0x19c46d426380ce 0x180e12b823e8717)) (q (w 0x1f24588847f1181 0xe2c43686fd0156 0x224c131882900fa 0x295c292897e8c0f) (w 0x6040e681d30ad6 0xc1429d8b4302f6 0x283444287e106c6 0x15444a484cf0dfe)))) (q (q (q (w 0x188646582190e62 0x232c015804b11a9 0x14e40ce897e8d47 0x14640e6817b0336) (w 0x2b2c5c981d30a4a 0x181c351862106d2 0x1f8444985511292 0x225c03e88cb110a)) (q (w 0x1cc426786ff141a 0x149613188290432 0x1e2c4098259047d 0x1bf43e48091013a) (w 0x73c09a8be710da 0x1a8c07b88cb00fa 0x131c5d8889700fa 0x98e29282631052))) (q (q (w 0x1e2a292c07d0c05 0x149440980930c0a 0x37c0e981cf026a 0x131c5d882190cde) (w 0x19ec31845259196 0x166c0a28307074a 0xb3c11f80ad07ea 0x106c6648af1058a)) (q (w 0x2bcc1aa881304b2 0x2b9c04e878b10be 0x114048809f0ed2 0x149401584b70f92) (w 0x2eac5d88263109e 0x131c4b386090e3e 0x1f842678219099a 0x1f446581b7110a))))) (q (q (q (q (w 0x332c40940ad912e 0x232c159824f04ae 0x98e1bb8a3c84b3 0x24740e986eb01e1) (w 0xd5a167c4c701be 0xc1e373837707d6 0xaca1abc2211355 0x149661389c70436)) (q (w 0x16ec301c2f3198e 0x2b2c2e9883d02b2 0x221444982190e0a 0x2d6c38c46078fc2) (w 0x19bc06f83c50b5e 0x16ec1e182190e62 0x16be0ac883d091a 0x138c0ca80db089d))) (q (q (w 0x204c64c8ccb1052 0xacc1278251042a 0x14c4264896f036e 0x694227cc271196) (w 0x18f42d785690ade 0x20f43f088bf198e 0x56410c8705110a 0x16be3038a0310da)) (q (w 0x13fc4278bad111d 0x1b8c34c84dd09a6 0x182431f844e8c13 0x217c2b4856f034a) (w 0x16bc20982eb05e6 0x2b3444287e1091a 0x259c10c87050842 0x5642dd840d099e)))) (q (q (q (w 0x280c43686070a62 0x213c5468768889f 0xda44658377070a 0x16be0a78c348adf) (w 0x204c12882590b3d 0x140c447814f0542 0xb0c02481cf026a 0x159c2b7884f0ed2)) (q (w 0x74c1bb83850aca 0x232c44287e101be 0x8643378421159a 0x59c289444f889e) (w 0xe24629416782e2 0x65459781ca8713 0x96444b4513994a 0x96622788790bba))) (q (q (w 0xac22b7c1af1171 0xac622788790bba 0x113c43c89f10a69 0xac617882b08a6b) (w 0x92431c81ef1932 0x30340f0824f0bd2 0x22143f080df0542 0x131c2fc88cb036e)) (q (w 0x257c05684cf0dfe 0x113c43c85dd112e 0x14d440982190cde 0x224c1588be0815b) (w 0x257c0568829194a 0x21e446585dd112e 0x1c1433784e3089e 0x96426786ff0432))))))) (q (q (q (q (q (q (w 0x2e942b7828c815b 0x2b1a12cc14f0396 0x11ca158c58b0b86 0xbc65a183051226) (w 0x2612227c595138d 0x7bc5cc4535932a 0xacc5a5824f14ca 0x1e0c4af82db01be)) (q (w 0x19bc4b7878d181a 0x1e3422782190992 0x15be3bb80ad0bba 0xaca2e1c1e70e99) (w 0x15bc5c0860794ca 0x5f22b7c5dd09a2 0x2e04597417d89ae 0x65405081cb0812))) (q (q (w 0x74c0ee8001194a 0x2e04056460981be 0x18243c4844f0c43 0x1e34268856f0c0e) (w 0x93c667456f8bba 0x11f44de460791f2 0x1964056447d88f6 0x1dfc20d886e8c13)) (q (w 0x106e1fc83fb0742 0x2b2318c0810add 0x195c13f45918b22 0x19660db8a908caf) (w 0x2b2318c6311801 0x1bc5d4467b8b12 0x1a8e0ca88950536 0x1a8c0e681d30c0d)))) (q (q (q (w 0x6c0568ce3026a 0x181e3a98891068e 0xb92167c2cf0f95 0x31dc46c85850c0e) (w 0x13342fb80f10056 0x36c03380b5059e 0xb3e27c80d50f96 0x26ac43089611029)) (q (w 0x1f2c16788910ea6 0x2d4033806d01aa 0x12c07987ca859f 0x12dc3e542e58056) (w 0x7322c2c02b0096 0x72a2c2c58501ee 0x1c74531460781ee 0x10f421c8adb10f6))) (q (q (w 0x21843c680b3081a 0x1c4445808b0102 0x17dc172406380c6 0x1a403182410cb6) (w 0x1f2c484829303de 0xb3c0b581350096 0x181c0a488151532 0x2184045858480c7)) (q (w 0x6bc3e589db169e 0x1c45518815139a 0xa4c628820b00d2 0x18e03182cf183a) (w 0x5ae44a88cd10dd 0x17a167c10f0f59 0x1a4480886100c6 0x3174056889100e2))))) (q (q (q (q (w 0xb960f784210e2e 0x2254172898b10dd 0x1762172c06300e2 0xb3443086e908f2) (w 0x2a8c54f802b06b2 0x2b64182854f0366 0x1cc4172839b061e 0x214426682190d42)) (q (w 0x317427180631122 0x176a172cc1d040a 0x1bfc29b86cf0ba2 0xa4a2c2c30d099e) (w 0x2ba42eb42e585ca 0x31441488aa3052e 0xca417486828ba3 0xc842cb835906aa))) (q (q (w 0x274c50980ad060a 0x4416b41b38366 0x1b3c1ac83f105d2 0x6cc44a816b061a) (w 0x94c2f481250c6e 0x90411d85d10436 0x8643508bb10e62 0x222441f84cd098e)) (q (w 0x13e403188510fc6 0xa4c0f7886f033a 0xa5c57489210056 0x72c0a78815026a) (w 0x2a8c0d9c291035e 0x1a844eb42d785ca 0x2ab43b5837b099a 0x3144031885105ae)))) (q (q (q (w 0x323216bc19505ca 0x654190c2e501ee 0x1c41ae8a5a87e3 0x18c5518a97009e) (w 0xb5c62882930522 0xfc40ca82e509be 0xd7602280fc85af 0x314454f89211545)) (q (w 0x266c39243f1832a 0x1c43e5838f10c2 0x53c0228069102a 0xd0c0e582d7026a) (w 0x222c55181af0366 0x7bc628829105ca 0xfc401581950526 0x25b20d9c1950642))) (q (q (w 0x6cc06a87cb016a 0x11451f876a85af 0x93c12288148643 0x19bc2fb82a10e4a) (w 0xa4c10c84cd038e 0x23741da807110c2 0x1f2c01580db1316 0x2d121f8c2d70642)) (q (w 0x43431845d188f2 0x22441e48a708c0f 0x13941cf88e10d9e 0x181c40a802f015a) (w 0x2d406085e1137a 0xa1c16180110f5a 0x1f443d8359191e 0xde41b789670bee)))))) (q (q (q (q (q (w 0x133c266869306ea 0x1f8c444883f02d6 0xac44a886f061a 0xb5c42883210f96) (w 0x3174056428787e2 0x1b3c1de8a6286df 0x3042f0847d137a 0x17dc1ac80f10022)) (q (w 0x12dc1b8836b12ce 0xac0b584cf099a 0x1f2c3f18889107e 0xfc4437830d0642) (w 0x5ae42882d7112a 0xb3a16bc9870159 0x21bc26685f7191e 0xa1c0b5887b0ed6))) (q (q (w 0xc843e5802b07e2 0x1cfc5ff892682d7 0xa1e1088b230b12 0x19bc02489310ed5) (w 0x23e2167c16b0432 0x176a1baca391632 0x16261d083f18b2a 0x190a303c0c30501)) (q (w 0x2092242c4850ab2 0xa5457246438d6a 0x7dc1288b4a8cb7 0x274c056468382be) (w 0xece1d980ac8d47 0x2b2101c2030159 0x168c05642098412 0x161e2c380ac8b47)))) (q (q (q (w 0x2b22c5c58b0159 0x137c056458f8b1e 0x16a62b885a889bf 0x1392108c2110159) (w 0xeb405644e58ae2 0xec61d880ac875b 0x2b21dcc3b90159 0x83405643b7876e)) (q (w 0x16862d080ac841b 0x2b2107c20f0159 0x15c427146ad9592 0x1bae59280ac89c7) (w 0x2b238cc7f50159 0x2f54056471b960a 0x1da657680ac8e3b 0x2b239fc73f0159))) (q (q (w 0xf8c056478b9132 0x1e3662780ac87c7 0x2b20b0c1610159 0x15c461b47939916) (w 0x1eae64480ac8f3b 0x2b21ecc57107b1 0x23d405647c9924e 0x1fd659e80ac8fc3)) (q (w 0x2b23fdcb590159 0x306c05648139246 0x20f659080ac9053 0x2b225fc4bf0159) (w 0xd0405640418082 0x4e609c80ac8683 0x2b2427c9190159 0x25ac05641f183e2))))) (q (q (q (q (w 0x218666980ac90bf 0x2b2436cd090159 0x2c8c056487999e2 0xfa61f480ac90ff) (w 0x2b2442c90d0159 0xb40564207840e 0xe361c680ac805b 0x892447cb090159)) (q (w 0x320405642258ae2 0x1cae39580ac9127 0x2b23d8c5710f61 0x15c45564897936a) (w 0x1fc63f880ac9133 0x2862460cc470159 0x6c05648cb8ae2 0x115e22b80ac8037))) (q (q (w 0x1a6a017c02f0159 0x534056469b8ae2 0x23362b889f8829b 0x2b2467c9c30159) (w 0x313405645238a46 0xf9e1f380ac91ab 0x2b246dcbf90159 0x277c05645418a82)) (q (w 0x23862b8890691bb 0x2b242bc57110ad 0x2f04056470f8e1e 0xea61d480ac91df) (w 0x2b247acb9f0159 0x172c05649079736 0x242659680ac8b97 0x2b2486c5711555)))) (q (q (q (w 0x2a0405645338a66 0x144e2b885129233 0x2b2158c2b10159 0x191c00740ad850e) (w 0x92c372887512b6 0x12c01587610e1a 0xa1e04e81b71302 0x27407e890b154d)) (q (w 0x5ec12780f48ae3 0x73405a8aa71266 0x2742b881d301fa 0x93c09d876081eb) (w 0x3d607a8045050e 0x1c1a09dcbed17b5 0x144c20541cd890e 0x86433782a303a6))) (q (q (w 0x3541498071013e 0x225404c8788850f 0xa1c159825704aa 0x26606a829300e2) (w 0x1cc11580e50539 0x144e2e280de850f 0x3f40228099032a 0xa1a04cc0d5013e)) (q (w 0x8443e483b7031e 0x35404f809906de 0x394115807a8133 0x101403980af07ae) (w 0x2be2ca85b880f7 0x173a072c1850ba5 0x1e742dd8287881a 0x5ac2ee818513ca))))))))) (q (q (q (q (q (q (q (q (w 0x5ec159824f04ae 0xeac0388293051e 0xeae29883b5076e 0x285a03dc07b051d) (w 0x61408c85bb10e6 0x194a1ebc40d087e 0xc844a2857184ae 0x4d40e38c1d07ae)) (q (w 0x844272851118fa 0x1014268807b03de 0x1144e683ab00be 0x27c07e80990a62) (w 0x1774072407b81aa 0x1144e689f102d6 0x145c06a809f01fa 0x333a03dc09900f6))) (q (q (w 0x1ee03d80771616 0x200a04cc0d714b1 0x135c09b40e5934a 0x212c4268137899e) (w 0x218c20a886e82d7 0x39607288108643 0xeae03e89ab10a5 0x189a1ebc5191429)) (q (w 0x1b9c40c44d18702 0x1b9c4014627903e 0x103436c87948c8f 0x10e440446539012) (w 0x10343fc86d914ca 0x2022383c8150f2a 0x103421b86d98db2 0x309a383c7070f2a)))) (q (q (q (w 0xb1434380df1866 0x1f3c4058b851006 0x1c9c10c866f1002 0x1dd419483f5073a) (w 0x2034220849b088e 0x13345d586f1100e 0x1b64383800f081a 0x1d52162c795081a)) (q (w 0xa9c25c449b947e 0x1c1c1628653088e 0xb161e280de854f 0xf1640a8a650ff1) (w 0x205458982c50b6d 0x86438f8731054e 0x299408682a7881a 0xb1620685ad0ff2))) (q (q (w 0x1cf405a8cef1005 0xe6408787551656 0x2eac37883f5100e 0x128c3ba84cd0bee) (w 0x1104223800f1882 0x20341628815086e 0xb163d982a7081a 0xb12220c94d0de1)) (q (w 0xf12162c2a70206 0x8447443c5881a 0x7ac02281ce888f 0xe642c344a38296) (w 0x43c49887548b0f 0x2c2329c2190cde 0x137c65246d982f6 0x21fc03484be8de3))))) (q (q (q (q (w 0x1f2640687078c12 0xac0a38a4b0fc9 0xc74401814d0e96 0xbe41ea82c10632) (w 0x102c41e858b0586 0x35c033806d0f66 0x11c418280b50272 0x4e61d9880d110a)) (q (w 0x5740a3c6e71011 0x203409c840d1006 0xbe603b87b2829b 0x12fc03e809f144d) (w 0x8f436e891d08d2 0x1034406815d1012 0xf56015813908f2 0x2d407880d70f65))) (q (q (w 0x29bc01583d50d5a 0x8f436e891d1142 0x1034406815d1012 0x5360a6813908f2) (w 0xecc3918be709c1 0x5760a6883d0f92 0xf560a680671079 0x57440181570271)) (q (w 0x130c59c861882af 0x543f288ef0ffe 0x55c40486530f2a 0x27c2c587b30b26) (w 0xf54356830500d2 0xb0c09c84790766 0x53441e807d0f16 0x1cea00ac15d1006)))) (q (q (q (w 0x200c23c85d70246 0xb74577880902ba 0x5343c587c909c2 0x1c3a091c139101a) (w 0x20f41d981230b26 0x2e3a00ac015029a 0x48e18c82a70942 0xb14404840d13e5)) (q (w 0x2d0c2b989c68273 0x16d4068846f060a 0x20442668bab09f2 0x18dc26486fb05fe) (w 0xcbc2448381137a 0x3c400880b0b76 0x203416083cd0876 0x20245318479054e))) (q (q (w 0x5361a3840d058a 0x4dc29b81870625 0x1ffc0a6880f146e 0xa9c16083cd14da) (w 0xbfc408855108a6 0x132437d8479101a 0x12241c089bd0d22 0x10342dd8a63065e)) (q (w 0x202c1628809068e 0x2c3c29b414d9002 0x20444078a37026e 0x1fac4de86910aa2) (w 0x200c400880b05ce 0xbfc0a684e51022 0x1bec2dd832f1006 0x298c244880d0992)))))) (q (q (q (q (q (w 0xb144048b8b100e 0x10342dd8377081a 0x176a0a6c2c51012 0x1b520abc39d0792) (w 0x15f42db82150052 0x28dc0ab8b130ff2 0xcbc40087cf101e 0x202420685bb14c6)) (q (w 0x108438b88bd058a 0x204440a84c91362 0x61e1d085b482bb 0xe143aa810b0899) (w 0xb1440482a70b76 0x178423e4313881a 0x3c4403807f0182 0xac3d982ff096e))) (q (q (w 0xd945a9877509ca 0xc4c16f843d0dae 0x17dc1c283810eaa 0x13342dd8139029a) (w 0x1f3c405840d14c6 0xb14404880d1002 0x2e2c403407f9006 0x4e61628809081a)) (q (w 0x534406843d0789 0x1fc17f815c8627 0x42c3aa83791006 0x2034189800f089a) (w 0x10342dd8139054e 0x1fe0a682c51012 0x201c03f81230c8d 0xb14404840d1716)))) (q (q (q (w 0x6140ac89e480ff 0x13cc5df41239422 0x2b7453141398572 0x51c401414d82b2) (w 0x57648f84e4828f 0x1c5209cc4f10271 0x5344f242a789ca 0x71c4fe414d9422)) (q (w 0x211215cc0d5183a 0x3dc0e742c586aa 0x299451943138096 0x35407e86f500fa) (w 0x1c9a1bcc04b102a 0x28c411685cf081a 0x79c3b1439d934e 0x37c1ce8101142e))) (q (q (w 0x1a406a814b0572 0x12c06a80fd00fa 0x4d41bc850b0586 0x187401d43138626) (w 0x2a3c24c8bc301fa 0x236406a86f50666 0x13cc18083690582 0xc4c2878c7f066e)) (q (w 0x3142180c04b09ca 0x6c4572831381aa 0xc040ca8a7d153e 0x2742d743018096) (w 0x1394025816c86f3 0x1dc2b8823e873b 0x1bd4532839d026a 0x3f41b9807d0b5a))))) (q (q (q (q (w 0x3c180804b01aa 0x654153430186f2 0xadc2d485ce86f3 0x40c58d82e10bbe) (w 0x88c572817102ce 0x139406a88b918a2 0xde40e583010e2a 0xc4c09941678602)) (q (w 0x52c0e3813902e3 0x29920b3c30102ce 0x21ba189c2b30dea 0x59c1894379861a) (w 0x139418087148627 0x48c082814c873b 0xae40bd85dd052a 0x1ac4c580d518a2))) (q (q (w 0x4cc1ce817301aa 0xc0409c84e503b2 0x65454f81708247 0xc0418981390246) (w 0x574581412382ce 0xc040b38123029e 0x4343d241238002 0xc141a941398de6)) (q (w 0x13dc27883e2829b 0x42451f876282bb 0x5c626b858882cf 0x13d456c81739106) (w 0xae627884f70ff6 0x160412784fb0b79 0x2bec0a981ef0496 0x222c220807d095e)))) (q (q (q (w 0x13c427b87fb0742 0x1c5c4ce88bd1376 0x4ac0978c590842 0x18442a341538262) (w 0xde27a84f1006e 0xe1a0c6c1a10319 0x63401881bf007e 0x19fc31f86a5006e)) (q (w 0x295c37c83310d0e 0x12f441b84e71106 0x104420c817104f6 0xae400081dd02a6) (w 0x1fec2678a0d0c8a 0x185443384f709e2 0x31642ee888b02ce 0x4ac098812f1376))) (q (q (w 0xc142a581728063 0x1a344ee817b11d2 0x30c62c84f50992 0x4c409789bb1046) (w 0xe6409c40378256 0x7bc595858f0f0a 0xf7401b89dd0bee 0x208c06184c9099a)) (q (w 0x13dc27889bb0062 0x222c0b3861510ce 0x4c4095812f0bba 0xf740f7867a8063) (w 0xde06184f709e2 0x151c09cc44f1105 0x30c01b868d02f6 0x219c27a84f11046))))))) (q (q (q (q (q (q (w 0x177444581670c2a 0xde098812b025e 0xc427a8ad919ad 0x1e120a9c4f1006e) (w 0x103421c85bd04c2 0x135c35a82c317a2 0x222c28c81531106 0x2b3445e80310bba)) (q (w 0x13dc01b87fb0842 0x4ac0978c5909e2 0x76c3b140318262 0x70429387ee806f) (w 0xda401b8199007e 0x256400081dd057e 0x70201bc4f109e6 0x13cc278803f175e))) (q (q (w 0xe8447988e882a7 0xd8c18283250d46 0x19040e0817b0056 0x143c4dd81350586) (w 0x54c42489530a22 0x27743228967006e 0x108426484cf133a 0xc44ac800103ba)) (q (w 0xaf427881670c2a 0x4c409584f509e6 0x310a018c867025e 0x4bc09581310bba) (w 0xc601880378566 0x54e2ee89f11115 0x19ac0b8c4791845 0x13dc3fa85dd1116)))) (q (q (q (w 0x2aea0b9c03109e2 0xacc05a818d849e 0x208c0b3861502e6 0x59e09781310256) (w 0x7740008ad90271 0x177444584f501be 0xc427b87f502ce 0x29b201bc03709e2)) (q (w 0x1b945474139893a 0x2b64055888282cf 0x59c23c82db0002 0x13d427882b3049e) (w 0x59e0a9880d0062 0x21220b9c5dd1115 0x27b444182cd133e 0x79c64a817307ae))) (q (q (w 0x93c56680fb026a 0x3164159842101be 0xc427984f112b2 0xdc4dd8153101a) (w 0x29dc0958131025e 0xcbc2cd8496806f 0x2e4c05589c70d96 0x14644418adf184e)) (q (w 0x5cc2a3861504ba 0x25bc506817b0212 0xacc26484cf0aaa 0x25640f38c59192a) (w 0x7bc06f81dd0002 0x59c4118037119e 0x139c2788153101a 0x4ac3ed84f509e6))))) (q (q (q (q (w 0x114c25e812f0262 0x3e443940318062 0x5c45f440378062 0x9220a9c03110e6) (w 0x7bc150824f00ce 0x2d433183dd101a 0x208c10c866f02a6 0x331a01bc03710ce)) (q (w 0x139c2a8852516c2 0xc443988370fb6 0x16c507884882a7 0x219c0a9888316e6) (w 0x13c45f482a308fe 0x1a840188873057a 0x26ec098812b099a 0x8643378705006e))) (q (q (w 0x4c4097812b18b2 0x208c6618554806f 0x20340fb84f1025e 0x13cc2788a7712b2) (w 0x129a02dc0371046 0x8ec268824f050e 0x203409a81f7014e 0x13dc27889590a22)) (q (w 0x20dc3ed84f309ce 0x222c2668963006e 0x271c2cc8489089e 0x220c05584c71762) (w 0xc4439882300b6 0x14fa01bc15d14ee 0x2b0c37387f70c06 0x21cc41b87db09ce)))) (q (q (q (w 0x16e10c87050062 0x864382815301bd 0x16c42486650156 0x1ec30a873512c6) (w 0x21cc09781310256 0x13c456c88830062 0x16e53b803709ea 0x13446138a2b0b75)) (q (w 0x139c15980df0436 0x16c4dd88370fb6 0x4bc095848d0912 0x271c01888730262) (w 0x13d42788ad91106 0x242a01bca77006e 0x103c56085cf09a2 0x19bc398840d188a))) (q (q (w 0x13dc10c8a6302b2 0x20dc3ed84f309ce 0x16c4dd803110e6 0xdc0958131025e) (w 0xde1918a4c8063 0xaca02dc10d0f1d 0x2ca403a412b84c2 0xac46c412f8ec2)) (q (w 0x54e12782468263 0x15820aecc770001 0x59e1c28acb163e 0xc41ff84331221) (w 0x5ce5ff858a82e3 0x252a0ccc0310581 0xc457141bf8062 0x76e0188b4c8383)))))) (q (q (q (q (q (w 0x4ca10dc0310e39 0xc421d41338062 0x91e01888a08477 0x1122143c031183d) (w 0xc434542b98062 0xafe01882f6857b 0x1a5a160c031071d 0xc44ba42f78062)) (q (w 0xc4e0188b668603 0x2f92191c031097d 0xc443643258062 0xe3e0188878870f) (w 0xb2103c031040d 0xc4577402d8062 0x9c60188270873b 0x285a1e2c0310e55))) (q (q (w 0xc453743cd8062 0x6a601881a887ab 0x2bfa1f1c031122d 0xc44f343ff8062) (w 0x10ce0188cf48833 0xbfa21dc0311785 0xc43a342ff8062 0x2660188098887b)) (q (w 0x262a018c0310e0d 0x29441d244498772 0xb3452a8957077a 0x12dc290801d007a) (w 0x37c1e48cbc874b 0xf264e380ab0566 0x2aba226cb190545 0x22c3054469932a)))) (q (q (q (w 0xabc1f8446f905e 0x60c29e43f1855a 0x205c15782ab0002 0xa8434182a28307) (w 0xab41578a84892f 0xab41558bc48943 0xaac1548468897f 0x128648d84a088d3)) (q (w 0x77a273cb3b1061 0xfca0efc2ad0556 0x1f425644f1929a 0x1c4425f41bf837e) (w 0x119422587b6895b 0x128440b444b897e 0xab4155844a89e7 0xaa409f8b368897))) (q (q (w 0x29a209fc839055e 0x20fa27ac2af0552 0x1bfc5a144f7886a 0xabc15584fb899e) (w 0x10fc33487788a4f 0x11bc27a8839175a 0x11a44ce8acd105a 0x1edc10c866f0842)) (q (w 0x17fc21945478fd2 0x20c441680d9154a 0x177441981df113a 0x259c362858103de) (w 0x133c26687170c92 0xaac1548421098e 0x13dc2a382ad055e 0x1fa4293883b03ba))))) (q (q (q (q (w 0x10d621a87e889ef 0x153c35181930265 0x1e4c28b852b0ad6 0x330c320454789be) (w 0x1fc457c8135024e 0x1c1421a883f0a8e 0x1fa40ee82310432 0x13dc09f883b09be)) (q (w 0x20ca21ac7e90a4e 0x1d6227bc7590212 0xd427b45278212 0x259c3db8359113a) (w 0x20fa01ac4cf08d2 0x278c35a44698852 0xaac154803489ef 0x10d427940358fd2))) (q (q (w 0x4fc26f893c8a8f 0x20b43f48231027f 0x60c41d8547006a 0x41c3bc456b886a) (w 0x20bc3058571810a 0x139a2b5c94d0ad6 0x13d441c84df1956 0xab41558421159a)) (q (w 0x151c01a882d0fd2 0x139e21a81831076 0x13d615682a915a5 0x139e2b584e71065) (w 0x253441d813f08dd 0x139c3db81830a8e 0x1fa421a8035105a 0x2f9c41e40358462)))) (q (q (q (w 0x60e2568830827f 0x23ba09fc817027e 0x4fe01a813f12e6 0x60a21ac4e111b9) (w 0x138421a88170062 0x28ba09fc13f086b 0x844037858b1692 0x139e01a819511de)) (q (w 0x10dc10c8a351065 0x23b4625883f0eb2 0x162c16c85930332 0xaa4033806d0816) (w 0x103441c8035055e 0x2adc1db813f086a 0x12b44188b5f076e 0x4fc21a84e7102e))) (q (q (w 0x1b1404f844a827f 0x205c5ae8831099a 0x4fc3db804b00f6 0x8dc150413f806a) (w 0x255c56688b70a0a 0xabc1548421098e 0x4fc4178839055a 0xa1456b853c827f)) (q (w 0x14740f98ca51076 0x1c5c37f84ff0b02 0x9ec21084cf159a 0x20d415782ab0552) (w 0xd40db82ad000a 0x20e409f84e309e6 0x20fc2ee8832800b 0x2b344b386b5113a)))))))) (q (q (q (q (q (q (q (w 0xaac1548421099e 0x20e4002882d055e 0x4fe27d883a800b 0x2d406b84651061) (w 0x182c3db807d139a 0xd415682ab08de 0x7ce26686c51756 0x20c440b865d0f6d)) (q (w 0x19841b9809f0ef2 0x17dc01a82bd02e2 0x1d4c16f8bad099a 0x7020b8c00503e6) (w 0x12c441981c18712 0xd40b880490eb2 0x103416f84cd12c6 0x5c600281f3175a))) (q (q (w 0x1a24015869f0f6d 0x10c419b88330ef2 0x1b6c21e8437087e 0x2eb416f817109ca) (w 0xd400284f903e6 0x20ea0f9c4cd0bee 0x1bfc15782859686 0x11a21b9c2ab099e)) (q (w 0xdcc53e81d30bba 0x12840158833102e 0x7cc4168359113a 0x1a8401a82ab0552) (w 0x40c3cc41f3899a 0x11943db80bd817a 0xdce15682ab097e 0x11bc30585710f6d)))) (q (q (q (w 0xdcc4188031105e 0x137c26686c51756 0x140f986f1102e 0x20b444e8833006a) (w 0x1a8415582a902e2 0xabc155813f099a 0x200426f885e800b 0xb6c3f44035800a)) (q (w 0xab415484f082e3 0x37426f813e83e7 0xabc15581710bba 0x20fa09fc0051002) (w 0xabc15485dd09ee 0x149a09fc13f1072 0x5c64b3835306f6 0x1de41b9c20f136d))) (q (q (w 0xfcc27a8417107e 0x10844ab899d00fa 0x4fc41982ad0552 0xdee41780051002) (w 0xdec00282e31001 0xd41424389868e 0x1a7437d82af0712 0xaac09f8833113a)) (q (w 0xda40df40358552 0x1b4411e41bf88f2 0x3c43108617081a 0x1edc0df81770056) (w 0x2adc23c80b501ae 0x20cc00288011206 0x20b41bd83b3027e 0xd44168541006a))))) (q (q (q (q (w 0xd6002880106f6 0x6fe0ef847f0a99 0x20cc1bb84171169 0xa163bc82ab0552) (w 0x17744198377037d 0x200401a88310036 0x1c0401741bf800a 0x255c264807d13ba)) (q (w 0x200415682ab0552 0xe2601a8831000a 0x2d0c41c84df1075 0x1b0c47b86ff0d6a) (w 0xbc1a080b508ca 0xab415782ab0552 0x20fc0028801041a 0xbe01a8831037e))) (q (q (w 0xbc04d812b0ef1 0x144008389105e 0x20ca017c1bf107e 0x27742ee812b83be) (w 0x6fe01a88310992 0x20c415682ab11d5 0x77e0178817006a 0x12c107852315f5)) (q (w 0xac0ef87b70146 0xdec41680051002 0x119437686b483bf 0x250c15e80b51072) (w 0xabc15582a90146 0x20c40028801055a 0x20fc1bd882d006a 0xaf2106c1df037e)))) (q (q (q (w 0x23dc35a88390142 0x8343db84bf0d86 0xdec0df883f03be 0x200415782a9105a) (w 0x205c01a8831000a 0xd40c141bf805e 0xa120c1c02f102e 0x1e644a1882f01fe)) (q (w 0x2774232862f016a 0xaa4419889d0d3a 0xbc40b82ad0556 0x1edc0df80351062) (w 0x77e00288010306 0x205c01a80bd1061 0x77c0c187b7005e 0x11940b886c2805f))) (q (q (w 0x60c3db81df005e 0x20c415682ab0552 0x4aa017c1bf006a 0xd6434e89dd027e) (w 0x20c40df802f0056 0xbe15582a9006a 0xbc15682af1799 0x26dc05ec1ef006b)) (q (w 0x105c41f8779012e 0x1440081f3082a 0xabc1548b36812f 0x26ac20387e88257) (w 0x93c09a812b1072 0x28c05e8249049a 0x144008097105e 0x2b3449740979066)))))) (q (q (q (q (q (w 0xd601a842103de 0x74c0dd81cf0fd1 0xac282813501be 0xaa421084b7159a) (w 0x20e404b87b7055e 0xaa441c803500fa 0xd60028801055e 0x25e26388b70ef9)) (q (w 0x1601a80051002 0xd618e81db08e1 0x2f65d6824712ed 0x2474152845d01e5) (w 0xfc441f412b916e 0x16002802f0bba 0xbe01c80c101e1 0x5d209fc65b040d))) (q (q (w 0x1ff400882ed004a 0xfc13c8805118a 0x204a008c00506ee 0xd242c040e381c6) (w 0x22ec078417189fe 0x2484628813282eb 0x1ab20c1c195153e 0x49c4e241bb863e)) (q (w 0x76e12183f4837f 0x904637801d13e9 0x24745d886850e4a 0x28fc3b041df800a) (w 0x836478899083e7 0x592123c3b70809 0x9e653185bb0902 0x137c1db83a90435)))) (q (q (q (w 0x91c1db85328437 0x444532421b8436 0x740068b9c848f 0x12dc29089570826) (w 0xa1600283a10882 0x147c27f82eb0b6d 0xaae08487568553 0xd6423282730d71)) (q (w 0x9ce00288af085a 0x46c0908bfb0fb9 0xabe366885a855b 0x14d20c6c18d0565) (w 0x14260847d05d6 0xbb60028982857b 0x1a1401580b50305 0xef422f43498e4a))) (q (q (w 0x2eb421f86d686f7 0xa5c0c98c1c8713 0x2a7c44c804e8327 0x240c19f81768753) (w 0x20f416b84e105fe 0x1bc03680670c12 0x1c9c1a785ba85ff 0x32740a085ea867f)) (q (w 0x14045870b0482 0xa6c11c83fa877b 0x10cc2478b268473 0x95404087cc87e3) (w 0x10b60a78918880f 0x320a21ac09f0435 0x1da4107858b0b96 0x1c921c6c3b7071a))))) (q (q (q (q (w 0x162a21bca7b114e 0xdca225c8611a0a 0x25420240938126 0x1176002868e86e7) (w 0x1a234c0050bcd 0x142f54007800a 0x123e00285ec88df 0x26f2250c00511fd)) (q (w 0x1434344ad800a 0x13060028628897f 0x1792273c0050bc1 0x1426c44f1800a) (w 0x13ce002893689b3 0x232227ac0050d91 0x140eb44f7800a 0x13ee00288e683af))) (q (q (w 0x2ed2282c0050bf5 0x1445f451d800a 0x148e0028cc68a3f 0x16c2255c0050955) (w 0x140de4527800a 0x7f600281fc837b 0x282a05bc005016d 0x1420f4533800a)) (q (w 0x151e0028a28883f 0x1ce22a6c005139d 0x14515456b800a 0x15ce002895c8ae3) (w 0x68a268c00509a1 0x145a041a3800a 0x122e002848a8b1f 0x65a053c005014d)))) (q (q (q (w 0x142ba4197800a 0x166e00286568aeb 0xe9223ec00508f9 0x38c4474005800a) (w 0x40e981ce81c7 0x16a60758b7c874b 0x5522d8c0b90d19 0x79c5584155824e)) (q (w 0x131c45b80df0542 0x20244f587548b6b 0x204453d88948b7b 0x1c941b4875c8bc3) (w 0x28f43c743f187e2 0xecc23845e58f7e 0x1aa44ff89ec8bcf 0x14dc0d085048bd7))) (q (q (w 0x15c20d0c30d156a 0x17b626c85058afe 0xcbc12145fb87d6 0x67c61e424385d2) (w 0x23843dd45ff82be 0x1826485824a8c07 0x24ba305cacf0a65 0xd06107834109aa)) (q (w 0x234459a85930b0d 0x9fc01182808b0f 0xf7411a85208047 0xa0600f81c284ff) (w 0x1d6a308c4e70bd1 0x269230ac0450096 0xddc236461d8aa2 0x66c0aa8a4a88db))))))) (q (q (q (q (q (w 0x66e2ba80de82ab 0x13322bac1350535 0x262314c2cd176e 0xbcc4434099813e) (w 0x13f627e857c8c5f 0x68a1abc3570e19 0x5641e780df0c26 0xd620d1c73514c6)) (q (w 0x11f2309c03d05a2 0xd5400682eb09ce 0xd56017845b06a6 0xf4047c4f1011d) (w 0x13c601787130e52 0x3461da80d1156d 0x190610485a30b15 0x88611482210b15))) (q (q (w 0x8a63358487008d 0x662322c1350481 0x147c09242dd85ba 0xd461a884648a3f) (w 0x6a2232ca4b0001 0x5be0e781d102de 0x20e7c3e306c5 0x17bc25f46478092)) (q (w 0x12ce25985b88c93 0xbde20482f70815 0x119e2908ba108cd 0xc5e2348695062d) (w 0x15c41fc82e9094d 0x282232bc48d0a46 0xf427d465b816a 0x2c006829a8cbb)))) (q (q (q (w 0x19864a7877a8537 0x218a332c1f70481 0x13622dfc79f0b7e 0x63c00043eb87d6) (w 0x19a64908000831f 0x21a21f0c3e10001 0x203a33fc7d7000a 0x1a1e40188070e92)) (q (w 0x219fc33f096d 0x60c00043498692 0x4fc14b82068307 0x81e3788000827f) (w 0x3400e832f03b5 0x12dc5318bab05d2 0x218c26687270a42 0x11043eb8865121a))) (q (q (w 0x211c3e9824283b7 0x3419f8a630b76 0xfd429084b7003a 0x21141fc84cd1756) (w 0x90e2668a551756 0x90c425833f10e9 0xcbe00685728487 0xba40c3863708f9)) (q (w 0x298c2dd8bab095e 0x1d243de4187899a 0xfe63dd87c50f72 0x12b231bcb030001) (w 0x2e9c39346898d4e 0x1104358468b8486 0x1a1c2108085133a 0x3c401286288883))))) (q (q (w 0xdc459a826b0072 0x24744ce89670afe 0x133c53185bb0112 0xb3452a84c70842) (w 0xe6e1cd800086e3 0x5160a2846f0c65 0x15ec0fb83a11039 0x231c43146338afa)) (q (w 0x199604586648d0f 0xddc166857f09e5 0x28e437744f38fee 0x11f44f5468f8f96) (w 0x2fa223ec4e70ae6 0x69194f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,297137347494770285183347638311),(2,282281462117727569246540783638),(3,220454363152390),(7,1753174),(8,2129905577471137752055272991637535),(10,986406528108871734),(13,102816619053134),(17,172627285393419),(20,208914994782253),(22,69823546729544850863652978),(23,1288079526508879883),(24,124259512541298),(26,581898317464849825275187888282),(27,70730425575202410382721178),(29,15033622624),(32,16375799922),(35,1277980),(38,1585333595798208599),(40,837756952401887281),(41,113808983597131),(43,1711496515891724378),(45,1013396787844857884),(46,136351656951838),(47,1035946125889749142),(49,9150517408498885935224),(58,193520556802128),(59,12215115830),(60,73752592536779443454320793),(61,118210050777247),(63,119309226369078),(71,25993897523210070901473286),(73,136901479833714),(75,1892535),(76,127008291610783),(83,297137951883780514666198204450),(84,927841585306673206),(85,876636),(86,136354609979506),(87,1693419988063158328),(88,11409670193),(91,123623216985037856336748558),(94,1040453024387555530),(99,65889777844154731103076358),(104,1058466323385409693),(110,1117019716348993711),(111,48),(112,916146359274931756155043266610),(113,842273747042017394),(114,70729761325728686972256298),(116,1040418382992457758),(119,157232243359766),(120,157232243359758),(121,157232243326990),(122,1008906933590286432),(123,177),(124,794715),(125,12349530278),(139,517946396431958042),(145,69823362131476081516896302),(146,14905419600110310195234),(149,15975668589030484992022),(150,136351858401432),(151,12987516754064487088144),(152,1053962173465280527),(153,12081004712),(155,517973337956999210),(156,1013430326775996573),(157,7342811701981790002521733363228768),(158,14831853648),(159,68613440133636077340803186),(161,14462490573459618586630),(162,30829305680793253087100934),(163,1008919578443186230),(166,1504313881341321286),(168,8265118744350733107257),(169,100617260679225),(170,70730646787499311108546702),(171,517967839459205205),(172,6510313552),(174,1035927981263011886),(176,120960977182834),(177,1612345298024603689),(178,981897974974726225),(179,481938492549890065),(181,70730646877534465519370282),(182,9150625516330419536014),(183,833264898855452814),(184,61484056442545548688442607980019204146),(185,9150539939142346096754),(186,252227969492402190),(187,1058466322915647630),(190,13355960682153648021583),(191,12322888959833724805134),(193,1058448727105191982),(194,123159127916625),(195,284757040333823350210204196942),(196,10994520702001000833034),(197,10994736874783114616842),(198,100609273618458),(199,102815948431406),(201,129205167038621),(203,299616552377657936594782715938),(204,14228750536),(205,450413291332935706),(208,7342497225312352008643822783381510),(209,30226724573065888517038106),(211,129204025663563),(212,98967926169768),(213,12282405017),(214,15906595021),(216,129207784317098),(217,9150643509288452178040),(218,1013423729169260689),(221,8670956121173276180594),(222,14351832620417824284678),(223,8671005642625155195053),(224,8670983143871089336518),(225,262473513392659557448776220682),(226,14832836705),(228,792729753094307879),(230,481935193209544730),(231,954876934013198478),(234,14315123789751940145186),(235,14942272545964605792262),(236,1121523315976298665),(237,554663031952743786334015184918),(239,8782565635006407006921443971874822),(241,6715096760428079038481),(248,9187537021625127215218),(249,15033565280),(252,1378133375436881971),(253,1378164161762459699),(254,4206118886174890213382),(255,12550840477),(257,100617462112370),(259,1058472918575366190),(260,12148170866),(262,981871589849833502),(263,12282388594),(264,12550824050),(268,413),(269,1058472920454709362),(270,59485062437019639940397353020015870024),(271,886440030015578486134232768542),(272,115461137539186),(273,8670811983992618975386),(274,616564265231618840321659682931),(275,70730646931632093517963423),(276,85770028081243),(284,6936868843000473018281953585455155),(285,136903762043084),(286,193520556802136),(289,69521499696976107013398550),(291,1117016414861008953),(300,69823841746828046554751146),(305,6510207005),(307,846816880043695580120248672326),(309,2332724718724998253256490438705158),(312,136901614207129),(313,2121223767992764310939437550431490913023668970109857366022),(314,100953275899579284265820174),(315,43433863667734),(316,981897974974709789),(319,265743717787492378),(320,262473513392659557448776220687),(321,136351656935452),(322,2332729673507765141262236760924182),(323,121510733349021),(332,12685099164),(333,517972787932028935),(335,1117021362931564599),(339,8634116675671562698867),(340,113652235457531251960594505),(341,1013412181410529296),(342,1612415116274950179),(343,8486511197880870289497),(344,7748465774756885626994),(345,56),(348,136903761952921),(350,960673812940915499691307376719),(351,986402131404865678),(352,8523382168583801094294),(354,100953571006960863132860430),(359,1116995523670302840),(361,63779392602162),(362,120960977641626),(363,1035946125620854898),(365,47),(366,1040449725651321031),(369,1035948325248549047),(370,74961887160650264221007992),(374,247614305093061503704348508170),(376,14021155919491226230882),(378,127243279833567804797796360),(379,968387732626915470),(380,12214255646),(381,9150422813659485626426),(383,8486488680432690905202),(384,1013431426891784399),(385,1049465171444301974),(387,12322861938235893014542),(391,8670987648019868377263),(393,6899906535768945041562),(394,129207784415402),(395,32039854976035746496987142),(400,9150593986729276547159),(401,986406526230118514),(402,986399382491603098),(407,23576673127328011293679626),(409,120410684514446),(411,113813212414094),(412,7896134288640320413774),(413,991329),(414,118761685475478),(415,3579064714900919279638),(416,108208011264811073905942598),(417,1058470169796796570),(418,7181451306),(420,86446866914381592246206495),(422,837756952133451792),(424,104575441073425443669098511),(425,1504246261309063238),(426,3724613747799689189566023328769629919654436891),(427,1040432131384664214),(428,1504245711217672206),(430,788217356300238993),(438,427413596501821668989769849068161033666600),(439,102815746965618),(440,2332732150294759442171193404440607),(441,118761685926041),(442,1116992773750390814),(444,9150566911256583331915),(445,12765561280206480253002),(447,13356496664934795034666),(449,1117016413317300240),(451,8302003222002040750194),(452,1040455773166624921),(453,128657558978711),(454,118209782210674),(455,986406528176308338),(456,932341891298746414),(457,932338592024764462),(458,819742001720664094),(461,1058470170803527726),(462,123709890977992),(465,1522266157846528083),(466,91268994965550),(468,581897712522198554209873543283),(469,571994192503022884788084400151),(470,120410819158130),(472,14295916658),(473,120410953375858),(475,14430134386),(476,14698569842),(478,51509958133631061579194132508990234634),(482,1121520563573293170),(483,7453326878971850571822),(484,540494634628710434),(485,202324166148144),(486,103916399558813),(487,6510018591),(488,12148154512),(490,995414828620832910),(491,13208413755560050876454),(492,134705007009907),(493,8634085150470546735193),(494,3959832602),(496,1121523314097201198),(497,116562259992721),(498,3579082731498989117471),(499,8523287577596651708530),(500,103366643654770),(501,1012735900725291188677219991575),(502,8633567165039774171176),(503,1504255607157866510),(504,319901816720906870535434266008458533003278),(505,1540279456911474758),(506,1540279456911474710),(507,1504255607157899278),(508,569518312424578215683681878046),(509,1540278906820018198),(510,1008906378196746294),(511,842274846687944858),(515,517946396431867929),(524,8523382166934332252302),(525,846825948315481241548315213846),(526,13208337187768711716937),(527,15052993577442018426905),(528,420),(529,1117016414861123641),(530,100953275899617767240359950),(531,9150422813660022513722),(532,8120623152),(534,1040432130981879922),(537,1058466322848104590),(538,1058472920454783090),(539,544983387358879758),(541,120410819068061),(542,1121523315238363340),(544,569518312129322200471960215577),(546,12765628834200219279389),(547,104576326557677773400432651),(548,1053962723153625202),(549,614086269569757256611876192370),(550,175932464824350),(551,8121114731),(552,1040455773166624934),(554,202317119479825),(555,15385386260885707923482),(556,78621188546589),(558,14942407690241203429452),(559,1558296054712647754),(560,1558361475721682970),(561,1558296054712582170),(562,1053944578527313966),(563,7969961764346052993050),(564,218255339896838),(566,8080619713538147213326),(567,222653386407942),(570,990912328102002771),(574,479134189942247728222914736001256807022598),(578,7785373773),(581,1010265461218782103424949542941),(583,224852409663494),(585,130872677099352133174812694),(586,118209782366374),(587,792376530062711697818893344814),(589,12214992950),(592,123623216985037856336625674),(593,1040427732532715665),(595,193520556769360),(596,12618009843415447429145),(597,555396320233986056471815510634630555992074),(598,1747451636638908488),(599,12618090910408166268998),(600,193520556769297),(601,14021219025409132101688),(602,1855549573440340016),(603,2080555022),(604,963870386419859479),(605,252227969492369422),(607,1837523629186318408),(608,1769969634775760968),(609,1288061931101593622),(610,950380),(611,432),(612,416),(613,11437499272096421175334),(614,428),(615,424),(616,30226724537062931430776866),(617,827043686533867342118183862342),(620,123624987840968476691021847),(621,194621209362531),(622,194621209395299),(623,129208120270962),(624,15705358563),(625,15436898419),(626,15705333875),(627,213857293385734),(632,5800994477726347653479185984512024),(633,58492806401818339813118526114301755423),(634,247617025508246573941046968348),(635,4021768550023289962530),(637,15089702383366206349318),(638,111829918476949987696984103),(642,8276050092462848744593839612354630),(649,15704653930),(654,7626485627525405692322357379924002),(655,247617327739620395210714185762),(656,2080587798),(657,1837523630058872904),(658,1842031078177906722),(659,14351814606019314769930),(662,1288061931101593614),(663,114860719424482289627127837),(665,222853085496281290389990891535),(666,481935193277063238),(670,58830449360938),(671,1657383493724545103),(672,1053960524197716082),(675,264949393729511754428645105690),(676,8670987641972487217325),(678,16616546745664767841152857628687286278),(682,3959832618),(686,1058472916629209118),(687,15906472108),(688,193520556793873),(693,297135835857889432578000748568),(695,123709487775768),(696,15052993577442018517068),(697,23575750736071234615853062),(698,752164366870962246),(700,108203104070562660382826534),(703,1504253408134668358),(705,8043465012764586795031),(706,4243233075995502854223),(707,7627032830268672713271571842261071),(708,544998783407841367),(709,134154512908402),(710,55497419007054343473973257905663180870),(711,15054128486197920202831),(712,124258908258418),(717,6368924221388166768519781139169286),(719,36271980932531419846418466),(720,136905641074802),(721,136905640812658),(722,102816686727327),(724,981886983817388059),(725,886440030015614541323556929566),(727,1040434330542137494),(728,32438411845661),(730,16644489360),(733,6510280784),(734,12987516734273277886518),(735,8265123215508593377328),(737,83572547788824),(738,128652524994609),(739,127008761389254),(741,136903627563122),(744,14316384944993705164834),(745,7181500496),(749,63779392733266),(752,1441288235905368170),(753,1035945575932575886),(754,1008893188419223582),(755,990912328974418034),(756,14315123789751604543522),(757,108206793631067477715124262),(758,454633859523945113938808465196840642691095),(759,15089887040847405711394),(760,3375152),(761,3449143),(762,59380138106927),(763,3514655),(764,3547451),(765,55497297305169081291358455224223416343),(767,34458075464566542386470955),(769,6937153602761295863205643621220374),(770,21475827737),(771,1414180314733232159),(772,100616455241776),(773,3813583975953095399874167421898407295639011343),(774,916150590515489558540430229534),(775,3318043),(776,30225064149929771279663110),(777,12322888955435275247623),(778,788217355561451536),(779,3383583),(781,69823399137573463825432678),(782,58829979639850),(783,1612398074918617126),(784,118761685704818),(785,14499591230488700059682),(786,3579078221850168516630),(787,1008919578711621690),(788,463918595677175822),(789,66528238952536),(790,53332421509168),(791,297137347494792792734781767714),(792,1013393482733314071),(793,916141522391061676920597569591),(794,8560329705974532849870),(795,8523413693231168675886),(796,3186987),(799,3350827),(800,136903292002418),(801,108207347195519275251580986),(802,1396207697397170198),(803,113809185431598),(804,247613398103517349159771635746),(805,3186995),(808,3219787),(809,123707273224246),(810,1117021357562339383),(811,1010265470147019751397685649430),(812,8707921672960638025775),(813,8080110801832988860438),(814,123615579906890551015989263),(816,1013423171090743320),(817,63225878470682),(818,93695994163116321102151711),(819,8265136754352538648718),(820,842268248410013742),(821,8121114716),(822,517972787932512298),(825,3288653839),(826,53332421484570),(828,6979977264),(829,134155586650226),(830,202317320953873),(831,569518308734706944349917405206),(832,8080583733670604152890),(833,6368961373795883984928796530057262),(834,1288077325875011610),(835,8265123232001669980187),(836,1526775254897754184),(837,69521499697014589987938326),(838,3959767066),(839,9150404802560047906846),(840,1008926173902413854),(841,43432789852177),(845,70730646958599258543751206),(847,10551974489564368805902),(848,3514703),(849,1062978720179241074),(852,66527366414392),(853,108211921663782136115421222),(855,8265123216608574701598),(857,129207784661194),(858,1612355193965133894),(862,3383643),(863,12322888965331752706122),(864,1008921775722152029),(866,3514715),(870,8486511163792654278743),(871,481935743771099215),(875,1117019716349255887),(876,9529860139),(879,1504280895992488006),(882,14161477815),(883,6510280783),(884,120960977658043),(885,1017933926604423282),(887,66526963761208),(891,1008926173902274590),(893,3416427),(894,50031738740758),(895,3481963),(897,7248412720),(900,50029859676174),(901,11437373169657520209951),(902,1040432681274695830),(903,134154512687218),(907,3449203),(908,1117016966630621298),(909,842273746773524594),(912,96768432914478),(914,1288077325875011598),(918,208914390720603),(919,10551947485560401289245),(921,96768164479022),(923,66528238960695),(926,1288072926217814033),(927,124259109585010),(928,34458075451054643992690728),(929,614054529363309102598229131288),(930,32039412254177977467748358),(932,4243215057748501389391),(935,1630431714076123171),(937,127008023109787),(948,101167351980146),(950,70730425516595134570651674),(951,9150296712869919252510),(953,127005942538286),(958,21476729015),(966,120410080764018),(969,1121520564580032626),(974,134704403030131),(981,124259512311922),(984,571992983282041853086264336499),(993,118209849516213),(1002,6368958896100904042723409526079528),(1008,134153036587122),(1011,1445719259778662482),(1013,1121523315976560841),(1014,100949106403997718168084494),(1017,1585320401255915597),(1019,193520556802127),(1037,927827294809759832),(1044,842274297670320242),(1054,986407080079573106),(1056,12987489696179685089360),(1063,101167351930994),(1065,8043744286519219970071),(1067,1666451723256750181),(1068,1288112512663248927),(1071,124259512279154),(1087,15167873138),(1095,842273747041992818),(1097,1121511768352768114),(1099,1121499123700424818),(1101,1425552),(1103,196819561537571),(1105,777516413888008653463013933100),(1106,287),(1108,884828),(1109,1117019166458323040),(1110,67963150245877619886192060354712141858),(1112,450585),(1113,932357836364963985),(1115,3547457),(1116,8375664084311025746090),(1120,846779546565034098),(1121,123313975794438577060413468),(1122,436897547668733966),(1125,7018293144695921463842028973703194),(1126,70730646661362233630933022),(1128,1693419988130259032),(1129,8486484160886587252763),(1130,1121520566325100658),(1131,3394610782210705539086),(1132,1053962173465280654),(1133,990912329042026610),(1134,124259243876466),(1135,8671005645374336917646),(1137,3579064711049407315990),(1138,517964540790104090),(1140,12765664862997775466522),(1143,1058448728514576498),(1146,968391028141899890),(1147,3481959),(1148,458800),(1149,8486322015906839584791),(1150,12765664863547799822362),(1152,111829881547431942942285874),(1154,972895731106570441),(1155,1040432130981847154),(1156,124257364795506),(1159,1044962121573064870),(1161,25503178859),(1162,14026547292),(1164,100616455315570),(1166,3547423),(1167,1058448728514674830),(1173,193520556769359),(1174,101167352135703),(1178,369),(1180,1116994972370288697),(1181,103915862761628),(1183,1013423728900579470),(1184,544759813907237043329574289551),(1185,968374535870169230),(1187,1040455770481967273),(1190,343),(1192,1058442131310518414),(1194,50031738740750),(1195,47834259308566),(1196,1044962122311065775),(1199,21475827765),(1200,47832447049754),(1201,3514721),(1202,2891824),(1203,3481935),(1204,111229809408600771780157470),(1206,9596821530),(1207,3416379),(1208,842268247806033966),(1212,43433863667738),(1213,8043496567099238236206),(1214,101167352111273),(1220,199018785882147),(1221,1053962723422486682),(1223,175938504687671),(1225,3547184),(1229,10588822941716789379103),(1232,1116992773615460380),(1233,8043708259925788049435),(1234,486447589735653418),(1235,842272098311438490),(1236,193520556793944),(1237,1040432131183337622),(1238,9150593984536427307062),(1239,199018785882154),(1240,3416445),(1241,1117015865104793657),(1248,67707889516604968001536096),(1251,950379),(1253,1062978718233223343),(1254,932341340804694166),(1258,26391433494542),(1260,3383631),(1261,8486322025807343861928),(1262,3416411),(1264,968388282987126926),(1266,8634085152673193787434),(1268,1040432130981970062),(1269,193520556802065),(1270,1612355193964904486),(1271,8301998703555718029335),(1272,991287),(1273,14026547288),(1275,8633787858466026315806),(1277,8634112177563386011744),(1280,8265123215508995563547),(1281,6510305360),(1282,2621617),(1283,8486340030308973068315),(1284,8080367511959618904086),(1286,3481969),(1288,123159933321309),(1289,129206173802669),(1290,13208386729564038815782),(1293,120410080493651),(1294,7018293144695921571928420030791706),(1295,3039553),(1296,103366643867802),(1297,12765664862997775114269),(1298,7785381944),(1302,1121523865061097589),(1304,102816753819802),(1307,8634112154473641828406),(1308,1116992773749678110),(1309,1008892638462214160),(1310,6510215197),(1311,17),(1312,1116979576859156510),(1313,3416435),(1314,828762947891413043),(1315,1666398390298755122),(1316,128653464543262),(1319,8634112156672665083962),(1321,1053944579802652841),(1322,463919145969901590),(1323,1657391190574424112),(1326,66528171884636),(1327,1657391190574424111),(1328,1116994974383554617),(1329,6510313560),(1330,136351656902713),(1333,8043483056850581823504),(1337,113648177664750485791768606),(1338,15089887043596923052066),(1339,174),(1340,1008926173902381086),(1341,21475827767),(1342,1058448728581857422),(1343,58830382399567),(1345,70730646931632093518160014),(1347,824254950418817166),(1348,120410953302203),(1349,30790016974870),(1355,103915594293390),(1356,96218677321870),(1357,1117021365884239977),(1360,13355960682153647882282),(1364,932346290217803935),(1369,11141234737),(1371,1058466323049865370),(1372,7416487435123968778406),(1374,25502244956),(1376,208928684867637),(1377,58830382293040),(1382,3449191),(1383,103367400792108542871592982),(1384,968375087236792473),(1389,120410617782426),(1391,1414162721943052317),(1397,436899197472956447),(1402,1441288234830872631),(1403,123709756686490),(1406,128657893728352),(1408,199025228603490),(1411,202317387866183),(1413,185),(1417,1116992770998689846),(1419,129205234262191),(1420,86871082672158),(1422,1711496513475805238),(1427,1058466322915647686),(1428,981863890114289680),(1429,1288077324264357913),(1432,10552181678238582693913),(1433,981897974974750798),(1437,53332421525578),(1441,199018786078794),(1442,14316384944985584926754),(1443,262473513392673069347169959946),(1444,134702725243050),(1445,6368939089060275454118814315561000),(1447,1040449725517127830),(1448,544998782937727005),(1451,8043618185727237677083),(1456,1657384043413250121),(1457,8486475169637500305608),(1458,990912328102273181),(1460,1116979579207491614),(1461,1657384043480358991),(1462,9150553435097082044446),(1463,968374535332282392),(1464,529893348768790964247219265566),(1466,10604380190),(1467,12322906976431257542670),(1468,108203325485547936780312655),(1471,101167351095319),(1475,7600878292671192621082),(1476,58827831894042),(1477,6510305368),(1478,14497276083),(1479,14765744330),(1481,202317321011280),(1483,120410617364555),(1484,118209849516210),(1489,66526963753040),(1490,1040432681274720431),(1493,3514711),(1494,127008090284239),(1496,3547447),(1497,8486434619096563007647),(1500,8523364137141049614495),(1501,11437499272096421175318),(1502,1711434386572664924),(1507,104576326557677776622018591),(1508,1053941280395296874),(1509,1121530463204868153),(1511,927840490828922958),(1513,1121523315976626377),(1515,8486430115490425069607),(1516,972895730301067417),(1517,109416420787301503696896074),(1518,1035951616198672408),(1519,1121523865060548665),(1521,129207784661199),(1523,129207314800791),(1524,794716),(1527,129207382008015),(1528,63229100089386),(1529,120960977617053),(1531,1630361895557636173),(1534,127008761258150),(1535,136355885252797),(1539,129207717552333),(1543,128656685768782),(1545,21475295273),(1546,1117005969499996217),(1547,202317119479885),(1550,12617998506),(1555,1842027226665984034),(1558,7896044219949998620695),(1559,247605539200129040543652315146),(1565,75264229494205337832972438),(1572,114363101986891),(1573,1058459725644292241),(1576,102816485294234),(1580,1035926881885814886),(1584,8080642292014457733263),(1586,1053962166686457949),(1588,1711421190150955037),(1589,1058448728716075162),(1590,113648177664765879021682744),(1591,11437373169657520111647),(1592,1058449279075868826),(1594,120407194804366),(1596,32039412254177977467789318),(1597,124807925784691),(1602,981883686357368922),(1606,1040428282691272873),(1607,1288079523287638030),(1611,120410617757847),(1612,94911671576630320557309996),(1617,927827291655610446),(1618,129207784399023),(1620,1711496515086417998),(1624,9150593984536695742522),(1631,7896044216647773003834),(1639,118210050850999),(1642,120411020517559),(1645,116010759012502),(1646,2031713),(1648,927828391167139870),(1650,8671005662968670707854),(1651,203417369329699),(1652,282280554095039643588458012712),(1653,120410617757789),(1654,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460170 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d42b88089091d 0x11d20c3c187050a 0xdc4401447588f2 0x22c405808b0f9e) (w 0x21a447d82848d2b 0x212a34bc7c50fba 0x14143fb469d8dce 0x1a54345450587d6)) (q (w 0x139c27584ac8d17 0x5fc26b803d09fe 0xddc279857f0622 0xab43fb82cd0d7e) (w 0x1a5651f875e8aff 0x1ef43e383a10b09 0x125a2c2c7bb13ee 0x13244b782190cde))) (q (q (w 0x201c5118794892f 0x4342d446a58ca6 0x1ab616d84968d4f 0x2552358c6530f29) (w 0x1ffc5ab8187088e 0x339c26686c51012 0x61e1d084c91486 0x22c34282850d0d)) (q (w 0x290c42b8ce7030e 0xe8426684c90bee 0x1a1450e4187801e 0x111e0b7870c850b) (w 0x21c435cc3c910ed 0xf2443546bf8fb2 0x179667085e48d87 0x202c3e783c91021)))) (q (q (q (w 0x224400288508d93 0x90e12184150fc6 0x1b821f5c3eb0ae1 0x135426e858708ba) (w 0xd5c2234587982e 0x4443ab4447829e 0x1b564058b468d97 0x1f4045821b001d)) (q (w 0x214453d88028437 0xbee08682fa8db7 0x26a2370ca6b0ec1 0x2022376c81f1962) (w 0x2ccc5f446f195d6 0x149e29385e88de7 0x12d60f383850969 0x124272854313d1))) (q (q (w 0x111a37ac1b501ba 0x19bc015861710b2 0x5d606182a502ea 0x20ac53086ef103d) (w 0x2eb416f81c0854b 0x111e22380008383 0x185e0fd846f0c9d 0x193e00084df01b9)) (q (w 0x1ffa377c9b30565 0x22dc41586f994f6 0x123403a4701898e 0x107c2c7470786d6) (w 0x96e383825b0bde 0x62e0c5846f0c79 0x201ac0350649 0x1c1c2b840dd81ba))))) (q (q (q (q (w 0x148401e86d109f6 0xcfe25b833f0432 0x79401c803d0a99 0x107e06f84b703c2) (w 0x2240de825d03a9 0x9dc4bc80df0566 0x336c0368ab683ab 0x1b65f3814f1356)) (q (w 0x91e2da82470565 0x336a13bc5df012e 0x13b45b544018802 0x47c2aa44eb89d6) (w 0x18f604481bc8b1f 0x19bc05c827f0541 0x21c079470d8432 0x196e32d85208e23))) (q (q (w 0x197625b865d0a41 0x202c3e782150a8d 0x57c05c870d15be 0x17e415980df1342) (w 0x179c0074713898e 0x11cc26d8b008bcf 0x148432e80b50dc6 0x126024841889b7)) (q (w 0x1066415844f104d 0x218a38ac257053d 0x724000471d8eda 0x4d412785ea8393) (w 0x17ae02f8cdb0dca 0x30c0de88650bd1 0x4d433986088e47 0x2b3417b82c313da)))) (q (q (q (w 0x31e2304c02b0842 0x244728bc7065a 0x1c9e01c80f0865b 0x8643378a7b101d) (w 0x1cae568800e8e53 0x2d2c28e878103de 0xf0c127825d04c2 0x202438f85f903ca)) (q (w 0x131c06f866b0566 0x146426287370432 0x21d416d85950c56 0x207c3ec887110f6) (w 0x1cd613b853119ba 0x155e0c085570a71 0x154439bcb610a45 0x225455e87398a4a))) (q (q (w 0x1c1444487e31122 0x65a39dc2190e62 0x257c2ea844f0fbe 0xa840af873b0b2a) (w 0x864337873101be 0x19220cbc73504ee 0xa40af8bf7077e 0xacc335895f0552)) (q (w 0x1c7c3988acd0df6 0x132406f85db0cde 0x21d42ca82190842 0x21dc3ec887110f6) (w 0x9dc39a819713f6 0x6040d285388053 0x16c4140852c832f 0x62a140c4cd0bee)))))) (q (q (q (q (q (w 0x6e40cf801f0012 0x16c4261852d023a 0x50a0c5c4cd0bee 0x77431186b50026) (w 0x1e1c26b83d7032e 0x4e3c487830ee2 0x14c40c5810f008d 0x20ac06f8a3f0ed6)) (q (w 0x146c58384fe821f 0x14945fb8597097e 0x154426b80ab138e 0x23dc37f810f112a) (w 0x224426780df141a 0x2912087c8890fc6 0xe644f68a47026a 0x26c5ec84050586))) (q (q (w 0x156c092845d001e 0x298449c825f0ab2 0x16e4262895f049e 0x19bc38f8acd0e2e) (w 0x8642108519081a 0x20843e888250c56 0x117400741438b2a 0x1e1c2b788d1024a)) (q (w 0x117439541978ee2 0x4945a585b703de 0x13b43ee82db0ac6 0x147439541b9834a) (w 0x2d2c44f83c303de 0x6e416d851911a2 0x1c7c0c580470ca6 0x131c2fc8421159a)))) (q (q (q (w 0x97412b824f02be 0x19ac19a84ed0566 0x165410c87310baa 0x65c2a880df021e) (w 0x17542768335034a 0x1cc40af825d04c2 0x37c159866b0e3e 0x43c0a185950432)) (q (w 0x151a014c2770052 0x1fda087c3dd03ea 0x21d20a1c37706aa 0x3b4002418b97ba) (w 0x27840cc41978c52 0x7842a641a587c6 0x6e606f803903ca 0xf5e4a88a870265))) (q (q (w 0x4c60158a830261 0x17c1a0839906a1 0x108456684cd0d8a 0x103423c88da86a3) (w 0x2fba1f1c92b0fee 0xaca22ec04d08f2 0xaca261c81504fe 0x37c34683dd0bfe)) (q (w 0x21bc06184c30462 0x131601488891056 0xcec3bf810d0d0d 0x28430444ff84c2) (w 0xedc22586208a3b 0x112e19d8687041e 0x17dc03e835101e1 0x209440e84cd0a42))))) (q (q (q (q (w 0x1314225818d068e 0x3c21a8c2770052 0x206426685f70a3a 0xd440c6844b104a) (w 0xa426282770896 0x19bc53d8b5686a3 0x19bc37c444b8432 0x97c36a451d8432)) (q (w 0x37c1508a7b0d1a 0x14c44bc80390a3a 0x3c410c866f12be 0x13342fb84c50896) (w 0x280c40f451d86a2 0xc6c1b18369070e 0x2043bb88f50332 0xbdc16c881d0ffe))) (q (q (w 0x7c04742f780fa 0x29ec34682610f9e 0x147436d82f70542 0x1484078802b0012) (w 0x133433785f70896 0xa41ef83510432 0x14642c3408f898a 0x208441282cd0c86)) (q (w 0x2eac10c871f0e0a 0x3c2108acd099a 0x22430b8b4a85ef 0x2194002825f03aa) (w 0x2fc06f82a110d2 0x14c415682f70186 0x1084566800f0052 0x19bc4af84c70bf2)))) (q (q (q (w 0x131413b808f0432 0x213c49c42f78462 0x150c33d431b849e 0x23e463680b10b26) (w 0x1c7c2f1820f0636 0x37a18dc02b0432 0x2240eb812503ca 0x17dc007831b01e6)) (q (w 0x2084337895f099a 0x37a0ebc2190fa2 0x75e40e81d703c2 0x75c06184ff0541) (w 0x3ac2d482f71346 0x23c10c866f098a 0xd020ebc02904ee 0x1f42108acd059a))) (q (q (w 0xc6c40c42f78a42 0x17dc078882505ee 0x75c0c6800f099a 0x75e13b808f0052) (w 0x1c2c060814103f9 0x1ffc530868518de 0xa413b8825103a 0xf74674868c83fb)) (q (w 0x29ec12f8b571016 0x75c0fe80df0542 0x19bc2fb85f312be 0x3c10c84cd0842) (w 0x23e01484c5011e 0x1dfc353833b0d0d 0x30c43782b304c2 0xbec52a41d7831a))))))) (q (q (q (q (q (q (w 0xbee186862901da 0x1d5c29d83050369 0x7840f281e7185e 0x154452f8a570002) (w 0x16a406082fb1346 0x2074410870501d6 0x864337882b12be 0x734086879685f7)) (q (w 0x206218dcb2b0eee 0xbec078831b0262 0x209440e88270dda 0x17dc10c86d1001e) (w 0x132437d81d7099a 0x75e047827706a2 0x11fc5c5840d08cd 0xc6e0eb870085f7))) (q (q (w 0xd065ab80c315e9 0x242b984f1100d 0x2e2413f811f003e 0x14841ee868d01e2) (w 0x2994052834103c6 0x17dc1ef831b0542 0x86433785e1099a 0x7f200fc1d7011e)) (q (w 0x1bc20f1c82b12be 0xd0434288070ca6 0x7c00781e30e26 0x19bc2fb85f30bc2) (w 0x75c10c84cd0842 0x24e4159401f811e 0x1742047c3230136 0x94044847309ce)))) (q (q (q (w 0x114c0cb8005060a 0x2d410c87310cde 0x65e1dc8ab68137 0x65c0ebc4e110bd) (w 0x23c007809b1032 0x2084014801f016a 0x23e13b88250fa2 0x26e01582ff0645)) (q (w 0x209417b8ce51031 0x1f404d800f0056 0x148426685f701e2 0x174c02a86ca832f) (w 0x207c2a8851914ae 0x30b40cb88270676 0x1484078807d0136 0x133438285f7011e))) (q (q (w 0x3ac00f80290432 0x15613b88251056 0xd641958025062d 0x2d41c7408f82fe) (w 0x3b4044808e8137 0x1a844288243059a 0x21ec44887e3099a 0x564198857082ff)) (q (w 0x11e425088a914c6 0xc7c21984730056 0x2d4229853102fe 0x222426685f7017e) (w 0x3c0eb887b0fc6 0x12740b0417f8136 0x5fe05c87ad02fe 0xab4002824310e9))))) (q (q (q (q (w 0x32620cbc421159a 0x7ec2aa819f05b6 0x11a4003863b0c9a 0x37c15681970112) (w 0x131c2fc8421159a 0x2112003c2b304ba 0x1e11880070676 0x11e4079863d1689)) (q (w 0x11cc3ec88710056 0x1c18f845d0866 0x2fc05a84530a62 0x86439886d10cde) (w 0x3c0eb84cd0bee 0x62a003c09b02fe 0x108456682ad000a 0x13bc27685d48317))) (q (q (w 0x62c5bf8b4a832f 0x93c26385f902be 0x127426d418b8566 0x114c0758005140e) (w 0x78e2108acd055a 0x80c2f4819d0265 0x92c12481bd0292 0x62c0f1807d0112)) (q (w 0x114c15681d50002 0x2b3406f815f0172 0x93c26486fb0842 0x12f4159826104ba) (w 0x62e10c8731032e 0x17542eb833509e9 0xfd417584110b66 0x1bac38c839912ae)))) (q (q (q (w 0x12dc015843309c2 0x65c2668bab08a6 0x9220cec2190e62 0x19840ce807d041e) (w 0x98400384bd0316 0x3c159824f02fe 0x9dc05a80b90136 0x1e02a801f0052)) (q (w 0x8540cf81970e81 0xf74346815f0e62 0x1c06f82190566 0x1e014823100aa) (w 0x1c0202ac533096d 0x254191409b800e 0xacc00a827f016a 0x2144219871482ff))) (q (q (w 0x22c39280050056 0x114c3f18891102a 0x5fc00784cd0bee 0x1c04d82b314ca) (w 0x62e014801f04ee 0xe6429182e907e5 0x11e407684710942 0x26b40268ba31412)) (q (w 0x29ec3e786530dde 0x2e405f82830316 0x17dc368866f016a 0x1cc40cb84cd1756) (w 0x29940bf800f0432 0x7c003809b0566 0x974674401f8052 0x130c13f83dd0d1a)))))) (q (q (q (q (q (w 0x57c3988197003e 0x26c06f82190566 0x4ca003c029000e 0xac219401f8442) (w 0x1a143928029816a 0x118c0d385d8809b 0x9742ce84b28137 0x255400481b882ff)) (q (w 0x6e20c5c809083e 0x62c431419d807a 0x207c3ec8871108a 0x69e49a84ea8317) (w 0x17e440c81f70c0d 0x2a40b284c706ee 0x78e501881c83ab 0x1b4420286bd08c1))) (q (q (w 0x3c03a807d00fe 0x2bac23f86250cc6 0x94439140758186 0xacc0f281e1010e) (w 0x201c33180df083e 0x78c0d380750fae 0x7ec03a884283f7 0x25c0c581d503c6)) (q (w 0x62e1bb881880eb 0xbac1798b9309a5 0x1bca0eac6510982 0x94c60941fb86ee) (w 0x80e01e871083fb 0x107a0fdc1fb1405 0x88640e88650fae 0x16b4110821b0d85)))) (q (q (q (w 0x201c43287d7000e 0x25c03a81fb1086 0x1bf410d86b883f7 0x1f6443888631012) (w 0x1d404b81fb103e 0x1f0a03ac0070b5a 0x1a8404741fb84d2 0x88605082d6811f)) (q (w 0xbea121c18b1405 0xa0e121824b8186 0xaf4168802f09cd 0x16ec29a81590bee) (w 0x20640c58827099a 0xb4641087d1104a 0xbb42478571095d 0x11ec0108009065a))) (q (q (w 0x2f1c37e89550cea 0x14c412180c307ca 0x339c26686c51756 0xba61d084210e2e) (w 0x15c434e82c9095d 0x84004848f097e 0x1bf44aa867508f6 0xb4406183e5178e)) (q (w 0x1c5c42b8ce705d2 0x13342108bab0d8a 0x1d4141800f0742 0xbac26c865c8013) (w 0x2fc12d842b0956 0x6340f281e10d76 0x37c150870703aa 0xf0c43287d70b5a))))) (q (q (q (q (w 0x133435085bb02b2 0x19bc29884f30a62 0x1a8410c87050da2 0x2f7a141c7d7099a) (w 0x174c4e382a10a2e 0x3c209857e85a3 0xa0c168886a85d3 0x8642dd866f081a)) (q (w 0x207443481651086 0x2600380750012 0x1b7448e827501e5 0x3a13ac6d113b2) (w 0x90c110828395d6 0x23a121c00900ea 0x634166808901da 0x884007867f099a))) (q (q (w 0x1f5c421881d0a62 0x16b41e4408f90d2 0x21ac3eb88650443 0x241218007011e) (w 0x63440f400980ea 0x78a004c0090d0e 0x92c14140758316 0x6e4212408f80ea)) (q (w 0x1034350807d10a6 0x16ec266841f010e 0x21940b28843100e 0x2403a808f0fae) (w 0xcc51d87a0811f 0x20244e089550e1a 0x23c40f884510c6 0x19e2004c0eb0012)))) (q (q (q (w 0x100428a403383ba 0x12242cc84d0811f 0x211c3e983c88487 0x3b40c6424b909a) (w 0x2b34156887d067e 0x15c41b842838842 0x2b3417182e885db 0x10841e186d10d42)) (q (w 0x5642dd8219099a 0xba622988250316 0xb8a136c26d12f9 0x12da17fc009012e) (w 0xc5e26686a1060e 0x65c176431b8506 0xf401c848f0e0e 0x86439886d1062e))) (q (q (w 0x108456682ad0636 0x2417482ff001e 0xb8c00442e9812e 0x146c1c082f48637) (w 0x148c00b85710592 0x28fc5f481e5091a 0x6f427d85fd01be 0x12dc07880890106)) (q (w 0x1f4c40c88471096 0x5e26685f70842 0x15cc32b829b1159 0x6340f080bf01da) (w 0x5c06f8a3f17d2 0x1b443e98847036e 0x2eac40c884b0432 0x3c26385f9099a)))))))) (q (q (q (q (q (q (q (w 0x29dc04b82e90636 0x1b4400483e3002f 0x141437340838432 0x20940c582cd000a) (w 0x1a8410c86d11042 0x108456682ad099a 0xb342f68004837b 0x1b9c3fb84eb0506)) (q (w 0xab40de831706ee 0x1a845668083001e 0x133421086d10e0a 0x5c04b84530432) (w 0x58465140058012 0x5c0028be908f2 0x1b645f840058012 0x159c1a9401781be))) (q (q (w 0x11dc09a83050a06 0x93c05a86e501f6 0xb3406f82a1031a 0x1a8456682ff001e) (w 0x86433784cd0842 0x207c004809710ea 0x1482002c005108a 0xdac245405580aa)) (q (w 0xe4305848f04d6 0x1a14101841312ae 0x1a2c166808b0e4a 0x1f4441288190ffe) (w 0x86436880eb1042 0x20e2668bab0bee 0xcfa0b0c881092d 0x864398808b032e)))) (q (q (q (w 0x13ec393848e84d7 0x1c1c19f85710112 0x9ac407880b0d16 0x86436880eb055a) (w 0x108456684cd0bee 0x6e427d80f08507 0xa6e26685f70406 0x31ec0e88543192d)) (q (w 0x11b420284030056 0x1fc164c3b509ca 0x122400142e99006 0x27542ac87f705e6) (w 0x7742fa82750022 0xe1ef803f0066 0x25423882870225 0x3ac1da840500ce))) (q (q (w 0x4174801197a6 0x1f3c03f80a90006 0x13e400485ad1006 0x2001c007000a) (w 0x189c16d840d0592 0xfe5e582b28067 0x33aa04ac4030a0e 0x103411d823d063a)) (q (w 0x16042c98399012a 0x86436881f70afa 0x139426a84210e2e 0x2540198818812b) (w 0x189c20680108067 0xc00380090066 0x14c40d386ac8023 0xb6c16881608067))))) (q (q (q (q (w 0x2561bb82190cde 0x47409083450fbd 0x1b9c20680948243 0xc00880338066) (w 0x13441684011800e 0x12243bd8251087e 0x1ab45f480df0542 0x211c40c87d3080e)) (q (w 0xc10c866f0022 0x1c1c1f54003800e 0x1f3c0a380a9067e 0x1b44401880b0ffe) (w 0x4626686a10432 0x22c3e8826300a9 0x199408d826a80ab 0x25621085f300aa))) (q (q (w 0xb6c51f800b0ae5 0x25440c87d30cca 0x443928685003a 0x133421085f70be6) (w 0x242298003001e 0x2d401a4003800a 0x10ac0fa82e707ba 0x1aec12d881104ca)) (q (w 0x1e5423c81e10cbe 0x12240ea815f05a2 0x98c5f480df0e0e 0x1fc0a382b30152) (w 0x200c40587ff0f9e 0x1b4433784530b5a 0x133435082190e0a 0x2d842b541a787be)))) (q (q (q (w 0x1514290854f0102 0x2d8c01a846b016a 0x10341ef82190e0a 0xf0c458856a806b) (w 0x174c01a882683ab 0xf0c0ea82e70a36 0x1c1c3fb879708f2 0x2094313818b04c6)) (q (w 0x86436885ad1042 0xd627181a707be 0x86433782d10d59 0xd20eec6e7081a) (w 0x1cda019c1a70066 0x1ce406f40358a4a 0x1f4c35681f597d2 0xcc42588471032))) (q (q (w 0xce10c8705034e 0x740d3ca3f0ae5 0x1a143e9800b17ae 0x4414186650e4a) (w 0x17cc019800f0106 0xc26684210bee 0xe0028009000e 0x1684016806715b5)) (q (w 0xb61d9883d0e1e 0x2b6c04080b511c5 0x103421f823b0eee 0x541d9818b005a) (w 0x48427581b8805b 0x1c142fb820308da 0x137c1d98219099a 0xc426f802d0496)))))) (q (q (q (q (q (w 0x1400485ad002a 0x3a016c0070006 0x4742c740118022 0xf402a84eb0372) (w 0x864382808b096e 0x2fa453a86568063 0x211c3e982b301be 0x13343688bab0062)) (q (w 0x3c008808b0432 0x140048453005a 0x4600a8010805b 0xc60ad811b0289) (w 0x15625389a902c9 0x101420483a705b9 0x2eec01882408107 0x10c430d403183ee))) (q (q (w 0x164208dc4f9175a 0x18c20a2c06b00d2 0x11d455e415b8872 0x2d0c13e83050b02) (w 0x2d44078a3717e2 0xe8c24686888373 0x155c1e083bd157a 0x7dc26b80e10b02)) (q (w 0x108438b85f30e62 0x1f5c05f84c90df6 0x15445b080c310ca 0x21a2061c2190e0a) (w 0x27ac02140e185f6 0x123c30085230fee 0x11e41f8404388d2 0x6f42f3423d8732)))) (q (q (q (w 0x1fdc0a18479103a 0x1f4441088190dce 0x1a842fb82190da2 0xfda0a1c0b5099a) (w 0x9601c80f1004a 0x2c9c1b4813d17dd 0x4f61d08b3a8073 0x6f640e85610ead)) (q (w 0x92e3de85610ea1 0x1fdc16684eb0b19 0x96e209840f06ee 0xdca132cce10d5d) (w 0x96c007426b876a 0x199c5c7427587c6 0x28f213ec31f0096 0xa0e3ab8797070a))) (q (q (w 0x16041cc8b970a79 0x16e2164c4210e2e 0x7dc2ca84cb09fa 0x2eec03e817085bb) (w 0x131c5d889f703ee 0x5c62108717159a 0xb9e415852f10dd 0x20a4c1490001)) (q (w 0x65400041918322 0x72e0e58000832b 0x20e8c1d10001 0x114000414f829e) (w 0x71e0e38000808b 0x2025c04b0001 0x7ac000414b8296 0x7a60f4800083d7))))) (q (q (q (q (w 0x2174c5490001 0x22cc00042f5952e 0xc5e54c800085ff 0x218dc9cb0001) (w 0x323400043239896 0xc3e18780008657 0x2196c91f0001 0x6d4000433194a6)) (q (w 0xcd64e68000836b 0x219dcaa90001 0x89c000433f93d2 0xd064ac8000844f) (w 0x21a2cbb90001 0x7c400043519172 0xd4e249800083e3 0x20ecc1d90001))) (q (q (w 0x31c40004359962e 0xdc6635800086d7 0x21a1c3430001 0x26ac00043738f62) (w 0xe3e4ed8000870f 0x21d1ca7d0001 0x6dc44d43a7974a 0xece4a38000836f)) (q (w 0x21decbb30001 0x241c00043c191de 0xfae652800087cb 0x2111c2230001) (w 0x6cc00043f18b5e 0x96612c80008367 0x2172c2e50001 0x18c00042cf859e)))) (q (q (q (w 0xd761ae800080c7 0x21d5c3ab0001 0x128c000416d82da 0x3d607a800087e7) (w 0x203dc07b0001 0x4fc000412b8256 0xfde46f8000827f 0x20dfc1bf0001)) (q (w 0x10b400043a98752 0x5be0b780008803 0x20aac1550001 0x1854000435786ae) (w 0x9f613e8000880f 0x21ebc3d70001 0x1bd4000426d84da 0x1b603680008823))) (q (q (w 0x2024c0490001 0x23f4007400182ea 0x1c118805c82eb 0x12d41a68426884b) (w 0x10ae08285b4884f 0xe4a1a6c34d0eed 0x8c4215439382f6 0x109410c866f131e)) (q (w 0xaae0f382aa884b 0xe0a211c4230565 0x3423e438383ce 0x207420983a112ae) (w 0x74015843303b6 0x1a14392808b016a 0x1f4441087b5103e 0x131c48e82190da2))))))) (q (q (q (q (q (q (w 0x1dda0edc00f068e 0x8fc042842b820a 0x79c3998757026a 0x131c5d888f903a6) (w 0x13bc274857c847f 0x79c0228756885b 0x1dda11fc8f9047e 0x15ca218c255020e)) (q (w 0x7421981e3070a 0x12dc290802b016a 0x20943e882370282 0x145c516444b868e) (w 0xb0c1cc850305a6 0x90403e8409080a 0x108456684c71762 0x2e2c1dd856a85a7))) (q (q (w 0xe041be8323034a 0x10cc0f181bd103a 0x12dc290802b016a 0x10fc22582d3046a) (w 0xf3c12782550eee 0x1ed400181db07be 0x258c40f88210b5a 0x6964128425099a)) (q (w 0xa0a028c0510f2d 0x9543bb80ff020a 0x69640f81a50566 0x1c5c0edc42d092d) (w 0x7dc29882838842 0x177416d81a505a7 0x7dc14141a5884a 0x2d434081a28507)))) (q (q (q (w 0x1f4406881bb0f2e 0x3a068c31f1042 0x17dc0d280d1009a 0xc141bd404d899a) (w 0x2b041b185d909ee 0x2e2c23f83690702 0x6f440e86471406 0x258c36287d1009a)) (q (w 0x19bc0fe8731099a 0xf8c007404d8432 0x20640a180750d0a 0x13342fb8963009a) (w 0x1360d2881f0f6a 0xa613f8029096d 0x1f143df861f0071 0x2d2c11982350052))) (q (q (w 0xa840cb815f04a2 0x14c45f184d501be 0x17e410c87310cde 0xa62108acd098e) (w 0x158c01cc00d0a05 0x234c51f859f0ae6 0x2b3425b827f003a 0x1cc40cb80df0842)) (q (w 0x86433782a104a2 0x50e34887be81a3 0x47c119823501a2 0x65c0af82511696) (w 0xd1c01480df0542 0x1340d285ad0a62 0x17e410c87310cde 0x1b9a014c425098e))))) (q (q (q (q (w 0xe442540d184ea 0x167c20f85730ac6 0x37c2108acd147e 0x12dc1288731032e) (w 0x19bc150827f017e 0x8d4119811f0432 0x131c2fc82511696 0x19bc15080df02be)) (q (w 0xe610c8731032e 0x2fa41f18657001d 0xe43df87b9184e 0x9445a5811f046a) (w 0x37c150819702be 0x1cc4368866f0a62 0x2eac26385f90432 0x9943df4039899a))) (q (q (w 0xe40ddc0090347 0x69421285ad0052 0xac11e4029809a 0xc7c2198ab708e6) (w 0x13661386568073 0x10942ee82db0051 0x12c06b84328053 0x20940688818846b)) (q (w 0x1c143688531103e 0x114c26686a10432 0x1d94082878681a3 0x158c37184dd0a02) (w 0x14c40f3859f184e 0x1cc40cb8421159a 0x2d40cd41058432 0x47c1198104847b)))) (q (q (q (w 0x65c12982511696 0x34445880df0542 0x6942d68531046a 0x864398866f0052) (w 0x34621284c70bf2 0xacc0de82550855 0x8643688029103e 0x150c2f1410581a2)) (q (w 0x2d419a809f028a 0x74c1c8817b0d1a 0x694025810501be 0x1d440f40298052) (w 0x21d4501886880eb 0x158c37184dd0a02 0x2b342cf8c270aca 0x1cc40cb80df0842))) (q (q (w 0x2d2c08f82330432 0xa840cb825304a2 0x344014807501be 0x131c33787310bf2) (w 0x10942d685310432 0x10942ee82db034a 0x1a1405a80388053 0x954040812a8073)) (q (w 0x3460fb81da8103 0x41640f813d1039 0x1f2c3df84150d1d 0x51634787be827b) (w 0x1b820d2c2770051 0x76e0c28159147e 0xc9211ac2ab0851 0x1c5c31940cd819a)))))) (q (q (q (q (q (w 0x2c2c117427f8842 0x1a4030843b0532 0x8ec0cc80830b4e 0x25440c406197a6) (w 0x14c406887b5103e 0x15c204ac4210e2e 0x206406f8707184e 0x1f44410881f0c4e)) (q (w 0xa0c068c2190da2 0x4cc1098be30a62 0x694007802903b2 0x19640ec813300c2) (w 0x18601481a50abe 0x186030831d0d65 0x45c2c080b51435 0x45e210871703ee))) (q (q (w 0x8be40f80030f69 0xe642e785070805 0x15f42c0824f0b26 0x2ec426a81f71776) (w 0xa662108717098e 0x18414c8099045d 0x8ec041807d087a 0x1ed2041c029034a)) (q (w 0x9f201cc81f0072 0x2f9c01c80d706ba 0xc7c2a5817b022e 0x45a01cc4c7123a) (w 0x45e26a817b0a86 0x135401c84530129 0x344128823e812b 0x14c401c80950506)))) (q (q (q (w 0x3c03082db09aa 0x25606b83348073 0x20e2af80830071 0xc745c780bd0071) (w 0x1e5a01cc0290106 0x20641178263019a 0x152c01c8117103e 0x20c18e82b500c2)) (q (w 0xe5a01cc083035a 0x141c1b083670c8e 0x9fc2c985cf0a52 0x1ddc26a82b904e2) (w 0xe8418284a90a8a 0xb4c40f881d020a 0x157c01c84cd1756 0x694014843d001e))) (q (q (w 0x1d6169807480c3 0x2592030c0610072 0x1d5c0de808383ce 0x8343df40bd903e) (w 0xc8c16980bc819b 0xe403a803900c2 0x11e4454403985b6 0xc7c2a5854f171e)) (q (w 0x1ed2030c0390322 0xc8c1c8843d030e 0x8c440e80bd03d2 0xd1c0d2802909f2) (w 0xb4c03080390322 0x14406f403985b6 0x207c40c8263045e 0x12fc17584d280a3))))) (q (q (q (q (w 0xb6c16940618d32 0x6942ee803900a2 0x10c415588f88073 0x1d61d888d480a3) (w 0x1d41e282e90331 0x1d626f87eb03e2 0xa401c81a505b6 0x346016881e817b)) (q (w 0x1f64438819d1089 0x34410d802d096e 0xe429880e9017a 0x17ec02640d18052) (w 0x94436886a11756 0x133437380df02b2 0x20843e882b30432 0x10d4007404d903e))) (q (q (w 0x207c40c818b009a 0xa401c80d1017a 0x153c0c886a2809b 0x2d2c08f859f078a) (w 0x65c150825104a6 0x19bc39885f901be 0x16b42988219098e 0x69402684df03e2)) (q (w 0x177416d80390052 0x14640b84029834a 0x4f40a2800f081a 0x1f2c3e287b51472) (w 0xe60148231000e 0x1d5c026c64702b9 0x207c5f8867d02f6 0x1c141188825104e)))) (q (q (q (w 0x9aa05ec0290432 0xd43c040d1887e 0x22c406f88a90f0e 0x86438281610aa2) (w 0x108438b81f7085a 0xa405e80d10242 0x94461740358072 0x14dc0bd855306a6)) (q (w 0x7415f83050a7a 0x1c94342802b016a 0x209c3da81fd0116 0x8643378821149e) (w 0x132437d84c7123a 0x2f601a800f0052 0xc418281811541 0x2fc00585e30a9a))) (q (q (w 0x1c9434286650056 0x131c5d8891d0116 0x10b400784c90df6 0x346210871703ee) (w 0x155c06bcb610a3d 0x23345248be90b32 0x3443e287bf13ee 0x19bc090816103fa)) (q (w 0x132437d82190e0a 0x108438b81f7085a 0xd60148035017a 0x160418483bf1185) (w 0x27ec5ed88a90536 0x1c343ec8afd108a 0x132437d82310066 0x1c5c0fb842d08a6))))))))) (q (q (q (q (q (q (q (q (w 0x752019c0290842 0x2fa437387070a36 0x1f143df87b912d2 0x1c1436883df0066) (w 0x10b401c85ad0432 0x8bc210871703ee 0x107c42240338052 0x10b4001808b0fb2)) (q (w 0x2f6210871703ee 0x1efc3dc8ce103b9 0x584019800f017a 0xd411781f7085a) (w 0xe401484210e2e 0x2d0c32380528067 0x209c40f81bd03c6 0x1bec10c86d1149e))) (q (q (w 0xd601980290992 0xe601480c30cc5 0xe4029c8d301c1 0x2f630388628073) (w 0x7f405e803901a1 0x86433781610242 0xcc01484c70bf2 0xcc0a1803503ee)) (q (w 0x572019c0330376 0x2fc43ab817b008a 0x2094413881f0cfa 0xa410c87050462) (w 0x1ca444840358066 0x2f605a86628073 0xcd4232807d0c89 0x11d2061c0290096)))) (q (q (q (w 0xa7a068c581060a 0x8c438a803905ba 0x131c5d882190e3e 0xe601484210e2e) (w 0x15445f4859901ad 0x1c1426b857d0aae 0x7dc21684c90df6 0x19bc0fe84210e2e)) (q (w 0x78431740d78432 0x17c4128853f01c3 0x35c159869d1096 0x58410c87050242) (w 0x2ec406180390b5a 0x7dc01980bd098e 0x22a201cc0350052 0x2bf44fd8bdb01a2))) (q (q (w 0x108438b80bd0072 0x7dc01484c90df6 0x5541de40bd806a 0xcc01482310096) (w 0x58401c813a8067 0x1bec01a80bd0066 0x1a019c0290992 0x1443da80358bba)) (q (w 0x1c345ee40398066 0x2f615987c504aa 0x1774061c0071481 0x108438b84d70afa) (w 0x58401980bd03ee 0x1d9201cc0390052 0x170c06f40bd947e 0xcc08481071162))))) (q (q (q (q (w 0xc2019c2db0072 0x1c9434280bf0016 0x14d2018c6650116 0x2cc43bb40398586) (w 0x1ed411783890236 0x131c48e803309ca 0x1d32068c81f0052 0x10340a886470962)) (q (w 0x2f4c5d683890236 0x1a0c01c840881af 0xddc49585f1081a 0x15dc4e340398da2) (w 0x2c006824112ae 0x1c94342801d0ae6 0x1fac068800f0116 0x207c117867d068e))) (q (q (w 0x2ec448e870509ca 0x86441387d1098e 0xcc3da80070052 0x148a005c7b5006a) (w 0x8c29340d185e6 0x2114053841f03c2 0x17e4019802d0fb2 0x1c5c0fb842d098e)) (q (w 0x384495402d8842 0x1ebc3dc80df12d2 0xcc27c802d0f7e 0xa410c87050da2) (w 0xb6129825104ae 0x37c2aa86470db1 0x35c0078031089a 0x19bc2728231005a)))) (q (q (q (w 0x2ec448e82190da2 0xa40b081f7098e 0x9dc27c82b304aa 0x9dc2ee80330016) (w 0x9541a6400b8066 0x1c1440f82b30cfa 0xa4413800b0432 0x312016c00b00a2)) (q (w 0x101c3b082630072 0x494390860f008a 0x74c0f081e702f6 0x37c2aa86630046) (w 0x131c2fc82190242 0x1c5c0fb842d01d6 0xacc12982510842 0xc1c3b04031813e))) (q (q (w 0xac02284070482 0x5ec0e58721026a 0x37c2aa81d303ce 0x133435084c71762) (w 0xa4018800f03ee 0x9da005c02d0016 0xb6c019800b0bba 0xa9421387b48017)) (q (w 0x86440f80071056 0x20ac11a87b4805b 0x8840164031800e 0xc4016c8210fa2) (w 0x17741188029104e 0x2c0148827005a 0xeb403c402d8462 0x1242d0849f0886)))))) (q (q (q (q (q (w 0x50416585028063 0x166c1f68563111a 0x167c1e484890386 0x17e40908be903c2) (w 0x37c2108acd098e 0x94c1288731032e 0xce10c866f0542 0x1b8c44682330d55)) (q (w 0x309c1e480230ac6 0x17e409080330b3e 0x37c2108acd098e 0xa841288731032e) (w 0x10942d682190cde 0x8e014800b005a 0x16ec0188061181d 0x31943d487890ece))) (q (q (w 0x122423f848d0aca 0x167c61383c90922 0x16b40908be9147e 0x65c26686a101be) (w 0xacc12882190e62 0x1094014800b1162 0xa400586bf0046 0x8e16d84250b5a)) (q (w 0x1ea43d187910791 0xb4005870d021a 0xa421285ad0046 0x1ebc3e083c8805b) (w 0x1dc41e440318f8e 0xce45881970f12 0xc410c8731005a 0xa400584250b5a)))) (q (q (q (w 0x8643988032805b 0x16b40148023020e 0x2e016800b084a 0x8e0038cdd0f7d) (w 0x8c03b8b0b0675 0x3e440340298016 0xcd2016c00b1012 0x2c03b40338192)) (q (w 0x12604e84468073 0x1462718be30059 0x9a41008b99197d 0x2e2c32383d70356) (w 0x864368881d037a 0x6440d8872080f3 0x1a5204fc1fb0266 0x29e015864712aa))) (q (q (w 0x210204fc4e3013d 0x122410981ab09a2 0x1a5406f8be907ae 0x178c1828bc70fae) (w 0x29c04f800f10ae 0x277452186d100f2 0x9b426482190286 0x14401484e317c6)) (q (w 0x1efc343818c813f 0x1445f1809f103e 0xf5c08c409f89c6 0xcec13780c584d2) (w 0x12c028809d0066 0x43a028c029013e 0xb415981b902c6 0x204440587cf0f66))))) (q (q (q (q (w 0x203c10c8731146e 0x1c5c566800b0ffe 0x14426486fb0842 0xf2a04fc00b00ee) (w 0x191c390836303a6 0x19f40bd83050eae 0x293c2a88bf11686 0x1c144138825103e)) (q (w 0x32626486fb0432 0xbfc1b189f303e5 0x3354206823b0632 0x2fa206bc09f0052) (w 0x3a600b80e198ca 0x5c43b405380a6 0x14406b805310ea 0x33540e28940802f))) (q (q (w 0x1f405a80a7076a 0x191c25b80f103e6 0x131c48e80170056 0x5e028809f0192) (w 0x93c05a86e508e1 0x2fa4150818d08f2 0x21a2029c2190cde 0x2f6c5e3805301d2)) (q (w 0x133436285e3060a 0x27c06484c90df6 0x14e00b800f00a2 0x15445f481970e6d) (w 0x48425080bd0a26 0x2fc10c87310e0a 0x7cc263891d01e2 0x3c029802b0c8e)))) (q (q (q (w 0x5e02880c9002e 0x1f043df81f50f8d 0x1c1400b87c50f5e 0x1a3200bc0510432) (w 0x250c05a80df0726 0x27404a40538096 0x3240298226812b 0x27c00b809500a2)) (q (w 0xb400a8ce4802f 0x16b4364800b002e 0x5600580170052 0x2c00a86470935) (w 0xa403c881e802b 0x2c40bd87d4805b 0x37c15081e503c2 0x19bc39885f9032e))) (q (q (w 0xb40058219098e 0x5c2e585e3063e 0x2072028c0150052 0x1cc4413881f0e5a) (w 0x19f43af40538432 0x1442a0407990d6 0xf2204fc015002e 0x262410c8731032e)) (q (w 0x1afc07084c90df6 0x217c04f85e3060a 0x542d6805109c2 0x922028c029002e) (w 0x83c5f383b91126 0x29c016409f83ae 0x5c00a809f019a 0xb602886470052))))))) (q (q (q (q (q (q (w 0x33401680a700a5 0x540288647013e 0x312016c029002e 0x274049833b0066) (w 0xe3411340338096 0x5404a803300a3 0x560148017005a 0x2e3c23c891502ed)) (q (w 0x20c2de4017863e 0x11e400b86470eaa 0x5e404831f171e 0x2fa41688243138d) (w 0x204410c866f01be 0x202440587cf002e 0x61c403401780fe 0x1fc3d98bad002e))) (q (q (w 0x13e401483470016 0x9a43b94017802a 0x9b419f87330352 0x336c5a7402d829e) (w 0x79c25d807d185a 0x30ea019c7b50eae 0x2eb4228890f0142 0x42c14053829e)) (q (w 0x6440e581d30976 0x334015814f0266 0xcc029800f00da 0x1dcc127826f04d2) (w 0x9b4016802b0c8e 0xa400a8017029e 0x14442e487728003 0x53c000803389ca)))) (q (q (q (w 0x60148015002e 0x4025802d0072 0x1b22000c029002a 0x5400080750b5a) (w 0xac200bc00b0052 0xee404983a70662 0x1d42324053841e 0x400a8017029e)) (q (w 0x4ac26340838052 0xe9c1c3824f00fa 0x20c32380cd041e 0x53c000807500a6) (w 0x14e00a80170052 0x14c041c04b08c9 0x400b814f00ea 0xa02000c029002a))) (q (q (w 0xacc0cf81e5042a 0x2e42d880df07ba 0x1e5440587ff0a62 0xbe400580010ca6) (w 0x6ac5b440158016 0x22dc2268a7307ae 0x1c10c871f098e 0x191c5ba4017802a)) (q (w 0x5e00380170053 0x5c029c5dd0001 0x7840f2836c802f 0x17e438f873102fe) (w 0x131c10c80df116e 0x1c3e587b50f82 0x14c400580170bba 0x181417340178002))))) (q (q (q (q (w 0x1dfa03ac56f008e 0xc14474886f0c0a 0x1cc403a800f0bc6 0x86445b85f90d8a) (w 0x40c04a84c7099a 0x2740838335016a 0x5400b804b0002 0x7a03ac0010bba)) (q (w 0x2464037812d02d2 0x41c03a85dd0676 0x5400b809d066a 0xd400040158002) (w 0x119200bc00b05f2 0x2b3450a81350052 0x1f1c3e284210a32 0x177400a80070f96))) (q (q (w 0x41c009401f8002 0x37c0af825d04c2 0x11c20c82b305ce 0x1b143988acd0df6) (w 0x86421084c90bf2 0x25402984c7099a 0x4005801f0206 0x2dd2009c015002e)) (q (w 0x1c1598b690222 0x2a0c46c401f8002 0x42ee801e8053 0x7c04a8050803f) (w 0x4e00a80170026 0x1ef422683a10fcd 0x1b4061841109aa 0x3c003864f01ba)))) (q (q (q (w 0x4c00b80010382 0x122000c0010bba 0x5c00980010096 0x4041801e8003) (w 0xb6c0098017029e 0x4e1db86408003 0x2c3d980031011 0x18fc45140038002)) (q (w 0x7940f080610bde 0x259c4b783c3091a 0x16ec0ac80df1406 0x1efc1bb84cf0992) (w 0x143d787c10f72 0xc2988001045e 0x20240088008802b 0x26000800b0f66))) (q (q (w 0x28344b386d104e9 0x14c426782190dce 0x1f1400087b908a6 0x143df82650aba) (w 0xb6c00a80090002 0x174c29280d08023 0xddc3e087af0dce 0x1f1c5248a7f0e06)) (q (w 0x143df87b906ee 0xe00180010022 0xc00480010009 0x8c2d68030800b) (w 0xe0018011000a 0xa002ca03100d 0x2c2c11240098072 0x4605185bb081a)))))) (q (q (q (q (q (w 0x28c66e826d0606 0x25ea00ac0090006 0x72c46281d30c5a 0x102c0c8840d0586) (w 0xac0998099080a 0x53c016835719b6 0x28c66e826d002a 0x1e6a00ac0090006)) (q (w 0x1140808943047a 0xddc0c287d3108e 0x240018001002a 0xce407f8ca2802b) (w 0x1e9c07f86cc802f 0x5c5018a3d04b6 0x1c1436885bb02b2 0x7e26686a10432))) (q (q (w 0x6145f481011945 0x8e001800106ee 0x19bc011877d003d 0x3c00180010432) (w 0x560048531002a 0x250c02281850021 0x9b402f830300de 0xc051800119ba)) (q (w 0x173420240118012 0x53c1a28341011e 0x2400180a30022 0x4600a84e519ba) (w 0x42dd801702b1 0x5e00880030046 0x7c56185250a45 0x1b9c3fb84eb0826)))) (q (q (q (w 0x2b3400b8377055a 0x86421086d10e0a 0x1394008800f0c6e 0x240018001002a) (w 0x5607a88088023 0xb6c001800b0022 0x441c680088023 0x103416840178006)) (q (w 0x8c33785bb003e 0x3374000800f0432 0x242008003002e 0x2616d80110006) (w 0xc004800b0029 0x26123800385b6 0x644182855f0a89 0x74c33981cb0c52))) (q (q (w 0x16ac60380df026a 0x138c00182e3001e 0x23dc00387c50f72 0x460008009099e) (w 0x1f1c5bc82e3001d 0x1f143e587b90022 0x2426788f7000e 0x4443b740118002)) (q (w 0x442f5800f07f2 0x2426788f70006 0x1f2c28c84550ea2 0x1f1410c87050f72) (w 0x2dba00ac0070002 0x1f400886030c0a 0x13343378bab002a 0x1c00087cb0432))))) (q (q (q (q (w 0xe0c06f40118012 0x37c30285c2802b 0x8643378003020e 0x4240088003002a) (w 0xc2ee80110006 0x5601a87c48023 0x22dc08886050add 0x1dbc3544017898e)) (q (w 0x3c08887cb16d2 0x283422a8751002e 0x1f2c3dc84cf0a32 0x60008003000e) (w 0x200bc5dd0005 0xc00a80030bba 0xacc12787688003 0x5c00080090022))) (q (q (w 0xc08480008013 0x1eca000c009036e 0x4003800b012e 0xe404b80008007) (w 0x1e1a000c0170006 0xe3bd874d0fda 0x1dec3bf8acf0f0d 0x2613d8000800f)) (q (w 0x2e000831f0f19 0x2a008c4e307d5 0x418f839b09c6 0x4600880008017) (w 0x36c00ac3c10001 0x224200bc0010022 0x1954057401f97e2 0x1c7c40888951536)))) (q (q (q (w 0x2bf409b40238432 0x98c3d3402d90ea 0x262a01acbf11096 0xe6000829300e2) (w 0x2412024c305057d 0xed418c82870476 0x1460008a890dd2 0x22c32d810b07b5)) (q (w 0x1f1c4088051001e 0x37c6348a3c80a3 0x1cc428980510f52 0x12429d40518432) (w 0x203c39285510056 0x1bfc263891d17e2 0x1f12024c00f099e 0x244c374405397e2))) (q (q (w 0x17e00082190e62 0x2fc405a88fb0a41 0x5ec02f800f0092 0x177c00b805100a6) (w 0xb443b405182f6 0x5ec00b8051005b 0x14e102800080a3 0x202fc2950001)) (q (w 0x8440004061832a 0x1d606d800080db 0x2041c0d30001 0xa2c000408f81b2) (w 0x25606580008127 0x204bc0d50001 0xa340004099819e 0x27e1488000813b)))))))) (q (q (q (q (q (q (w 0x2050c28f0001 0x240fc40a38526 0x2be0048188814f 0x205cc18f0001) (w 0xa2400040bd852e 0x30e5188000817f 0x2062c71b0001 0xc6c00040c99692)) (q (w 0x33e1b780008197 0x2068c7930001 0x288400040d38f56 0x35e60e800081ab) (w 0x206cc30f0001 0xcb400040db8fc2 0x3a6334800081c3 0x2075c3130001))) (q (q (w 0x20a400040f5878e 0x40e1a8800081f3 0x31a082c1ff0001 0x25c400040c78012) (w 0x4266678000820f 0x2085c5a50001 0x269c000410d87d2 0x45e5b28000821f)) (q (w 0x208cc88f0001 0xdac000411b86b2 0x4861b88000823f 0x2095c3430001) (w 0xf34000412d912e 0x4ee4608000826f 0x20a1c6e90001 0xe8c000401b8036)))) (q (q (q (w 0x5561ff8000828b 0x20b0c3e70001 0xfac000416391ba 0x5c6111800082d3) (w 0x20bbc9090001 0x6cc000417f87e2 0x2b605680008303 0x20c3c2590001)) (q (w 0x3144000418985ca 0x63616780008317 0x2031c0630001 0x1ec00041398272) (w 0x48e091800080f7 0x20c7c2070001 0x4fc00041918416 0x38e0718000827f))) (q (q (w 0x20cac3f70001 0x240ef41838306 0x6961a48000833b 0x20c9c1930001) (w 0x240d040018752 0x45c163814c8013 0x28f438387a903aa 0x1b9c3fb837708f2)) (q (w 0x2134446888109e6 0x204443b87df0f8e 0x259c10c86d108a6 0x177c2d68017099e) (w 0x11e408b414d80a2 0x5ac29d87f7060a 0x86436880350aa2 0x53401684cf0dfe))))) (q (q (q (q (w 0xd6028817b002e 0x69a028c3170265 0x39c5f941178fa6 0x20c04f80a300e2) (w 0x2d403e8c6081cf 0x57401580f1096e 0x1420a6c4c7123a 0xac074c18b01d2)) (q (w 0x6863428725016a 0x20443ca84911579 0x53400781a11012 0x247410c873101ce) (w 0x39e00b8035098e 0x1f1c33e804d0ea1 0x86438280e70f7e 0x37a026c017006a))) (q (q (w 0x2474078802b0162 0x39e01c80b5098e 0x20c07385e50f7d 0x5c01a804d0072) (w 0x1364d78894806b 0x5c041c4e101a5 0xac0e44035806a 0x247404587250482)) (q (w 0x66c3ca40d39762 0x912073c7cf1016 0xacc23b824f00d6 0x1a6c29e8135060a) (w 0x1d443b88ab13f6 0xd1c00d8cdd0322 0x24c164414d82f6 0x4d442a849503de)))) (q (q (q (w 0x5ec4fd869b16f2 0x133c47b887710ea 0x21ec42288ab10be 0x5c270814d19ba) (w 0x1d4051414d806a 0xd40a681910343 0x69e0a480fa829b 0x4cc08281ab0225)) (q (w 0xd40a6826d0172 0xd601a81910342 0x44e51b8b130af5 0x66a0a6c1290539) (w 0x1a1402387af0f82 0x6a633688948343 0x131c48e81a101cd 0x6ae32383628343))) (q (q (w 0x120d6c4eb108d 0xde444a40058152 0x2792054c04d10a2 0x2720d8c17b00c2) (w 0x22c24d41b380da 0x23a442941b7896e 0x3c26685210d8a 0x6ee09887248373)) (q (w 0x12c20dec4c7123a 0x15cc24786750ae2 0x8442980890f9e 0x6e4077868501e2) (w 0x1b44263891d001e 0x108438b88570432 0x1fdc3a783548043 0x131c48e83770dce)))))) (q (q (q (w 0x133435082190da2 0x6b4044c4cf0dfe 0x31a0dcc2190e0a 0x1d7c0438385147a) (w 0xac32380f1096e 0x2d0c0bd802702ba 0x21a443584d717e2 0x1bfc263891d100e)) (q (w 0x9e2718169099e 0x2cec67380ab0e89 0xdf420684050732 0x21c5018b8b08fe) (w 0x1c5c1a384b700fa 0x902043c0c10842 0xc140a08b3b0af2 0x1f7c44083630086))) (q (w 0x280c5f883690702 0x2364161815d02f6 0x2ec4043802b01da 0x23dc10c86d1098e) (w 0x3042718169099e 0x43804e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,71032435610610043953504302),(1,6774894322303017365448324221698062),(2,981897980679036982),(3,6937153602761000472082443011293206),(4,896300930824261719804348547078),(5,1058472370967797806),(7,1753174),(8,129208052244526),(9,136903627546738),(10,129202951962670),(11,129208053096494),(13,12281856078),(15,9150620954452648878122),(16,4422095186943246275672786147205146),(17,9150639029328794247274),(18,12323713124063024242699),(19,4665494013265638921174903383506975),(20,8634112174271495790734),(22,8634112177563385987114),(23,1288079526508879883),(24,1053929182277287966),(25,75264266387669292573155374),(26,1035951074295660590),(27,70730425575202410382721178),(28,1053962723153756314),(29,15033622624),(31,136905574121688),(32,16375799922),(33,2564882459782178015769252361738313140852219931),(34,87420906364974),(35,1277980),(36,38219747256420436502423572549699190815),(37,113810124955694),(38,13356559730724217372714),(40,810742502336348206),(41,1482931),(42,1585386929427062872),(43,1711496515891724378),(45,1013396787844857884),(46,136351656951838),(47,12685058205),(48,15771983918),(49,1117006518450847790),(54,1466482),(58,1794203),(59,12215115830),(60,13577857600419466584154),(61,14429708334),(63,119309226369078),(64,15975627995610272227353),(65,128658297282674),(68,70725850233169745566490651),(71,14698143899),(73,12013887643),(74,10671595675),(75,1302683),(76,1286299),(77,114860719068728155701993498),(78,12617924778),(79,12617859226),(80,12617924762),(81,11946770586),(83,168228903354419),(84,109416937314146673646043178),(85,876636),(86,16644849778),(87,1342097980676988938),(88,11409670193),(91,123623216985037856336748558),(92,11611234350),(94,12684992669),(95,12684976283),(97,12416622746),(98,100616455241842),(100,16443154602),(101,129758144315438),(102,1008926173902798878),(103,11409768562),(104,136904365744242),(105,1072109273029487190215083016223),(106,12617965722),(107,1540266),(108,1058470171877425198),(109,16376103026),(110,1117019716348993582),(111,48),(112,129203757498414),(113,100616723734642),(114,70729761325728686972256298),(115,819740900598399002),(116,93468824289326),(117,824252201572737178),(119,157232243359766),(120,157232243359758),(121,157232243326990),(122,909827187602276398),(123,177),(124,101167352037490),(125,12349530278),(129,1022418831782789166),(130,1482909),(131,95117487751214),(132,14429913271),(133,12349530271),(134,12617752690),(135,98967993155738),(137,916150591106109664907825397814),(139,7600409864429044318214),(140,100616723710066),(141,15772123182),(143,129205233991726),(144,129204562903086),(145,8523359626942741372974),(146,14905419600110310195234),(149,129207784128558),(150,136901345632370),(151,12987516754064487088144),(152,8634112174271495790607),(153,12081004712),(155,12684951709),(156,123709756686493),(157,103366375194738),(158,9150593966942630633502),(159,8375578500523533156398),(161,14765744343),(162,129204428587054),(163,1008919578443186230),(164,100616656707630),(165,127004935774254),(166,103915392934044),(167,127005875298350),(168,8265118744350733107257),(169,100617260679225),(170,101716369662106),(171,517967839459205205),(172,6510313552),(173,8302012232489628852247),(174,1035927981263011886),(176,1040440377856041074),(177,15168364658),(178,981897974974726225),(179,481938492549890065),(180,15772434478),(181,70730646877534465519370282),(182,9150625516329815359534),(183,833264898251276334),(184,1058440480902299694),(185,9150539939142346096754),(186,12766110732555360362522),(187,15168102514),(190,13355960682153648021583),(191,127005875159086),(192,1117021910539894830),(193,129202952192046),(194,123159127916625),(195,8523418179786486661166),(196,9150620981943056924718),(197,12148097178),(198,136349039394862),(199,129208119345198),(200,1499315),(201,15772000413),(202,1058472368484237358),(203,3113061),(204,14228750536),(205,450413291332935706),(206,1072090531616979522691889545222),(208,6715326497339818565658),(209,1008926177124139038),(210,10552596003906742763551),(211,101167352061998),(212,74962034432828689017815082),(213,936862535503716398),(214,202323964764257),(216,8265123243001819955246),(217,12617859186),(218,1013423729169014830),(219,819734302857355278),(220,70729760942913371991433243),(221,5801348572104041671359007117729823),(222,579425459663930110093249929247),(223,8671005642625155178542),(227,94019452526638),(229,96768433111086),(230,481935193209544730),(231,954876934013198478),(232,93469629595694),(234,297135836005476897066070900791),(236,1121523315976249390),(237,8265123243000813715553),(245,97318121644078),(249,15033565280),(253,136903627563189),(254,21475287081),(257,1288072927828500487),(260,12148170866),(263,12282388594),(268,413),(270,59485062437019639940397353020015870024),(271,886440030015578486134232768542),(276,85770028081243),(284,6936868843000473018281953585455155),(293,12987489699481374171166),(306,8265123243000947548190),(307,846816880043695580120248672326),(310,136901479964718),(312,136901614207129),(313,2121223767992764310939437550431490913023668970109857366022),(316,981897974974709789),(322,57494912166266088324436146942078345242),(339,8634116675671562698867),(340,113652235457531251960594505),(343,8486511197880870289497),(345,56),(350,960673812940915499691307376719),(351,986402131404865678),(352,8523382168583801094294),(354,100953571006960863132860430),(356,66194370739048437453832234),(362,120960977641626),(363,1035946125620854898),(365,47),(374,67792960517181004277531823269826805791),(376,14021155919491226230882),(378,103915459821614),(379,614073572048117553036163014682),(381,968327252305764378),(384,1013431426891784399),(394,129207784415402),(400,9150593986729276547159),(405,1040428282355720238),(407,23576673127328011293679626),(409,120410684514446),(410,932332544376094766),(411,113813212414094),(414,118761685475478),(415,1040432130646196270),(430,716157013214765102),(441,571992983282032842037309366318),(442,1116992773750390814),(447,13356496664934795034666),(453,128657558978711),(455,8486322025807008301102),(458,819742001720664094),(462,123709890977992),(466,91268994965550),(469,571994192503022838055887429655),(470,120410819158130),(472,14295916658),(473,1040455770146414638),(475,14430134386),(476,14698569842),(484,540494634628710434),(488,12148154512),(490,995414828620832910),(492,134705007009907),(493,8634085150470546735193),(496,1121523314097201198),(498,1040432129639333934),(503,1504255607157866510),(505,1040424433326628910),(506,1540279456911474710),(509,1540278906820018198),(510,1008906378196746294),(512,1040432129907769390),(525,846825948315481241548315213846),(526,13208337187768711716937),(528,420),(529,136354542829727),(539,544983387358879758),(544,569518312129322200471960215577),(546,12765628834200219279389),(548,1053962723153625202),(551,8121114731),(555,15385386260885707923482),(556,78621188546589),(559,1558296054712647754),(563,7969961764346052993050),(567,222653386407942),(578,7785373773),(583,224852409663494),(586,118209782366374),(596,12618009843415447429145),(598,1747451636638908488),(603,2080555022),(604,963870386419859479),(611,432),(612,416),(614,428),(615,424),(616,30226724537062931430776866),(620,123624987840968476691021847),(624,15705358563),(625,15436898419),(626,15705333875),(627,213857293385734),(649,15704653930),(656,2080587798),(666,481935193277063238),(687,15906472108),(688,193520556793873),(695,123709487775768),(696,15052993577442018517068),(698,752164366870962246),(706,579421832738645061460455710750),(708,544998783407841367),(709,134154512908402),(712,124258908258418),(721,136905640812658),(730,16644489360),(735,8265123215508593377328),(738,128652524994609),(739,127008761389254),(763,3514655),(774,916150590515489558540430229534),(776,30225064149929771279663110),(777,12322888955435275247623),(782,58829979639850),(783,1612398074918617126),(792,1013393482733314071),(794,8560329705974532849870),(796,3186987),(800,136903292002418),(803,113809185431598),(805,3186995),(809,123707273224246),(810,1117021357562339383),(821,8121114716),(829,134155586650226),(830,202317320953873),(831,569518308734706944349917405206),(834,1288077325875011610),(841,43432789852177),(843,4665494005708967104870682232283214),(847,10551974489564368805902),(848,3514703),(850,856722517306436607618574630943),(856,123707272380444),(860,70730425129295462758350882),(864,1008921775722152029),(866,3514715),(871,481935743771099215),(875,1117019716349255887),(879,1504280895992488006),(882,14161477815),(883,6510280783),(891,1008926173902274590),(895,3481963),(897,7248412720),(899,193520556695629),(900,50029859676174),(901,11437373169657520209951),(907,3449203),(910,70730425570698803507068954),(912,96768432914478),(914,1288077325875011598),(918,208914390720603),(919,10551947485560401289245),(921,96768164479022),(926,1288072926217814033),(927,124259109585010),(929,614054529363309102598229131288),(932,4243215057748501389391),(935,1630431714076123171),(937,127008023109787),(974,134704403030131),(993,118209849516213),(1013,1121523315976560841),(1017,1585320401255915597),(1019,193520556802127),(1037,927827294809759832),(1056,12987489696179685089360),(1065,8043744286519219970071),(1067,1666451723256750181),(1087,15167873138),(1097,1121511768352768114),(1106,287),(1108,884828),(1112,450585),(1115,3547457),(1125,7018293144695921463842028973703194),(1131,3394610782210705539086),(1132,1053962173465280654),(1138,517964540790104090),(1147,3481959),(1152,111829881547431942942285874),(1166,3547423),(1174,101167352135703),(1181,103915862761628),(1183,1013423728900579470),(1190,343),(1195,47834259308566),(1200,47832447049754),(1201,3514721),(1204,111229809408600771780157470),(1206,9596821530),(1221,1053962723422486682),(1225,3547184),(1229,10588822941716789379103),(1232,1116992773615460380),(1234,486447589735653418),(1238,9150593984536427307062),(1240,3416445),(1251,950379),(1262,3416411),(1266,8634085152673193787434),(1271,8301998703555718029335),(1272,991287),(1275,8633787858466026315806),(1277,8634112177563386011744),(1280,8265123215508995563547),(1281,6510305360),(1282,2621617),(1284,8080367511959618904086),(1288,123159933321309),(1289,129206173802669),(1295,3039553),(1298,7785381944),(1307,8634112154473641828406),(1308,1116992773749678110),(1312,1116979576859156510),(1316,128653464543262),(1326,66528171884636),(1337,113648177664750485791768606),(1340,1008926173902381086),(1341,21475827767),(1349,30790016974870),(1360,13355960682153647882282),(1369,11141234737),(1371,1058466323049865370),(1372,7416487435123968778406),(1374,25502244956),(1376,208928684867637),(1377,58830382293040),(1383,103367400792108542871592982),(1389,120410617782426),(1403,123709756686490),(1406,128657893728352),(1413,185),(1420,86871082672158),(1422,1711496513475805238),(1428,981863890114289680),(1433,981897974974750798),(1437,53332421525578),(1441,199018786078794),(1447,1040449725517127830),(1448,544998782937727005),(1456,1657384043413250121),(1462,9150553435097082044446),(1464,529893348768790964247219265566),(1466,10604380190),(1467,12322906976431257542670),(1475,7600878292671192621082),(1478,14497276083),(1493,3514711),(1494,127008090284239),(1496,3547447),(1502,1711434386572664924),(1508,1053941280395296874),(1511,927840490828922958),(1517,109416420787301503696896074),(1528,63229100089386),(1534,127008761258150),(1535,136355885252797),(1543,128656685768782),(1546,1117005969499996217),(1572,114363101986891),(1580,1035926881885814886),(1586,1053962166686457949),(1591,11437373169657520111647),(1594,120407194804366),(1597,124807925784691),(1602,981883686357368922),(1607,1288079523287638030),(1620,1711496515086417998),(1651,203417369329699),(1654,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2460170 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x864398872d1119 0xda40d58754810f 0x2d0c5018561060a 0x21c0218811146e) (w 0x133c37f82190da2 0xbec01384e302d2 0x192c2564043804e 0x103c10b80a70616)) (q (w 0x24045a1857b0826 0x6f44088a3707fa 0x3c42b86970742 0x1bfc1a380270086) (w 0x5a42108717099e 0x191c624402789c6 0x92c4fb83690a6e 0x1f1437b87c71492))) (q (q (w 0x133c37f82190da2 0xd401384e302d2 0x3c4015815c804f 0x10e03084c7123a) (w 0x66c043c0990f1d 0x2d402187af0f82 0x10e0138061019e 0x247400781bb100d)) (q (w 0x6f458e40a7898e 0x13244d880a708fe 0x29e2708163001e 0x29c53c8a491151) (w 0x9e01a80270086 0x67c2568639015d 0x1544561848916c2 0x1c1c3fb802517e2)))) (q (q (q (w 0x210c432886910d6 0x1c1436884c7123a 0x9626686a10432 0xddc021cc0f02d5) (w 0x5a40dc8ca8814f 0x11fc10c873109c6 0xd2c19740af85f6 0x1c94060845f07f6)) (q (w 0x3c14283a10116 0xe14053811d015e 0x1b140128a0308fe 0x1334002891d1756) (w 0x138c1328169098e 0x754179841c814f 0x210c43487070fee 0x6b426788f70da2))) (q (q (w 0x52060c2190e0a 0x15406082fb016a 0x5a426a82190da2 0x29c00285ad07be) (w 0x1562ef8035004e 0x15400788a50349 0x1560138035000a 0x3cc05a802b0305)) (q (w 0x2d840ea40c181de 0x1b9c3fb87070aa2 0x16b4421886910d6 0x1c140d683df0da2) (w 0xddc65440c78432 0x1cc40638a0308fe 0x19fc42140c78432 0x6e423f8ca881df))))) (q (q (q (q (w 0x22c07782190e62 0x2474063800f0d0a 0x99402a8005098e 0x177c01a8027014e) (w 0x8dc30f8408804f 0xa84007807d02a2 0x247447b81a50182 0x135426384cf116e)) (q (w 0x21d43df880902d2 0x116c0784055804e 0x5ec0ae802b157a 0xf2443b802d17b6) (w 0x21c43df85df0b5a 0x247443b88630fb2 0x133c37f82190e62 0x9c01a8055098e))) (q (q (w 0xb627180d8804f 0x1fda02ac2c30ae9 0x742053c84d18ca 0xc140bd836700aa) (w 0x1e45a18bf10c8e 0x156434886b09ae 0x2cec1cf84d101bd 0x191c1b48363060a)) (q (w 0x319428981591582 0x131c45b87df1102 0x133c37f80550e62 0x138c0b482190e0a) (w 0x41c0fd813280f3 0x2aa060c26d0c8e 0x191c01440ab88fe 0x1bfc0558054818f)))) (q (q (q (w 0x5a410c8705099e 0x41a02ac07909c6 0x9a407d40798c8e 0x9b405c81c70266) (w 0x15601a80548157 0x138c0b480c1018d 0x177c01a805503e6 0x13641764055804e)) (q (w 0xddc3f982cd159e 0x2234435884d10ba 0x2eac35086d10fbe 0x86438281ad099a) (w 0x99405780248183 0x31e5998ca8815f 0xaf43a7800d09cd 0x14d401787f716ee))) (q (q (w 0x6b406383770dce 0x1c1439886a10dfe 0x304012891d0da2 0x86426684cf015e) (w 0x15401a8265098e 0x22012c4e302d2 0xbc18684d70c26 0x133c2fb86a10dfe)) (q (w 0x218c43b8845099a 0x15401287bf10ea 0x2601a84e302d2 0xa8c012c02b0161) (w 0x247422b87bd01e2 0x1fdc36e86d3116e 0x38c02380b51422 0x83c00d80610242)))))) (q (q (q (q (q (w 0x2be270817680ab 0x9c004803500aa 0xa8c0128c8e80ab 0x2d422b86710c32) (w 0x18409080e3008e 0x1efc43180af041e 0x9c004803500aa 0x960d488908013)) (q (w 0x482013c48111c9 0x2a8415740358322 0x133c50486ff07b6 0x5ec63a8591001e) (w 0x138403d815d00d2 0xafc182807d0016 0x23c19a806b0096 0x138c09540558012))) (q (q (w 0x2404780af802a 0x6415a80368163 0x206c094840d0166 0xc07f8271021e) (w 0xd7401580770952 0xe6403880650666 0xe405c898b0716 0x1a84047800f0bbe)) (q (w 0x2403d84cd1756 0x1e0200cc0550162 0x23c19a80911162 0xe6411c40378012) (w 0x27ec0bd82c91316 0x21dc404808f0072 0x21d40078845059a 0xf2403d84cd1756)))) (q (q (q (w 0x1f6443885df0b5a 0x202401b80b110ee 0xa200cc0190012 0xde03d804b0306) (w 0x15601b802d0029 0x76a032c4170881 0xac022800301fe 0x19426686a101fa)) (q (w 0x1ec0078019006e 0x24400340038012 0x3c032800300fa 0xdc03d84cd1756) (w 0x29a001c0090032 0x1b433d8593138e 0x138410c86d10006 0x2400c803700aa))) (q (q (w 0xda001c009012e 0x1e00c8009012e 0x214177815704e5 0x1b3c35086c5011a) (w 0x13344fd89570a6a 0xb41d0874910ee 0x218c3ec88711012 0xde43a8845059a)) (q (w 0x1f6443880550d71 0x2403d800f006e 0xc00385df0b5a 0x26c38e40378032) (w 0xdc05a80951422 0x133410c86c50e62 0xc43180070362 0x42a001c0090032))))) (q (q (q (q (w 0x24003c2b3049e 0x19ac0c640038006 0xc041ce82d906ca 0x26001814308f2) (w 0x1c7c00cc39514e5 0x8c00f82190092 0x26005817b0012 0x240ae86470b69)) (q (w 0x1841da898a8013 0x8c53d801e8017 0xe6433787170226 0x1844c582190842) (w 0xe201bc00902f6 0x2427180370256 0x12641d684708013 0x1260db8374806f))) (q (q (w 0x2600480150105 0x1f1a00acbff0cf5 0x7a02ac7c517e2 0x440bd8023089e) (w 0x21a45f8886a80cb 0x3c25c841a80ef 0x62422780228107 0x392011c01100ca)) (q (w 0x191c024408581ea 0x3c014808d8056 0x184270802302c6 0x80c60a408f8012) (w 0x22c5d88c6f033a 0xac09a87328123 0x201a048c7250122 0x58c0078091010a)))) (q (q (q (w 0x8c030832702f6 0x13342fb84c709c2 0x2160308009011e 0x1ee43de8a491349) (w 0x3dc04240918f8e 0x5ec004808f0122 0x2ec358400980c2 0x12dc078872510a6)) (q (w 0x21626685f7001e 0x20443ca84451005 0x29ec047c8070ca6 0x8c00480ce812b) (w 0x1842011c0750013 0x113c408409b8622 0x643e540a7902a 0x1624241821c8033))) (q (q (w 0x14645de84850552 0x1f1c52087bd13ee 0x23dc07887c10f8a 0x133c38f87310bee) (w 0x18c1a38219099a 0x2d4008815d0056 0x19601180650012 0x17dc142833d001d)) (q (w 0x148403e84cd0d8a 0x18c421c80b5005a 0xa140478521001e 0x17dc00480b50006) (w 0x19401684cd0d8a 0x86438f80190046 0x3c401581948033 0xb64528009016a))))))) (q (q (q (q (q (q (w 0x18c01689f10f65 0x4c4078402d80c2 0x17dc2708163016a 0x6d41ba4065899a) (w 0x1f1c524853b060a 0x133c37f802300ca 0x240bd80190006 0x3c41ba402d805a)) (q (w 0x133401586470bee 0xb400480b502ba 0x2e1c4f78520805b 0x19c16b4065801e) (w 0xb400c80090163 0xe3c04c814c8033 0x3dc03081bf0236 0x5404e40b38012))) (q (q (w 0x2dc40e6805a802b 0x1f2c3e387b90f7a 0x8c00c80650f8a 0x2405a802d0166) (w 0x16143dc40098006 0x177400140198f8a 0xc2ee80088047 0x2421180028013)) (q (w 0x2f3a004c0030bba 0x321462c8bc902fa 0xd1c008801a805b 0xbdc43440118012) (w 0x132447b8457043e 0x3c107801b099e 0x2642ee80470162 0x5c06c84d509c6)))) (q (q (q (w 0x2d400880090006 0x2c2c1224011815e 0x4dc09c814900d6 0x240c880d50006) (w 0x11e43358024802f 0x1b9423b8471060a 0x28c0bd810f0186 0x241a3801b0322)) (q (w 0xc2ee8011002e 0x93c0d38132802f 0x35402f80bd0566 0x116401440258012) (w 0x5ec3e1807700aa 0x93c0c880a3021e 0x5c00880470566 0x9400483470036))) (q (q (w 0x1d0c2278766802f 0x932012c0a50222 0x6441c586e502aa 0x444c580b90012) (w 0x113c3c44029802e 0x9740f081e7004a 0xacc06f825f04c2 0xc01481190312)) (q (w 0x9600480110462 0x422014c1530565 0x11ba02ac0091616 0x11c0928709007a) (w 0x78401681370426 0xacc06f814902be 0x17dc05c802f0052 0x133c37f874f099a))))) (q (q (q (q (w 0x215c0bd80770086 0x13840bb84210e2e 0x5dc00c80090142 0x5c012805509c2) (w 0x240c880110012 0x5c0c880a2802f 0xe00185dd0012 0x7c44a401780ea)) (q (w 0x7c04c8228803f 0xc0bd801700ee 0x44270887f0022 0x3c45ba401f8006) (w 0x74c390802b0c8e 0x2d426685f701be 0x62012c01f0006 0x24b4290401996da))) (q (q (w 0x22dc150824f0032 0x9400180b5098e 0x6440048011002e 0x1cfc00a40038012) (w 0x13840048003041e 0xe011801f0022 0xe00180070011 0x52c003ca050e65)) (q (w 0x29c53d804c8013 0x1bfc04682bf060a 0x5ec26384cf116e 0x139400186d7001e) (w 0x1cbc4d640118242 0x4dc13389a10642 0xacc46c82c30012 0x2eac2fb813d011a)))) (q (q (q (w 0x3c26388b7099a 0x48405084e50dae 0x132004c0030022 0x1bfc15f8257060a) (w 0x3c267808d0566 0x29c27280030dae 0x4442da40118242 0x23446c82c30106)) (q (w 0x139400186d7001e 0x4409084cd1756 0x1a004c17b0012 0x1e263808d116e) (w 0x4601b83b902e5 0x2eb41db842f02e5 0x1c28688d8802b 0x2b40908007811a))) (q (q (w 0x440508015001e 0xc00480a10bbe 0x37c01583a48013 0x134101809a8023) (w 0x9440f088890fc6 0x37c53d8c150caa 0x17405381fd0566 0x22dc26685f702f6)) (q (w 0x2426786ff098e 0x18743af40158242 0x2a200bc5c50eb6 0x22dc37f8449012a) (w 0x133426384cf0d8a 0x1742ef812102f6 0x5a004c009002a 0x28a00ac76705e2)))))) (q (q (q (q (q (w 0xe7423840098012 0x5c0428374802f 0x5b45fe802b0c8e 0x1c403084e50dae) (w 0x14c099814b0bbe 0x5e00180090172 0x18c400784391719 0x23c12b8a8b0e16)) (q (w 0x1c44c580a90122 0x1b145d886ff0bbe 0x5c26684c7099e 0x184004817b03de) (w 0x2d4200bc00900da 0x66403875503ce 0x290400fc4871449 0x6421b8a390f7a))) (q (q (w 0x1832011c137008e 0x194c21b8a7b143e 0x177c011812702e2 0x191c55b8b4f001e) (w 0x60c015818103de 0x8e0348071023e 0x177c57b808500b9 0x6bc0e5850d0816)) (q (w 0x47c0c1802b0266 0x5a4034818b00e2 0x960018009002e 0x94014c1eb0655) (w 0xc0c18023009e 0x29a004c0170012 0x5c074818d14f6 0x2600484c7116e)))) (q (q (q (w 0x260048017019d 0x184399850b11b1 0x1e5405d81cc802f 0x1ecc4088803100e) (w 0x290400f878e8047 0x239200fca390f7a 0x29a012c7bd090e 0x1d4023802512c2)) (q (w 0xc36b800f0132 0x2405a806109ca 0xbe03a8008805b 0x2440d8815b0a41) (w 0x1014206807f04f2 0x19c04c806f008e 0xb4004817b016a 0x232a01bc02f00c2))) (q (q (w 0xbc01b800f050a 0xb426685f70d8a 0xb60308009016a 0xeac3ca80271011) (w 0x9e00785210116 0x21fc0078061000d 0xb400480750ea6 0x20401140078006)) (q (w 0x10e42b78091098e 0x1014205850d0bbe 0x43443f806700de 0x2405f817b00ea) (w 0xb4003800300c2 0x24403285de805b 0x5ec05a802d005e 0x1e00380610012))))) (q (q (q (q (w 0xa016c6470229 0xf4414e40378ea6 0x7440e58647035e 0xbd449f81ec807b) (w 0x10dc00c4043828a 0x31ec021802b0c8e 0x177c00f803d0296 0xc540238037001e)) (q (w 0x18c03a80990236 0x6600380090006 0x102a01bc96d03a1 0x31ec01ec06700de) (w 0x7c05a80370087 0x1c04c801901b2 0x21200cc02f0012 0x3dc0a240378056))) (q (q (w 0x7c00c85df006e 0x660048099005e 0x201c2a8848714b9 0x11c01289611022) (w 0x18c36b800f0132 0x1c00480b50006 0x7e017801909ca 0x3c401580f70e41)) (q (w 0x17dc0038009016a 0x7340434037899a 0xdc3e387bd0f72 0x2d400c802f003e) (w 0x24fc2ef40198012 0x824064867b0a1a 0x1e432381d100a2 0x1d4c024800e803f)))) (q (q (q (w 0x7c00487210056 0xbe00180070032 0xf440d981af0539 0x2404c801f005e) (w 0x7e0018019000e 0x143402e803d00c9 0x1c0e5887f0bbe 0x2d40018019003e)) (q (w 0x61a003c0f70012 0x37427280610322 0x102004c003000e 0x58417082b717fe) (w 0x31409d80c30266 0x2e400d834701f2 0xf940a7820f092a 0x374004820f030e))) (q (q (w 0x1dea003c003000e 0x1a84002869f07de 0x24426681b10bee 0xea004c06102f6) (w 0xebc03986c102b2 0xd9419b83690332 0x143c28a81c7002e 0x28411581050bba)) (q (w 0x2e40ec813300a6 0x139400180070fd6 0xf5416a401980c2 0xd6c18c85cf0332) (w 0xc39982bf0a16 0x30c08285dd005a 0x4cc02980a1045a 0x1c3f580b903b2)))))))) (q (q (q (q (q (q (w 0x2534133401b8006 0x5a00fc00f081a 0x6c00f85cf005a 0x177400c82c305be) (w 0x28411681050186 0x13940ec813300a6 0x2e4001800700c2 0x51c2b88808802f)) (q (w 0x6605b87251016 0x3b404580e71011 0x13b42b88afc8037 0x45c1a78568803f) (w 0x3400e848f003e 0x6c4ab83f50a42 0x13345d585f70032 0x1efa006c2190e0a))) (q (q (w 0x664194800d12d2 0x1c00185170a52 0x173a006c2190e0a 0x1c5c673800d0c6a) (w 0xe641d7800f0842 0x30c2ee898b0016 0x2841168105008e 0x13940ec813300a6)) (q (w 0x5c05c8003000e 0x2ec233400b80c2 0x56413c8165081a 0x1840bd80910362) (w 0x56405d8164801b 0x6c400680270033 0x5c0058a110122 0x5ec2ee8105008e)))) (q (q (q (w 0x13940ec813300a6 0x2e4001800700c2 0x5e03a800b81ee 0x6e00780270049) (w 0x284400d87530019 0x2d400b8099008e 0xc00585dd0126 0x6dc5ba400b800e)) (q (w 0xfa006c02b0c8e 0xdcc252850907a6 0x5a40148133026e 0x3c006898b009e) (w 0x11c456d82c107b2 0x3a42ee806900e2 0x1c0c580a3013e 0x27a006c00b0006))) (q (q (w 0xf8400bc133017a 0x264c35b401b85be 0x1e742e7840d04ce 0x74c065855f0576) (w 0x14ac19582c306be 0x64c09b810307c2 0x760b48183023e 0x2044404867d0ea9)) (q (w 0x131c10c80d30e0a 0x1ef40b38750803f 0x9e58c87bf0f8e 0x13941d98137013d) (w 0x1c00d800f003a 0x6e006800b0006 0x235a00ec99b0349 0x7440383a10176))))) (q (q (q (q (w 0x3c09a80cd003b 0x24ec5088b4f0396 0x1c4034802b0c8e 0x47c2ee804703de) (w 0xc00381210306 0xa600d800d0016 0xc5d682df0b8d 0x24ec00f402d89ca)) (q (w 0x28c04f802703de 0x4cc016800f00f2 0x2c00184e50766 0x1c00d80290bba) (w 0x6e005818b001a 0x60c980010265 0x427283b3002d 0x6c006800b0006))) (q (q (w 0x3c00e81a28003 0x72c09a8c7b0816 0x11c015893b1422 0x7bc03880690bba) (w 0x5a40908183023e 0x6c006800b000e 0x22450040178002 0xac0788057032e)) (q (w 0x17dc654813305ea 0x284410c8731099a 0x404f801d8346 0x2c00184e50766) (w 0x6006801b002e 0x62c00085dd000d 0x1a1435240018016 0x2c012878e8017)))) (q (q (q (w 0x1ef401088628017 0x2c0078a1111ca 0x3c26685f70d8a 0xd1c04c80750ea6) (w 0x2e00080b50006 0x1ef43c7848719d9 0xac02180e0801b 0x2d426685f701e2)) (q (w 0x27740ba8852802f 0x68c2648521002e 0x17745088169016a 0x56417d8164802f) (w 0x2d42ee8a110e3a 0x1b140068685001e 0x2d401184cd0bee 0x2c03a8099002e))) (q (q (w 0x142000c0070002 0x1cca005c0790c8e 0x6da006c64703d6 0x3c2d680310022) (w 0x52c16f800d0023 0x40c7800707c2 0x16439940178006 0x4ba00dc1eb02f2)) (q (w 0x303c33b869312c6 0x61455987030546 0x1f400d804f004e 0x162c44985c1080a) (w 0x14ac0a585dd076e 0x2200dc003000e 0x5e439982710056 0x42004c5dd0172)))))) (q (q (q (q (q (w 0x2e4099800903d6 0x112400d82e105fa 0x40c7806d002e 0xf84161852b0296) (w 0xc00380b90266 0x2ccc39e8b288013 0x140ac85f70116 0x61401389e5099a)) (q (w 0x400480ce800b 0x3408681148013 0x40a580bf0bba 0x2ae2006c003000e) (w 0x3c170800503d6 0x1d444985c1080a 0x1774033806f01b6 0x24c05f817b031e))) (q (q (w 0xc0a5800707c2 0x2e40998001001a 0x26414e40058012 0x432006c06d013a) (w 0x2c0068115017a 0x2400080070bba 0xa740d9400b800a 0x1d400e80d6801b)) (q (w 0x177404c800d024e 0x24001818f000e 0x16000800b000a 0x16fc22f89930d8d) (w 0x1ccc2e781d3081a 0x73c2868507060a 0x63c2d1864711b2 0x28441d880c30732)))) (q (q (q (w 0x4fc2ee86410772 0x400280d10252 0x682004c003000e 0xc400481b10032) (w 0xee40078a11022a 0x63c2ee85ad0026 0x4fc023818b0c82 0x1c00280d10252)) (q (w 0x1409680030002 0x24ea000c001000e 0xcc090811f01d6 0x2ac08c826d0396) (w 0x53c07d826902de 0x160008003000e 0x4002806702fd 0xbd404f40018006))) (q (q (w 0x1ac19a40058096 0x421185de800f 0x2e04b80008013 0x13340ac86a10589) (w 0xac02281850d82 0x60c2ee8071060a 0x35c09081931426 0x1ec09180b9000a)) (q (w 0x15b44208afc801b 0x61409781e701fe 0x1c1426689630202 0xe403d800f0432) (w 0x460228106801f 0x28440ac8abd10ed 0x1cc401c800f030a 0x1400685dd0432))))) (q (q (q (w 0x2e400580110012 0xc000807b0246 0x12c07b8732800b 0x36001814b0002) (w 0x74c1bf86df0e65 0x133c06f86a10dfe 0x340c2817b099a 0xfcc0a584d50586)) (q (w 0x177409981d907c2 0xc002818f0012 0x3f2006c0b90002 0x3e00080450082) (w 0x86439881e70029 0x37c00784cf0dfe 0x19042d184d5000e 0x240bd800d01a2))) (q (w 0x40018005031e 0x404b8005019e 0xd402582a6800b 0x48c05c800b067e) (w 0x140a7800100f6 0x400284010006 0x2db0006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h80 h95 h96 h123 h125 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2460170 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4036,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u73 Z1264 73),Z2211,Z3385⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2333,Z3635⟩,⟨(R u80 Z805 80),(R u98 Z1837 98),(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨Z1032,(R u56 Z2028 56),(R (R Z2938 u59 59) u61 61),Z3931⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4057,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1316 82),Z2239,Z3467⟩,⟨(R u73 Z554 73),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z2364,Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u69 69) u97 97),Z2656,Z3859⟩,⟨(R u18 Z1083 18),Z2076,Z2994,Z3952⟩⟩,⟨⟨⟨Z322,Z4103,Z322,Z322⟩,(R (R Z1367 u31 31) u59 59),Z2261,Z3536⟩,⟨Z633,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2446,Z3737⟩,⟨Z937,(R u98 Z1943 98),Z2736,Z3881⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),(R u128 Z3109 128),Z3973⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4122,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u32 Z1413 32),(R Z2299 u61 61),Z3589⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z1794 u67 67) u97 97),(R (R Z2537 u81 81) u97 97),Z3773⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R u56 Z2871 56),Z3909⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2171,Z3317,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4041,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u73 Z1271 73),(R (R Z2221 u111 111) u123 123),Z3432⟩,⟨⟨Z530,Z4149,Z530,Z530⟩,Z1481,(R u62 Z2341 62),Z3642⟩,⟨(R u80 Z812 80),Z1855,Z2624,Z3828⟩,⟨Z1044,Z2039,(R (R Z2960 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4062,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1329 82),Z2243,Z3493⟩,⟨Z581,(R u34 (R u1 Z1663 1) 34),(R u63 Z2388 63),Z3699⟩,⟨(R u82 Z907 82),Z1905,Z2681,Z3863⟩,⟨(R u82 Z1103 82),Z2093,(R Z3016 u126 126),Z3956⟩⟩,⟨⟨⟨Z336,Z4107,Z336,Z336⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3543⟩,⟨(R u73 Z645 73),Z1754,(R (R Z2460 u16 16) u64 64),Z3745⟩,⟨Z948,Z1960,(R Z2749 u119 119),Z3885⟩,⟨(R Z1176 u95 95),(R u34 Z2134 34),(R u128 Z3115 128),Z3978⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4127,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,Z1424,Z2311,Z3595⟩,⟨Z722,(R u34 Z1800 34),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u82 Z998 82),Z2011,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3915⟩,⟨Z1211,Z2177,Z3323,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u73 Z1280 73),Z2226,Z3451⟩,⟨⟨(R u73 Z539 73),Z4156,(R u73 Z539 73),(R u73 Z539 73)⟩,(R (R Z1497 u95 95) u125 125),(R u62 Z2345 62),Z3661⟩,⟨(R u80 Z821 80),Z1868,(R (R Z2642 u119 119) u123 123),Z3832⟩,⟨Z1053,Z2046,(R (R Z2964 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨Z308,Z4083,Z308,Z308⟩,Z1341,Z2252,Z3500⟩,⟨(R u80 Z610 80),(R u34 Z1719 34),(R u63 Z2396 63),Z3719⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),Z2700,Z3873⟩,⟨(R u82 Z1115 82),(R u73 Z2100 73),Z3086,Z3963⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4112,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u32 Z1395 32),Z2275,Z3564⟩,⟨(R u73 Z651 73),Z1765,(R u128 (R u80 Z2480 80) 128),Z3758⟩,⟨(R (R Z964 u67 67) u81 81),Z1971,(R u62 (R u56 Z2755 56) 62),Z3897⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),(R u62 Z3194 62),Z3985⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z4133,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z1436,(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1811 34),(R u98 (R u82 Z2577 82) 98),Z3793⟩,⟨(R u82 Z1009 82),Z2016,Z2912,Z3920⟩,⟨Z1236,Z2185,Z3331,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4053,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1302 18),Z2231,Z3462⟩,⟨Z545,(R (R Z1549 u96 96) u126 126),Z2356,Z3670⟩,⟨(R (R u80 Z829 80) u96 96),Z1880,(R u56 Z2652 56),Z3848⟩,⟨(R (R Z1072 u69 69) u81 81),Z2064,(R u62 Z2972 62),Z3947⟩⟩,⟨⟨⟨Z315,Z4091,Z315,Z315⟩,Z1355,Z2256,Z3517⟩,⟨Z621,(R u98 Z1737 98),(R u63 Z2402 63),Z3725⟩,⟨Z924,(R u98 Z1936 98),(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨Z1132,(R u73 Z2109 73),(R (R Z3093 u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u80 Z384 80),Z4117,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1404,Z2281,Z3577⟩,⟨Z660,Z1777,Z2511,Z3762⟩,⟨Z970,(R Z1984 u55 55),(R u62 (R u56 Z2767 56) 62),Z3904⟩,⟨(R u56 Z1189 56),(R u98 Z2160 98),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z3999⟩⟩,⟨⟨⟨Z498,Z4138,Z498,Z498⟩,(R Z1446 u96 96),Z2329,Z3619⟩,⟨(R u80 Z752 80),(R u98 Z1827 98),Z2594,Z3801⟩,⟨Z1021,Z2020,Z2932,Z3926⟩,⟨(R Z1256 u9 9),(R Z2195 u59 59),Z3339,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4038,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1265,(R (R Z2217 u111 111) u123 123),Z3399⟩,⟨⟨Z519,Z4144,Z519,Z519⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u62 Z2335 62),Z3637⟩,⟨(R u80 Z807 80),(R u98 Z1839 98),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z1038,(R u56 Z2030 56),Z2946,Z3932⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4058,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1319 82),Z2240,Z3488⟩,⟨Z557,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),Z2370,Z3688⟩,⟨(R u18 Z891 18),(R (R Z1901 u69 69) u97 97),(R u56 Z2664 56),Z3860⟩,⟨(R u18 Z1088 18),(R Z2086 u9 9),Z2995,Z3953⟩⟩,⟨⟨⟨Z323,Z4104,Z323,Z323⟩,Z1375,Z2265,Z3538⟩,⟨Z634,Z1746,(R Z2456 u64 64),Z3738⟩,⟨Z938,(R u98 Z1948 98),Z2745,Z3882⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),(R u128 Z3110 128),Z3974⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4124,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z1414,(R Z2300 u61 61),Z3591⟩,⟨(R u80 Z700 80),(R (R Z1795 u67 67) u97 97),(R (R Z2538 u81 81) u97 97),Z3774⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),(R u56 Z2872 56),Z3911⟩,⟨(R u32 Z1199 32),Z2172,Z3318,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u73 Z1273 73),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,Z1490,Z2342,Z3644⟩,⟨(R u80 Z814 80),Z1860,Z2630,Z3829⟩,⟨Z1046,Z2041,(R (R Z2961 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,(R u82 Z1331 82),Z2247,Z3495⟩,⟨Z585,(R u34 (R u1 Z1666 1) 34),(R u63 Z2390 63),Z3703⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),Z2682,Z3864⟩,⟨(R u82 Z1107 82),(R u73 Z2094 73),(R Z3017 u126 126),Z3958⟩⟩,⟨⟨⟨Z346,Z4108,Z346,Z346⟩,(R (R Z1392 u95 95) u123 123),Z2270,Z3553⟩,⟨Z647,Z1756,(R (R Z2461 u16 16) u64 64),Z3749⟩,⟨Z950,Z1962,(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),(R u128 Z3116 128),Z3979⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4128,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,Z1428,Z2320,Z3596⟩,⟨Z724,(R u34 Z1801 34),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R u82 Z999 82),Z2013,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3916⟩,⟨Z1214,Z2179,Z3325,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4047,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1288,Z2228,Z3456⟩,⟨⟨(R u73 Z541 73),Z4159,(R u73 Z541 73),(R u73 Z541 73)⟩,(R (R Z1499 u95 95) u125 125),(R u62 Z2348 62),Z3663⟩,⟨(R (R u80 Z826 80) u96 96),Z1874,(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z1058,Z2052,Z2965,Z3943⟩⟩,⟨⟨⟨Z309,Z4085,Z309,Z309⟩,Z1343,Z2253,Z3505⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R u63 Z2398 63),Z3721⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1918 34),Z2706,Z3874⟩,⟨(R u82 Z1120 82),Z2102,Z3087,Z3964⟩⟩,⟨⟨⟨Z353,Z4114,Z353,Z353⟩,(R u32 Z1399 32),Z2276,Z3572⟩,⟨Z654,Z1768,(R u128 (R u80 Z2481 80) 128),Z3759⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1979 u55 55),(R u56 Z2757 56),Z3900⟩,⟨Z1182,(R u98 Z2154 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z3993⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4134,(R u73 Z455 73),(R u73 Z455 73)⟩,Z1440,(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1813 34),(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨(R u82 Z1010 82),(R u56 Z2017 56),Z2920,Z3922⟩,⟨Z1239,(R Z2191 u59 59),Z3333,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4054,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1303 18),Z2233,Z3463⟩,⟨Z548,(R (R Z1550 u96 96) u126 126),Z2357,Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u56 Z2653 56),Z3849⟩,⟨(R (R Z1074 u69 69) u81 81),Z2065,(R u62 Z2977 62),Z3949⟩⟩,⟨⟨⟨Z317,Z4093,Z317,Z317⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3521⟩,⟨Z622,(R u98 Z1739 98),Z2404,Z3726⟩,⟨Z926,(R u98 Z1937 98),(R (R Z2724 u55 55) u61 61),Z3878⟩,⟨Z1135,Z2117,(R (R Z3094 u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨(R u80 Z388 80),Z4118,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u32 Z1406 32),Z2285,Z3578⟩,⟨(R u73 Z663 73),Z1778,Z2512,Z3763⟩,⟨(R u18 Z972 18),Z1985,(R u62 (R u56 Z2768 56) 62),Z3906⟩,⟨(R u32 Z1190 32),(R u98 Z2163 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4002⟩⟩,⟨⟨⟨(R Z511 u66 66),Z4139,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1447,Z2330,Z3620⟩,⟨(R u80 Z755 80),(R u98 Z1828 98),Z2597,Z3803⟩,⟨Z1023,(R u56 Z2021 56),(R (R Z2933 u59 59) u61 61),Z3928⟩,⟨(R Z1259 u9 9),(R Z2196 u59 59),Z3341,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4039,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u73 Z1267 73),(R (R Z2219 u111 111) u123 123),Z3417⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,(R (R Z1473 u31 31) u61 61),(R u62 Z2337 62),Z3639⟩,⟨(R u80 Z808 80),Z1852,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨Z1039,(R u56 Z2031 56),Z2948,Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1323 82),Z2241,Z3489⟩,⟨Z565,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R Z2381 u126 126),Z3691⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1903 u69 69) u97 97),(R u56 Z2665 56),Z3861⟩,⟨(R u18 Z1089 18),(R Z2089 u9 9),Z3001,Z3954⟩⟩,⟨⟨⟨Z334,Z4105,Z334,Z334⟩,(R Z1388 u95 95),Z2266,Z3540⟩,⟨(R Z640 u9 9),Z1751,(R (R Z2458 u16 16) u64 64),Z3739⟩,⟨Z940,(R u98 Z1950 98),(R (R Z2747 u119 119) u125 125),Z3883⟩,⟨Z1156,(R u34 Z2131 34),Z3112,Z3975⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4125,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1418,(R Z2302 u61 61),Z3593⟩,⟨(R u80 Z709 80),(R (R Z1796 u67 67) u97 97),(R (R Z2539 u81 81) u97 97),Z3784⟩,⟨Z995,(R (R Z2009 u111 111) u119 119),(R u56 Z2875 56),Z3912⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2174,Z3319,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4043,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1274,Z2223,Z3446⟩,⟨⟨Z532,Z4153,Z532,Z532⟩,(R (R Z1495 u95 95) u125 125),(R u62 Z2343 62),Z3651⟩,⟨(R u80 Z816 80),Z1866,Z2636,Z3830⟩,⟨Z1048,Z2042,(R Z2962 u123 123),Z3938⟩⟩,⟨⟨⟨Z303,Z4079,Z303,Z303⟩,(R u82 Z1332 82),Z2249,Z3496⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1668 1) 34),(R u63 Z2392 63),Z3706⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R Z2696 u120 120),Z3866⟩,⟨(R u82 Z1109 82),Z2096,Z3071,Z3959⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4109,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1393 u95 95) u123 123),Z2272,Z3559⟩,⟨Z648,Z1763,(R u128 Z2473 128),Z3752⟩,⟨Z952,Z1963,(R (R Z2752 u119 119) u125 125),Z3895⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3117,Z3981⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4130,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1429,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z735,(R u34 Z1802 34),(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨(R u82 Z1000 82),(R u56 Z2014 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3918⟩,⟨(R (R Z1234 u96 96) u120 120),Z2181,Z3327,Z4023⟩⟩⟩,⟨⟨⟨⟨Z158,Z4048,Z158,Z158⟩,(R u18 Z1290 18),Z2229,Z3458⟩,⟨⟨(R u73 Z542 73),Z4160,(R u73 Z542 73),(R u73 Z542 73)⟩,Z1532,(R u62 Z2349 62),Z3665⟩,⟨(R (R u80 Z827 80) u96 96),Z1875,(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z1064,Z2055,(R u62 Z2966 62),Z3944⟩⟩,⟨⟨⟨Z310,Z4087,Z310,Z310⟩,Z1344,Z2254,Z3506⟩,⟨Z618,(R u98 Z1735 98),(R u63 Z2399 63),Z3722⟩,⟨Z917,(R u34 Z1922 34),Z2719,Z3875⟩,⟨(R u82 Z1121 82),(R u73 Z2103 73),Z3091,Z3965⟩⟩,⟨⟨⟨Z363,Z4115,Z363,Z363⟩,(R u32 Z1400 32),Z2277,Z3574⟩,⟨(R u73 Z656 73),Z1769,Z2488,Z3760⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1982 u55 55),(R u62 Z2761 62),Z3901⟩,⟨(R u32 Z1184 32),(R u98 Z2157 98),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z3995⟩⟩,⟨⟨⟨Z471,Z4135,Z471,Z471⟩,(R Z1443 u96 96),(R Z2327 u125 125),Z3617⟩,⟨(R Z750 u31 31),Z1824,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R u82 Z1011 82),Z2018,Z2921,Z3923⟩,⟨Z1242,(R Z2193 u59 59),Z3335,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4055,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1308 18),Z2235,Z3464⟩,⟨(R u73 Z550 73),(R (R Z1552 u96 96) u126 126),Z2359,Z3682⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R u56 Z2654 56),Z3854⟩,⟨Z1076,Z2067,(R u62 Z2978 62),Z3950⟩⟩,⟨⟨⟨Z318,Z4097,Z318,Z318⟩,(R (R Z1364 u31 31) u59 59),Z2258,Z3524⟩,⟨Z628,(R u98 Z1740 98),Z2435,Z3733⟩,⟨Z934,(R u98 Z1938 98),(R (R Z2726 u55 55) u61 61),Z3879⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),(R (R Z3096 u59 59) u64 64),Z3971⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4119,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u32 Z1407 32),Z2287,Z3579⟩,⟨Z671,Z1780,Z2513,Z3764⟩,⟨(R u18 Z974 18),Z1988,Z2789,Z3907⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2166,(R u128 (R u127 Z3296 127) 128),Z4005⟩⟩,⟨⟨⟨Z512,Z4141,Z512,Z512⟩,Z1464,Z2331,Z3632⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1829 98),Z2598,Z3805⟩,⟨Z1025,(R u56 Z2025 56),(R (R Z2934 u59 59) u61 61),Z3929⟩,⟨(R Z1260 u9 9),Z2198,Z3351,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4040,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1268,(R Z2220 u123 123),Z3424⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,Z1478,(R u62 Z2339 62),Z3641⟩,⟨(R u80 Z810 80),Z1854,Z2623,Z3827⟩,⟨Z1043,Z2033,(R (R Z2959 u123 123) u125 125),Z3934⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1325 82),Z2242,Z3491⟩,⟨Z568,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R u63 Z2385 63),Z3697⟩,⟨(R u82 Z906 82),(R (R Z1904 u69 69) u97 97),Z2671,Z3862⟩,⟨(R u18 Z1095 18),Z2091,Z3007,Z3955⟩⟩,⟨⟨⟨Z335,Z4106,Z335,Z335⟩,(R (R Z1389 u95 95) u123 123),Z2268,Z3542⟩,⟨(R Z643 u9 9),Z1752,(R (R Z2459 u16 16) u64 64),Z3741⟩,⟨Z941,Z1958,(R (R Z2748 u119 119) u125 125),Z3884⟩,⟨Z1167,(R u34 Z2132 34),(R u128 Z3114 128),Z3976⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4126,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,Z1423,Z2307,Z3594⟩,⟨(R u80 Z713 80),Z1799,Z2541,Z3786⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),(R u56 Z2878 56),Z3913⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2175,Z3321,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u73 Z1277 73),Z2224,Z3447⟩,⟨⟨(R Z536 u9 9),Z4155,(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R Z1496 u95 95) u125 125),Z2344,Z3654⟩,⟨(R u80 Z818 80),Z1867,(R (R Z2641 u119 119) u123 123),Z3831⟩,⟨Z1051,Z2044,(R Z2963 u125 125),Z3940⟩⟩,⟨⟨⟨Z306,Z4081,Z306,Z306⟩,Z1337,Z2250,Z3498⟩,⟨(R u80 Z604 80),(R u34 (R u1 Z1669 1) 34),(R u63 Z2394 63),Z3716⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R Z2699 u120 120),Z3868⟩,⟨(R u82 Z1113 82),(R u73 Z2097 73),Z3085,Z3961⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4111,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1394,Z2274,Z3560⟩,⟨(R u73 Z650 73),Z1764,(R u128 (R u80 Z2477 80) 128),Z3756⟩,⟨Z961,Z1965,Z2753,Z3896⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),(R Z3121 u123 123),Z3983⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z4131,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,Z1430,(R Z2324 u111 111),Z3614⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1810 34),(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨(R u82 Z1007 82),Z2015,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3919⟩,⟨Z1235,Z2183,Z3328,Z4024⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z4051,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u18 Z1297 18),Z2230,Z3460⟩,⟨⟨Z544,Z4165,Z544,Z544⟩,Z1534,Z2351,Z3666⟩,⟨(R (R u80 Z828 80) u96 96),Z1877,Z2647,Z3837⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2063 u120 120),(R u62 Z2971 62),Z3945⟩⟩,⟨⟨⟨Z314,Z4088,Z314,Z314⟩,Z1349,Z2255,Z3510⟩,⟨Z620,(R u98 Z1736 98),(R u63 Z2401 63),Z3724⟩,⟨Z922,(R u98 Z1932 98),(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨Z1129,(R u73 Z2106 73),(R (R Z3092 u59 59) u64 64),Z3967⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4116,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1401 32),Z2278,Z3575⟩,⟨(R u73 Z657 73),Z1770,Z2499,Z3761⟩,⟨(R (R Z969 u67 67) u81 81),(R Z1983 u55 55),(R u62 Z2762 62),Z3902⟩,⟨(R u32 Z1187 32),(R u98 Z2158 98),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z3997⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4136,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R Z1445 u96 96),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u80 Z751 80),(R u98 Z1826 98),(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R u82 Z1012 82),(R u56 Z2019 56),Z2922,Z3924⟩,⟨Z1248,(R Z2194 u59 59),Z3337,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4056,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1311 u30 30),Z2236,Z3465⟩,⟨(R u73 Z551 73),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2362,Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,Z2655,Z3858⟩,⟨(R u18 Z1077 18),Z2070,Z2989,Z3951⟩⟩,⟨⟨⟨Z320,Z4099,Z320,Z320⟩,(R (R Z1366 u31 31) u59 59),Z2259,Z3525⟩,⟨Z632,(R u98 Z1742 98),Z2440,Z3735⟩,⟨Z935,(R u98 Z1942 98),Z2732,Z3880⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),(R u128 Z3108 128),Z3972⟩⟩,⟨⟨⟨Z402,Z4121,Z402,Z402⟩,(R u32 Z1412 32),(R Z2297 u61 61),Z3582⟩,⟨(R (R Z694 u16 16) u30 30),Z1789,Z2525,Z3765⟩,⟨(R u18 Z981 18),Z1997,(R (R Z2805 u120 120) u126 126),Z3908⟩,⟨(R u56 Z1192 56),Z2170,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4007⟩⟩,⟨⟨⟨Z517,Z4142,Z517,Z517⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u62 Z2332 62),Z3633⟩,⟨(R u80 Z804 80),(R u98 Z1836 98),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z1027,(R u56 Z2027 56),(R (R Z2935 u59 59) u61 61),Z3930⟩,⟨Z1262,Z2205,Z3384,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
