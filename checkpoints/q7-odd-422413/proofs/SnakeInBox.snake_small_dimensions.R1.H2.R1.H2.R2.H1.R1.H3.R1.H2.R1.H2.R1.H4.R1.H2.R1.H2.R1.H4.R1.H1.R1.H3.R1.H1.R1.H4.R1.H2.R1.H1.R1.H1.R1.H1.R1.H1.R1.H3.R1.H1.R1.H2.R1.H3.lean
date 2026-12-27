import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094107701) (lf 7315742819) (lf 12482723875)) (node (lf 96216999387271) (lf 138551351550108) (lf 1024059) (lf 827488)) (node (lf 10404224881745549475850) (lf 15906480269) (lf 3424567) (lf 10404224881745549475850)) (node (lf 1908921) (lf 14967005339) (lf 3342709) (lf 1908921))) (node (node (lf 10134560903) (lf 1515577) (lf 16040911023) (lf 138550143057966)) (node (lf 3422773267) (lf 11953940565911115726914) (lf 139104597278908) (lf 138553901154406)) (node (lf 86322065875085) (lf 62128917192721) (lf 3178821) (lf 86322065875085)) (node (lf 1433647) (lf 14832738461) (lf 9663963152) (lf 1433647))) (node (node (lf 110511187435657) (lf 16711622809) (lf 1990771) (lf 12483076154)) (node (lf 47830836387863) (lf 126457260597382) (lf 3178761) (lf 47830836387863)) (node (lf 106113677893777) (lf 958549) (lf 3473751) (lf 106113677893777)) (node (lf 1071952929991475342) (lf 57731273482311) (lf 102264782405656) (lf 1071952929991475342))) (node (node (lf 13624270987) (lf 1548349) (lf 139104664576213) (lf 14362001475)) (node (lf 963870386017198226) (lf 7181262859) (lf 3260709) (lf 963870386017198226)) (node (lf 11745419399) (lf 8120885333) (lf 3539303) (lf 11745419399)) (node (lf 16174817457) (lf 1071983720075411622) (lf 133051376877596) (lf 16174817457)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 7181459531) (lf 16241279011)) (node (lf 10035389090457605750792) (lf 175926223011888) (lf 1702428836518248506) (lf 16241279072)) (node (lf 10537361547) (lf 183623811121166) (lf 3178809) (lf 10537361547)) (node (lf 58827026571307) (lf 122060556288154) (lf 3449251) (lf 58827026571307))) (node (node (lf 11208351879) (lf 66524279136281) (lf 1657386792527921232) (lf 117659958689846)) (node (lf 12013707411) (lf 14228750536) (lf 3162371) (lf 16912449642)) (node (lf 121508719730837) (lf 1728595) (lf 3342661) (lf 121508719730837)) (node (lf 1360113478899417102) (lf 6510321745) (lf 105562780467216) (lf 1360113478899417102))) (node (node (lf 1006739467) (lf 4094124059) (lf 134706483585203) (lf 133053390143546)) (node (lf 30238650327047) (lf 7047094345) (lf 3490065) (lf 30238650327047)) (node (lf 105563922071696) (lf 14832803989) (lf 3318163) (lf 105563922071696)) (node (lf 62126769446959) (lf 1612345848116068390) (lf 126454038577176) (lf 62126769446959))) (node (node (lf 86321394720907) (lf 35738221977629) (lf 138555110105300) (lf 16107044931)) (node (lf 101715094462613) (lf 1679437) (lf 3211559) (lf 101715094462613)) (node (lf 15503515783) (lf 8120885321) (lf 3391851) (lf 15503515783)) (node (lf 63225610002451) (lf 13282196222757368004680) (lf 12482723870) (lf 63225610002451)))) (node (node (node (lf 2617319431) (lf 101717107957911) (lf 68727060930667) (lf 105564793733166)) (node (lf 7674566190327676371080) (lf 106115490054320) (lf 8389369917) (lf 16107044965)) (node (lf 837755303000948874) (lf 7583965261) (lf 3350935) (lf 837755303000948874)) (node (lf 12483674283) (lf 68725987057749) (lf 3219847) (lf 12483674283))) (node (node (lf 7305658333200028598407) (lf 106115288719513) (lf 132507192107241) (lf 131953610063926)) (node (lf 12013756563) (lf 5839052807) (lf 3293443) (lf 136355683172466)) (node (lf 8117414157133615939724) (lf 16309199059) (lf 3342667) (lf 8117414157133615939724)) (node (lf 131403519221931) (lf 106994141370980030466244642) (lf 9664544784) (lf 131403519221931))) (node (node (lf 2885804043) (lf 103916399648923) (lf 134156727763122) (lf 117660629778496)) (node (lf 118207768879251) (lf 14027399367) (lf 3359007) (lf 118207768879251)) (node (lf 811043) (lf 1540278906820018198) (lf 3490145) (lf 811043)) (node (lf 62126769446929) (lf 128108608643239) (lf 136349643374616) (lf 62126769446929))) (node (node (lf 25840603766799) (lf 68723839311901) (lf 136905641238713) (lf 14362083414)) (node (lf 828750302635278484) (lf 7315628109) (lf 3440943) (lf 828750302635278484)) (node (lf 1450151) (lf 8120967241) (lf 3375473) (lf 1450151)) (node (lf 133602945163411) (lf 136904835915977) (lf 786462) (lf 133602945163411)))) (node (node (node (lf 4764852231) (lf 101167352135846) (lf 16108069068) (lf 11677810734)) (node (lf 7674638256168252833928) (lf 581699) (lf 139104664395965) (lf 15435907174)) (node (lf 51131384569869) (lf 6510223377) (lf 3473729) (lf 51131384569869)) (node (lf 4094042157) (lf 68725987057693) (lf 3383707) (lf 4094042157))) (node (node (lf 110510650499207) (lf 136901614297241) (lf 1085498367919587504) (lf 105565599039546)) (node (lf 117108525703317) (lf 127007083520135) (lf 3482023) (lf 117108525703317)) (node (lf 157232243359758) (lf 133605092909203) (lf 3490127) (lf 157232243359758)) (node (lf 792729753094504590) (lf 860261) (lf 138548129792016) (lf 792729753094504590))) (node (node (lf 11476770955) (lf 103366643826842) (lf 112434528969722038816768052) (lf 131954281152576)) (node (lf 118209782145171) (lf 14027399305) (lf 3490079) (lf 118209782145171)) (node (lf 56628540137479) (lf 122060220809366) (lf 3359079) (lf 56628540137479)) (node (lf 106114751783057) (lf 1071984270166999238) (lf 117658213859356) (lf 106114751783057))) (node (node (lf 25840603750407) (lf 139100906021021) (lf 16712007864) (lf 131955757547606)) (node (lf 1269787) (lf 15906480331) (lf 3162419) (lf 1269787)) (node (lf 1515697) (lf 14967087315) (lf 3539313) (lf 1515697)) (node (lf 133053390676114) (lf 16712081641) (lf 16241279006) (lf 133053390676114))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852236853) (lf 7315742795) (lf 14362001443)) (node (lf 79174434898054) (lf 1581121) (lf 942187) (lf 15435874400)) (node (lf 102814874558611) (lf 5436399631) (lf 3473719) (lf 102814874558611)) (node (lf 1908873) (lf 14161633435) (lf 3252619) (lf 1908873))) (node (node (lf 11208302727) (lf 35737953558581) (lf 131957436235950) (lf 102266795671606)) (node (lf 5570453523) (lf 1679561) (lf 139104060407996) (lf 16107044970)) (node (lf 121506840682645) (lf 132505178579089) (lf 3195205) (lf 121506840682645)) (node (lf 26941189316623) (lf 16980353181) (lf 95667175669776) (lf 26941189316623))) (node (node (lf 13490069641) (lf 1531963) (lf 7852679219) (lf 126456320278586)) (node (lf 47832447000599) (lf 1646665) (lf 3260681) (lf 47832447000599)) (node (lf 106113677861009) (lf 14832804051) (lf 3490135) (lf 106113677861009)) (node (lf 1450033) (lf 57731273252903) (lf 105563317338136) (lf 1450033))) (node (node (lf 11476885643) (lf 35738222026797) (lf 139104933028053) (lf 786499)) (node (lf 963870386017198214) (lf 12175328511995280900106) (lf 3309861) (lf 963870386017198214)) (node (lf 15503581351) (lf 6510272585) (lf 3211625) (lf 15503581351)) (node (lf 16174686353) (lf 1908841) (lf 136349911810076) (lf 16174686353)))) (node (node (node (lf 9799024774) (lf 1396146674501828630) (lf 7181262891) (lf 16643981347)) (node (lf 79724190736521) (lf 175926222979120) (lf 2072701) (lf 16643981408)) (node (lf 12550643867) (lf 183623408467982) (lf 3211577) (lf 12550643867)) (node (lf 58827831894059) (lf 120960373571738) (lf 3473785) (lf 58827831894059))) (node (node (lf 13355835527) (lf 66524816023577) (lf 1657386792527921200) (lf 12214599734)) (node (lf 10403111059) (lf 1630279) (lf 3187075) (lf 133057014022256)) (node (lf 6936696433977169445004) (lf 63227757748243) (lf 3162439) (lf 6936696433977169445004)) (node (lf 1360113478899384334) (lf 193520556802128) (lf 9664225296) (lf 1360113478899384334))) (node (node (lf 1812045835) (lf 3959840795) (lf 133605898215603) (lf 136351925076026)) (node (lf 47830836371463) (lf 860233) (lf 3522833) (lf 47830836371463)) (node (lf 319523) (lf 16443416725) (lf 3375457) (lf 319523)) (node (lf 62125695688721) (lf 1612345298024710182) (lf 10201415704) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 68723839311925) (lf 2039929) (lf 16241279043)) (node (lf 101715631349911) (lf 6241755211) (lf 3309863) (lf 101715631349911)) (node (lf 100617059360903) (lf 8120885273) (lf 3244397) (lf 100617059360903)) (node (lf 92487031319405306755432466) (lf 136905372803303) (lf 12885426206) (lf 92487031319405306755432466)))) (node (node (node (lf 4764803079) (lf 101717107859607) (lf 110016382146554406048989228) (lf 11677491246)) (node (lf 7674638247921714299016) (lf 106115490054304) (lf 14020088509751603462204) (lf 16241279077)) (node (lf 1286173) (lf 6510223433) (lf 3375425) (lf 1286173)) (node (lf 11678343306) (lf 53332555767837) (lf 3342715) (lf 11678343306))) (node (node (lf 1188989885655097350) (lf 136902151184567) (lf 132507192107217) (lf 133053121708086)) (node (lf 14161240211) (lf 98531217821732469624815622) (lf 3326211) (lf 138554706460786)) (node (lf 8117414155484147122316) (lf 14295916691) (lf 3359055) (lf 8117414155484147122316)) (node (lf 131403519221927) (lf 1884387) (lf 131951059927056) (lf 131403519221927))) (node (node (lf 5033287691) (lf 103916399583387) (lf 1099011914909499570) (lf 12885688384)) (node (lf 100615582834823) (lf 15638012103) (lf 3408159) (lf 100615582834823)) (node (lf 1315106070263595042) (lf 118211661586583) (lf 3514795) (lf 1315106070263595042)) (node (lf 12953460911) (lf 131407277777095) (lf 138548666662936) (lf 12953460911))) (node (node (lf 2080514063) (lf 95509714816837451367415836) (lf 16712106216) (lf 14362124374)) (node (lf 828746454143238280) (lf 6241755149) (lf 3457327) (lf 828746454143238280)) (node (lf 1515687) (lf 6510157849) (lf 3457393) (lf 1515687)) (node (lf 133603213598867) (lf 16712016103) (lf 15435874334) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 101167352135830) (lf 16913375436) (lf 131953073193006)) (node (lf 1204243) (lf 614467) (lf 139104127525053) (lf 131956831289446)) (node (lf 10478164998020038606860) (lf 7583965201) (lf 3506497) (lf 10478164998020038606860)) (node (lf 7315267629) (lf 16980353237) (lf 83572547584016) (lf 7315267629))) (node (node (lf 10268778631) (lf 12953526425) (lf 1085498367919390896) (lf 12482797626)) (node (lf 116558702747794) (lf 127008023044231) (lf 3514795) (lf 116558702747794)) (node (lf 157232243326990) (lf 16309182611) (lf 3539279) (lf 157232243326990)) (node (lf 1071953480082866342) (lf 893029) (lf 85772107743256) (lf 1071953480082866342))) (node (node (lf 13624254603) (lf 103366643761306) (lf 112434676543674628493180980) (lf 133053792796736)) (node (lf 118209782145159) (lf 1044949476249747592) (lf 3522847) (lf 118209782145159)) (node (lf 10847144907794593103878) (lf 122060220711062) (lf 3424615) (lf 10847144907794593103878)) (node (lf 132504104607919) (lf 1071984270166999206) (lf 10469769244) (lf 132504104607919))) (node (node (lf 2080497671) (lf 139101174472861) (lf 136905574121656) (lf 133055269191766)) (node (lf 17044376608787) (lf 13758980237) (lf 3277107) (lf 17044376608787)) (node (lf 1450121) (lf 14967087259) (lf 3195253) (lf 1450121)) (node (lf 3825639475) (lf 16175145161) (lf 16643981342) (lf 3825639475))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 7315742763) (lf 786467)) (node (lf 1187857) (lf 35738222010417) (lf 942139) (lf 868448)) (node (lf 10537361555) (lf 183623811153990) (lf 3506487) (lf 10537361555)) (node (lf 1044936280432230536) (lf 122060556353738) (lf 3375481) (lf 1044936280432230536))) (node (node (lf 13355786375) (lf 35737953558553) (lf 1974385) (lf 105565330604086)) (node (lf 10134659219) (lf 1745097) (lf 1958111) (lf 16241279082)) (node (lf 103914654638221) (lf 132505178546321) (lf 3227973) (lf 103914654638221)) (node (lf 11142049619144025096206) (lf 1135028616360984732) (lf 100065222246416) (lf 11142049619144025096206))) (node (node (lf 13490135177) (lf 4094124083) (lf 134706483716307) (lf 12483117114)) (node (lf 30238650327059) (lf 5436416071) (lf 3326217) (lf 30238650327059)) (node (lf 88521156264080) (lf 16443416787) (lf 3539287) (lf 88521156264080)) (node (lf 35737416622125) (lf 1612345848116297798) (lf 117657945423896) (lf 35737416622125))) (node (node (lf 13624369291) (lf 35738222026781) (lf 136355885498580) (lf 15435874371)) (node (lf 963870385950048390) (lf 13758980235) (lf 3326245) (lf 963870385950048390)) (node (lf 12282290311) (lf 8120967255) (lf 3309929) (lf 12282290311)) (node (lf 132504104607889) (lf 66528037642343) (lf 138548935098396) (lf 132504104607889)))) (node (node (node (lf 1105927) (lf 1396146674501730326) (lf 13355929156955920744490) (lf 16912449571)) (node (lf 114909770817679) (lf 106115288670369) (lf 8389501021) (lf 16912449632)) (node (lf 12550627475) (lf 1712209) (lf 3277113) (lf 12550627475)) (node (lf 58827026554891) (lf 122059885199514) (lf 3539321) (lf 58827026554891))) (node (node (lf 11208417415) (lf 11511308765289750364184) (lf 1657386792527724592) (lf 12214640694)) (node (lf 12013723795) (lf 5839069255) (lf 3227907) (lf 136355548954736)) (node (lf 8117288054694580748428) (lf 14430150867) (lf 3342663) (lf 8117288054694580748428)) (node (lf 1360112928808026126) (lf 1859683) (lf 117657408552976) (lf 1360112928808026126))) (node (node (lf 2885787659) (lf 3959775259) (lf 134156727894226) (lf 138550948364346)) (node (lf 47832447049751) (lf 598025) (lf 3244315) (lf 47832447049751)) (node (lf 352291) (lf 1761367) (lf 3440993) (lf 352291)) (node (lf 35737416605713) (lf 131407277777123) (lf 131951596797976) (lf 35737416605713))) (node (node (lf 112160656171146) (lf 35738221912093) (lf 8121032761) (lf 16643981379)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3326247) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 8120967253) (lf 3309933) (lf 127005875364007)) (node (lf 102816619585683) (lf 132506789404873) (lf 548894) (lf 102816619585683)))) (node (node (node (lf 1543626759) (lf 100617327796375) (lf 110016824868412175078228012) (lf 117659421818926)) (node (lf 7674638256168252850316) (lf 106115489988768) (lf 139104664527069) (lf 16643981413)) (node (lf 33537051025421) (lf 7583965257) (lf 3408193) (lf 33537051025421)) (node (lf 12483649674) (lf 68725987057741) (lf 3391869) (lf 12483649674))) (node (node (lf 84122371432583) (lf 12416639129) (lf 132507057856689) (lf 136351656640566)) (node (lf 14161436819) (lf 127008023060679) (lf 3350935) (lf 138555109113976)) (node (lf 8117414157133615890572) (lf 16309215443) (lf 3440975) (lf 8117414157133615890572)) (node (lf 131403384971431) (lf 1982691) (lf 133050571571216) (lf 131403384971431))) (node (node (lf 2885902347) (lf 102816351084699) (lf 133605831098546) (lf 126456722931776)) (node (lf 118207768879239) (lf 13490512009) (lf 3440927) (lf 118207768879239)) (node (lf 1368103) (lf 122060220809414) (lf 3539297) (lf 1368103)) (node (lf 11879702673) (lf 131407143526567) (lf 100066027552796) (lf 11879702673))) (node (node (lf 3154255887) (lf 106115557187741) (lf 136905574121656) (lf 126458199326806)) (node (lf 828750302635278472) (lf 14027432139) (lf 3506479) (lf 828750302635278472)) (node (lf 1368201) (lf 8120967193) (lf 3482023) (lf 1368201)) (node (lf 102266796662930) (lf 15638257865) (lf 868382) (lf 102266796662930)))) (node (node (node (lf 4765048839) (lf 101167352037526) (lf 16175194343) (lf 133052584837166)) (node (lf 1812127763) (lf 680003) (lf 139104597410012) (lf 133056342933606)) (node (lf 103914654638235) (lf 62128917192781) (lf 3522881) (lf 103914654638235)) (node (lf 4094009357) (lf 14832803997) (lf 85771570872336) (lf 4094009357))) (node (node (lf 110511187370119) (lf 16711688377) (lf 1085498367650955440) (lf 117660227125306)) (node (lf 1237015) (lf 126458200129735) (lf 3547567) (lf 1237015)) (node (lf 88521223381137) (lf 1089988771796639890) (lf 3359063) (lf 88521223381137)) (node (lf 1071953480082866318) (lf 958565) (lf 10200793112) (lf 1071953480082866318))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 139104933028083) (lf 136352327729216)) (node (lf 819738705199775878) (lf 1663051) (lf 3178789) (lf 819738705199775878)) (node (lf 10847144912192639614982) (lf 999917328870719638) (lf 3457383) (lf 10847144912192639614982)) (node (lf 132503030849681) (lf 1044962122311188646) (lf 10469851164) (lf 132503030849681))) (node (node (lf 3154370575) (lf 138551351550138) (lf 1024115) (lf 136353804124246)) (node (lf 17044376608779) (lf 15906513101) (lf 3309875) (lf 17044376608779)) (node (lf 1908913) (lf 14832787659) (lf 3277173) (lf 1908913)) (node (lf 4094074931) (lf 16712016073) (lf 16912449566) (lf 4094074931))))) (node (node (node (node (lf 1204359) (lf 31339772698647) (lf 59930564976683) (lf 868387)) (node (lf 10035389090457605750796) (lf 175926223011896) (lf 876603) (lf 16107044960)) (node (lf 102814874558603) (lf 183623811153934) (lf 3522871) (lf 102814874558603)) (node (lf 1400875) (lf 122060556353690) (lf 3424633) (lf 1400875))) (node (node (lf 10134610055) (lf 66524816023607) (lf 62129722499121) (lf 12214362166)) (node (lf 10403094675) (lf 1745101) (lf 1949918) (lf 16643981418)) (node (lf 121508719763613) (lf 114912656949392) (lf 3293509) (lf 121508719763613)) (node (lf 1360113478899417126) (lf 1827031) (lf 102264245534736) (lf 1360113478899417126))) (node (node (lf 1138699) (lf 4094124075) (lf 134706483716275) (lf 131953878499386)) (node (lf 47830836371475) (lf 598087) (lf 3457297) (lf 47830836371475)) (node (lf 105563922071704) (lf 16443482325) (lf 3211609) (lf 105563922071704)) (node (lf 35737416622097) (lf 1612345848116297766) (lf 10201333784) (lf 35737416622097))) (node (node (lf 13624500363) (lf 68723839311931) (lf 138554908754132) (lf 868419)) (node (lf 1253401) (lf 13691871370) (lf 3162407) (lf 1253401)) (node (lf 15503646887) (lf 6510272537) (lf 3342697) (lf 15503646887)) (node (lf 1466419) (lf 13282160193960349040712) (lf 12214255646) (lf 1466419)))) (node (node (node (lf 1543577607) (lf 1396146124410372118) (lf 1941613) (lf 102266258800686)) (node (lf 6493974569610265067656) (lf 869298094524989600) (lf 8389500989) (lf 868453)) (node (lf 12550627467) (lf 6510223437) (lf 3277117) (lf 12550627467)) (node (lf 102816082649227) (lf 1810525) (lf 3187075) (lf 102816082649227))) (node (node (lf 13355901063) (lf 12953526455) (lf 1657386792259289136) (lf 12214681654)) (node (lf 14161207443) (lf 6912925767) (lf 3285391) (lf 138554572243056)) (node (lf 8117414157133615939732) (lf 133605092925651) (lf 3162443) (lf 8117414157133615939732)) (node (lf 97318524510351) (lf 106994141352965631956762658) (lf 9664462864) (lf 97318524510351))) (node (node (lf 1812062219) (lf 103916399648939) (lf 134156727894194) (lf 12885450816)) (node (lf 100615582834835) (lf 7047028745) (lf 3391773) (lf 100615582834835)) (node (lf 417827) (lf 5839052823) (lf 3473761) (lf 417827)) (node (lf 62126769446957) (lf 128108608643271) (lf 133051108442136) (lf 62126769446957))) (node (node (lf 1171471) (lf 68723839311917) (lf 1693419988130267192) (lf 16912449603)) (node (lf 720660063086346376) (lf 5436448781) (lf 3359023) (lf 720660063086346376)) (node (lf 127005338427527) (lf 6510256153) (lf 3285391) (lf 127005338427527)) (node (lf 133603213631667) (lf 16175145191) (lf 14362001438) (lf 133603213631667)))) (node (node (node (lf 2617368583) (lf 828762948696850582) (lf 139104396091597) (lf 11677728814)) (node (lf 7674638256168252850312) (lf 106115221553312) (lf 139104664527037) (lf 16912449637)) (node (lf 51131384569883) (lf 7584096337) (lf 3440961) (lf 51131384569883)) (node (lf 4094009387) (lf 53332555702301) (lf 3416479) (lf 4094009387))) (node (node (lf 9731907719) (lf 16711622839) (lf 1085498367919587536) (lf 138550679928886)) (node (lf 86321931657363) (lf 118210990497927) (lf 3449251) (lf 86321931657363)) (node (lf 157232243359766) (lf 14430134419) (lf 3457359) (lf 157232243359766)) (node (lf 131403384971407) (lf 827491) (lf 136349106503696) (lf 131403384971407))) (node (node (lf 5033517067) (lf 103366643826858) (lf 2007157) (lf 12885770304)) (node (lf 118209782161559) (lf 15638077641) (lf 3473695) (lf 118209782161559)) (node (lf 56628540203047) (lf 999917328870719638) (lf 3162467) (lf 56628540203047)) (node (lf 16174686383) (lf 131407143297191) (lf 102265050841116) (lf 16174686383))) (node (node (lf 2080497675) (lf 139101174472891) (lf 16712106168) (lf 14362165334)) (node (lf 828750302635262088) (lf 14832738507) (lf 3522863) (lf 828750302635262088)) (node (lf 1908903) (lf 12691900401952093700120) (lf 3506545) (lf 1908903)) (node (lf 133053122240658) (lf 136905372803273) (lf 16107044894) (lf 133053122240658)))) (node (node (node (lf 9597689991) (lf 100617260679318) (lf 16175194287) (lf 136351119769646)) (node (lf 3422740499) (lf 811075) (lf 139104597409980) (lf 136354877866086)) (node (lf 121506840682651) (lf 53331750395921) (lf 3547567) (lf 121506840682651)) (node (lf 7315365933) (lf 16980353229) (lf 9663922192) (lf 7315365933))) (node (node (lf 10268844169) (lf 136902151184537) (lf 1085497268139327664) (lf 12483035194)) (node (lf 30238650343447) (lf 117661167575174) (lf 3383707) (lf 30238650343447)) (node (lf 106113677893785) (lf 761941) (lf 3424599) (lf 106113677893785)) (node (lf 1071953480082833550) (lf 1892455) (lf 100065759117336) (lf 1071953480082833550))) (node (node (lf 11476787339) (lf 102816283967642) (lf 136905641320661) (lf 138551351017536)) (node (lf 963853893275631750) (lf 7181279307) (lf 3195173) (lf 963853893275631750)) (node (lf 12282355879) (lf 6510272597) (lf 3506535) (lf 12282355879)) (node (lf 12953460881) (lf 1071984270166769830) (lf 131951865233436) (lf 12953460881))) (node (node (lf 96216999387275) (lf 138551150198940) (lf 1024107) (lf 138552827412566)) (node (lf 32437673631771) (lf 15906611405) (lf 3359031) (lf 32437673631771)) (node (lf 1515657) (lf 14832787611) (lf 3309941) (lf 1515657)) (node (lf 7852171315) (lf 1117024664621465800) (lf 12214255651) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185a35bc33506a9 0x184235cc5af0396 0x16a235dc1cb03a2 0x168e35d85a30392) (w 0x16da35dc3170609 0x1c40d446bd83a2 0x15662cc85588d7f 0x144c360c59909a1)) (q (w 0x13c62c484f08d87 0x1b1634183e50d15 0x1732363c5990a25 0x1b26356868706ea) (w 0x146a28ec4bd0a39 0x1b2e26c828b0976 0x13ba2c3c5890b0d 0x1b042a546cd8b32))) (q (q (w 0x1612368c13b0d9f 0x12e42ae46d38b32 0x1b1e36384ee8abb 0x136a369c6d309fd) (w 0x160c2b546d5897a 0x105615084150a4a 0x96a264c5530991 0x6a407c8525830e)) (q (w 0x12fc26884ef0272 0x34c0b5821c897f 0x13be0f7825689a3 0x135a2b5c1c90515) (w 0xd6a36bc4f30aea 0x11b421746d981aa 0x11b628985710516 0x13e236dc1f30015)))) (q (q (q (w 0x89c10444f98b1e 0x1b7e36b81388dbb 0xf6a370c0bf0275 0x117422846e382da) (w 0x1b9e361813a8dcb 0x9d432646e98512 0x9e431c46eb8cbe 0x1542375c6eb04f6)) (q (w 0x1bbe28d86ed8aa6 0xa5a378c5750a6d 0x154c29c46f383c2 0x140237ac4f50a73) (w 0x1b3c1d544b7896e 0x414084800a8def 0x18fc13c868c8213 0xa8425a85288df3))) (q (q (w 0x12e427946fb89ca 0x1bf628c81ab09e7 0x83227fc59909fd 0x13fc28946ff8da6) (w 0x1c0e25d85048e03 0x14fa382c4d9041a 0x1c1e26a853f8b12 0x135229ec5990a79)) (q (w 0x12f42bc4709896e 0x1c0c107470b885e 0x2ac072470389b2 0x12f625e84f68e1b) (w 0x194431482270cf9 0x1c461cf82a88e1f 0x1c4e31483650c69 0x165c2ca47158c56))))) (q (q (q (q (w 0x12ee25d84d88b2b 0x18ac32982270d15 0x142c2c884de89b3 0x12bc27d450b82a6) (w 0xa82257c4e103d6 0x12d427247178a42 0x1740e044b582a6 0x1c6622e847689cb)) (q (w 0x96238dc17708f1 0x18c12b471d84ee 0x1b342a5471f84b2 0x1c8e0c7800a8e43) (w 0xcdc1ac47258c2e 0x1ca60ed82908e4f 0xa22395c45d089d 0x1664299472d8dfa))) (q (q (w 0x1aba2ccc54b0a67 0x11ca397c6a107d6 0x1bc426b473188ba 0x58c1f783de8e67) (w 0x1cde2ae85408e6b 0x2ea278c4f10a01 0xf7a280c3490252 0x70239cc16d0842)) (q (w 0x7bc2f4473b82da 0x17f423e84810bf2 0x99c13285e48e7b 0x1b2e365813a84cb) (w 0x96a285c50b0459 0x1396252818f09ca 0x4ea39fc18f0379 0x6fa3a0c1ab0dae)))) (q (q (q (w 0x1d160af874383a6 0x1d1e06781ed0435 0x187a3a4c4b90ae5 0xa2a3a5c61506ca) (w 0x42c0a2474d838e 0x16402f808e8e9f 0x10e417e841a8ea3 0x1d560c08753887a)) (q (w 0xa1a3abc32d0551 0x13c40d647598a26 0x1d6e2c784a889e3 0x1d760a9800309ba) (w 0x11ba0c4c189031a 0x98412c418d87c6 0x1a9c11386568ebf 0x6a436382888ec3))) (q (q (w 0x12ac25480028ec7 0x89411385d08953 0x192c0c5861e8957 0x149613085248317) (w 0xa2a3b2c1570795 0x12e428c4767844e 0x89c2f544b98ae6 0x1c461cd87108ae7)) (q (w 0x1c041054769870a 0xe1a3b6c2870ed7 0x119424e476f821a 0x15a62cb85688ee3) (w 0xa423b9c3450679 0x7540df4775845e 0x1de61f684368eef 0x1282297c58f0a5d)))))) (q (q (q (q (q (w 0x71c2d9477b84ee 0x6840e4861b8c36 0x186e2d1861a8efb 0xe323bfc2290cb9) (w 0x10442164781866a 0x156e2c4855a8823 0x10ea2c4c6ff08dd 0xb9a21bc43702fa)) (q (w 0x19417346ff85f2 0x1e160f3825e8f07 0x11da3c3c3e308f1 0x11ba3c4c4730302) (w 0x13cc0d4478b88ae 0x13de38584f68f1b 0x87c385c1730435 0x1e4625b820a8f1f))) (q (q (w 0xa84001875b0a41 0x1d6e21083b28a43 0xa4a3c9c49908d1 0xaa23cac29502f2) (w 0xeb4227479785ae 0x1e6e0f7821e8f33 0x54a3cec1ef04bd 0x98425146fb8df6)) (q (w 0x1e861fe84728f3f 0xaa23d1c4990501 0x154c2bb47a58086 0x1e9e19a83588aef) (w 0xe1c3d4c3470899 0x1c0414547ab8662 0x54a3d6c20b0e03 0x7fc22184af895e)))) (q (q (q (w 0xe3417b83868887 0x1ec606081368f5f 0xf7a3d9c1ef08a9 0xe123dac2d705a2) (w 0x4ea3c1c3870f06 0xa1a3dbc20b0e12 0x112423247b984e2 0x106e17f841a8f77)) (q (w 0x1ef625283eb0879 0xb9a3dfc13f0525 0x15dc2a847c180ce 0x15de0f7844e8aa3) (w 0x82a3e1c5990609 0x1f1e09b87c58e12 0xa5a3e4c3170851 0x8d410e47cb83be))) (q (q (w 0x1efa3e7c1650f9b 0x14a415047d184ea 0x4da3e9c30f0a53 0x9ec3df47d581f2) (w 0x150e2a985428faf 0x141a2a9c2c106a9 0x1d2c30b45078a3e 0xd5401783588fb3)) (q (w 0x1f7601b80928fb7 0x154a3efc1e10521 0xc5c21645538fb6 0x1f8e06681368fc3) (w 0x8723f2c3e50789 0x8bc10c47e782f2 0xf640bb83e08fd3 0x1fb61f584728fd7))))) (q (q (q (q (w 0x1f523f7c45d0939 0x1c443f747d58dee 0x149e29382a08fe3 0x4ea20ac19b0829) (w 0x136e28f80bd09b6 0xc1c3f9c5990755 0x4e23fbc0730feb 0x14de29b857509ae)) (q (w 0x82a3fcc10f0719 0x9d412c47fb819a 0x1ffe15786ba8ffb 0xa2a400c0730271) (w 0xb410c4803844a 0x8cc23b48058436 0x2a605480ba900f 0x186a3c0c3a70f01))) (q (q (w 0xd1c3c9461b8506 0xf9e1dc83e68f27 0xaca22dc3bd08b5 0xa6c17142b38532) (w 0xfa61dc83e885c7 0x7aa22cc3bd08b1 0xeec20941eb829e 0x5760a5815c8827)) (q (w 0xeba0adc14b02b5 0x5441d843af82a2 0xec606987ce82a3 0x622221c3bd0885) (w 0x12c40014189829a 0x12ce25980028963 0x54a001c4ad0005 0x137c0a944ad89ba)))) (q (q (q (w 0x137e270815289bb 0xa820a9c4e302a5 0x164c24442a18a46 0x133e2cb84ce8913) (w 0x132a263c575098d 0x163c2ab44cb8a3e 0x138e2c7852a89c3 0x15ea273c58f09cd)) (q (w 0x164426e451f8b22 0xa862c882a089bb 0x130a001c5830005 0x15bc26f44c38ade) (w 0x12c62a484b089bf 0x1312291c5490a4d 0x144427644c58a22 0x12ce28884b289db))) (q (q (w 0x5421d7c29f075d 0xedc1d74151853e 0x5461db8150875f 0x110a1dbc3450f75) (w 0xd842914443829e 0xa14237451186d2 0x14ae03181928a4f 0x97a2a4c0af0f1d)) (q (w 0x2405985578326 0x13f625884fc8adf 0x54a2bac2e50711 0xd0c3d445118a22) (w 0x113c1a284548af7 0x163e29b830a8b07 0x12d22c8c41d094d 0x117c3f6459384de))))))) (q (q (q (q (q (q (w 0x1ea63a4842c8b2f 0x4ea3ddc05f0325 0x5541ef47cf8daa 0x14dc183480987c6) (w 0x202e039831b0a6f 0x8623ccc1e70f31 0x9dc25143d187a2 0x203e0c9879c901b)) (q (w 0x1282408c2bb06b9 0x103c2144813868a 0xa40054815893a 0x15962918564902f) (w 0x104e20985230ad9 0x15b626e856307cd 0xe1c05580650015 0x20661ac87db070a))) (q (q (w 0x127240dc2210f71 0x207e231881d8832 0x12e614584b9085d 0x1efa2a4c0b50a91) (w 0xac1ae47bf8462 0x6600c82b29043 0xad420e83ed07b1 0x10ec16b84389047)) (q (w 0xc1c00c8304904b 0x209e0b3821c8033 0xc1402980150965 0x79414b40158612) (w 0xc1402982e283cb 0x36c40840538612 0x10bc17884149023 0x206220ac3e50852)))) (q (q (q (w 0x159a414c3a7066a 0xe9c253482b896a 0x20be02384a8905b 0x3ca418c0d70f4d) (w 0x120c30c48338152 0xb7418348358c3a 0xf8416983da906f 0x20ee36a81369073)) (q (w 0x96241ec27704b5 0x96241fc4a10892 0x1862420c4510932 0xecc3d94843890e) (w 0x188423f8618908b 0x211e03381928c33 0x10da424c10b04b1 0x7dc12f484b861a))) (q (q (w 0x213e15b835a909b 0x20a63a588291069 0x96a428c6f7026d 0x1264087878100ce) (w 0xecc22a844d0db6 0xd5419a82b7056a 0xcd41d386190e22 0x20a4421860f106a)) (q (w 0x41c12d460f8e96 0xe24059833c8e97 0x15be05a856e9053 0x2cc421c2e70711) (w 0x214e3c1833d0012 0x2ea42ac1ef0431 0x29607a80f7014a 0x185a3e0c7c104bd))))) (q (q (q (q (w 0xe74154460f8c1e 0x14bc38b46178742 0x15941f4452f80a6 0x215e11982908acb) (w 0x87a42cc4170939 0x31c1a8485b83f2 0x8fc14b432b8656 0x217e09480f690bb)) (q (w 0x11e2414c8290709 0x4141c34861847e 0x21963cf828690c7 0x95c12d80b103ed) (w 0x1b9e373828690cf 0x1dc03d84b30a61 0xabc195830900a6 0xcae0f6821e80a7))) (q (q (w 0x11e2434c30d0f79 0x21b61f9886b846e 0x4da437c33b08a9 0xbe41c24871817e) (w 0xb9c1c5487385fe 0x21de0f7825890eb 0x20d443cc45d0f11 0x1e22307c60f0c32)) (q (w 0xd14154461988c6 0x207e40f82a8868b 0x12d241ac6170711 0x33409d487b839e) (w 0x148c2bf845890fb 0x15fe11d829288b3 0x21fe19c80d906b1 0x12a2440c45f0899)))) (q (q (q (w 0x97a441c4ad0142 0x9441c3488583e6 0x118419884a108a6 0x218e19d886288a7) (w 0x221e15384170ee1 0xfcc444c24108f1 0x223611b84749117 0x10ba447c2a70831)) (q (w 0x115c40a48918aa2 0x224e05f87b6902b 0x11e244ac0b50679 0x2bc0054897847a) (w 0x63c12d4899805a 0x227611586349137 0x2a44fc5550755 0x120431148a180c6))) (q (q (w 0x1b1e36381a89147 0x12b2452c47f0c5d 0x7140a948a7838a 0x22ae085825a9153) (w 0x702456c081037d 0x8ec14b48af832a 0x962459c1df1163 0x40c09748b583e6)) (q (w 0x1b6c437410384f2 0x58c0dd48b78016 0x96c05882569173 0x18fc0f786889177) (w 0xe1a45ec48108fa 0x5540d548bf8e22 0x230e207842c9183 0xe2227bc4f70355)))))) (q (q (q (q (q (w 0x85412f48c580ce 0x2326056800a918f 0x1152465c1f508a9 0x65c3ae48cd866a) (w 0x232e19a88ca919f 0x872468c18f1099 0x1b4c10548d382da 0x235615a82a88da7)) (q (w 0x216c0b981f90435 0x83c0c3878490b7 0x200e0e488028f0b 0x82246bc2d306b5) (w 0x119a46cc51309fe 0xac1f048db8932 0x235c1ff48dd8052 0xcf41a1838887ff))) (q (q (w 0xcc445f48df8ff2 0x204c45f48e18552 0x69a409c2a50736 0x1f42cf48e382aa) (w 0xabc18448e580ea 0x23a618d842e91cf 0x4b609682970501 0x1a32475c07d0bdd)) (q (w 0x1eda476c63f0902 0xcd422648ef819a 0x23ce18b830691e3 0x203247ac07d0bd5) (w 0x1e0a47bc40f071e 0x17440b48f9894a 0x22ec40bc1bd0376 0x43440b48fb84b6)))) (q (q (q (w 0x23fe1d385ee91fb 0x128c24f834708c9 0x240e086825e9203 0x24160b580d3043d) (w 0x241e227858308d1 0xafa484c41f0375 0xabc328490b9072 0x5cc0dd490d8caa)) (q (w 0x7dc12b490f82f2 0xbfc20f84189223 0x244e250849f0326 0x24560bc81730371) (w 0xb9a48bc533060d 0x87a48cc38d0f5e 0x7dc12c491b82d6 0x247e20e83b2923b))) (q (q (w 0x1e02490c45d093d 0xbfc20c492380c2 0xe3405a8258924b 0x8f414b4927821a) (w 0x22d405984509253 0x127c49284a09257 0x24b613b8294924b 0x24be1ac87db01b9)) (q (w 0x2c498c1611159 0x20403f800a9267 0x58404081b8926b 0xb40df493783aa) (w 0x24ee2528939804e 0x24f610e82191192 0x11d249fc7110945 0x44019494182ee))))) (q (q (q (q (w 0x120c2fa4011859a 0x251618b83aa9287 0x243c0df805f0329 0x10aa0cac17902e6) (w 0x9e4455494787ca 0x252613b82909157 0xc2416680130065 0x1de2009c3190112)) (q (w 0x121c2fa42cd883a 0x44603281108ef3 0x17d422e84830bf1 0x8f44a4494b8f12) (w 0x250e4a185f8929b 0x12824a7c1e11291 0x1de42f449518e22 0x255611e847492a7))) (q (q (w 0xe1a4abc3250551 0xfcc1ed49598216 0x1bd637a81aa92b7 0x128a4aec4810bf9) (w 0x25742f4495f871e 0xd9423c85fa92bb 0x192c1b585c092c3 0x18d41b585be92c7)) (q (w 0x259e119847892cb 0x25a61b2836b0b8d 0x25a42e883670d15 0x19c41ba85c492d3) (w 0x25b61ba85bc92d7 0x25be22480b503f1 0x25a44b5c96b0cf9 0xd54169855292d3)))) (q (q (q (w 0x1a141b385ca92e3 0x173c1b3868892e7 0x25de02f81ba92eb 0x87410c80ad03f1) (w 0x25de4bb81be83f3 0x25e60be8177037d 0x25a24bdc3f90ea5 0x58c1d9497d88f2)) (q (w 0x96c0c788c892ff 0x1084253498184b2 0xa6415685649307 0x9d414945658772) (w 0xd1c46d4985847e 0x1ade1d386b691b7 0x2612459c1431165 0x107439a4985827e))) (q (q (w 0x22e621088b88e6b 0xd6248dc0db1235 0xef422c4987894a 0x1596157856488b3) (w 0x38a229c39b08a5 0x24aa070c0e1000e 0x2446840e383e6 0x2086013882091a3)) (q (w 0x16e239dc4210e75 0xabc1e4492b8632 0x1bc0aa81be8793 0x262e240867e9313) (w 0x16ca4c6c2af0d41 0x250410e498f8632 0x238438885749283 0x238603081bc8aeb)))))))) (q (q (q (q (q (q (q (w 0x16ba415c82b07d1 0xf9435849918636 0x242c1f049938d3a 0xc06180806c9217) (w 0x9624cac0ab04b1 0x7843ba49978a56 0x266606b821a8eeb 0xeca4cdc1ef120d)) (q (w 0x17c24cec90702ce 0xc6c2da499f86ca 0x143e26f850e9343 0x8f44d1c1d30521) (w 0x269e1f2846e934b 0x12ca4d4c3350fb5 0xe224d5c0fd01f6 0x150c1a849ad8216))) (q (q (w 0x26be087825e8a87 0x13463a384d10015 0x97a4d8c0810381 0x26d610d89b38156) (w 0x7bc42a802d0435 0x26e61d3835c936f 0x26ee1db837f0941 0x11924dec2f90711)) (q (w 0x223e4928901111e 0x10624dfc75b11e1 0xb5c23c49c190e6 0x270e0f7846685af) (w 0x26d24e2c16b0381 0x5b410c49b583da 0x242e0b3890a938f 0x272642b817d12cd)))) (q (q (q (w 0x17d24e5c0090325 0x273e2fe89cd88fe 0x10840c949d184ee 0x27561d382be93a7) (w 0x275e03180670f01 0xeac179819d0df5 0x144c2a580870512 0x1b041b1835f098e)) (q (w 0x57c10e42f389ae 0x10f420b83268df7 0xfe423c43278872 0x276e22e847493b3) (w 0x95a4eec3f908e9 0x8f44ec49df84ee 0x278e05a891893c3 0x279624284830c89))) (q (q (w 0x279e06680bf0b89 0x279c2df80c10c51 0x1c8639081a893cf 0x1a7a4f4c1570e81) (w 0x1e9a4f5c63502ae 0xb4c35b47a7874e 0x27be16886b693db 0x15ec35b83cf12e1)) (q (w 0xe1c3d789ed0552 0x1b421e7c335074e 0x27c64a286d180fa 0x194c2d781c70511) (w 0x27d603e830a93e7 0x233a4fbc0cd0419 0x1460d581a700a2 0x1b741e384570f31))))) (q (q (q (q (w 0x161c25b855b08de 0x27e60e482888f33 0x8724fdc225050d 0x8cc10c49fd82ca) (w 0x34406a800a93ff 0x225e1f988969403 0x19c2501c07d0e81 0x1c43654a05874e)) (q (w 0x3343384a07838e 0x1962504c3a70be2 0xa522d1c77d0b46 0x7bc228477d83b2) (w 0x8943b588029417 0x200e0b081be8ed7 0x148a506c0710bdd 0x8ac1434a0f8722))) (q (q (w 0x164e13585928457 0x160220ac4150755 0xe442944a1190f6 0xe545074a13872a) (w 0x283e1c789ac872b 0x57250ac0b90679 0x69e0d381a9002e 0x1dba50bc4ad09ce)) (q (w 0x2040054a198676 0xf8446e82be9437 0x1fc39f48399072 0x23761cc85d88e7f) (w 0xf9a50ec07d0271 0x824237837102ae 0x144c28b84ff0b0e 0x287e1f5847487cf)))) (q (q (q (w 0x23a24adc16312b5 0x4fc45848e983a2 0x288e03781be9443 0x2882512c41f094d) (w 0x5540dc4a2183a6 0x28a606484a8944f 0xc8c19285970551 0x103c4af45978f7a)) (q (w 0x1bb43dec42d0756 0x257e28c851b0e92 0x28ae31e84870ced 0x14a2516c3210ce1) (w 0xde42284a2f86da 0x28ce36081389463 0x28d6360824b026d 0x4dc26a82450f21))) (q (q (w 0x144c4fd47918492 0x277251bc8710d82 0x9044ec49dd8482 0x28ee22e84a09473) (w 0x155451ec6d51001 0xfcc4ed4a3f8756 0x290e20e87529483 0x6324c5c98b0c79)) (q (w 0x81c09d4a458b0e 0x28a60628a28948f 0xf2a524c157041d 0x1ed4166415182a2) (w 0x50c04b4a4b883a 0x25561f98954949b 0xf72527c9e70bdd 0x1b5c0d44a51876a)))))) (q (q (q (q (q (w 0xa842a3837694a7 0xc8e191895686ef 0x2f436688c10439 0x151e14486e90a26) (w 0x19da460c9390015 0x24e4464495788fe 0x5b4469821912ee 0x24f64bb893c91a7)) (q (w 0x2a49fc825127d 0x5f44ed4a55819e 0xb3619282cc94af 0xd06237834108b5) (w 0x10f222dca0d0b59 0x29661f68a0d864a 0x296e11c83f108f1 0x21ba3c3c787085d))) (q (q (w 0x1dcc24e486f83e2 0xf94293894694bb 0x297e0af81f88a4f 0x4ec0aa80bd0439) (w 0x71c03a81a894c3 0x11fc35a4a638cbe 0xa1a533c6a714cb 0x89c2ea4a69844e)) (q (w 0x13f627e81ea94d7 0x18da536c07310f9 0x11fc32b4a6f914a 0x29ce1b28a6694e3) (w 0xa2411181cd02a5 0x284c1ca8593050e 0x1b042a585130756 0x71c3b3459390fa)))) (q (q (q (w 0xa2429281a88ecf 0x61c0aa81a48a4b 0x3e405e825b043a 0xa2409c813b04c2) (w 0x69628e84bd0daa 0x13443a5c18f0e95 0x21f44c489f689a3 0x29d61b285b69313)) (q (w 0x96253bc3190755 0x29c432f4a798502 0xc266810094f7 0x29e2080c0a10007) (w 0x133610580f903ce 0x6b253ec07d10f9 0x61c36bc13b0dae 0x86c12f8155017a))) (q (q (w 0x7bc3524a7f8432 0x120c3544a8194f2 0x29fa542c6b31507 0x11f43584a8780fa) (w 0x2a2e087800a9513 0x2a3635884830d4d 0x1f62547c3650cb9 0x18d453e81791312)) (q (w 0x14823ecc221069a 0x32c06382ef0092 0x3e409b81390236 0x1f6454481ef14f2) (w 0x13fc26786ed0756 0x146c1b1835f0d82 0xe6413885130a2a 0x1ad42f185fb0f72))))) (q (q (q (q (w 0x19b434a860b0cba 0x23ba024c22106ca 0x29b2177c5f100e6 0x98414385130d82) (w 0xbbc0f385f104b2 0x194c31584d90216 0x71c038874085df 0x86439280bd02aa)) (q (w 0x8d41d887470436 0x17c42d788bd04be 0x1a34177810b0ca6 0xbbe0a48a730b5e) (w 0x1f8a28ac47d03d5 0x144c36084ff099a 0x18ac26c80cd0f72 0x1a3432985db0be2))) (q (q (w 0x1a3445e8a78899b 0x86c0698a8a8e4b 0x8d434688bd0e8e 0xbbc09e84cd0e4a) (w 0xfe431842ef94e6 0x1f6618c85a48e4b 0xa7614c829d06a1 0x26260a7814b041d)) (q (w 0x5540d181bf0c1d 0x13f20d1c1c300de 0x183a27ec14f0142 0x1bc23c88e512f2) (w 0x2a4623f862f10fa 0x66c21382ed0825 0x16c20cdc4930756 0x262425a41cd839a)))) (q (q (q (w 0x115c0cd8a13039a 0x1a3c1b1835f08ee 0xa7414482870446 0x12dc29f85130a96) (w 0x134c26a86c10b2a 0x11fc31780cd1522 0x164a0e6c25904c2 0x1a3c2d886a30642)) (q (w 0x68c1b1847907f2 0x83c14e82890296 0x1b0425b853f0a26 0x2a44066847f09aa) (w 0x11fc0e6862f03ce 0xfe4215898e8827 0xeac142847907c6 0x12dc3a4854b0416))) (q (q (w 0x109e26a84d70d82 0x21f24c4c0730b61 0x109e31780cd084e 0x109a4c7ca5310f9) (w 0x104c248848f1312 0x7360e681e708fe 0x273408582ef027a 0x3343e287e29523)) (q (w 0x40602781009527 0x2a4617782411521 0x1cba139c50f04e5 0x239c23c83e311d2) (w 0x21f426b87490de2 0x16e4177892b00e6 0x2a4431b85fd027a 0x872287c2ef0482))))))) (q (q (q (q (q (q (w 0x8e423b48e982ee 0x96c02c81329523 0x186c47286e88267 0x87405e81bb0c1e) (w 0x93c0bb817d07f2 0xec4005813304c2 0x2a444e180b908f2 0x4ce11c8747027a)) (q (w 0x4cc54ac71b0431 0x143c17782390216 0x4cc39e8a948267 0x4ce177850f0472) (w 0x2a2287c0710dd1 0x117e23b80f308be 0x11fc3178a490d31 0x2f409b84d5096e))) (q (q (w 0x29260f3845f1116 0x183a54bc2231151 0x95407c89371492 0x1b6c01a80b103ee) (w 0x43c524c0b103ee 0x2a6617781330292 0x2a6e23f847d0d49 0x9c424787c90bbd)) (q (w 0x124c1dd819a953b 0xfe454e82890777 0xd8c1af847907c6 0x1d24289854b053a) (w 0x135c36085950a7e 0x3343f184d309aa 0x1c943a9449388fe 0x1c960e181c90c62)))) (q (q (q (w 0x124e23f84930c5d 0x177254ec2af0ec9 0x115c23f84930732 0x78c4bd449388a2) (w 0x33442883170d56 0x11f42f086330732 0x124e07c83810926 0x4cc0a482ef1532)) (q (w 0x2a7e01f80f29533 0x111c1f0802f08bd 0x183c0ab86a108ee 0x95410781551362) (w 0xeca22fc03503ce 0x117c4d8c4551116 0x1f8c26a84b7019a 0x117e0058a8501f2))) (q (q (w 0x18dc0878381021a 0x4cc0a482ef1532 0x2a664e782ef0482 0x1e32550c2230959) (w 0x66a3c6c4d7050a 0xc4c187835f08b2 0x144c2a582890756 0x66e26986c10b2a)) (q (w 0xeea189c47f0bb9 0xd8c1af847708ae 0x144c2a5829d0512 0x135436085950a7e) (w 0x25e442343bb89a6 0x11241c5828104b6 0x1bc53c847708f2 0xc4c13883bb10fa))))) (q (q (q (q (w 0xa22cc0cd08fe 0x2a6a2cac07700f6 0xe64189445988b2 0x4cc54c84591547) (w 0xeec09d445985de 0x90422c88a4954b 0x21f222cc9cd05de 0x33403e87b70f1a)) (q (w 0x2c0ea89308f1b 0x7cc3c68621031e 0x1aa40c384830d66 0x18860f3826104b6) (w 0x1acc452c1f31265 0x63c0ea86a90906 0x27c44ec86ae9263 0xa0412d89310c1e))) (q (q (w 0x1ba2499c0cd14f2 0x24c4307807d1152 0x1db4111828104b6 0x1a5c53c81e70c42) (w 0xd8c29180cd0c1a 0x19bc4998393072e 0x904310c5e50d2e 0x2a6422c86370292)) (q (w 0x11642fe82ef0266 0x24c60f78a7888b3 0x1d1c4e6c3b10015 0x2a0454cc10f0472) (w 0x2732540c47f08fa 0x2a124e6c747021e 0x11645408a991262 0x21f2099c2ef0266)))) (q (q (q (w 0xc6403983ab0d9e 0x239c445865485df 0x1cc43e84d70de2 0x4f42f585a90632) (w 0x29ea22cc1490c4a 0x71c28741338266 0x16a623f86848a1f 0x4ce09989318d1a)) (q (w 0x55c15784e102a1 0x165c1118683114e 0x156c28986870f72 0x135436081c30392) (w 0x1a0403e887d0dd2 0x1a2406682710c0a 0x287c22383da82a3 0x229e39783de8b2f))) (q (q (w 0x178a540ca7714e9 0xd9435a4aa786ca 0x2a0455383991553 0x2ab60e187529557) (w 0x2abe18c83170b65 0xeac55783f910c1 0x18bc4c4887c9563 0x2ac42aa86d51567)) (q (w 0xbbc2dc4ab188fe 0x2ac655882ef8c6e 0x1bc447388970d41 0x24ac039887d09ae) (w 0x2ac455186370b72 0x2a8e4e78143027e 0x16e2558c47f1565 0x2ac4536c63714da)))))) (q (q (q (q (q (w 0x273c55585550daa 0x2a8e0a1813f1546 0x1a721a7c34f0611 0x4ec47380bd104e) (w 0x15542a586d50a66 0x1cc1cc83ab1563 0x11f42f085b50632 0x209c3504ab383de)) (q (w 0x14cc09d88e7017a 0x209e2aa854b0daa 0x4fc0f78ab31509 0x4cc55182310286) (w 0x4cc5518231152a 0x1c43a2860e9567 0x1cc558474580de 0x11f42da8aab0632))) (q (q (w 0x24ac4134ab183de 0x2ac42dc87451556 0x183c391825e8e8b 0x4ec09b88e501f2) (w 0x2f455585550daa 0x86c06988278436 0x50c09f8ab30e8a 0x4cc55182310e8e)) (q (w 0x95c06988a09563 0x274439e821b04b2 0x2a8c11887471562 0xfac2cb41338266) (w 0x4ce09989308b2f 0xf7a558c8bd0d19 0x123c2134ab387e6 0x11fc4c481e70826)))) (q (q (q (w 0x11fc2d84427871e 0x116421382ee891f 0x4cc0a4811f071e 0x1b5443e862e85df) (w 0x11fc4c48a770aaa 0x4cc1c782ef1552 0x2a177c2ef14ea 0x96c0ea818f1006)) (q (w 0x9c4552806f0502 0x33423f81f30626 0x109e23e847f0d4a 0xc4c138807d1549) (w 0x183c066847f071e 0x195c1bd838f084e 0x4f423f862f08fe 0x18da189c13305de))) (q (q (w 0xdec1c783131266 0x29cc09982ef027a 0x47c12c42ef939e 0xdec53c411f824e) (w 0x4cc177811f823e 0x29d2189c24105df 0x1bc0df860f00e2 0xd3409e871511de)) (q (w 0x5e40b981e70442 0xbbc02482ef0626 0xd942fd40498626 0x47c02482410627) (w 0x270a024c13305de 0x12454882ef868e 0x2a2435a44278266 0x12422cc1ef06ca))))) (q (q (q (q (w 0x126099811f084e 0x1cf208fc23108ed 0x50c177811f0e8a 0x2a8c1188133027e) (w 0x1c6c413411f8092 0x86412c80d313a2 0xdec3a3811f0436 0x4fc0a18aa30462)) (q (w 0x12649881330092 0x16f208fc06b0551 0x16fa099c5bf11de 0x170a177c4ab113a) (w 0x16f2213c4ab0efe 0x30e1a689e70186 0x304255c07d0275 0x7540af81be8e7b))) (q (q (w 0x57c3f381be8eff 0x209e4e581f68fcf 0x2b4079489d9476 0x1c6423181f70152) (w 0x24ce01f82410f12 0x262601f824101e5 0x18c24e1c0bb01e5 0x8843a649cb8392)) (q (w 0x29de0e3851d034a 0x42c44ec89d04b1 0x52445583a304f2 0x2a4609e89329513) (w 0x2a8e2ee84830bc1 0x7dc00481931175 0xbe405a838a954b 0x94424d841903ee)))) (q (q (q (w 0x2a445444aa5954a 0x95a548c4a50092 0x1d243f04aa9932e 0x2ad60e482890a32) (w 0x1a8c55bc4830d55 0x125c12084769573 0x12940248abb9552 0xdec12c4abd9522)) (q (w 0x28c43f74abf8946 0x100c3174a3188ba 0xc5c43e88f3085a 0x1b04299874900fa) (w 0x72414485130a32 0xfe40f184389583 0x2b0455c8ac3894a 0xc5c1a7813a9583))) (q (q (w 0x144c360853300fa 0x2b02562c1c90512 0x2af455f82611462 0x1243078a891522) (w 0x120c32b4a31894a 0x21e455ec65b1523 0x28c651884a50092 0x2b1e34484830d09)) (q (w 0x28c4252804910f2 0x28c625280491296 0x61c390c7210755 0x2b26251825b071e) (w 0x2b2e0e380750ec5 0x9641db88470715 0xe8c13c810b0942 0x29f42fd48479156))))))))) (q (q (q (q (q (q (q (q (w 0x1ea426b4a7d8c6a 0x29f40e483170f53 0x257c2b54acd8d5a 0x6a2567c1c9062e) (w 0xd945664ad18d9a 0xfbc0c24acd881e 0x5544f5803f03c6 0x79c105820f0442)) (q (w 0x29641544ad38c6a 0x113c0e183310766 0x98424b86e908a2 0x120c3588ad31552) (w 0x1f406684d5096e 0x18d42fd86a714fa 0x2b4e20b860f094a 0x2b5625083b70715))) (q (q (w 0x183c566836515a5 0x1ba41c7879e959b 0x1f406681c913e2 0xd9431a85fb0d5a) (w 0x83c16689ea8f3f 0x2afc25181e70e22 0x239c34f4ad38c6a 0x10ec21c830d07de)) (q (w 0x2b4c13086e90386 0x135426b84b70de2 0x17ec53e807d019a 0x1e7c1b284a50c6a) (w 0x2a3c307879f959a 0xa1c1308aa894fb 0x21f40f386c10a26 0x136403e80cd0f6e)))) (q (q (q (w 0x29f42f886530c56 0x12451888470292 0x1bfa518c60f094a 0x128c3b9838b00ce) (w 0x9e408584a11476 0x1f8237fc8ab0746 0x1dcc1c547e18392 0x19c20c8925073e)) (q (w 0x9640f783b10016 0x8e43a38a9904b6 0x11da53eca39069a 0x2a6611c8a7d092e) (w 0x8e415483fd08f1 0x128c24f839f068e 0x14643a48786959b 0x2b4e0e483170512))) (q (q (w 0x94456bc8050015 0x7bc55c4ad9821e 0x1f456c8a7f15b7 0x2b7611c87470bee) (w 0x2b341308ad31586 0x2a6630782391532 0x27f256fc1ef1579 0x29fa4fec23901a6)) (q (w 0x27f4005810f15be 0x1d1c54c85eb11ea 0x2b1a54cc60f0472 0x2c38f8ae183de) (w 0x27f611c874713fa 0x28e434381c90a8d 0x194c03e89fd04c2 0x1bfc0a48a990be2))))) (q (q (q (q (w 0xd3451882390e8e 0x27f625280490c1e 0xc9e19382a51385 0xc9638883250125) (w 0x2b540f1805900be 0xfc447819300ce 0x273412d825903de 0x7bc54383129387)) (q (w 0x1a742418698939b 0x2b8e1b28a8c9533 0x183c4e18ad9139a 0x5243a384a50092) (w 0x129402489fd108e 0x78c19249c39462 0x16402f888f15aa 0x43c0f7825b00ce))) (q (q (w 0xfc1d8800b0e3e 0x2b8454343258e8e 0x17c419289cd95b2 0x28c430787471386) (w 0x1244fe88470292 0xc965188235094a 0x2512193c4a5064d 0x2ea2a8c7e10aa2)) (q (w 0x2512053c0a70696 0x19fa448c3171122 0x270e1d3895792ae 0x2a2448c1c91121) (w 0x136c2aa434b8696 0x2abc2d1872089b7 0x9c435747218c1e 0x1bbc2b545df8bbe)))) (q (q (q (w 0x291c0d546ef928a 0x147425e86d50e9a 0xb1c1bb49fd838e 0xeac175839106ef) (w 0x14ec2aa83070612 0x16b4175c31913fa 0x1944314867f0bde 0x39c1d386610ce6)) (q (w 0x183c472846b064a 0x19ea1c8c325140a 0xfe433c4a3188fa 0xe6423c83e31122) (w 0x19442ec82410cfe 0x4f45028a47874e 0xe4630783250722 0x284c56580570965))) (q (q (w 0xc1c1b883ab0922 0x14ec2aa80c50192 0x23944fe8319140e 0x17bc2d6867d0e1e) (w 0x19c432886290cfe 0xe9c33086730c06 0x324187852080af 0x4ec1d580fb01fa)) (q (w 0xdc436086ed0272 0xe64289851b06da 0x1c3c2ec807d0f72 0x18a433f85ef0cfa) (w 0x198433986030ca2 0x4f450283a70a43 0x183c192839100ae 0x227a1c8ca8900af)))))) (q (q (q (q (q (w 0x96a3dcc31913fa 0x52244ec279113a 0xe4602b8391108e 0x144a44fc3a70ca1) (w 0x12f402844bf897e 0x155406280c9040e 0x14618b83ab13e2 0x128c09c840f0f51)) (q (w 0xa24028838f022e 0x1f4567895f0446 0x19d2028c1c9062e 0x55c15583e307be) (w 0x6ac184842f02aa 0x146436685330e92 0x14413082890a26 0x28e433c83170392))) (q (q (w 0x18a42f785d900fa 0x198433986030ca2 0x4f41d38117894a 0x12fc1454207940a) (w 0xd041e083ae897f 0x15a42c38441081a 0x22ec26984d503ee 0xb840c981390b1e)) (q (w 0x28a42c0804701fa 0x62425684b509c2 0x79c3db80c9018a 0x626307807d1552) (w 0x26ac187c30f145d 0x1bb409c83710756 0xa1c289851b0d82 0x1edc064818904d2)))) (q (q (q (w 0x103c33b8aa903ce 0x198430186290916 0x1f425f81c50ce6 0x129449f43af8c1e) (w 0x158c1b882a08783 0x9a422b828707ce 0xe4c0c481e70942 0x19dc554838f072e)) (q (w 0x78c1e0840f075e 0x18a402886790916 0x71433986610c06 0x626307807d097e) (w 0x2514178840305c5 0x14a21d7c7e111e6 0xeaa1e0c3970726 0x26ac1e0830f861e))) (q (q (w 0x4ec09c83710192 0x144c28d86c10dda 0x62413083e7850e 0x1c3c2f785d900fa) (w 0x19c432886290cfa 0x183c33086730c06 0x4f410383a70313 0xc9430780570722)) (q (w 0x81e1c783aa80af 0x19ec1c8c4830ced 0x43c53f81ef081b 0x8d41d887470016) (w 0x183c2f784e180fa 0x12d41b883c08ad3 0xf022c0c26904da 0x27407e801b0966))))) (q (q (q (q (w 0x1b3409c81ab06e2 0xa2437485130d82 0x15a2c0c07d0b02 0x15e1d383250ad2) (w 0x99c192c0cd0a1d 0x1a3431585af0c7e 0x15a611182f284cf 0x193418c83630b25)) (q (w 0x180431d86410b4e 0x91c28745938c46 0x120427985b914c6 0x2394066887d09ae) (w 0x22ec24086369177 0x28ac13388e50b26 0x281a2c9c95d04cf 0x21f418c81c70ad2))) (q (q (w 0x18ec32085a7019a 0x2394311863f0c02 0x169e12381a88ad3 0x13cc2d881c70a1e) (w 0x33443e84d7090e 0x121c31748bb91ca 0x15a62b488bb12bb 0x183c2c9894b1456)) (q (w 0x1bd4473459380ae 0x144c40d46f582ae 0x4ec23f86c10776 0x33403e839904e2) (w 0x188c2f4864d0bae 0x120424386a89037 0x11e240dc81b1177 0x8843218a2f87d6)))) (q (q (q (w 0x298e3a086cb02ae 0x55c1d588690c85 0xa1425a89f70782 0x1443238a630386) (w 0x1804130826904da 0x3341b186410c76 0x1b042a584d5096e 0x1f4a028c07d10fa)) (q (w 0x12d41e083ab06be 0x1ba414381c50446 0x1b04289854b00a2 0x1f4066887d06c6) (w 0x180431d86410bae 0x1e32028c6230bd2 0x1a92122c247048a 0x91414382210e32))) (q (q (w 0x121c24286c10a26 0x18063bc807d10fa 0x206c028c05112ba 0x22ea320c13d0c1e) (w 0x1904315863f0c02 0x15c51585930c1e 0x18061b2864a8b27 0x144c14382270d4d)) (q (w 0x21f412284870d82 0x1d62122c60100fa 0x1f44778791146a 0x33412284d90c7e) (w 0x190625a83c0848b 0x254c51582450e29 0x91602b860f0b26 0x164e31c84870cad))))))) (q (q (q (q (q (q (w 0x1912122c057048a 0x5dc0fc464388fe 0x190c326845d0eb3 0x91411c847908ee) (w 0x1c643ac464380ae 0x1de611c875988f2 0xa2c134826d0a15 0x27623c8c51b0512)) (q (w 0x1f42a347d38472 0x1c6251ac26510d3 0x121424386a50472 0x91632182451176) (w 0x18fc321c4870d09 0x298e0b381f89177 0x1d8c289824d1465 0x18045154a338512))) (q (q (w 0x135c27985a69513 0x2b2e12481388b4f 0x28ca2d3c07d0b4e 0x1a9a2d3c5a700fa) (w 0x2a241b28a33890e 0x91402b8a899456 0x15e1d380571176 0x151a122c62d0a15)) (q (w 0x2152285c071038e 0xea43c3454782ce 0x2b3e13684ac8f0f 0x19dc56ac3650d4d) (w 0x104c066863695b3 0x12942d184138dd2 0x104a572c60f00fa 0x2b941fc87530386)))) (q (q (q (w 0x42c307807d094a 0x1e340e686368827 0x96412d81e7030e 0x183c252841304c2) (w 0xddc18441cd8216 0x18a4175867e86ef 0x1f433086730b5a 0x183c073846b039a)) (q (w 0x18d419285b6839b 0xc9611388ee85d7 0x1ad417584910f71 0x1f41b286350b6e) (w 0x183c0e6841392ae 0x211c1d1889c839b 0x904209489d8216 0x736307889d039a))) (q (q (w 0x6141f983f90d35 0x6b2209c15502ae 0x70c0e484130f0a 0x12dc27985130a4a) (w 0x21f426a84d70d82 0x1294392469b819a 0x80413782448e4b 0x96c0c384bf0ec6)) (q (w 0x15400147858bfe 0x144c3608139113b 0x1e12063c0c715cb 0x1e1631b846b0e4a) (w 0x1ba414480cb018d 0x98439280c78ec6 0x1a6c2ff86270f0a 0x1f412180e7007e))))) (q (q (q (q (w 0x19e2392c10b0226 0x12940e181c912f6 0x140c9825a95cf 0xa240628ae495d3) (w 0x2ba413087630dd2 0x183c03e8243001a 0x11c05b800a95d3 0x4ec05e8a2901da)) (q (w 0x9bc27a84ad0976 0x61c11187630352 0x19cc330825b097e 0x3245724aeb8c06) (w 0x1d8c3748289018a 0x2b9c5748aeb04c2 0x180c314867f007e 0x1f412187250cc2))) (q (q (w 0x90408581130c1e 0x1bfc05b81028e4b 0x66a081c7250746 0x22a423e847f072a) (w 0x88c34a860b0d6a 0x144c14e8287044e 0x1ba426a86c10a7e 0x1f4066887d06c6)) (q (w 0x79c14288ee8337 0x13cc28982590a4a 0x66c26b86c104c2 0x183c537807d10fa) (w 0x255c08188470216 0x15c0e68103108e 0x1684417800a8207 0x4c04e80cb0b56)))) (q (q (q (w 0x12ec26181390276 0x13d4284850d0992 0x6a429d8201045a 0x1f40d284bf0ec6) (w 0x25ec30d41a5840a 0x61c1d881a50386 0x11ac07384a504b6 0x183c08582390e8e)) (q (w 0x7361fc8aac834b 0x16ac2d085b3018e 0x694130850b15a6 0x44c03e8243094a) (w 0xe52063c60f0472 0xc241d58153058e 0x9bc29d855504d6 0x19fc18c8a770a16))) (q (q (w 0x198433986030b5a 0x1bfc307807d018e 0xe2a063c2390e8e 0xb5c30b812d142a) (w 0x1a4047809900c2 0x98443481c30016 0x2a1c0f787470dfe 0xfc11c810b0762)) (q (w 0x24416b8616825b 0x2c034805f0262 0xec401f812d04b6 0x183c11c8747018e) (w 0x71c53a405f8216 0x8d422c8a86818f 0x4b6423810b0c1e 0x8d454381ef1461)))))) (q (q (q (q (q (w 0x17c423812d0cfe 0x183c02b810b0206 0x9143dc859c80bf 0x5340cb82710922) (w 0x12fc0d482890402 0x9c41dd410380fa 0x16942ce80cd0732 0xa241308102825b)) (q (w 0x11ac23f812d038e 0x1b0428984d709e6 0xbcc10082888207 0x183434b81c70e9a) (w 0x1f42dc892b0cde 0x1e42096c6c10a26 0xe640e383ab0dda 0x17fc2ea85a50fb2))) (q (q (w 0x1f4081887d0c5a 0x4641d5410388d6 0x17542d287d9010e 0x13d43c684c90dda) (w 0x46603e81a90ec6 0x28ec25181f71575 0xfe455d8438834b 0x94414481c30c36)) (q (w 0x4b428981a504c2 0xdec08681390d82 0x183c03e84a501f2 0x9164ec861a845b) (w 0x96c0f381870231 0x1f641a7411984b2 0x1ba428980cd0a66 0x91408c82610512)))) (q (q (q (w 0x1f40738103045a 0xdda081c2410c1e 0x1ee429d83970726 0x18a42ec831913fa) (w 0x40c33086730b5a 0x17c307807d01ce 0x2924249410388d6 0x18da08cc4a50916)) (q (w 0x43c1c084a508be 0x4341bd81a5021a 0x46a08cc10f0232 0x7a425883c1009a) (w 0x1a443558153096a 0x83c0a6800d1472 0x6b451c866906c6 0x18c406682230826))) (q (q (w 0x1b94551800b1472 0xa1c0e181c9038a 0x98412882810512 0x13cc289803f0232) (w 0x135c36084cf096e 0x43409c84d309aa 0x1f407c8381021e 0x136081805f0c1e)) (q (w 0x1f401f869b0f09 0x122c14080e70916 0x1a6c49986368233 0x46e12c807d007e) (w 0x54e25286210c6d 0x2b143188abb1585 0x54c01f869b1266 0x13408c811b04c2))))) (q (q (q (q (w 0x40c02f860f00fa 0x45c523404d8482 0x13602f860f009a 0x1902081ca6905d5) (w 0x79c19286950c16 0x984134826d1552 0x3341b1829d0206 0x2a0428984d50a7e)) (q (w 0x4e4360854b154e 0x1c54307807d01f2 0x178c13886b48207 0x183c3cf83650336) (w 0x17c08181178e2a 0x31c2924103809a 0x135c36084f30a26 0x1c54307807d10fa))) (q (q (w 0x13402f8103022e 0x71c2c087b8818f 0x19f42ec81890b5a 0x19cc30186290a42) (w 0x1f402680c70cc2 0x3d2026c05f0c1e 0x8e069821d0046 0x2a1202fc7471515)) (q (w 0x40e0f780c79536 0x8e4011805f150e 0x46653e8acc822f 0x9845698a3915b9) (w 0x15c11c81170232 0x17a08bc04d0c1e 0x8e02b82350046 0x183c54381ef15c5)))) (q (q (q (w 0x13408b8023046a 0x8e307804d09c2 0x13635784810c8d 0x118c02fc3fd0551) (w 0x1c3208bc47908ee 0x48407880f70042 0x7d44d884668233 0xfdc23c411b88ee)) (q (w 0x2e408d41218552 0xe0408c827d026a 0x15c011810506f6 0x21f44e541198482) (w 0x46e28e86d50512 0x17a09ac27d0261 0x9f423c812f0172 0x224202fc13500d6))) (q (q (w 0x48423c804d07c6 0x17c1c783a1073a 0x15c13381190482 0x2ae2026c0230c1e) (w 0x2b0202fc40f0fc2 0x486251811984c2 0x45a02fc41700bd 0x1b94090805f0482)) (q (w 0x4e426b874903ea 0x1f407c81050702 0x2b02082c3a30c1e 0x46c2bc871900be) (w 0x45c035813104c2 0x46202fc3a300fa 0x1ac20b81310fe2 0xe8c08b805f0546)))))))) (q (q (q (q (q (q (q (w 0x1342b481050482 0x8c515860f00ae 0x2e41a3812e809b 0x11e423b83fd0552) (w 0x276a02fc23904fa 0x91c323410582ee 0x45e30787211122 0x1244326812d1595)) (q (w 0x168c1f18869022e 0x183c03e87d308f2 0xe8409a41178472 0x42408b805f00d6) (w 0x5d410e405f8762 0x1343bc805e822f 0x1360118a2b00ae 0x144515881b0c1d))) (q (q (w 0x1340118a2b0c1e 0x21a40e6864680a3 0x19342eb827115a6 0x15e11c860f094a) (w 0x70c240897b0d5d 0x15c1328a3515a6 0x1de411c860f094a 0x136011804d00a2)) (q (w 0x1802028c18b0d4d 0x13402bc3651466 0xaca011c0231456 0x2a5c143404d858a) (w 0x8e1d3802280bf 0xed208cc71f15ad 0x1a0c1f583db0b2e 0x83c343815502ae)))) (q (q (q (w 0x1ba411084b70392 0x1e3447784d50d16 0x1294066887d064a 0x46e0c381e700fa) (w 0x7b434686ff108d 0x96c08d862b117a 0x42c338860f04b2 0x48611a8a7e8237)) (q (w 0x90c08d85a90df1 0x28ec488411b8046 0x6a41bd810d030e 0x28e4343412d8a4a) (w 0x2aa2096c12d0392 0x4b4345832503ce 0x144c26b84f30c1e 0x8c315887d0d82))) (q (q (w 0x9c40a889f2825b 0x1334346847d08fe 0x21f43608513025a 0x176c307807d0c56) (w 0x2b8408c412d8046 0x8c09682350e8e 0xa1c51c84d8825b 0x1b040e485130d0e)) (q (w 0x18ac066887d0dd2 0x273209ac26100fa 0x4b409a82350e8e 0x8c338860f0236) (w 0x4b6278820e8237 0x8e011811b1175 0x12940c0817307b5 0x8e1d380228237))))) (q (q (q (q (w 0x129441c4135939e 0x17bc4a5831282a3 0x102c18341538046 0x62e1b286748313) (w 0x2aa209ac1530269 0xe9c09a415383de 0x66e0ab83c8826b 0x696357847f0d45)) (q (w 0x167c47283190de9 0x7a653585e2839b 0x8b612083f308e9 0x17c208bc11701e9) (w 0x1412011c023026a 0x113410783290a86 0x2a3c395845d03ce 0xe9c32880cd121a))) (q (q (w 0x11fc241865f0cb6 0x55c2f586570766 0x189432986110caa 0x46c52041358046) (w 0x8c09a84830cb6 0x91e1208a1e848b 0x9961d3887d0ca1 0xaac0d688090f91)) (q (w 0x23cc184840b0806 0x135c3a484f30de2 0x91c32c831704ca 0x129412283b508ba) (w 0x4d42f586250ca6 0x8c30888f50cae 0xe9c1b28650826b 0x8c32981350cba)))) (q (q (q (w 0xb741c7838a826b 0x91e23f865e848b 0x4d60118657026a 0x482132c8f50c21) (w 0x18e40f787b30702 0x196c13285eb090e 0x195c09a83b30906 0x2af2090c0230c22)) (q (w 0x151c31c42658046 0x48409a8265090e 0x4d411a80230cae 0x192424386a48047) (w 0x2c4564412193ca 0x183c5548aa503ee 0x70c0a188e5155e 0x48413b89490526))) (q (q (w 0x4d6307802313c2 0x179c2f781cd0be5 0x9dc0f0888e839b 0x8c09a81211292) (w 0x4d6011823b158e 0x1aca132c47d1505 0x992133c6a508fe 0x4d609a8267026a)) (q (w 0x1a9a132c0ff0271 0x992133c6a313c2 0x19142fa85dd00fa 0x188c43e85e884cb) (w 0xf6a135c265090e 0x192a137c17d02e2 0x8fc38c427d9466 0x28ac142c36504fa)))))) (q (q (q (q (q (w 0xb1609a8023074e 0x16c433b80750de9 0x9dc2bf42c78d32 0xbae11d894885af) (w 0xb1c31742f383c2 0x6260c481a8858f 0x280c4f581570315 0x73438a80f3017a)) (q (w 0x24941a5817b074e 0x183c09f82771552 0xbcc4a48a570386 0x4d416282d70286) (w 0x111c137417b8046 0x5ec2528aa9124a 0xb1417982771292 0x8c11d8023026a))) (q (q (w 0x2aac367826a826b 0x8ec379802282f7 0x1204322418b8046 0x9fc3ef41cd88fe) (w 0x62c09a823f027e 0x5ec515426f8046 0x9bc0bdc8e5074e 0x8c0c5813f0286)) (q (w 0x1baa137c1350c1e 0x2abc163848708fe 0x70c307828303be 0x8fc149885d1116) (w 0xb161d3802304de 0xb1e243847f0c99 0x8fc14982c504fd 0x188a162c1350046)))) (q (q (q (w 0xb14544432592ba 0x12342dc42c5874e 0x10bc21483ab0396 0x135c36087490a96) (w 0x239455781a504d6 0xe9c515886107c6 0xb1409f814302f6 0x4d4307802304de)) (q (w 0x9ae02489c282f7 0x5ec09a818b094a 0x22c40be88608317 0xb1611d87d084df) (w 0x21f453684110c5d 0x153c0d286d50e92 0x27444ab8aab0aaa 0x77c1498aaf11ca))) (q (q (w 0x22c40e182c50476 0x4d40bd818b04de 0x9ac1d380230c1e 0x4d6252813502f6) (w 0x22ea0bdc4870c7d 0x11fc346418b826a 0x4d4342802305ae 0x1bc40c4426f8316)) (q (w 0x282409d84d709e6 0xbcc34389910d72 0x17c40c5862b0d0a 0x9bc0a188e5026a) (w 0x28120c4c60f0046 0x62c13781890092 0x18f209ac4a5026a 0x62e2438189850a))))) (q (q (q (q (w 0x7e406b89db15b2 0xa5c0be8171043a 0xe9c56c426f8462 0x35c4198998850b) (w 0x5dc0ba832685af 0x35c4cc821d03e2 0xa1409084870312 0x1f5c137814313c2)) (q (w 0x78401181350462 0x1e1c4a241898046 0x135c36087490a96 0x16c413282850396) (w 0x62c09041f18d46 0x9bc0a1818903e2 0x8c11887d70c1e 0x7920c4c3a7026a))) (q (q (w 0x1204354418b8286 0x6240f2c2c70c8a 0x7c603e85e88313 0x5dc10e80d712ad) (w 0x129414b80490ea6 0x8c44a781e10462 0x9960c48023026a 0x223a137c2771391)) (q (w 0x1d1c08c826f03de 0x87208cc23104ee 0x46409a426f82e2 0xa1613281890046) (w 0x19fc2ec839913e1 0xb1e05e80d70cf2 0x8c4252826b052d 0x21843a282c684d7)))) (q (q (q (w 0x5f40b8821d0432 0x1f4445984a513a2 0x994142826b0462 0x8c30781350312) (w 0x35c16385ee85e7 0xbcc149804904de 0x1f44132828504d6 0x8c430784a50312)) (q (w 0x23a20c4c023026a 0x1243a9867101ae 0x78411884a5052e 0x8c4243863f129e) (w 0x22ea132c6850046 0x9dc498426b8312 0xa1601182310526 0x19c414281190091))) (q (q (w 0x624132826b074e 0x8e01184a5026a 0x512024c3991289 0x46642b829303be) (w 0x68409ac02312d1 0x62413b87588313 0x68401181890232 0x191c24386a28233)) (q (w 0xe9c11781188313 0x9961ba864a8233 0x12f436a8a610355 0x128c46186c884d7) (w 0x2abc1d5838f08f2 0x15542bc81e102fa 0x5040e188e504d6 0x8c11782930522))))))) (q (q (q (q (q (q (w 0x9ae08c827b0342 0x5f423c83750bf5 0x9ec14880230b7a 0x9ac0d08119045e) (w 0x170c1b3889e8233 0x4660d080230232 0x25a2132c2650b81 0x237433f426b874e)) (q (w 0x259c1354285874e 0xa440be81a10046 0xd9c33f42c7845e 0x11fc2e542f38ba6) (w 0x16ec02485cc864f 0x19e414289448093 0x126179804906ce 0xa160ef81411251))) (q (q (w 0x2abc37888370715 0x16f41b388fe868f 0x25bc1a384d70276 0x864093811d017a) (w 0x5dc1fc8929043a 0x8c403896702fa 0xb1c13a822f0342 0x8c135828511ca)) (q (w 0x136c10e42858342 0x5dc1fc804900fa 0x68401183a712fa 0xa1413f89d1045e) (w 0x684011826b058e 0xeac18b86c88093 0x4640248a7a850b 0x24055880e8093)))) (q (q (q (w 0x7bc4db821b01be 0xb1e013879a8233 0x256412c88131129 0xa121a3c10b0746) (w 0x3e41c781370d9e 0xf5422a434f870a 0x259c1e986b686ef 0x8741eb835c872b)) (q (w 0xdde1bb8218873b 0x262a1a7c34f0719 0x4740938387066a 0x78414b829104fe) (w 0xd9c4c5411d845e 0xe3c368828484ff 0xd3c4648065070e 0xe741bb80bd072a))) (q (q (w 0x68425384231022 0xa0c0248335045e 0xa0c024811d04fe 0x1fa208ec36701ce) (w 0xcd408c427f933a 0x1fa40b383b30f66 0x68408e81ef045e 0x152442d411981ce)) (q (w 0x46608c80c6823b 0x124142c423094d 0x245a1bbc1a10506 0x277a1cac54b0632) (w 0x7bc13b839d932e 0xeee117894e8743 0xdd41dd89e104f9 0x290413e43bb8232))))) (q (q (q (q (w 0xf24119827c8793 0xeec08c837706ea 0x274c25343778242 0x96403182830092) (w 0x108c13b84ef03de 0xa0c02484a70342 0xf2608c83770776 0xf4e13b8897111d)) (q (w 0xa12137c26f1291 0xa0c02481a107a6 0xf2408c83770776 0xdde1f787528233) (w 0x4644a943bb83c2 0x86c05588a08793 0x27441e9c25904ae 0xf244a181ef136e))) (q (q (w 0xb5a08cc22f0232 0xd6410e832f02ea 0x23940d443c981ae 0x170424385ca87af) (w 0x1042209c1190823 0x4640f2827b0f7e 0x9f4118871884f7 0x2b6222cc1e50826)) (q (w 0x117e23584871062 0x117c1b283c90c79 0x124209823104f6 0x28aa024c4590506) (w 0x124090427b86ca 0xc9e19385d28093 0x259c13f41198232 0x8c40f7885502ee)))) (q (q (q (w 0xf6a08cc0490232 0x31a118c16702fa 0x1b7c0d441198232 0x9d409f828e84ff) (w 0x173c24185ca851f 0x9dc4b3888e8793 0x7840b8885502fa 0x8bc08c80491292)) (q (w 0x4664b986768093 0x30a209c3a71351 0x108437140c3840a 0x117e20e8a5888b3) (w 0x2652233c4a50fcd 0x10844694475815a 0x1206252893c88fb 0x1d62246c3b91055))) (q (q (w 0x9e41a34491846e 0x124e18c8306868f 0x210a25fc06111bd 0x246419e8343054e) (w 0x130e02489308687 0x2b1a247c48f0b71 0x121431f44cd8092 0x1a141d0817a899f)) (q (w 0x12426184cd0342 0xe8637888e682f7 0x1a22261c9630c79 0xc6c47344cd899e) (w 0x134e02488ec899f 0x198226dc0491175 0xdac2e5429d853a 0x7b400544e18cee)))))) (q (q (q (q (q (w 0x18f41b2863e89e3 0x183c3ad89068a13 0x19fa285c4a703de 0x792286c68d06ca) (w 0x142e063817b0a16 0x14860f783b3120d 0x14961d9899b018d 0x1a322a1c0710bed)) (q (w 0x8bc53145498092 0x15a619a83848a9f 0x183a269c4d30c1d 0x8bc52f44db89b6) (w 0x16060bd860e8aff 0x165e2858277111d 0x7bc27781b50fd1 0x16043ba8597094e))) (q (q (w 0x4840dac50b04ee 0x19e41b286868b3b 0x121432545a18d5a 0x142432544858d62) (w 0x168e1b286848a13 0x142413e8a2b090e 0x9f424384e08b53 0x6d42d444c38986)) (q (w 0xa5e0e98296836b 0x27b416a81d30309 0xd6410882150582 0xcd446684130d6e) (w 0x16040da83b30b3a 0x9dc0a98596836b 0x6d44c184db0a16 0x248a0a9c1b50b22)))) (q (q (q (w 0x6d64eb81bd102e 0x24a160c0d90e4d 0x1e6a092c097024a 0x1e3a285c1ef0e16) (w 0x7922c0c1ed01b2 0x12641c445258a4a 0x97c1d980670aee 0x63c4d7457784b2)) (q (w 0x15de0f785768b2f 0x196c0f789d704bd 0x2c06f810f1522 0x3641b386508b3b) (w 0x2af22cec5c30b3a 0x16762ce85bb8a16 0x2c08785771579 0x2a7a2ddc5bb019e))) (q (q (w 0x16ec2ce45c1846a 0x4ea2cec52502a6 0xc5c03e846d0d82 0xdd42de85bb8392) (w 0x14cc23645cd817a 0x16f418b807d0612 0xd6c15583750392 0x167430785cd12d2)) (q (w 0x61c13087628b9b 0x9622ebc25f04b2 0x43400545db89e2 0x35c2dd85ee8bd3) (w 0x11416b45bb817a 0xe8c38882d7846a 0x237c3fc8389065a 0x5222ffc00900ce))))) (q (q (q (w 0x45e11a81170b82 0x10341ac832d0152 0x142c2ff825f1156 0x149430781530b76) (w 0x16ee1b285cd0b3a 0x144c10b86cd11c5 0x9840c38289046a 0x2c0f685db04be)) (q (w 0x16740e485bb14aa 0x17a22cec5cd0c1e 0x16762ce85bb821e 0x167429285771571) (w 0x17360f685568b3b 0x16ec2ce85ff8016 0x2dc09e80ec8b3b 0x144c3608a1c81db))) (q (q (w 0x184606b84108c03 0x18441ac83350239 0x4761b283751456 0x2ac005459d8b3a) (w 0x63c56f825e8157 0x87406b859a8c23 0x7440dc807f097e 0xa1c14482210386)) (q (w 0x96c13080090456 0x8ae0c7825f03de 0xb9419684190ee1 0xe3c2068389070e) (w 0x146c376894506ca 0x7bc308815f0456 0x8ae0a9818f04be 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(8,145138152308745),(9,827026162938685564888883011598),(10,1012735900393173226457181380626),(12,100957333674372041076719688),(17,14966702233),(36,106115153797167),(38,12027736550505055838214),(40,1116994973847191595),(41,465561775549407417096910745158920901509151),(43,136351924887639),(47,8194885791725961331992154069131298),(82,7822248237555686514824),(83,134700644655253),(84,116560246309013),(85,85222285721734),(97,83568722632727),(99,2064626),(112,117659959230615),(113,1099011912359174291),(118,55616380669045303061651592),(128,163425616491775641710397349894),(129,138551015956659),(130,1139547611231355047),(132,10537361542),(136,914332989407846546),(139,7084373968808452472980),(140,14362542186),(141,127008761438393),(142,999901384139546721),(143,954873082702602381),(144,1982650),(146,62871116281940435107168392),(150,16624574905800796888285198),(153,55011732994507992415272974),(154,136354408874158),(168,8523413698179507732623),(169,136354341593271),(173,1324114368627269638),(174,1324114369164140550),(189,12953509935),(196,16107651184),(197,1085473625417654417),(198,1693481561117065272),(202,130854367469743),(205,13208337187767973240879),(209,130845172359183),(210,16913399920),(211,91284746525816695934017578),(218,73451025160138496763117707),(230,1523837),(242,2064570),(244,9150404801458388541468),(245,11289920815357093109778),(248,102258474082319),(252,1089973376754573478),(259,193528878342224),(277,2821381867603452429884400393082566804920737889),(278,136905574113433),(280,1071983720075288753),(290,115459056443467),(291,138551350878272),(306,1116994972370608186),(307,106110926061674),(309,16644825240),(311,9334921798841802350742),(313,307039355139028688265558638620),(317,117660227412065),(318,16644522104),(319,1771099123350428139534),(322,131956832190638),(327,7121285486749087408281),(331,106115221545120),(334,188030850195478),(336,14499591248083033849922),(345,12027736550504451858438),(352,122060220588179),(354,106115422724249),(355,8965959893569615552647),(358,1085497268072161425),(363,7933054825329310531737),(369,1486246156249423882),(373,1139516821147615385),(375,1116992773347090489),(377,1135024764043100257),(384,130302598029450),(391,1010265461993558870817996603458),(393,136345952116766),(401,132505379938449),(402,12483739702),(403,16912678936),(405,842273746773524627),(416,931043344219167655751412285492),(417,8929224048450779365514),(418,134704336044232),(419,9335142494467010289821),(421,134702188167317),(423,5030631860027602778604441228795926),(443,1135039613222314160),(456,14362239062),(458,1589823999741927438),(462,9334921799391759450286),(464,1914086472320417806),(471,61151628041330302333717630304372506634),(472,12282175623),(475,136355885244595),(477,1135039613222314177),(480,123314123386407213708361757),(484,16241590296),(487,133606300901530),(488,8597223194669492920498),(489,6936818046012461826182),(491,1360166255524700202),(499,1349331213576099324324583335221547806140637198),(500,1621361843598311496),(511,74962256302727561331007638),(518,16242098262),(520,12483493912),(521,16309215367),(522,33618462758565869366754145803798870242765155401794),(525,16913375453),(531,1116998270905163831),(539,132507124990160),(545,526953045662466066),(553,9335147000266197999803),(556,1044962122311065775),(557,963849490866233359),(559,1085494517279621265),(563,1004403333962842254),(566,15200662114419358572592),(570,103366643605651),(574,1040432681274704047),(576,8228076619823022727334),(578,136355683713144),(580,1837536825339363386),(582,36271648864101102147436578),(583,16912613392),(584,139104932544695),(585,1504255606821888014),(596,14351864145614343323654),(597,157233317142550),(598,1747451634491162658),(599,282280554242613596177798807570),(600,14942159955973048975366),(601,15089733908562725388294),(602,1842027226665943074),(603,3449143),(604,4169432579004432842800),(605,3514655),(606,3547439),(607,599230082293161386320573096075),(609,136353804664984),(610,3350793),(611,3481873),(612,3514641),(613,3547409),(614,16241868896),(615,12322934004626560786446),(616,56826413432934087078944921),(617,1135013221453193390),(620,1116998272918749241),(621,106115355828398),(622,1769969632628015138),(623,1805998429646979106),(624,117657945710698),(625,3187015),(626,8228094636420488282251),(627,3186983),(630,3350823),(631,1094478076094898346),(632,842273747645841542),(633,3481903),(635,34155991687194967395319822),(636,3186995),(638,282270278373146871828672757766),(639,3383607),(640,121508719665298),(643,3547447),(644,136353804664890),(645,133603213631638),(646,138552827412601),(647,2398346971400487747601),(648,299611715862628170939471593506),(650,11289970354952994185234),(654,3547457),(655,3219829),(656,9298276039463301243063),(657,14942313105852063088706),(658,138555109982391),(659,7627097171416228316220263823319101),(660,15052993570294320398402),(661,11678343323),(663,6774587281134231325916529580097602),(665,3383631),(667,360328654200455182),(668,3514703),(670,3383639),(671,3449175),(673,1080925486374330383),(675,1094501715594903735),(676,1135013221251383343),(679,1089998116370202807),(680,4169450602750603173935),(681,1035949974516023496),(683,842270998531358858),(684,3383655),(685,3449191),(686,3481959),(690,4427691503485559865415),(692,1094496770007425226),(693,1441214007528063023),(694,277330306866276256178634063906),(695,116011027513491),(697,864757652734271518),(698,9335146998065697865867),(699,626471110608446183661609631883),(701,133605831188693),(703,1089977225179488431),(704,118210050842771),(705,133605831123122),(707,3449209),(708,36574286156372784414244886),(711,333304857412976654),(712,16175128798),(713,12886425664),(714,163425615864572832405390508047),(715,102816284008587),(716,2892111),(718,5030631862445897054135172799078497),(720,136355549724784),(721,8121040983),(723,292766414593712159),(724,16644751546),(733,12550627462),(736,824242854515867793),(742,6899906537967028691082),(747,56523849801464234482458638),(749,6936818045460759527558),(751,9298239962829606625341),(756,102814740201606),(767,6899906537967028617350),(768,176474770628634),(775,1425454),(779,14832697501),(780,16980582613),(801,786491),(859,16309215430),(861,1504264404458881094),(862,9150233644884560453681),(863,11142049619144025038865),(864,3383583),(865,2629919),(866,1117019159009239136),(867,1445681871819456526),(869,2398328957551734079502),(870,3383599),(873,1697887849535651862),(874,3547423),(875,1734183115005848895502),(876,999917328065044615),(877,1094477525801844870),(878,11437526296992653131814),(880,1288059732078305294),(882,1139547611231568050),(883,2398346976348290072590),(884,2398346971950243561486),(885,851266649557827642),(886,3514721),(887,4169401060404111015983),(888,3481935),(891,157786428899408),(893,101167352111254),(894,1445681871819423758),(896,170978420654128),(897,1292563332980850710),(898,1292563883072208918),(899,2810143),(900,2547999),(903,9150548936445525671993),(904,16980353224),(905,1117010367546662966),(906,136353804632118),(907,14315123807345938333762),(908,139104933011640),(909,16711614631),(910,1139516821147631770),(911,103366643826827),(913,842269349062525062),(915,122060220317843),(916,1085473625686343855),(917,1139547611231699122),(918,2398346971951317434382),(919,9298280537558256320614),(920,139104933011688),(921,2744607),(922,132506654916783),(923,2941271),(924,1044962120432017583),(925,1040432130981970062),(926,1288077325338140697),(927,8781492448984833335435),(928,1771099121151404851214),(929,1071962825931669646),(931,842274297670213779),(932,3481969),(933,846779546028187787),(935,842261651407437968),(936,6494024117452704669832),(937,1135039613222322352),(938,1135039613221937328),(939,118211661627592),(941,16040878255),(942,247607957051759257103510880262),(943,102816283836477),(944,1116998267818156087),(946,13208332681418425950255),(947,11806461178466844139537),(948,1139532765609935048),(949,34154552728568326877552662),(950,2398346976349900914710),(951,999920077649698963),(952,9335169527061367455956),(953,1103514963975757970),(955,1071952929722867854),(957,1139544860908855483),(958,869298093920878737),(959,1071957328373358734),(960,133605092835482),(961,122060556353740),(964,2040052),(965,1693488158186733624),(969,136355885326525),(970,12953551008),(971,128107333427404),(972,8539496118570289373311757392994342),(974,1094477526070542490),(976,16712106185),(977,1103503417627091100),(978,116561923940489),(979,16309215382),(980,1292595222710714416),(981,1094498969164882074),(982,2398328961401300058134),(983,122059885224090),(984,1288077324264357913),(985,1094498968359362743),(986,1071983718934585510),(987,2066283061724846407694),(989,11678343311),(990,911230263721065209849025527856),(992,918845936964616346),(993,194069171617862),(994,1292563883072307222),(995,2066283061724846440470),(996,1657386792527921249),(997,106115221422225),(998,100616455266454),(999,238046347968526),(1000,869297544769020057),(1002,5718927562596719779862),(1005,122060220809351),(1006,7674638247921714299015),(1009,1288077325875011610),(1010,13208413754460270772294),(1013,130857387704518),(1014,136905574195431),(1015,1139547611231781084),(1017,184174707966032),(1018,436899746759131150),(1019,3579082725450802520081),(1020,999914579554689163),(1021,11437373169657520209951),(1022,869297544366366874),(1023,12322934004627232448586),(1024,157232243359761),(1025,1071953480082636935),(1026,101167352135815),(1029,508947441903681553),(1030,1139540462862344379),(1033,1139532765811146906),(1034,111230510447903428141973584),(1036,122060556394706),(1038,1139544862251253964),(1039,9335174029560409325768),(1040,999917328870269063),(1041,1085494518957662409),(1042,1085498367919333552),(1043,1089971177395699883),(1044,8929224051753341321418),(1046,1949911),(1050,999910181373714586),(1053,238046348001302),(1054,1139516821147566234),(1055,76473524199153047258488986),(1056,76473524203656097062863002),(1058,1094501167382618295),(1059,1139547057717362845),(1060,103366643826845),(1061,132507124990033),(1062,8929066404872709161106),(1063,999917328266346631),(1064,3579082725447916797974),(1065,8929224051753341321420),(1066,1094477526137757862),(1067,1121502422705299632),(1068,1139544862318362829),(1070,1121502421899804825),(1071,66800125231718427016765576),(1072,136904768495769),(1073,1094496770006950035),(1074,11807055747636974329912),(1075,1089974476467519658),(1077,16712007863),(1078,16711999671),(1079,133605830877331),(1080,1288059732078313497),(1081,130307027779789),(1082,990907380433895562),(1083,1094478076094898330),(1084,16980582643),(1085,123616834470152191827386402),(1086,1288077325875011598),(1087,1094496769671618707),(1088,1121529913046376658),(1089,2028404384168270133653786572439558),(1090,1094477525197996179),(1091,9335169527061703000269),(1092,16712007833),(1093,16711999641),(1094,136905574121655),(1095,1139547061408891068),(1097,2066283061724846432270),(1099,16711999681),(1100,116009685147786),(1101,846779546028163211),(1102,163425616196627736531044548614),(1105,102266796220470),(1106,601710797078850408706309496970),(1107,5111783786199394620848090802684006),(1109,139100771664029),(1110,8781442908838572466311),(1111,8781487944834846146698),(1113,12953264273),(1114,1094478076094660755),(1115,1094498966815457414),(1116,127005405601962),(1117,1523808),(1119,1139532765609918618),(1120,8781442908837565841546),(1122,999920075032182923),(1123,6899906535768877908119),(1124,98416425255046),(1125,8966135551548611543186),(1126,133605831139506),(1127,2028404386888390116771249403281414),(1128,8929066404873044705419),(1130,1040449725651321031),(1131,1049460773398061206),(1132,1445686270402904102),(1133,134706416558269),(1135,599230082293228958457462407307),(1136,8781564506578871468171),(1138,9664061455),(1139,1504258906229702670),(1141,117653515919375),(1143,3209985700644520189966),(1144,134156727894231),(1145,1504264404458881038),(1147,1139516821147066461),(1148,131406405189836),(1149,8781496958631842013354),(1150,8781492448984833540251),(1152,1139547061408858300),(1153,102816283967635),(1154,824256600088977543),(1155,1135043461848514738),(1156,1085464278964977830),(1157,8781690634858845888646),(1158,1035945574924869696),(1159,130854300278954),(1161,9335151511010368905354),(1162,101716571013262),(1164,122059884806282),(1165,968374537145409671),(1166,8929070911221920907410),(1167,16175194339),(1168,1139547611231781052),(1170,139104597442748),(1171,999910180568653971),(1172,136902151110816),(1174,1139516821147615392),(1175,8191322758107861549202),(1176,2064480),(1178,96217066512527),(1179,96218677125255),(1180,1071953480082710663),(1181,1004399485672153223),(1183,9335137999664952344752),(1184,1121530459983372438),(1185,1982494),(1186,193521630584924),(1187,13577348635934797389872),(1188,1139516821147680944),(1189,16980582430),(1190,1139547607875936432),(1192,139104597115068),(1193,1523742),(1194,136905574113473),(1195,16913186902),(1197,1121527164602957999),(1199,97025631923314147166126128),(1200,1044936275129983006),(1202,1116992773347270710),(1204,16644751512),(1205,136353804386390),(1206,83571004678174),(1208,1049465171914449106),(1209,10201415767),(1210,133051108442199),(1211,1071953480082833547),(1212,130857521504398),(1213,1135044011470209200),(1215,15235145895),(1216,6936818041062713122950),(1217,15503966383),(1218,1121502422637977753),(1219,131406069645462),(1220,1121480429922320529),(1222,1135033558256771143),(1223,26296165934664916056399886),(1224,79172421288017),(1225,9150675058121249792105),(1231,8120885278),(1232,1089950282312196177),(1233,106115490054319),(1234,136902151209135),(1235,13872496542763753201720),(1237,123615100178952994481725446),(1238,999920077112828061),(1239,102816283967627),(1241,842270998262898835),(1242,842274297670353043),(1243,1094477526137757831),(1244,118211594469526),(1245,9335169510015715664027),(1246,1067475172243120282),(1247,1099011915781955759),(1248,131957301952722),(1250,8781474434036232470663),(1251,1040432681274720431),(1255,2064414),(1256,106115557187614),(1257,131407143067786),(1258,122608969900166),(1259,133605092581515),(1260,16712081592),(1261,1139547611231748280),(1262,136905574195353),(1263,1139516821147631786),(1264,16712081601),(1265,999897533902905482),(1267,963870386016215063),(1268,31131869213123432016953358),(1269,9150620988537844391975),(1271,133605092892873),(1272,4169401060402902851606),(1274,1504242962169978911),(1275,11437373169657520111647),(1276,1441214007528095791),(1277,1441187618913443865),(1279,1121502422369714342),(1280,118207768879242),(1281,216198623187427350),(1283,2398328957001978265617),(1284,122601989398551),(1285,1099011913835569335),(1286,8892402627796157202577),(1287,999910180501299293),(1288,112736502093620529255030818),(1289,123315045737123898500644930),(1291,50180425894264476946820393908281098274),(1292,1094496770007195795),(1293,788210208870621322),(1294,157233317142554),(1296,106114617417881),(1297,1071953480082833423),(1298,16175055023),(1299,792729753094307879),(1300,117570471175457090184601610),(1301,14362820694),(1302,963832448436281361),(1303,136905372786872),(1307,2398346975798534291481),(1308,16712081561),(1309,1139547611231649980),(1310,238046348001297),(1311,3579082725447916797969),(1313,1135039612819660976),(1314,1896143544348737592),(1317,1085497268072161446),(1318,62871263855890825760325768),(1319,963870386016665623),(1320,1089998668676251814),(1321,1292559484488859662),(1323,1139547611231355057),(1325,1121523314298642585),(1326,76473487377727443424665746),(1327,1089973376754573487),(1330,138555109081195),(1331,16913465464),(1332,1441218405574606903),(1335,16912924726),(1336,12885925952),(1337,138555108892759),(1340,9298023807094353002650),(1349,102814740267142),(1350,16644980856),(1353,3209985700644520189978),(1354,136901547188402),(1356,16242229350),(1357,1982589),(1358,13208332681419566800943),(1360,117269494144199087408644130),(1364,103366643826862),(1367,131951059804241),(1368,138550747488352),(1369,1121527164602728614),(1370,4169450602748791193647),(1371,133057014005867),(1374,16241918016),(1375,9335115473417257050290),(1379,1982560),(1383,117269494144201286230491165),(1384,1860013037537542158),(1386,136346556178519),(1389,1080966727188504688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c1018a110681 0x4722cdc46f050e 0x4762ce85250456 0xd3a115c32f08a1) (w 0xcd44c380bd01ae 0x19425389530242 0x43c13d811d021e 0x57c1954065823a)) (q (w 0x103208ec7b3015e 0xcae1d9811d06ca 0xcac1d9886f0241 0x1942ce800b0582) (w 0x63c56d825e80cb 0x47455b42c18312 0x62400583b30d46 0xb06032859d0582))) (q (q (w 0x19416085bb0311 0x2a342bb852080cb 0x47435842c184fa 0x155c1d986a70906) (w 0x194160800b03da 0x25142cc87fe8657 0xe1c1c6838f05ba 0x2c19584850676)) (q (w 0x1a7c356867d0582 0x7bc54642c180ca 0x120c358432b84b2 0xcbe1c386a7066a) (w 0x1fc0c7815f0371 0x7440e485b70c3e 0x155428e82890386 0x984197838f128a)))) (q (q (q (w 0x1212195c27d0656 0x2c06c85810f4e 0x197435682c10656 0x9f42dd815300ca) (w 0xfc049406580ca 0xcae0af81ba8583 0x237a197c41f03ae 0x176a1a7c0670012)) (q (w 0xd3c12d44859136 0xb042e7434f8bb6 0x15dc2ab42c18b6a 0x35c1e4452583de) (w 0xd941ba840d06b2 0x17d428785b08aef 0x17e428785b48b03 0xb6c3d285810906))) (q (q (w 0xf222c0c0bd06a6 0x10cc2188581022e 0xcb425382a90152 0x12741b28375081a) (w 0x96c12f8261076e 0x2af42ff80671156 0xe242bb860f02a6 0x45e0638065110e)) (q (w 0x237c1ba82d70791 0xe8c2ff856f0e22 0x45c1be80c70736 0x19451281210aee) (w 0xb5e29081e4822f 0xdf606b83750821 0x14941b28a2b0f4e 0x194512811705ae))))) (q (q (q (q (w 0xb5e09085bb022f 0x10c613d8a8b022d 0x2ce05880b308a9 0xcd43d9837d06b1) (w 0xb5c1d980b30862 0x5e40df4117822e 0x8ae230822a85af 0xdf6004810f11bd)) (q (w 0x154a218c2e50709 0xbe44144433865a 0x43c1c44521854e 0x72437e452585ca) (w 0xcdc3b745778ad6 0x10c621887828b03 0x1ada061c0c3149d 0xb441aa459991aa))) (q (q (w 0x176e05d80ee8b3b 0xd6a213c4270c49 0xeaa1adc02b004e 0xe5618c8075072a) (w 0x21aa2ffc319147d 0x2fc4f8461187f2 0xf6621083d88c37 0x213a30fc2b70db1)) (q (w 0x93c227462181b6 0x189618c87f68c47 0x22b21bbc41d06ed 0x1b6c2ab462d82de) (w 0x9840c3825c8c73 0x10840b18ab284bb 0xaec0b783e08c7b 0x10844ad46418842)))) (q (q (q (w 0x192605f84aa8c8b 0x23ea147c23b051d 0x193614381c304c2 0x12aa348c2270f31) (w 0x744365469b8e0a 0x10044a346b380e6 0x1ae605f869a8803 0x1ae2326c64d0515)) (q (w 0x17d434c85cb02ae 0x1b2613b89248d73 0x1b3e13b823b0e51 0x13ba368c17914ad) (w 0x27e236fc87700c6 0x36400546c38d86 0x872371c21f1236 0x1bce252815f121e))) (q (q (w 0xaa237ac0271389 0x179a37cc4170c32 0xd42061c9e70186 0xabc1a846fd8e0e) (w 0x1c16399813a8dff 0x2422383c06f11cd 0x27a433a470b82ee 0x219a386c5ef0c52)) (q (w 0x1c14473472184ee 0x1aac34e89a100e6 0x1a762fc85b50cf6 0x1232382c0730275) (w 0x1c96217842d033e 0x1a22394c1550e81 0xe9c4c14745862e 0x1cc0e886e88e9b)))))) (q (q (q (q (q (w 0xdbc1b985288eb3 0xdce28e89fa86df 0x8840e1847d0c1d 0x11f614489f9050e) (w 0xfa4215840705c5 0xc2418583150622 0x139c0ae80010562 0x12d425685310ace)) (q (w 0x13cc37881a9032e 0x1b2c26b82010e92 0x30439e8a030dd2 0x23a000c1c900fa) (w 0x1f42fc40c1828e 0x11dc1fb834482bb 0x1f418442b188f2 0xc46190808885c7))) (q (q (w 0x63c08788c70371 0xd1639988f2862b 0xa2a203c1d10b69 0x294c09d44e792be) (w 0x37a39ec0710acf 0x1aaa3b1c0050012 0x67c50b40018002 0x12f414582890402)) (q (w 0x3c3ae419f8a3a 0x4e404e804b033a 0x1c409d80870112 0x6c467400f8402) (w 0x6ac0d4809d00aa 0x1b5425e813b0272 0x15425940898402 0x6ac0d4809d0036)))) (q (q (q (w 0x1b0436684ab0272 0x224144401b80fa 0x1a92044c51d0516 0x934244419d8806) (w 0x6c0d481390816 0x15e42b884bd0daa 0x1824335819d085a 0x72c35f419d860e)) (q (w 0x12040ea869c849b 0x57c487832f1216 0x129437980bd0dea 0x1a72197c3a7076a) (w 0x75c0ea8231017a 0xed425281af08ce 0x25d2118c3a7065e 0x63c0f6800b0762))) (q (q (w 0x2c067897488cf 0x12940df821f004e 0x119c0af83a70cf6 0x63c1d3867b0462) (w 0xdac358421f865e 0x297c11a82370b9e 0x87e10f83a70cf6 0x19ec118c02312e9)) (q (w 0x119e10f832f874e 0xb5e3d9875b05ad 0xd0a244c1ed1365 0x1fe234ec1ed04aa) (w 0x7bc4d746bf80c2 0x86c0b584f08de7 0x10841f0416b843a 0x1bd6093838887c3))))) (q (q (q (q (w 0x1f8a3aec2370435 0xb7407c83050e66 0xdf23b7c385070e 0x109a1bec19300ce) (w 0xf6430742ef85de 0x1fb44b8847287b3 0x11c623882da884f 0x21323bac4170f05)) (q (w 0x6423bcc00900ce 0x3e42c7419186fa 0xdf61c288bf05ba 0x10341b382410791) (w 0x8dc0af84808b1f 0x1e1e40a846e8f0b 0x12940a8897907b5 0x1d0e252874287b7))) (q (q (w 0x4e23c6c22f1345 0x19c23c7c5ef08b6 0x22c07747918756 0x28aa045c9810256) (w 0x1154206412b8216 0xecc07680af1192 0x5cc0b1818f0016 0xfc0df81bd1006)) (q (w 0x8c0ea84a51456 0x88405e86e681db 0x22c07b80ef04c2 0x20403f800b016e) (w 0x4f401180ed00de 0x28ac1628651007e 0x1452045c5ef0256 0x66413984ad09f2)))) (q (q (q (w 0x26c289828703fa 0x1edc36580e50d82 0x88405e80270276 0x180c33980f701de) (w 0x194408982430c52 0x1bc2f78a2b058a 0x19e450786ee81db 0x5e404c86150646)) (q (w 0x1a403f80610442 0x1944072800b01ea 0x2e40458a2b058a 0x19c401f80ed016e) (w 0xb6c08f408b827a 0x31444e40998132 0x6a436084ab0272 0x19e40e4846d0d9a))) (q (q (w 0x19f404c830d0646 0x3d412081790302 0x204013802b0c2a 0x3b405c808b001a) (w 0x90c31486610c06 0x194401f813d0226 0x1bc2f78a2b058a 0xfbc20e843c8117)) (q (w 0x3b63e7858c8133 0x1c3a08fc07d0111 0x9ce328856b08f2 0x5c02781fd1105) (w 0x141c09d820b041a 0xeac42885550daa 0x9840cc812f071e 0x402097c28b050e))))))) (q (q (q (q (q (q (w 0x4dc105820d002e 0x144c36084ff0276 0x2f404b830d025e 0x3dc077822102f2) (w 0x18a433086030ce6 0x19c409e81130486 0x28ac1628651007e 0x5e04585ef0256)) (q (w 0x2c15482d10061 0x5cc047806900d6 0xfc09e80e902f2 0x1e5a074c0b70172) (w 0x23e047818500d6 0x9cc28986c10955 0x23c0ea817d0c2a 0x3d405e80e5005a))) (q (q (w 0x4f4191867901d2 0x17bc01f8a2b058a 0x5c05b80b90116 0xaa401782da805b) (w 0x1a403580f50016 0x25c048817902fa 0x5c05c80b7005a 0x5e01f813d0116)) (q (w 0x1ba2016c3490175 0x4ec360851300be 0x1a615285da80bf 0x1474145822108f1) (w 0xac15f406b8af2 0x24650e85ee8117 0x19fa04bc47f0cfd 0x19dc1f9847f0e62)))) (q (q (q (w 0x2e613b8096816f 0x21c2074c45d1249 0x18a42f780c30f8a 0xac2f441018b8a) (w 0x111c1ef82590257 0x13944a4811b0302 0x24940b181d30e86 0x28ac13b84211306)) (q (w 0x224c0f3839c8237 0x19f431485c50452 0x4be2f78a2b04ee 0x135c20586f111e5) (w 0x72c03e813b0e7a 0x10b4202824c84e7 0x72c26b874909e6 0x132429c8012858b))) (q (q (w 0x61c26081a909ea 0x3e407e883d1452 0x72c13982c50272 0x19c42ec85ad155e) (w 0x4bc073813f0286 0x198430185ef00fa 0x28ac33b84250c52 0x255c05b811b0c2a)) (q (w 0x28ac13b8795084a 0x58c0df411b92ae 0x2c31685ac825f 0x964273810d03a2) (w 0xf6c3388447062e 0x10844c1818f02c6 0x15ac03e86c684e7 0x70c27343498392))))) (q (q (q (q (w 0x2494338831704e6 0x10940c383490c1e 0x16b4360880084e7 0x23ec32681d50a26) (w 0x18042b5439d8842 0x96c07c839d0c2a 0x134183427384e6 0x102c29680c90616)) (q (w 0x1f41a4801b0956 0x6e29986c10392 0x28a421681a30419 0xaac17084030612) (w 0xf8c27183df0032 0xe5c1c987870e2e 0xc5c4a28371071e 0x183c21081630ce2))) (q (q (w 0x161c3a486ed0036 0x146428d84ff0a66 0xa1c2ec85130a2e 0x19cc139826104f2) (w 0x28ac31486610c06 0x255c33b867d077e 0x2dc08d870f0ca2 0x5543bb40198bde)) (q (w 0x4ec106806f0037 0x12e2026c6c109fe 0x19f438783e5145a 0x5f42d684790ca2) (w 0x70c0ea81d302f2 0x30c07640b78cea 0xf94037846f0bde 0x249433e874308ae)))) (q (q (q (w 0x2534110823b02e6 0x1094515894904ee 0x16b445a8a1a81db 0xa2c09c81d101f2) (w 0x11bc2c6851d0daa 0x249447d8457031e 0x6ea08dc06f084a 0x11bc0aa84570c46)) (q (w 0xa1c28b85870d22 0x1c3c1f2811b04c2 0x194425286290cfa 0x28ac05b895701da) (w 0x6ea076c0190cea 0x2494127890f020a 0x22da08dc45d0e56 0x3b40de8803031e))) (q (q (w 0x2dc4ab811b0bde 0x28ac2128019094a 0x185205bc0190766 0x3f451440ed91d6) (w 0x180c2f7870d0272 0x12b407ec6290cc2 0x12ec00b85d904da 0x89411184f50b8a)) (q (w 0x7242bb81ab0e5a 0xefc30186730ca2 0x46e30a862902ae 0x252433f83990c35) (w 0x1714061870d0386 0x5040a185ef0bb2 0x28ac08d87cb0ce2 0x3b430a8629077e)))))) (q (q (q (q (q (w 0x13dc16780328237 0x13d426483210622 0x130433881cb0356 0x6ac27a84bb01fa) (w 0x1c3405f80c902ae 0x46c2d681cb01da 0x17bc31483bf0c2a 0x1cb4516800e8067)) (q (w 0x17643e886510aee 0x17bc38680c30066 0x198430186731456 0x13d425d84c9077e) (w 0x46c2d681cb0356 0x3b430a862902ae 0xce38c870e801f 0x3b61c789450ce1))) (q (q (w 0x103207ec0b503ed 0x3e00786750032 0xc4208dc3210755 0x28a426086710022) (w 0x9342bb8055017e 0x17bc22d878f140e 0x72431486610c06 0x131c28986cd0d82)) (q (w 0x3c110856b0a32 0xeba008c5ad0c2a 0x32402a89ab0a62 0x180c36581390352) (w 0x1b3436081c90cc2 0x14643a485130a66 0x1f42b5851b0dda 0x88431485d90ce2)))) (q (q (q (w 0x5c2f78615001e 0x30c25540118022 0x144c36085ef0022 0x3c11086150ad6) (w 0x3c11e896a8023 0x3c11d80110ca2 0x12ba007c0110ca2 0x163428e828703fa)) (q (w 0x460e7844308de 0x15643a48401078d 0x4414585130a32 0x27c395867d07ca) (w 0x19ec301867303ce 0xf943c58924802f 0x9842c284250cfa 0x19441108513050e))) (q (q (w 0x1540768a3a80ab 0x1bb4289828704c2 0x19d4328850509fe 0x83202ac2210032) (w 0x19fc02a8209002e 0x88433b83b308fe 0x19d432882430c52 0x156515867b0032)) (q (w 0xecc23f80170cfd 0x82410686750cee 0x149c33e40178486 0x128451d840f08ae) (w 0x11fc33f80ed0946 0x161414382610cee 0x13fc3a486ed0a26 0x19ec00b85030a0a))))) (q (q (q (q (w 0xcc33f40178cea 0x15400b867708fe 0x28ac314867b0032 0x10b200bc3910ca2) (w 0x156190811b11ee 0x5140e9823b0521 0x21608980850f2a 0xa440a1823d12d1)) (q (w 0x5c00781d90efa 0x26941ba867c813f 0x2142ec8a210b8a 0x5c007809f0b5a) (w 0x5c33b8a2b0172 0x4e42f740178ce2 0x88411d8100810b 0x3c0f381d30522))) (q (q (w 0x115c4d3409f81f2 0x19fc00c89250cea 0x8f433e847f081a 0x95c0d782910442) (w 0x4e426a8587013e 0x28ac007842500de 0x27e2f780f90cee 0x11bc061883b0b19)) (q (w 0x74c14882210476 0x249433e845707ca 0x19d42f784250e56 0x25c00780190766) (w 0x74c0dc40978cee 0x28ac007809704aa 0x27c07c801702aa 0x1e2c4894097881a)))) (q (q (q (w 0x11fc0df85850cfe 0x224c105806f09fe 0x8ec1f285c50186 0x2694148867d0442) (w 0x18a400c867503a6 0x79c33b801702aa 0x25c12d818f04b2 0x5e2f78a2b001e)) (q (w 0x103204bc9a5111d 0x19dc51580b9002e 0x103c3e48670802f 0x98407684a3013f) (w 0x11fc33f8651050e 0x11bc2c58749002e 0x98407684a108ae 0x11fc33f8651050e))) (q (q (w 0x103400c867507ca 0x27c24e40b9802e 0x1d24237845701da 0x2e428b85190b0e) (w 0x19d41f2847f0cfe 0x166a04fc40d0032 0x15542a6851d0b0e 0x180c33983e5013e)) (q (w 0x19d4241847f0ca2 0x27e00b840d0032 0x207405cc2511379 0x40622e8a3b0fde) (w 0x147414382611249 0x1cac08080ed0aaa 0x109404f867d08ba 0x11fc33f80b70ca2)))))))) (q (q (q (q (q (q (q (w 0x5c20680190766 0xca007ca2b001e 0x19fc00780198442 0x3e00b840d08fe) (w 0x19da00bc0f90109 0x12c001400f801e 0xce52285168007 0x25a200bc0170711)) (q (w 0x784148823b13c2 0x3c33c8a2b04ee 0x52407789688097 0x20400f83a3005a) (w 0x63c00589391006 0x128407181d711f6 0x524034402d883e 0x20fc1c5406985b2))) (q (q (w 0x4344608068810b 0xb9c4b480850216 0xaa41fd843d0646 0x63c2308417092a) (w 0x24fc20f81d711f6 0x28ac206802d03ae 0x3c33c841f0096 0x1cc2016c40d10f2)) (q (w 0x3244d5406987f2 0x132042c1390276 0x1cc03b85ad1452 0x14a438b85ef010a) (w 0xeac1cb839306e2 0x1b0433086030ce6 0xaa41278582809b 0x2641fd870b0766)))) (q (q (q (w 0x19c204fc41f087a 0x18a404f830d009a 0x9e42ec841f081a 0x3c33c8a2b03ae) (w 0x146c37685130cfa 0x1944130870f050e 0x103403488590096 0x1e42026c00f0cf2)) (q (w 0xe3c24d843b061a 0xa1c28d86ed009a 0x194420680690e1e 0x75c130841f0096) (w 0xa1a026c00f0cf2 0x19f438784390066 0x13422b845d092e 0x107c016826103ae))) (q (q (w 0x1944206800f0cf2 0x4d4253402d8096 0xc8c21e403388ba 0x1d9c14585ad0386) (w 0xb4019840c809b 0x78c18c85ac8067 0x19c41d5830d087a 0xfec026851b0dda)) (q (w 0x128417f838f0552 0x12841cd8615093e 0x2de3c4867c809b 0x13605b82270099) (w 0x126c338884b0755 0x5e407940b7871e 0x17141868045087a 0x38e1fd83750756))))) (q (q (q (q (w 0x16b403a81c70025 0x3cc0bc843d0646 0x13141ba8969008a 0x19cc33880e30782) (w 0x146426385330cc2 0x144c235851b0dda 0x2f41fd82c3050e 0x114c10682a90176)) (q (w 0x286433a83b302ae 0x3c33c86290b22 0x13fc2ec8a2b081a 0x12c32882870a26) (w 0x1f437085c48027 0x216400985ef0046 0x1b0413c8615016e 0xa1c28d86ed0a26))) (q (q (w 0x3c33c804d04c2 0x12c3288a2b0c52 0x4c034867c8027 0x4e0078679081a) (w 0x88438783f913b5 0x3c33c80330026 0x4e016804b081a 0x6602580190819)) (q (w 0x18540c388eb0359 0x96c07c80908067 0x141427984bb0066 0x2aa40f382090a06) (w 0xce30a8a2b0c52 0xe0c2f7807d002d 0x97c4628556802f 0x113c22a87a3002e)))) (q (q (q (w 0x1b0427f820903ce 0x98413c82870a26 0x19d40ab80190066 0x4c252841d123e) (w 0x19e4314802d0c2a 0x1944515840d001e 0xdfc22a400f8096 0x3c4ab401384b2)) (q (w 0x5e01184a6801f 0x1cd40df87b50115 0xd8c294401992fe 0xcd40fb402d86be) (w 0x4441c34033866e 0x43c242404b870a 0x8bc240404d800a 0x5b444c884480d3))) (q (q (w 0x17e203ac18f10aa 0x15aa045c63310fa 0x18cc32d86b1044e 0x2de3c983868123) (w 0x1362071c49b0835 0x1a2076c2210522 0x672034c1d302be 0x1f418b81390e66)) (q (w 0x24c02081468223 0xe8c388806d012a 0x46e0e485a68227 0xcfc17882cb0a51) (w 0xc5c1d5842d085e 0x1ec06284b30d12 0x1bb409c813700ee 0x146428d86c10e92)))))) (q (q (q (q (q (w 0x19ac30482890a26 0x15bc48c41358d26 0x2aa20a0c009021a 0x504344804903ee) (w 0x260c30e812104ee 0x6be1d189ac8353 0x41c13c825b00ce 0x82606a80f2820f)) (q (w 0x1552139c04903ed 0x1f40e489450112 0x89405f86ca859f 0x22429d819c85b3) (w 0x1a4c335860900fa 0x89c38086dc833b 0xbfe04d84b285c3 0x9fa183c2251125))) (q (q (w 0x175c12b80f9030e 0x984361813884ff 0x7242eb827f01f2 0x2fc112820c84ff) (w 0xab615687248623 0xc5c0448579085d 0x21f2190c1c900fa 0x2ac21a4c0cd0dfa)) (q (w 0xe4630783838092 0x19ea1c9c17d08f1 0x25cc206439d92ea 0x36c069839d0906) (w 0x19ea1d7c1ef09e2 0x1a4c2fc85cf0002 0xd9c1e440018c12 0xf9610889d8878f)))) (q (q (q (w 0xe2438884990f41 0x12141d380610206 0x40e1d7810f000a 0xebc08183930629) (w 0xebc00280df0422 0xeba081c60f03da 0xe4a026c60f009a 0x12fc0dc42118422)) (q (w 0x13412882110f0a 0x35c10a81ed03de 0x183c1d7818f0206 0x8c1d380de809b) (w 0x21b421184a70207 0x6841d7800503da 0xa22026c3e5009a 0x10ac108c6590bbe))) (q (q (w 0x135c36087490a26 0x1abc0e4865e842b 0x129c4368422862b 0x12ac39989f48727) (w 0x2abc4c88686875f 0x134423814487cb 0xa4c148826f03be 0x9dc3c6822f0046)) (q (w 0x183a1c1c38304df 0xcaa1c1c3830f1a 0x93c1c884a503a6 0x2a137c26f0706) (w 0x20141e9432b88ea 0x1f436b438384de 0x40c4da81870723 0x57c1c1860f13a2))))) (q (q (q (q (w 0x2f410c8155100a 0x9be117826f0436 0x7e21c1c06909a6 0x12420fcc1710da2) (w 0x136a1c1c38304de 0x151a034c06904de 0xc6c184426f846e 0xb26164848c87a7)) (q (w 0x8720a9c06902a5 0x8cc4ff83fb809a 0xa601482c68803 0x170a163c9d70ec5) (w 0x144c143865d06d6 0x235c435441b8d82 0x128a21dc4a50552 0xe7c1c4844385f2))) (q (q (w 0x13421d445b894a 0x2a3408b8ac68877 0x244c20c8005083a 0x204c12d84651202) (w 0x21dc063845b094a 0xd3c002869c88db 0x204c22d846d0876 0x96c43b8259018e)) (q (w 0x8e42e7434f894a 0x1034211836702d6 0x10ee1a7810f009a 0x296c30780011579) (w 0x10ec1df84210352 0x1294154846b040a 0x3ca000c0c70d12 0xd1c10e80a902ea)))) (q (q (q (w 0xe7402680230472 0x24520d4c121018e 0x236c1a18941097e 0x447c8251049e) (w 0x13410f8a25094e 0x6a409081ed067a 0x1554202819e8003 0xe3c0e489450aa2)) (q (w 0x119c2c888530d56 0x11643078049157a 0x18241da83bf07e2 0x1a2415486a50d26) (w 0x8dc10c419f840a 0x1ffc20483cb02aa 0x25142a585330ab2 0x2a6415786a50d56))) (q (q (w 0x236c44641a9881a 0x129c0d4841f1552 0x6a21a3c38f0242 0x214c1c7834707ee) (w 0x67c00086890552 0x410f82308003 0x252432d4001881a 0x12dc10683110442)) (q (w 0x1d0409d81c309aa 0x6a612988fc833f 0x10343448a39078d 0x1a221a3ca25074e) (w 0xf1e206839d86ca 0xd1c3588a25074e 0x19c0fb8556868f 0x10261c383890ade))))))) (q (q (q (q (q (q (w 0x10ee204810f0325 0x3e450e445990ce 0x55c159445b8c1e 0xc240d680c90a5a) (w 0x102c255808b010a 0xe5425e86d50a66 0xeac2da85550a96 0x19ac304830d0646)) (q (w 0x129a045c07d0c66 0x2132159c347065e 0xd1c0a086110812 0xc261598121094a) (w 0x71c06a89890b69 0x55c18881ab0b9e 0x12dc27986110c66 0x2ec00584d509ae))) (q (q (w 0x3e4085810f0272 0x50420e8a990612 0x250c03e8121094a 0x2af41a3860f0566) (w 0x188454541ab93c2 0x12941a38141069e 0x10fa184c2b30242 0x1254184808b02f2)) (q (w 0x1784239847911b6 0xe8c16183f70d12 0x1a940d5838f0e22 0x250c1a3860f018e) (w 0x22c15284328117 0x22e159841d094a 0x1c4437c8a5d06f9 0x55c066869a8357)))) (q (q (q (w 0x423c86330442 0x6ac15182a507ee 0x4842528141018e 0xd1c307894300fa) (w 0x2a64045840d055e 0x1ac2045c2b3083a 0x6ae206808b073a 0x1e0a184c3c70d61)) (q (w 0x1c44443837d8eae 0x31c0d58621072b 0x45c15984a50116 0x22c34486b1083a) (w 0x173a1cec2b3094a 0x43c51b800b0c3e 0x9dc4268abd01f2 0x50422c843b04c2))) (q (q (w 0xe544a18121068e 0xacc252808b0356 0xf1e1ce8633018e 0x31437684b3061d) (w 0x6b436b84f50192 0x11c087884d030e 0x1f4349866b0c12 0x2fc0cf40478c66)) (q (w 0x2c15b86d90792 0x55c1e3838f008e 0xb0c344839d0c66 0x22c35881ab072a) (w 0x2a640a0894300fa 0x183c15984a5083a 0x11e09080c7068e 0x7242e782eb0cb5))))) (q (q (q (q (w 0x22e3a0819f0386 0x173c062c61f001d 0x32610280bf019a 0x1aac1c789f10d11) (w 0xa8c1a68853008e 0x1e2c364419f854a 0xfc435880910452 0x3141ee83c907c6)) (q (w 0x1aac09080c7076a 0x2a6415c8205008e 0x55c2c38513033e 0x22c26a86c102aa) (w 0x11c06486ab0276 0x22e03e80c70242 0x31613b894d1201 0x6c4151806d0181))) (q (q (w 0x106406281af00db 0x16d401c89370362 0x31c25382e700e6 0x183c1518005008e) (w 0x30603781210116 0x20401c810b00d9 0x9842da825904ae 0x8944fd86b303ce)) (q (w 0x11c3558abd060e 0x1b042898121000a 0x1b61e480bf0276 0x10a40e1894d1325) (w 0x23cc18b8403085a 0x1bc4253806d0d12 0x30409d84d70e92 0x31c30f83c9017e)))) (q (q (q (w 0x183c02386ab0d4a 0x3c1df81210116 0x190454c406d840a 0x8141da800f00da) (w 0xd0a036c08b0c1e 0x1c00283170faa 0x1a2406686ab071e 0x214c023806d069a)) (q (w 0xa94036834d0546 0xa8c000830880db 0x18840368633054a 0x64a000c06d0c66) (w 0x42fc406d800a 0x1c00283428003 0x1b0428988648117 0x22c07c89430fc6))) (q (q (w 0x1ac44068abd044e 0x1c44023881f0832 0x103431980c70002 0x94c49b408b8242) (w 0x202c2da84a30183 0xd0c16e80f91286 0xa9c064c5211052 0x11c35581210116)) (q (w 0x43888007000a 0x444344408b818e 0x3e455e89430392 0x2a6c2908343101a) (w 0x1402386ab0242 0x31c0008711000e 0x1c036884c8223 0x24420c880c80db)))))) (q (q (q (q (q (w 0x3e43f186c10a26 0x44440f894300da 0x484206808b0c1e 0x438880470d56) (w 0x9fa036c633018e 0x1aac0908abd03ee 0x1f40c98721008e 0x250c3078007000a)) (q (w 0xb02045c0c70242 0x14741b7828903a2 0x23cc29b853b1356 0xc5c349866b0c12) (w 0x4463ee85b48123 0x6dc0d8809100e6 0x9e42f084a70d12 0x340fb825904c2))) (q (q (w 0xbec17a82dd05d2 0x250c55e8007109a 0x1aac1c482f9101a 0x31c0008711008e) (w 0x4d2048c1210116 0x30613080c1080e 0x1aac23280f90942 0x31c0008711008e)) (q (w 0x250c153808b0c66 0x4d60488abd0242 0x24c2bc8a3d0b69 0x103c18082fd0852) (w 0x1d140dc82530946 0x5dc0be818306b6 0x3e400286ab07c6 0x1ae035842c833f)))) (q (q (q (w 0xc5c03581d10221 0x103c18082fd0d12 0x219c25181b70362 0x129c0cf80c1000a) (w 0x1c4402386ab026a 0x1b431980c70002 0x250c08580f90116 0x1ae55e81210122)) (q (w 0x119425381b11299 0x1ac3bd81f713be 0x1c440038121054e 0xdf404580c70002) (w 0x31c000871100da 0x1dc405c84a080d7 0x246c153871108ca 0x1406d816b046e))) (q (q (w 0x48403580c70002 0x11c35582a70192 0x43888007000a 0x2072036c121018e) (w 0xaa43c1832d0ee6 0x43888007008e 0x1a22000c06d018e 0x4307806b0092)) (q (w 0x1b603e827e80d7 0x1a2418b819d0bf1 0x2a6c0358abd0392 0x430780470d56) (w 0x1ae08685cc8003 0x13b40d3408b8016 0x25141b884050782 0x1a2403283bf156a))))) (q (q (q (q (w 0x144c28d86cd0dda 0x129c1a7826113f2 0x1a94349866b0d62 0x81402386ab0392) (w 0x22c08781070bc2 0x31c09080010342 0x22e0d080470726 0x15aa048c1410015)) (q (w 0x6840a040b991b2 0x306000800b0242 0x3263888525103d 0x1c4445f85250ead) (w 0x5742eb4107856a 0x240fb80010b76 0x11c355808b0392 0x48400080910242))) (q (q (w 0x9cc344408b8342 0x9dc12c80c10012 0x16ec063808b0cb6 0x2502045c1210002) (w 0x11f41108065009a 0x25142aa851d050e 0x1aac1c788db0d12 0x1962dd848504c2)) (q (w 0x87402683b71039 0x14941c48061122a 0x57c55e80650862 0x23440c7883d04be) (w 0x42dd8047018e 0x196090808b0c1e 0x1d642a283730581 0xabc4a180cd06a2)))) (q (q (q (w 0x129c54c81b70362 0x11c35583b50c8a 0x97c2c0840d0652 0x2bc3ae863304c2) (w 0x2d4045860f04b2 0xbec17a800b070e 0x16ec1c4806505ce 0xccc23281210002)) (q (w 0x16ec032800b070e 0x1272048c1210002 0x31c048881d0a42 0x2c0908581008e) (w 0xb2048c00100ca 0xc141a882df002a 0xca42a585330a7a 0x24641578317128a))) (q (q (w 0x19ac30484211532 0x11c35586a50d26 0x22c30781210b76 0x4032800b0136) (w 0x10342538689071e 0x246200acabd0122 0x4842dd8015066e 0x600080650016)) (q (w 0x400ac277012d 0x484063808b0c1e 0x11c00a4001808e 0x10341188121018e) (w 0x200ac001074e 0x88c27e4065865e 0x1ec0d189f7041e 0x1b54283887d00ee))))))))) (q (q (q (q (q (q (q (q (w 0xbc4214408b819a 0x11e443d83e3005a 0x25e2048c2210446 0x191423c8a990e0e) (w 0x25d41da853b0482 0xc5c03283650d62 0x103425280470d56 0x25e0008689074e)) (q (w 0x25c36a808b0fc5 0x129433581210486 0x5455e83a7081a 0x19410f86331286) (w 0x6c107408b8002 0x1dc03d85b509fa 0x1f8c382822300de 0x1b54283828b10fa))) (q (q (w 0x19ac09082430a3a 0x33400a8abd094a 0x250c032821f0c66 0x22c00083a7081a) (w 0x1ac42c78478802b 0x15e4217836507c6 0x1a2418b808b002a 0x1aac00083a7081a)) (q (w 0x15942974001808e 0x10bc19f839706c6 0x155429d8317128a 0x9e42ee86850af2) (w 0x199c3478121018e 0x5623580010906 0x5434283170f79 0x424180c70d46)))) (q (q (q (w 0x46200ac5790aaa 0xd3400084831472 0x11e20f843c8037 0x254200ac01b0029) (w 0x10f2032c2a508c6 0x168c353408b83ba 0x42418015012f 0x306167860e802b)) (q (w 0x27406581150005 0x20040398705010e 0x96c0c7816a8007 0x21f407c80bd0c5e) (w 0x424181390276 0xd3c3bf40878242 0x16542548ace813b 0x96404e81f70136))) (q (q (w 0x181c347824301f2 0x98400084830cce 0x1ec03b806f0242 0x18bc05e86fa813b) (w 0x21c04e87e3026e 0x98410080030b62 0xa2c144860f0442 0x147436a84cb023e)) (q (w 0x1a3c0908243002a 0x424186670c0e 0x16c40ec894c8007 0x120c03e80730c1e) (w 0x21e09080c70002 0x100425381b30c1d 0x276034804910ae 0x61c2b389a50c1d))))) (q (q (q (q (w 0x2743178867019a 0x195c13b8685010e 0x424181210006 0x222c08c4003818e) (w 0x135c37888e71532 0x4241834d10fa 0x10641748052810f 0xe3c44584a31532)) (q (w 0x1bc42a589450232 0x135426b86c10a7e 0x1a1435186670c0e 0x31c0008483069a) (w 0x88c134876c80a7 0x26c2ca84a9095a 0x3e412c81e703ee 0x1dc03d80530fc6))) (q (q (w 0x253455e81cf010e 0x181c34781210486 0xc0e186a30cce 0x120c31780cd018e) (w 0x13410c40538002 0x8e4090815f0b82 0x27426880ba813b 0x31c03282390e8e)) (q (w 0x183c1a681190242 0x2af40e885b10392 0x1a8c0e1805310ae 0xe00084830006) (w 0x1aa029c3fb0431 0x1c6c02940658012 0x276090823700d7 0x1a9c1d3802309c1)))) (q (q (q (w 0x32e0008483013a 0x27435385a30819 0x250a088c0010906 0x1a8c52883e30642) (w 0x45c2c8810702ce 0x1a9c33386070d1e 0x42418005013a 0x31c13b8abd021e)) (q (w 0x32c08886850242 0x32e30780010906 0x59410e80db09c1 0x1a9c065800b0762) (w 0x1940008483013a 0xcb445f40658242 0xdd434240cb854a 0xf241b5840c820f))) (q (q (w 0x8d408383c8822b 0x120c04e86a700ca 0x41c35340658002 0x4241809d020f) (w 0x172c06b87cc813b 0x120c032815f013a 0x462032c1110002 0x276000848301ce)) (q (w 0xb9c174836f0d09 0x3e44d588d10712 0x250c1888a3702b2 0x181c347878911b6) (w 0xa1c28984ff0cce 0x1774032862f044a 0x984000848304f2 0x260c54c8277157a)))))) (q (q (q (q (q (w 0x31c04e83a70242 0x2760008483020e 0x27430786491285 0x89414385130d82) (w 0x2af413080650c5e 0x120c063812104ee 0x2ec104409d8002 0x236c06485810016)) (q (w 0x289430c83fd0306 0x9e41d3847908ee 0x28e42e540d78482 0x39e0008483013a) (w 0xf04294831f0755 0x146c36086ed010a 0xdc41b682870a26 0xc640434085844e))) (q (q (w 0x21435380d7081a 0x181c34785b10d0a 0x9dc55e82610cce 0x31c09082790bba) (w 0x2742e580650c5e 0x11a083c0010906 0xc74016404787f2 0xc3402386a310f6)) (q (w 0x21c33386070d1e 0x1b0428982870446 0x1034066887d0dd2 0x9dc55e826101ae) (w 0x19431780c70242 0x120c342809d0b96 0x89c1f340478002 0x1a3c34280470d4e)))) (q (q (q (w 0x2af413086670c0e 0x18bc13c85dd04ee 0x424181d500ca 0x11e0838121018e) (w 0xba419e82ff0059 0x129418b876f054e 0x25e43518711103e 0xabc44483f907fa)) (q (w 0x181c34780d7081a 0x19431780c70cce 0x1ec090809d0b96 0x120c023806f00ee) (w 0x28041ff40878002 0x25e40dc841f031e 0xc5c20a40d782ee 0x107c5068394820f))) (q (q (w 0x1bb406b81070d46 0x146428d83a70e92 0xdc41b68287001e 0x21c353822706ca) (w 0x199c3478a9b1532 0x18bc13b8abd04c2 0x75404e85cb00ca 0x11c03780730b62)) (q (w 0x48406380010906 0x21c210812e810f 0x120c03985b103aa 0x1a14023806f0002) (w 0x11e4a180010906 0x1a3c4a180710109 0x183c2ee86670c0e 0x1943178685008e))))) (q (q (q (q (w 0x984000848304f2 0x4840638277157a 0x2a4004855680e3 0xd4c16d40858176) (w 0x24c0bc817d01e6 0x1c443fc83ab061a 0x102402c8779071e 0x7dc42685570f76)) (q (w 0x8c06580850282 0x1a141b2800f008e 0x89c143851b0dda 0x98413c80650c5e) (w 0x16c401f8277157a 0x172c09080c700e2 0xfe0008483013a 0x250c01f804708b5))) (q (q (w 0x89c14385130d82 0x2af4032862f04c2 0x4241812104ee 0x3544c4403f818e) (w 0x160400581490176 0x60c46d80a50192 0x11dc073861907fa 0x9dc023802308f2)) (q (w 0xfc353824104f2 0x2742e58121018e 0x240a038c0010906 0x207a042c0bb0152) (w 0xa9c1cd846313ba 0x5240784087854a 0x17a052c2411312 0xba44a1852300fa)))) (q (q (q (w 0x199c303868f0552 0xd8c307862f04c2 0x2f4342840d06be 0x6440438085014a) (w 0xfc353802300e2 0x2742e58abd008e 0x120c13b827900ca 0x17e06381210002)) (q (w 0xff423d88db10a5 0x1c4043805f0546 0x8c01f86a70482 0x120c04e85cb008e) (w 0x85a01fc0c70002 0x2c0698165046a 0x11e12c810f021a 0x1b8c02fc1150d4d))) (q (q (w 0x2c0b2875d1552 0x11c12c810f021a 0x4840008483007e 0x19406d811880cb) (w 0x434087800b008e 0xfc000848304b2 0x13402f40478242 0x4241812101b6)) (q (w 0xd3c253404d808e 0x19601f812100bf 0x19408a89bb06b1 0x424180c70d4e) (w 0x1360268047007e 0x1960b2823700a5 0x1361d88121009a 0x134005810f00bd))))))) (q (q (q (q (q (q (w 0xfc090804703da 0x1dcc2908782808f 0x128409084a3021a 0x183a026c0c7007e) (w 0xac451282210d72 0x208c023862f0c3e 0x4241832d0552 0x1dd41968465076a)) (q (w 0x128c086810f0016 0x484063803f0942 0xfc2518419009a 0xd40a3404d818e) (w 0x200201ac0950126 0x129a02fc1d10f52 0x16c404080350362 0x95c554831700be))) (q (q (w 0x13417e84170d46 0x103c18081f70d0a 0x11c01f80c70946 0x43c00580f90506) (w 0x4241810b021a 0x106201ac1211286 0x31c01a839f084a 0x3c15b82da809b)) (q (w 0x774307811f002a 0x181c34781c3086a 0xe400084830cce 0xf8c0cd840c80e3) (w 0x13542ad82db06ae 0x9c54c81390c1e 0x117c03780810056 0x1a8c19180710226)))) (q (q (q (w 0x11c3178039009a 0x43c00580f90506 0xe7c0908943021a 0x120c1bf839b0e22) (w 0xe601a80c70002 0x3e401c85ff0b61 0xd4342838f1286 0xd5a01cc0010906)) (q (w 0x2f4066800f056e 0x11c4079404d8c5e 0xd5c08c803d1202 0x89c237403d893e) (w 0xc5c35183f70d4e 0xf401082db07c6 0x127c05384570c5e 0x2144186803f0072))) (q (q (w 0x13409b84d50b0e 0x43c005871106fe 0x42c07c8047021a 0x1a141c781211286) (w 0x424180c7006a 0x70c08981488043 0x103408c801501de 0xbc15b80250056)) (q (w 0x214436a830d0042 0x127c053804d026e 0x1c441bf86850072 0x2c01a838f073e) (w 0x434085810f1286 0x120c09080c701f2 0xa0c023803f0002 0x54003891c802b))))) (q (q (q (q (w 0x86090803f008e 0x234412c89e30015 0x11c00a80210282 0x962010c121007e) (w 0x7dc090803f002a 0x96200ac0470042 0x223a010c38701fa 0x43c0c989a5144a)) (q (w 0xfc06388670042 0x120c00a8657008e 0xd5a010c1210002 0x24e4133811505a6) (w 0x109436781db087a 0xfc24a84191226 0x214418680150cae 0xe7c388837f009a))) (q (q (w 0x11c086810f0016 0xe3c090894301f2 0x120c06380210d0a 0x76455740258002) (w 0x2aa401280c503b6 0x5432b803f13be 0x1c441bf804d10a2 0x11c086810f0016)) (q (w 0x1a140908943071e 0x424180c70042 0xb9c493401581f2 0xe7c12c81f70012) (w 0xfc02380c70042 0x95400a40218242 0x48402388670042 0xc56a4015807e)))) (q (q (q (w 0x1a1401f86a3062e 0x10344a180010906 0x1a9a001c015074e 0x103400183650036) (w 0x42418685074e 0x1d410d4001802a 0x5619a80de8007 0x215411a801b8002)) (q (w 0x14000850b02ce 0x40c1c440218012 0x8dc02280f6804b 0x4a430b81270036) (w 0x113c01287a30f26 0x428580210766 0x155c0338009000a 0x1e4c1c5402184a6))) (q (q (w 0x282c3d983b304de 0x155c03380010042 0x124342402184a6 0xa1a010c60f0042) (w 0x8bc32b402f8c02 0x17d44db8221005e 0x984087810d0016 0x843ce80f90c1e)) (q (w 0x122454540218002 0x94c00089b70436 0x2c0148914805f 0x94c017810f021a) (w 0x1a9a014c0210002 0x8dc11a86e309c2 0x63c03a802f82e6 0x84014850b0f3a)))))) (q (q (q (q (q (w 0xbc00140218002 0x401084ef0dbe 0xcaa001c0211552 0x64c24440218dbe) (w 0x1ecc1d9800b02da 0x2014c0011132 0x9dc2a4402f8a8e 0x183c00089b70042)) (q (w 0x94093885e806b 0x5d400482810036 0xbc1d980350f66 0x2154014818f00ce) (w 0x86c4db802104a6 0x6e001847f0002 0x113c00d84990049 0x63c033802f0766))) (q (q (w 0xa4004802104a6 0x44db88550436 0x215410d80290de6 0x106a00dc001136e) (w 0x144c1438651046e 0x9611081370d82 0x8dc014c36b0bf5 0x9dc01285bd0bde)) (q (w 0x8bc32f402584c2 0x1ec43608513050e 0x944e7867f0ba6 0x6c110800308fe) (w 0x2a2c06d80d304c2 0x13bc3ce848901f2 0x25a2012c0bd0002 0xbe03280db01a6)))) (q (q (q (w 0x21d201ac0730b6d 0x60439c82bf0546 0x2bc06c83b31082 0x6c0c7800b023a) (w 0x4017802104a6 0xb1c2ab4039804a 0x8401282530072 0x6c11a8001005e)) (q (w 0x5619d80148073 0x1e4c2ab80670715 0x1bc00a8a0b05ae 0xa1c28986c10276) (w 0xe4117865f139e 0x9841298237046a 0x84c012802f0042 0xc23f8001017a))) (q (q (w 0x4285801b0442 0xd9432185088007 0xd6200ac46b1456 0x1c44218401b874e) (w 0x1adc1d9800b056a 0xcd41d3887f0826 0xc0f28001119a 0x8411b84c28043)) (q (w 0xf441d940258006 0x2a52017c9db0e56 0x8400184c3004a 0x411c802e8043) (w 0x96010800303ca 0x129a017c9c70045 0x84017821907aa 0x8601082350766))))) (q (q (q (q (w 0x8446680250b51 0x2122001c0030002 0xe9c2b4402184f2 0xbe22e844c804b) (w 0x18b201cc41d0775 0xee42b6403d8842 0x11618d805e807f 0x45a023c3a90121)) (q (w 0x240da404d88d6 0xd7415d83b280bf 0x2f41d38335119a 0x43f18137001e) (w 0xf42d840658006 0x6940e481d10c1e 0x1bfa038c1c3145e 0xecc34c84550652))) (q (q (w 0x104c00780cd00e2 0xa1c11082270d4e 0x1b0429f85130512 0x18bc138806509aa) (w 0x432b86a90bba 0x2c08580f90006 0x1c60f2810f021a 0xca403ac98d06a1)) (q (w 0x14fc00083b308aa 0x434005806509aa 0x33407c81e5021e 0x1c423f80858c6e) (w 0xac45340878006 0x10842dc81bf03a2 0xefc0e1816f007a 0xc543978a428123)))) (q (q (q (w 0xefc048860f0392 0x43400581c3010e 0x11fc32f81e5021e 0xb2c1f4408780e2) (w 0xbb4016868c8123 0x694048842f042a 0x1d2433783bf145e 0x12d4110846b09ae)) (q (w 0x9b413484dd0ac6 0x79408585e50512 0x144c145860d0d2e 0x24623f865f0d82) (w 0x21c04880030109 0x18dc0328413001e 0x2c001807108fe 0x3e40f2810f021a))) (q (q (w 0x7240ad40858002 0xd441b483c3007e 0x13a40f583410146 0x137c26e84fb0afa) (w 0x3c06689f71526 0xa1c0cc82690826 0x21435a82270516 0x161c25b853f0a26)) (q (w 0x1a5c03284d50d82 0x197c2f286370c1a 0x1104001807108fe 0x42c07c82430002) (w 0x43c086800b001a 0xd34286407183ca 0x225c1d940858d6a 0x246000808788aa)))))))) (q (q (q (q (w 0xd4423c83f31319 0x8f40488329012b 0x19426a853f019a 0x3e4087810d0016) (w 0x246038808503ca 0x11e41f982af0d31 0x19426a853f06a2 0x21a032c0cd01f2)) (q (w 0x43400580650652 0x24423f81e5021e 0x462032c0710002 0xd340388065047e) (w 0x11fc04b809108fe 0x143435a40658122 0x21e16e86ba80e3 0x26ac15482e90059))) (q (q (w 0x1ff443085e507fa 0xbcc34b860d0cde 0x23c092402d869a 0x29e42dc8183027a) (w 0x83c0aa84790e0a 0xa2411181c309fa 0x1104179802d0cbe 0x19bc066834d0486)) (q (w 0x1f8c43e804f00de 0x1a34110825904c2 0xcc423f80850a0e 0xc53780650002) (w 0x151404a408f83ca 0x2140668221011e 0xc537832908fe 0x197c016868c811f)))) (q (q (q (w 0x11fc042808f050e 0x98400083310fc6 0xc537806504b2 0xf4005402d83ca) (w 0x1d42047c1e50aae 0x96404780670dea 0x183a048c1e504be 0x70c0ea86e900fa)) (q (w 0x2440218834812b 0x79412f808f00ce 0x10c44b8a788087 0x29bc032808503ca) (w 0x260c31c40438006 0x10c047c0070012 0xc53780650002 0x23c000404383ca))) (q (q (w 0xac0df408f83ca 0x19144bf863d0016 0x2460f2818f0842 0x197c0e580390d5d) (w 0x244307850f0e7a 0x1d640d24039830e 0x16e40478038813b 0x98404280cd0086)) (q (w 0x29bc032825f04b2 0x16e201cc1e50006 0x7540eb865f013a 0x1f42b3404383a6) (w 0x97c0c380cd0c1e 0x7940018a6f00ca 0x47c0390386 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,242),(1,1499314),(7,14362787926),(8,1349350272047873706670621774525914872199528466),(9,8966135554847280685234),(10,14362820729),(11,15973335193),(12,596759038545238559768270209199),(13,14430126230),(16,139100771729565),(17,14966702233),(18,133605428486346),(20,136345280561177),(22,6491079251041117736600669530611718),(23,1139547611231699154),(25,118211661447347),(26,1116971880478400527),(28,623991603457070509610056212511),(30,1040428282691068039),(31,33853797224871843798024226),(33,76168857571321839725305878),(34,4169450585154323169297),(35,33617314255212231347101383981347025775751053320226),(36,106115153797167),(37,8191345276106266869906),(38,8486502173637977514081),(40,1116994973847191595),(41,1121499123901980838),(42,7464798320403150999799123879002129),(43,136351924887639),(47,8966189594743468843147),(50,9297960739101276037151),(52,14966857911),(53,136901748523191),(54,6899883986427813683231),(56,138555109851260),(58,103372455771960033906671638),(66,138555109113943),(67,1504313883556061254),(68,8782530966338704686193726175043598),(69,8892402627796626956433),(71,623991603457070508510544584735),(72,76171514154698628054474898),(74,6530800459777304682518),(75,16643866711),(76,132506654998704),(79,601711704548090967912307097775),(84,116560246309013),(85,85222285721734),(89,133605830647955),(91,9150688564528528466074),(92,34154552733074675485499430),(96,3529419075710993722792431910666271),(97,117659959230487),(112,117659959230615),(113,15906611389),(116,1139547611231813820),(118,9150431837357253328953),(128,626472924476872035559049486515),(130,1139547611231355047),(132,10537361542),(140,14362542186),(141,508942495980576799),(146,62871116281940435107168392),(149,896319140586971274),(150,16624574905800796888285198),(153,55011732994507992415272974),(160,122058341466259),(168,8523413698179507732623),(169,16644579511),(173,1324114368627269638),(189,12953509935),(196,16107651184),(197,1085473625417654417),(198,1693481561117065272),(202,130854367469743),(210,16913399920),(212,8781501462231469383835),(230,1523837),(242,2064570),(244,9150404801458388541468),(248,102258474082319),(252,9335173999871179284657),(259,193528878342224),(264,96723363809152957745594416),(277,1139544310817661106),(278,136905574113433),(290,115459056443467),(291,138551350878272),(294,11142342353119804121105),(302,842270997188419627),(306,1116994972370608186),(309,16644825240),(317,117660227412065),(318,16644522104),(319,56523849616816649693028366),(322,131956832190638),(327,869297544232149145),(331,106115221545120),(334,188030850195478),(336,14499591248083033849922),(342,500915584819723043233922330186676045217826),(354,86744597003439445391958033),(356,36271648864106049949761570),(358,1085497268072161425),(364,2398324453952106733582),(368,4464404830053416173606),(369,1504246260704862239),(375,1116998272919207993),(377,1135024764043100257),(387,2398324455051618361358),(393,136345952116766),(401,132505379938449),(402,12483739702),(403,16912678936),(416,931043344219167655751412285492),(418,1292595221972467726),(420,3210102802481504575502),(421,134702188167317),(443,138554640228528),(449,136904164516023),(456,211692274780987414),(464,1914086472320417806),(471,333304858486759446),(487,133606300901530),(489,1504264402646474766),(491,1360166255524700202),(492,1044962122311188526),(493,8523413698179507806374),(496,1040455772025512102),(498,16107307089),(512,1121502422638190758),(520,12483493912),(521,16309215367),(531,9187577559522486182098),(536,122060556353675),(539,132507124990160),(545,1139531665762771132),(553,9335147000266197999803),(582,36271648864101102147436578),(583,16912613392),(585,1504255606821888014),(596,14351864145614343323654),(597,157233317142550),(600,14942159955973048975366),(603,3449143),(606,3547439),(614,16241868896),(615,12322934004626560786446),(620,1116998272918749241),(623,1805998429646979106),(638,282270278373146871828672757766),(639,3383607),(640,121508719665298),(643,3547447),(644,136353804664890),(645,133603213631638),(647,2398346971400487747601),(648,299611715862628170939471593506),(654,3547457),(655,3219829),(661,11678343323),(665,3383631),(667,360328654200455182),(668,3514703),(670,3383639),(671,3449175),(673,1080925486374330383),(679,1089998116370202807),(680,4169450602750603173935),(681,1035949974516023496),(683,842270998531358858),(685,3449191),(686,3481959),(691,1771099123350428106766),(693,1441214007528063023),(697,864757652734271518),(698,9335146998065697865867),(701,133605831188693),(703,1089977225179488431),(707,3449209),(708,36574286156372784414244886),(712,16175128798),(713,12886425664),(715,102816284008587),(716,1094501717474181324),(718,999917328870809801),(720,136355549724784),(733,12550627462),(775,1425454),(786,436899746356125713),(798,136904701427887),(845,2066283060076048801814),(857,4169256925422543880209),(859,16309215430),(861,1504264404458881094),(862,9150233644884560453681),(863,999914578547695755),(864,3383583),(866,1117019159009239136),(869,2398328957551734079502),(870,3383599),(873,1697887849535651862),(874,3547423),(875,1734183115005848895502),(877,1094477525801844870),(882,1139547611231568050),(884,2398346971950243561486),(885,851266649557827642),(886,3514721),(888,3481935),(891,157786428899408),(894,1292580927314640918),(895,1540287703248683030),(897,1292563332980850710),(898,157232243326993),(900,2547999),(904,16980353224),(905,1117010367546662966),(906,136353804632118),(908,139104933011640),(910,1139516821147631770),(911,103366643826827),(913,842269349062525062),(915,122060220317843),(916,6161428719241707831310),(917,1139547611231699122),(922,132506654916783),(923,2941271),(925,1040432130981970062),(926,1771099123350428106769),(927,8781492448984833335435),(929,1004408831521112206),(932,3481969),(933,846779546028187787),(934,15503909039),(935,842261651407437968),(937,1135039613222322352),(938,1135039613221937328),(940,4169256927621567135761),(941,16040878255),(943,102816283836477),(944,1116998267818156087),(946,13208332681418425950255),(948,1139532765609935048),(949,34154552728568326877552662),(950,2398346976349900914710),(955,1071952929722867854),(957,1139544860908855483),(960,133605092835482),(961,122060556353740),(964,2040052),(969,136355885326525),(970,12953551008),(974,1094477526070542490),(979,16309215382),(981,1094498969164882074),(982,2398328961401300058134),(983,122059885224090),(987,2066283061724846407694),(992,918845936964616346),(993,194069171617862),(995,2066283061724846440470),(1005,122060220809351),(1009,1288077325875011610),(1010,13208413754460270772294),(1013,130857387704518),(1015,1139547611231781084),(1017,184174707966032),(1018,436899746759131150),(1020,999914579554689163),(1021,11437373169657520209951),(1023,12322934004627232448586),(1025,1071953480082636935),(1030,1139540462862344379),(1036,122060556394706),(1038,1139544862251253964),(1040,999917328870269063),(1042,1085498367919333552),(1043,1089971177395699883),(1046,1949911),(1054,1139516821147566234),(1056,76473524203656097062863002),(1064,3579082725447916797974),(1068,1139544862318362829),(1070,1121502421899804825),(1073,1094496770006950035),(1075,1089974476467519658),(1081,130307027779789),(1084,16980582643),(1085,123616834470152191827386402),(1086,1288077325875011598),(1088,1121529913046376658),(1090,1094477525197996179),(1093,16711999641),(1095,1139547061408891068),(1097,2066283061724846432270),(1099,16711999681),(1105,102266796220470),(1106,601710797078850408706309496970),(1109,139100771664029),(1111,8781487944834846146698),(1113,12953264273),(1114,1094478076094660755),(1115,1094498966815457414),(1116,127005405601962),(1117,1523808),(1119,1139532765609918618),(1124,98416425255046),(1125,8966135551548611543186),(1126,133605831139506),(1136,8781564506578871468171),(1138,9664061455),(1143,3209985700644520189966),(1144,134156727894231),(1148,131406405189836),(1149,8781496958631842013354),(1154,824256600088977543),(1155,1135043461848514738),(1156,1085464278964977830),(1158,1035945574924869696),(1162,101716571013262),(1164,122059884806282),(1166,8929070911221920907410),(1167,16175194339),(1168,1139547611231781052),(1170,139104597442748),(1172,136902151110816),(1174,1139516821147615392),(1175,8191322758107861549202),(1176,2064480),(1178,96217066512527),(1179,96218677125255),(1181,1004399485672153223),(1186,193521630584924),(1188,1139516821147680944),(1189,16980582430),(1190,1139547607875936432),(1193,1523742),(1194,136905574113473),(1200,1044936275129983006),(1202,1116992773347270710),(1204,16644751512),(1206,83571004678174),(1211,1071953480082833547),(1213,1135044011470209200),(1215,15235145895),(1217,15503966383),(1218,1121502422637977753),(1222,1135033558256771143),(1223,26296165934664916056399886),(1231,8120885278),(1234,136902151209135),(1235,13872496542763753201720),(1238,999920077112828061),(1244,118211594469526),(1247,1099011915781955759),(1248,131957301952722),(1255,2064414),(1257,131407143067786),(1258,122608969900166),(1259,133605092581515),(1261,1139547611231748280),(1263,1139516821147631786),(1264,16712081601),(1269,9150620988537844391975),(1271,133605092892873),(1272,4169401060402902851606),(1274,1504242962169978911),(1275,11437373169657520111647),(1276,1441214007528095791),(1284,122601989398551),(1289,123315045737123898500644930),(1292,1094496770007195795),(1293,788210208870621322),(1297,1071953480082833423),(1298,16175055023),(1299,792729753094307879),(1301,14362820694),(1307,2398346975798534291481),(1309,1139547611231649980),(1317,1085497268072161446),(1318,62871263855890825760325768),(1330,138555109081195),(1331,16913465464),(1332,1441218405574606903),(1335,16912924726),(1336,12885925952),(1337,138555108892759),(1340,9298023807094353002650),(1353,3209985700644520189978),(1358,13208332681419566800943),(1360,117269494144199087408644130),(1364,103366643826862),(1370,4169450602748791193647),(1375,9335115473417257050290),(1384,1860013037537542158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x23c13080cd0085 0x29bc03282590072 0xe4201cc1e50006 0x61c066860f02ae) (w 0xe435081e504be 0x23e0018a6f00ca 0xb628e86d50059 0x34016854500e9)) (q (w 0xcec047818f0016 0xe41d984550652 0x97c00086a9019a 0x7940018a6f00ca) (w 0xaac31e898c8073 0x24203ac0cd06a2 0x422a83b30086 0xb42a280748087))) (q (q (w 0x342ab80430652 0x1aa40668005000e 0x97c12c8261010a 0x7940018a6f00ca) (w 0x8c1b385d2805b 0x419d800b031e 0xbca021c68d03ca 0x10c22a83b31116)) (q (w 0x97c01c868d005a 0x29bc032834d03ca 0xb600080850006 0x1f4374825d0acd) (w 0x29bc066806503ca 0xfac3a940398006 0x1a64113841d0d4e 0x1b5c2898157050e)))) (q (q (q (w 0x61c255807d0d82 0x79412c825f04c2 0xc53780cd00ca 0x6940e1802d08fe) (w 0x11fc32b80390392 0x225c04b4039805a 0x1b5c0ab86990087 0x97c0c3807d019a)) (q (w 0x29bc03281e50072 0xe6016847f0006 0x107c113897b0d4d 0x74428981a5050e) (w 0x4ec37486c10386 0x96413080cd00e6 0x7940018a6f00ca 0x11fc32b80390c1e))) (q (q (w 0x21ec5094075805a 0x6941b189450446 0x152c1bb8685050e 0x4ec37486c10a26) (w 0x58c0ea81bf00de 0x1a3c30380cd0842 0x19412c82610cce 0x183c0f2800314de)) (q (w 0x1d42d886570072 0xeaa042c02d08fe 0x152c1438289008e 0x150429e851d0e92) (w 0x1a1415783510a8a 0x107c1868907034a 0x29e401b8803024a 0x181c0018a6f03aa))))) (q (q (q (q (w 0x96413086670d1e 0x2c04083290cae 0x63c00084550676 0xecc34c81e504be) (w 0x33403a85b1010a 0x29bc032802d08fe 0xde01c860f0006 0x241c49481430231)) (q (w 0x11e0e9847f0002 0x19615780730691 0xca403280470b61 0x41d9869908aa) (w 0x29bc016847f069a 0xdc01c860f0006 0xb423f80370086 0x23343a683b2805b))) (q (q (w 0x19c2ab40378002 0x794000878104be 0x104c0054037806e 0x79401b810f021a) (w 0x4001802d001e 0xd94329402d939e 0x18ea01cc65d006f 0x11e3338043890e)) (q (w 0x1cac22e89550765 0x22ec02b802d0002 0x19e0e9819280af 0x129c3a1812b07bd) (w 0x274c55481730302 0x18c1d980671292 0xb44ef827704b2 0xaf4070803080cf)))) (q (q (q (w 0x2524151823b02fe 0x74c0db81610832 0x129c4e98aa9083e 0x2cc1c0880d0016) (w 0xc03384550026 0x277c13b825900c6 0x15c000802d069a 0xc61b288ba8027)) (q (w 0x4018887904f9 0x21e40004031805a 0x962031c02d00af 0x19e01684a106fe) (w 0x8c0eb8019013d 0x247c1d984a712d2 0xc0c2164019903a 0x146429e874906a2))) (q (q (w 0x33414486e90a26 0x63c50d81be80eb 0x16dc3ad81631172 0x70c0e481d10c1e) (w 0x6442c86ad00ea 0xca41a6840f01c6 0x9841d9833b0c6a 0x27c416685a08033)) (q (w 0x260c307850f0b6e 0xe3c1bc87110d16 0x19c1308019093a 0xb4000844f0766) (w 0x4c32e8031069a 0x18c31a85fb019a 0x1bc3bb40198006 0xabc03283490b6e)))))) (q (q (q (q (q (w 0x1941ed869e80cb 0xca41a684a702c2 0xa1c0e78aa080cb 0x96425482610512) (w 0x1b543f180f901f6 0xd242a280770a3a 0x1ab434f82af06a2 0xca4032841f0842)) (q (w 0x33434a860b0cda 0x2c00680210bc6 0x36222833b0b2e 0x1fac20e827f0d59) (w 0xd2415582af0d3e 0x18d432e832900fa 0x64222800d0c1e 0x18c2fd86350cba))) (q (q (w 0x4c01680030002 0xec0c2400d8062 0x17440e18221079a 0xa2414384a702d2) (w 0x144c2518261146e 0x3e400587e30d82 0xe1c2188a1910e6 0xc31a85fb0062)) (q (w 0x11541d980130cba 0x1c4422884610552 0x4016800d0dca 0xa240e181a88033) (w 0x1b042e885130046 0x129407c87e3146e 0xd1409d402184c2 0x64c4bf8a228077)))) (q (q (q (w 0x16dc04a803b05ca 0xbd421b86ad0eb2 0x841c5825f05ba 0x19740188261092e) (w 0xc31a80cd0026 0x1a2c25284510bf6 0x4016800d0dca 0x16dc0ea803c80c7)) (q (w 0x434356800b008a 0x103c20b819301f2 0x128c38f825704b2 0xaa4388801900c6) (w 0x4c32e85fb0062 0xb4372845108c2 0x400684550766 0x11620c8abe8033))) (q (q (w 0x84031c7c10715 0x17ec01880450932 0x4c32e80030c6a 0x400686e508a2) (w 0x3043454045805a 0x1143c1838f1306 0x4c32e85fb0d5a 0x1b9434a860b0cda)) (q (w 0x3422a83b3005a 0x11600c82a30002 0x292c03e81c30e51 0x289424a860f104a) (w 0x2102032c2a30f06 0xae439a406786f6 0x434010800b1552 0x1940338063021e))))) (q (q (q (q (w 0x19740188045123e 0xc31a80cd0026 0xb437284510bf6 0x400684550766) (w 0x17c2006c0190546 0xd942d0865300da 0x247c307846b069a 0x3401880130eb6)) (q (w 0x10e200cc00108aa 0x8620b83ef03ae 0x1362022c5730bcd 0x4c001806586ca) (w 0xfa036c00d08d6 0x11bc14382cb03fa 0x7140e485870a26 0x23bc26a86c10296))) (q (q (w 0x1f4255869b0d96 0xf8c0084075819a 0x1b2c47783df0136 0xf403782bf0016) (w 0x16bc0b181d5037e 0x168430286810d66 0x11ac121834d06ca 0x183c2cb8021019a)) (q (w 0x1c541df844100ea 0x267c235834d006e 0xc154801900da 0x11541d984570026) (w 0xc4006845108c2 0x32008c001005a 0x6341ef4019933e 0x8c26a816f0b0e)))) (q (q (q (w 0xd3438a89690fc6 0x115c001801908d6 0x3e447c800d08a2 0x43c086800b0572) (w 0xc4151878300c6 0x4400084550766 0x5bc1fa83de8033 0xae400c82ef0046)) (q (w 0x18c087810d0016 0x44151878311f2 0x11ac01880130006 0x422a83b3001a) (w 0x6623580648023 0xd9431580750ca5 0x260c3078019133e 0xecc1df801100ce))) (q (q (w 0x4228845708aa 0xc4009802d0006 0x1d43154011801a 0xd94315401986ca) (w 0xfc2be83408043 0x7140e4858709be 0x1b2c26a814f03fe 0x84066887d11de)) (q (w 0xb0c2458019077a 0x11ac01c807d077e 0x260c3074019933e 0x1bfa00cc4410032) (w 0xd943158683019a 0xe201ec5130a7a 0x11ac4cf803d050e 0xc00080190ebe))))))) (q (q (q (q (q (q (w 0xca400680310026 0x441bc802d06fe 0x11ac009800300ca 0xb41cf82a9001a) (w 0x6600080110662 0x6641de82030a21 0x1f43658075050e 0x1b04289869b0296)) (q (w 0x56a01ec0cd0956 0x27dc1a884eb055e 0x28427f853d0962 0xa1c3b68513029e) (w 0x1ec07c825904c2 0x12ac43e87e3009e 0xee41a0403f819a 0x56c274851f0542))) (q (q (w 0x7f415482e9007a 0xd44143801d055e 0x14fc28989f70ff6 0x13543608587096e) (w 0xd84066848b007e 0xdc1b2866306d2 0xc4009802d0882 0x441988329001a)) (q (w 0x3400180210002 0xd340018714803b 0x1682010c00d08d6 0x5541c483db0d8a) (w 0x27dc23782e701f2 0x141c2c285970fc6 0x151429e860f0daa 0xd341a4835100fa)))) (q (q (q (w 0x44194846b0062 0x33400e82a30032 0xde00683650042 0x1684362807507b1) (w 0xd94235834d0ca6 0xf615782ab07c6 0x183c1f0803f1219 0x16340aa86d50956)) (q (w 0xaac01e846f0b12 0x115c22280370532 0xd340168001103a 0xca400680310026) (w 0x7415180190022 0x183a00cc021019a 0xf7c0aa869b0e6a 0xabc341841d07da))) (q (q (w 0xfa01bc0cd0556 0x198c1a885450daa 0x4c00c8653006e 0x7400883290062) (w 0x341b28021019a 0xc032800d133e 0x36006846b0026 0x22fc3b482e50155)) (q (w 0xd641d982b50b32 0xcd446684130d6e 0x3c016822b074e 0xe0008003001a) (w 0x23e2008c4310015 0x4e19a80250886 0x7e200cc0691449 0x153a00ec1530466))))) (q (q (q (q (w 0x54c11983f313b6 0x8cc38c857e8043 0x84142402582a6 0x1332010c1530802) (w 0x183c0108049020a 0x54c11989490706 0x54c1198949004a 0x14a00ec01d0043)) (q (w 0x8cc010801d02e2 0x8cc03581e502a6 0x64307401d82a6 0x115200cc01d02f6) (w 0x20a00ec33903e6 0x17ea010c0070012 0x89c3564025808a 0x3d2016c6310cb2))) (q (q (w 0x1c142d740318292 0xf6113876c806f 0x18da01fc91501e5 0x21e40f240459146) (w 0x104c51540498002 0x79c001405386ca 0x18ac54985f080c7 0x1cc1d084d680cb)) (q (w 0x2082033c7050632 0x2034c3a7066a 0x1ae39f8003114a 0x154a036c5430b65) (w 0xe3c3fa40758b3a 0x1de1c6838705ba 0xb742a582070709 0x3e409c85370d82)))) (q (q (q (w 0x2334000407780ee 0x15c42a5805480f7 0x23ec12a800280ab 0x224c4b2408584ee) (w 0x3c0f38133047a 0x9dc1488221105a 0x79c09980290032 0x88403780850e3a)) (q (w 0x9dc148823d001e 0x5cc0df882d0032 0x25a2014c2770522 0xa44492845d0476) (w 0x1dea042c41f04ee 0xa2047c37f0892 0xa4404280298476 0x2472042c1d304ee))) (q (q (w 0x2340a280210216 0x6040b9843d037e 0x253411d888f083e 0x640e98291052a) (w 0x3a2010c08504ee 0x962042c9e104ee 0x77c13b87950e9e 0x2144338827129a)) (q (w 0x21601082770032 0x25a2046c07d0f6d 0x5c44a44085810a 0x5a048c0850476) (w 0x108a00bc0850042 0x270424f844707ba 0x5f400b80910046 0x644338257011e)))))) (q (q (q (q (q (w 0x9dc11d89490042 0x1bc41714017810a 0x23e1f2813909ae 0x239404789610be1) (w 0x183c00780170556 0x50c0be80f90032 0x252401082770526 0x8429580850476)) (q (w 0x21411d894903c2 0x9343668054802f 0x3344728566811f 0x1b341eb40918b4a) (w 0x167c2fb85f100aa 0x24202ac83d030e 0x61c3078019011e 0x1b44c7408f907a))) (q (q (w 0x183c00c808f0c62 0x1cf2036c83d030e 0x1b431585af019a 0x70c307801900aa) (w 0x5c0f0883d030e 0x8ec4a482930286 0x3c13b8021010a 0xa6c4fa40178032)) (q (w 0x15637880218532 0xca41d684550001 0x21603984ce80db 0x23e06687810cf9) (w 0x16dc32e86ad0eb2 0x1fc03081d303ae 0x96c13081c10376 0x2463ce86350bf6)))) (q (q (q (w 0x23c04ac7030e09 0x18d42fd825f03ce 0x16dc0de806102aa 0x2443ce81710e7e) (w 0x23c401980b6811f 0xfa048c75b094a 0x16dc2e8807f0082 0x1974345875906ce)) (q (w 0x22ac41e85750152 0x39406687ab14ca 0x97c44280910cfa 0x96c130879d0c6a) (w 0x1a9c3ad84a5000a 0x17ec047841f0d5a 0x20435e86ac807f 0x1fe0e181b91212))) (q (q (w 0x334047c7a70cf9 0x1fc03780270dd2 0x1e7431a81610372 0x23a03fc25b04c2) (w 0xd409d887d017a 0xa2428989370d82 0x17ec130807f0386 0x19743ce825b0c6a)) (q (w 0xd413b8a66806b 0x97c01f86db04b6 0x5c53340358002 0x1fe36d8000807f) (w 0x1e00480070006 0x1a419a86bf0105 0xfc034c3a70002 0x1a201fc007126a))))) (q (q (q (q (w 0x912034c007126a 0x54424983ab0896 0x1a7c0aa86f10a96 0x19c04a84d70d82) (w 0x7bc31a80cd10fa 0x19f4037800303ce 0x3ba041c68b0632 0x9ac013801f0696)) (q (w 0xdec00581490942 0x299c02e810b04a2 0x16dc2fd80830006 0x21415683d2803f) (w 0x1ab418d81d10eb2 0x88c3a486f1144a 0x33443e88ef09ae 0xc0f381ef0c6a))) (q (q (w 0x19f4000801f0c16 0x16dc01f865d00d2 0x17ec0378007126a 0x9e0ea806a803f) (w 0xc416e81230715 0x24ec01d80f301ea 0x2c0378081134a 0x25dc0df824f04aa)) (q (w 0xd9c19380230376 0x5f41fc8177034a 0x12400184a50306 0xc64e780cd1262) (w 0x263401fc47f0d31 0xc423c405d855e 0x11241b383270482 0x29bc49881f30f12)))) (q (q (q (w 0x1240f7800f10f2 0x2172018c3a70006 0x52c096406983b2 0x1c12035c14d029e) (w 0x17ea040c3190dee 0xcd4000408392da 0x23e2238000810b 0x2048c45d0001)) (q (w 0x112400040978662 0x2760f780008137 0x204fc1f30001 0x1eac00040a18f02) (w 0x2963f780008147 0x2053c57b0001 0x114c00040a98d6e 0x2be43180008157))) (q (q (w 0x2059c8cb0001 0x22d400040b7916e 0x30620980008177 0x2062c8f10001) (w 0x275c00040c79242 0x32e1e780008193 0x2069c9ef0001 0x28ec00040d78f4e)) (q (w 0x37e38c800081b3 0x202fc05f0001 0xbc00040e18b32 0x38e0808000805f) (w 0x2009c0130001 0x110400040e58a16 0x3a6440800081cf 0x2029c0530001)))))))) (q (q (q (q (q (q (q (w 0x26fc000401d803a 0x6018800081df 0xc605d872304b5 0x10aa05dc0851231) (w 0xd52078c42d0592 0x2b406b40f3874e 0x24a056c0b300f6 0xc6431885a503c6)) (q (w 0x1f0c1d54093862e 0x18402d862b0126 0x2a400582ab05aa 0xe3c16e80d30182) (w 0xe1c05087af0552 0x27c04283a70146 0x3841d980ad00f6 0x16e04283a70f5e))) (q (q (w 0x24e08780c1016d 0x29c02d409f815a 0x24c1c3405b813e 0x2141d380ad00b6) (w 0x2141d3881880b7 0xad43888a6e8127 0x24c054805b0766 0x24e1c7894480b7)) (q (w 0x24c204fc1f50005 0xa5c45d8179125a 0x24c44a488ba8143 0x107c0ca40a383b6) (w 0xa43aa40b38146 0x107c0ed80a30166 0xa3401489308147 0x252449840298142)))) (q (q (q (w 0xa645d81d30052 0x9d43a5810b0175 0x28445d84a5028a 0x3ac1ac40b38052) (w 0x21413b81d30522 0x2cc45d84a51262 0x269a059c0290142 0x115c076868b0da6)) (q (w 0x31413b802f03ce 0x2fc4988003010a 0x2cc0a181d90b8e 0x108445d86830eb6) (w 0x28405186870052 0xa600c862b0be2 0x22ec01480171261 0x1984066829c8053))) (q (q (w 0x5c23f866e805f 0x2860238591074e 0x6fc01582d113a9 0x75c0b187350132) (w 0x17b2015c983083a 0x30c046409993ea 0x401185ed05de 0xc0f38591074e)) (q (w 0x284102802b0c1e 0x22c2d5402b8cce 0xf14039830d07c6 0x1bc42ae830b060a) (w 0xa64066829d0a82 0x1994330829f0536 0x262045c5ed0056 0xf2c2af85390536))))) (q (q (q (q (w 0xa6414f861302ae 0x22a015c02b0cca 0xae015841f105a 0x22e14f82990ec9) (w 0x72414580550a31 0x17b402ac02b0cd2 0x82046c66d044e 0xc5c33140218a66)) (q (w 0x88423c83e3085e 0xac33481c900aa 0x17b430980210ae2 0x184c327808d0c9e) (w 0xa6c14c80988043 0x23635d866280ab 0x11fc33340998a72 0xe6c1cf80e08143))) (q (q (w 0x156c04586650026 0x5c13b80550a6a 0xeba009c0a10cde 0xa6401185ed0186) (w 0x129a02ac6130536 0x184c01080550026 0x4c4164055840a 0x11c309802100aa)) (q (w 0x1cdc01785ec8027 0x232010c66d0fca 0x2642af40478de2 0xa64024866d0fca) (w 0x19a4332829f0536 0x24433740558056 0x199c1d9847f018a 0x14d42ad87e50cda)))) (q (q (q (w 0xa6c14c86630d76 0xac3348665053e 0x1aec18b87f28117 0xa6c14c838f0cc6) (w 0xc00080e2811b 0x11fc337808d0042 0x19a414f82990cce 0x15404586650056)) (q (w 0xbc02385408043 0x19a414d82990bda 0x84210882d0056 0x27400140138026) (w 0x199c00986270086 0x861d287828027 0xae25b80630415 0x12413e83a70029))) (q (q (w 0xbe0a18068802b 0x10e06883a70e4d 0x11e001809d0311 0x2ea02ac0b10005) (w 0x2448c4069874e 0x1c0c4400980aa 0x2605a800880ab 0x222045c01309f9)) (q (w 0x11e43c940138026 0x75402f891501de 0xaac1d7860f0062 0x17dc31285b301e6) (w 0x32416e8061071e 0xe341c380cb017a 0x3042dd80d70016 0x15404283a70d0e)))))) (q (q (q (q (q (w 0x33437e87e280ab 0x18611d818a80bf 0x2261d3800100e1 0x2b2046c085070d) (w 0x124038401d803a 0x17f4066806680e3 0x39403840998cfe 0x19fc2fe8067017a)) (q (w 0x3da038c0990c6e 0xc5c03b40998482 0x1232051c07d0143 0xa2414582010596) (w 0x1c4402540b18a26 0x2a406b82b501a2 0x27a025c3a7010a 0x1842d840b3815e))) (q (q (w 0x183c03e80770632 0xe9c2fa8a25010a 0xe9c04280a280c3 0x18435185f50147) (w 0x16c40208a4c816b 0x1bc039855300ea 0x74c042831700ee 0xe9c2fa80b50c1e)) (q (w 0x27a020c0610d46 0x18600c80d701a2 0x1fe421081d311c1 0x354464860f0e46) (w 0xc06b80a3000e 0x1842c886a30bea 0x1060428041074e 0xa3a017c02f0c1d)))) (q (q (q (w 0x4c402c819303a6 0x4fc13a810b04b6 0x122c1cc85dd03ca 0x15c3534059871e) (w 0x19dc02c86a906ca 0x22cc2d840598082 0x10433b80cd0102 0x1642fa80190c5e)) (q (w 0x464019892e8083 0x1c00080030032 0x1a9a02cc0410092 0x1042e5805906ea) (w 0xe9c000896880b3 0x83c0f3806c80c3 0xa22036c157153a 0x5c208407384c6))) (q (q (w 0x25c0744075864e 0x5340a581ac812f 0x1a7c03385b6813f 0x2c06780e480cf) (w 0x8c04e8597120a 0x93c0e040a380c2 0x2541c781550942 0x2060f384a50102)) (q (w 0xf6a013c4a5004d 0x2540408155011e 0x7c53380270b6e 0x184011871506ca) (w 0x79c05183a7001e 0x1c5200fc0150006 0x28c007801f019a 0x3c1898015074e))))) (q (q (q (q (w 0x7e00a80a3074e 0xac26a8027006d 0x17c431584d91412 0x184011801f006f) (w 0x7e00080150146 0xe9c00a80a30e25 0x3341b280668103 0x20401383a7001e)) (q (w 0x28c00f80610046 0xe9c0078313002a 0x8c01b80150146 0x400a80a300c2) (w 0xa423f80408003 0x5c04480610046 0x61d38001002a 0x5618b80b1085d))) (q (q (w 0x5200fc0011449 0x9243f140158ae2 0xac28b84d514d2 0x144c03980148047) (w 0x29a40158516802b 0x8e1138022804f 0x1f40e48ad10029 0x192c34586ad00a2)) (q (w 0x164200ac60f0c16 0x260c00a40298002 0x5600083bf0052 0x5b439d80c9115d) (w 0x1bc0f8860f0842 0x1424000808500ee 0x18fc0148647062e 0x1060008982806f)))) (q (q (q (w 0x2141d180af0021 0x46c02340518002 0xa401b80410c1e 0x106020860e806f) (w 0x28aa011c0cd0045 0x144025404781ae 0x5413d805304ca 0x1f1c12480268097)) (q (w 0xc06b81e7017a 0xc92013c05b044e 0x12c0138a2b0046 0x22ec0f28037002a) (w 0x289c30740158b26 0x9e03885b88047 0x13200fc01f0c1d 0x2b201bc00101b6))) (q (q (w 0x35c31f80370766 0x54325863f04f6 0x4029804c806f 0x12e00a827d1176) (w 0x1db405e80cd008d 0x1360f485d5008f 0x11a028c3a30165 0x14435a8045044e)) (q (w 0x92c124804b009a 0xde000803701fe 0x282008c0010021 0x2a4c51540458002) (w 0xc9405681e7044e 0x12c1d9827d0006 0x164c0e68015006e 0x12f404f8012802b))))))) (q (q (q (q (q (q (w 0x21404884268027 0x16434240378002 0x8340fd808a808f 0x13c0ab8079041e) (w 0xc00481f48097 0x4ea004c0010032 0x1b5428381370096 0x136000838c8097)) (q (w 0x1eba027c0010709 0x405540518002 0x16600087f880a7 0x2462030c001125d) (w 0x421840678002 0x1ce00089ac80e3 0x1f6a03bc0010281 0x401040798002))) (q (q (w 0x6000808c8043 0x1da040c18f0c1d 0xd430740778342 0xc6018860e806b) (w 0x132044c329009d 0x24c052404d8652 0x2ad428d840f0dda 0x103c2a8408b93f2)) (q (w 0x98406c80c7071e 0x544a9408b8116 0x1a82004c0490012 0x90c0044015804e) (w 0x12603f8008804f 0x2203fc10f0011 0x96c004408d84aa 0x24e04e8008811f)))) (q (q (q (w 0x22040c0810011 0x9c3754095849e 0x14e0298008813b 0x2202cc0590011) (w 0x2614004409f907a 0x1ce03980088143 0x2203bc0770011 0x1c0044017802e)) (q (w 0xd601a8008800f 0x22018c0310011 0x9c025400980aa 0xb741c78072804f) (w 0x1ec04680688097 0x19c04d892480ab 0x204001808d012a 0x256539893080e7))) (q (q (w 0x20402a800f00e6 0x26c3c440558766 0x154001808d00ce 0x1e400540558102) (w 0x122033c085003a 0x126401840738182 0x1cc002807f00e2 0xc1d98085018a)) (q (w 0x17c16e80888063 0xe3c34f82af0ffe 0x1bc42a5894506ca 0x2a4c26b86c1005a) (w 0xd9401a40798fc6 0x1c54189807901f2 0xd6007800303ce 0x19413080f9011d))))) (q (q (q (q (w 0x194c26c80cd007a 0xd431585f10d16 0xd6007800303ce 0xd2011c06f0045) (w 0x154018801700ae 0x11a405380708063 0xd6062808500ce 0x49c05482d50131)) (q (w 0x37428080210552 0x35c0008051000a 0x6042808f00d2 0x25c000807f00e5) (w 0xecc00e807b006a 0x3a002c03100aa 0x8c107401d812a 0x141c36a80cd10fa))) (q (q (w 0xa24538809c8043 0x8e13081c30502 0x11c017847f0029 0x8c010402f9262) (w 0x132010c1e70a3a 0x151435d835105ba 0x33404780210a76 0x1bc4043804e8043)) (q (w 0x214426b8329071e 0x8407c87e300be 0x3341b38327005e 0x273c001805d062e) (w 0x7453781a51262 0x1540188005001e 0x860498002800b 0x1a32002c01f000a)))) (q (q (q (w 0x1040024015802a 0x7e05e87b6800b 0x1d24289842f0421 0xd42011c4d70d82) (w 0x16fa017c2af00da 0x1edc018c62b06ce 0x16f41b385f0807b 0x194c1b385c28083)) (q (w 0x7240158630809b 0x1f425586cb09aa 0xbc2e4402b800a 0x14fc25b8005044a) (w 0x12ac26a80310ab6 0xcc0304031800a 0x3a027c003000e 0x18aa026c04f009a))) (q (q (w 0x72404585c705b2 0x1403e80370012 0x79c00f805a80a3 0xbbc00fc00301ae) (w 0x146002807d00a2 0x18c202ac0630ed5 0x88401487fb0ad6 0x25a4007800501be)) (q (w 0x1b040f384b70a26 0x14255800d09aa 0x13402880c3001e 0xc9c112801e80a3) (w 0x134002807d14de 0x79c183401f80a2 0x1f4537800d064e 0x14400f800f000a)))))) (q (q (q (q (q (w 0x79c01e401f809a 0x1403e8031001a 0x7c02780c3001e 0xdc041400d809a) (w 0x17c44e780550bee 0x6a00fc0050b7a 0x7c05e80030066 0x7e006804d0bce)) (q (w 0x3400f8041001d 0x1f4022400d8042 0x1dc0428060803f 0x5c018c0050032) (w 0xbc0024033801a 0xde1b38930805f 0x1d2018c0310019 0x64018800f006e))) (q (q (w 0x1a82006c033001a 0x65c2464031807e 0x12ac384802e8067 0x33401385610a8a) (w 0x27aa013c0e7000a 0x244116402f844e 0x15c1234037801a 0x35c007403d8cae)) (q (w 0x1201fc0bd019a 0x214004801f803e 0x8c11180328013 0x1ac47786e90ace) (w 0xd8c03e83170956 0x72400181e7019a 0x15e40784023834a 0x4c1118197080a)))) (q (q (q (w 0x33447786e90ace 0x11ac01140138392 0x3c01b8005077e 0xa401b89310012) (w 0x27c4025803a8047 0xdc00281a500fa 0x8c01f80371262 0xbdc1d240238052)) (q (w 0x1ec024801100b2 0x3406080850086 0x3240004033812e 0x1ec01981090092) (w 0x25c00680c10086 0x9c01840018766 0x8c02b8001001e 0x15c5374001807a))) (q (q (w 0x252c4e740018002 0x21400f40018002 0x8e1b2800e803f 0x194c32c865d003e) (w 0x182c03e8012803f 0x1eb43b082270d2a 0x33400181e70392 0x4c016802a8027)) (q (w 0x3c0668005077e 0xfc3d640098012 0x2434384d90392 0x7c002800303ce) (w 0x16c01140098002 0x4e00086350c56 0x7243d640098012 0x260148008803f))))) (q (q (q (q (w 0xfc013c7030955 0x19540ab81e7000a 0xbc3db402b800a 0x10fa013c07d004e) (w 0x9c002402d892a 0xfc1d9807b03ce 0x41d9807b0056 0x79c013402b8012)) (q (w 0xe406680050006 0x4004802b001e 0xd400e40098026 0x17dc05e801e801f) (w 0x179c002802901ae 0xb2009c1e70046 0x3542c4801107c6 0x31400d8457017a))) (q (q (w 0xc8c011800d010a 0x71c2fb859f00a6 0x55c17080b90386 0x79c00983b30be6) (w 0x179c0028003000e 0x273c2fd80250bd6 0x8400080090be2 0x1fc064809e8003)) (q (w 0x26e2001c001002e 0xc00580d50576 0x340028077010a 0x122003c001002e) (w 0xc03d801b01aa 0x400b800d010a 0x2001c0070766 0x12aa003c00d1166)))) (q (q (w 0x29bc247803f058a 0x6400289cf034a 0xf9402380030002 0x160008029000e) (w 0x284019847f0029 0xecc0038003001a 0x3c0008047000a 0x6400180050766)) (w 0x2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h31 h39 h44 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1299 18),(R u61 Z2705 61),Z3985⟩,⟨Z332,(R (R Z1552 u86 86) u90 90),(R u63 (R u61 Z3128 61) 63),(R Z4133 u112 112)⟩,⟨(R Z643 u45 45),(R u98 Z1950 98),Z3575,(R Z643 u45 45)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u109 Z2315 109),Z3849,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z116 65),Z1394,(R u127 Z2850 127),Z4033⟩,⟨(R u1 Z423 1),(R u34 (R Z1729 u2 2) 34),(R (R Z3226 u125 125) u128 128),Z4157⟩,⟨Z702,Z2031,Z3632,Z702⟩,⟨Z1129,(R u109 Z2364 109),Z3898,Z1129⟩⟩,⟨⟨Z185,(R u84 Z1440 84),Z2912,Z4057⟩,⟨Z519,(R (R Z1795 u97 97) u103 103),Z3351,Z519⟩,⟨Z817,(R u44 (R u34 Z2131 34) 44),Z3721,Z817⟩,⟨(R Z1181 u95 95),Z2597,Z3924,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z2997,Z4081⟩,⟨(R Z561 u79 79),(R u39 Z1868 39),Z3493,(R Z561 u79 79)⟩,⟨(R u84 Z949 84),(R u44 Z2226 44),Z3792,(R u84 Z949 84)⟩,⟨(R u84 Z1226 84),(R Z2646 u123 123),Z3958,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),(R u61 Z2717 61),Z4011⟩,⟨(R Z378 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 (R Z3149 u45 45) 61),(R Z4138 u112 112)⟩,⟨(R u109 Z653 109),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3581,(R u109 Z653 109)⟩,⟨Z1027,(R (R u109 Z2326 109) u125 125),Z3861,Z1027⟩⟩,⟨⟨(R u65 Z126 65),Z1404,(R (R Z2880 u55 55) u64 64),Z4039⟩,⟨(R u65 Z440 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3317,(R Z4161 u117 117)⟩,⟨Z716,Z2064,Z3641,Z716⟩,⟨(R (R Z1153 u31 31) u55 55),(R u44 Z2446 44),Z3903,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z195 1),(R u61 Z1457 61),Z2948,Z4062⟩,⟨Z529,(R u34 Z1811 34),Z3397,Z529⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2161 98),Z3756,(R (R Z827 u79 79) u112 112)⟩,⟨Z1191,(R (R Z2619 u55 55) u59 59),Z3934,Z1191⟩⟩,⟨⟨Z275,Z1512,(R (R Z3017 u90 90) u114 114),Z4095⟩,⟨Z594,Z1905,Z3500,Z594⟩,⟨(R u84 Z953 84),(R u44 Z2231 44),Z3803,(R u84 Z953 84)⟩,⟨Z1251,(R Z2671 u20 20),(R Z3965 u79 79),Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1370,Z2755,Z4019⟩,⟨Z401,(R (R Z1654 u95 95) u128 128),(R u61 Z3187 61),Z4145⟩,⟨(R Z665 u79 79),(R u39 Z2014 39),Z3613,(R Z665 u79 79)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z2341,Z3868,(R (R (R Z1071 u81 81) u86 86) u117 117)⟩⟩,⟨⟨Z139,Z1426,Z2886,Z4046⟩,⟨(R u65 Z449 65),(R u39 Z1764 39),Z3325,Z4165⟩,⟨Z721,(R u109 Z2096 109),Z3670,Z721⟩,⟨Z1159,Z2513,(R Z3913 u117 117),Z1159⟩⟩,⟨⟨(R u1 Z206 1),Z1479,(R (R Z2961 u123 123) u125 125),Z4068⟩,⟨Z542,(R u98 Z1826 98),Z3460,Z542⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2196 u47 47) u59 59),Z3762,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1202,Z2624,Z3938,Z1202⟩⟩,⟨⟨Z308,Z1516,Z3112,(R Z4115 u112 112)⟩,⟨(R Z614 u108 108),(R u34 Z1922 34),Z3539,(R Z614 u108 108)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u44 Z2240 44),Z3826,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1277,Z2681,(R (R Z3972 u79 79) u112 112),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1389 u95 95) u123 123),(R (R (R Z2802 u86 86) u114 114) u117 117),(R Z4029 u117 117)⟩,⟨Z405,(R u34 (R u1 Z1663 1) 34),Z3222,(R Z4153 u117 117)⟩,⟨Z691,(R u39 Z2020 39),Z3617,Z691⟩,⟨(R u18 Z1087 18),Z2345,Z3881,(R u18 Z1087 18)⟩⟩,⟨⟨Z174,Z1430,(R Z2907 u128 128),Z4050⟩,⟨Z498,Z1782,Z3335,Z498⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2106,Z3686,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2557 18) 34),Z3917,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1496 u95 95) u125 125),Z2989,Z4075⟩,⟨Z554,(R u98 Z1838 98),Z3465,Z554⟩,⟨Z937,(R (R Z2219 u108 108) u123 123),Z3784,Z937⟩,⟨Z1216,(R Z2641 u123 123),Z3950,Z1216⟩⟩,⟨⟨Z317,Z1536,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4120⟩,⟨Z618,(R u98 Z1937 98),Z3553,Z618⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u109 Z2303 109),Z3832,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u84 Z2691 84),(R Z3978 u79 79),(R (R Z1286 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1306 18),(R u61 Z2708 61),Z3995⟩,⟨(R (R Z348 u79 79) u103 103),Z1606,(R u63 (R u61 Z3135 61) 63),(R Z4135 u112 112)⟩,⟨Z650,(R u39 Z1965 39),Z3577,Z650⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u109 Z2320 109),Z3854,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z117 65),Z1395,(R (R Z2855 u103 103) u117 117),Z4034⟩,⟨(R u1 Z426 1),(R u98 Z1735 98),(R (R Z3227 u125 125) u128 128),(R Z4158 u117 117)⟩,⟨Z710,Z2053,Z3633,Z710⟩,⟨Z1135,(R u109 Z2365 109),Z3900,Z1135⟩⟩,⟨⟨(R u84 Z186 84),Z1447,(R u61 Z2919 61),Z4059⟩,⟨Z522,Z1799,Z3355,Z522⟩,⟨Z820,(R u98 Z2148 98),Z3722,Z820⟩,⟨Z1182,Z2604,Z3925,Z1182⟩⟩,⟨⟨(R u65 Z237 65),Z1502,Z3003,(R Z4085 u112 112)⟩,⟨(R Z563 u79 79),(R Z1877 u45 45),Z3495,(R Z563 u79 79)⟩,⟨(R u84 Z950 84),(R u44 Z2228 44),Z3794,(R u84 Z950 84)⟩,⟨(R u84 Z1227 84),Z2647,Z3959,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1364 u31 31) u59 59),(R u61 Z2720 61),Z4013⟩,⟨Z380,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3177,(R Z4139 u112 112)⟩,⟨(R u109 Z654 109),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3582,(R u109 Z654 109)⟩,⟨Z1038,(R (R u109 Z2327 109) u125 125),Z3862,Z1038⟩⟩,⟨⟨(R u65 Z127 65),Z1413,(R (R Z2881 u55 55) u64 64),(R Z4041 u112 112)⟩,⟨(R u65 Z443 65),Z1746,Z3318,Z4162⟩,⟨Z718,Z2080,Z3642,Z718⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3904,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z199 1),(R u61 Z1466 61),Z2958,Z4063⟩,⟨Z530,(R u44 (R u34 Z1813 34) 44),Z3399,Z530⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2163 98),Z3758,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,(R (R Z2620 u55 55) u59 59),(R Z3935 u117 117),Z1192⟩⟩,⟨⟨Z288,Z1513,Z3071,Z4097⟩,⟨Z597,(R u34 Z1910 34),Z3505,Z597⟩,⟨Z960,(R u44 Z2233 44),Z3813,Z960⟩,⟨Z1260,Z2678,(R Z3966 u79 79),Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1375,Z2776,Z4020⟩,⟨Z402,(R (R Z1655 u95 95) u128 128),(R Z3203 u64 64),Z4147⟩,⟨Z671,(R u39 Z2016 39),Z3614,Z671⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z2342,Z3872,(R (R (R Z1072 u81 81) u86 86) u117 117)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1427,Z2888,Z4047⟩,⟨(R u65 Z450 65),Z1770,Z3327,Z4166⟩,⟨Z722,(R u109 Z2097 109),Z3680,Z722⟩,⟨Z1162,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3914,Z1162⟩⟩,⟨⟨(R u1 Z207 1),Z1481,(R Z2963 u125 125),(R Z4070 u112 112)⟩,⟨Z546,(R u98 Z1828 98),Z3462,Z546⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2211,Z3763,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1213 84),Z2626,Z3939,(R u84 Z1213 84)⟩⟩,⟨⟨(R u39 Z309 39),Z1525,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4116⟩,⟨(R Z615 u108 108),(R u34 Z1923 34),Z3540,(R Z615 u108 108)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u44 Z2241 44),Z3829,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1280,(R u84 Z2682 84),(R Z3975 u79 79),Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1390 u95 95) u123 123),(R (R (R Z2804 u86 86) u114 114) u117 117),Z4030⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),Z3223,Z4154⟩,⟨(R Z695 u16 16),(R u39 Z2021 39),Z3618,(R Z695 u16 16)⟩,⟨(R u18 Z1089 18),(R u109 Z2361 109),Z3895,(R u18 Z1089 18)⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1437 84),(R Z2909 u128 128),Z4051⟩,⟨(R (R Z510 u66 66) u90 90),Z1792,Z3337,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u109 Z2109 109),Z3688,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),(R u34 (R u18 Z2560 18) 34),Z3918,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1497 u95 95) u125 125),Z2990,Z4076⟩,⟨Z558,(R Z1850 u108 108),Z3467,Z558⟩,⟨(R Z940 u20 20),(R (R Z2221 u108 108) u123 123),Z3787,(R Z940 u20 20)⟩,⟨Z1217,(R Z2642 u123 123),(R Z3952 u112 112),Z1217⟩⟩,⟨⟨(R u39 Z318 39),Z1542,(R (R Z3123 u108 108) u128 128),Z4121⟩,⟨Z619,(R u98 Z1938 98),Z3559,Z619⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u109 Z2306 109),Z3843,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u18 Z1290 18),(R u84 Z2692 84),(R Z3979 u79 79),(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R u61 Z2709 61),(R Z3999 u112 112)⟩,⟨Z353,Z1617,(R u63 (R u61 Z3137 61) 63),(R (R Z4136 u112 112) u117 117)⟩,⟨(R u109 Z651 109),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3578,(R u109 Z651 109)⟩,⟨(R u84 Z1021 84),(R (R u109 Z2323 109) u125 125),Z3858,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1400,Z2859,Z4035⟩,⟨(R u65 Z434 65),(R u98 Z1736 98),(R u127 Z3260 127),(R Z4159 u117 117)⟩,⟨Z711,Z2056,Z3635,Z711⟩,⟨(R Z1150 u31 31),(R Z2381 u112 112),Z3901,(R Z1150 u31 31)⟩⟩,⟨⟨(R u84 Z187 84),(R u61 Z1454 61),Z2946,(R Z4060 u117 117)⟩,⟨Z524,(R u34 Z1800 34),Z3359,Z524⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2151 98),Z3724,(R (R Z825 u79 79) u112 112)⟩,⟨Z1184,(R (R Z2615 u55 55) u59 59),Z3929,Z1184⟩⟩,⟨⟨(R u65 Z238 65),Z1503,(R (R Z3015 u90 90) u114 114),Z4091⟩,⟨(R Z564 u79 79),(R u109 Z1887 109),Z3496,(R Z564 u79 79)⟩,⟨(R u84 Z951 84),(R u44 Z2229 44),Z3799,(R u84 Z951 84)⟩,⟨Z1228,Z2652,Z3960,Z1228⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1366 u31 31) u59 59),(R Z2723 u55 55),Z4015⟩,⟨Z388,Z1649,(R u61 Z3185 61),(R Z4140 u112 112)⟩,⟨(R u109 Z663 109),Z2011,Z3585,(R u109 Z663 109)⟩,⟨Z1039,(R (R u109 Z2328 109) u125 125),Z3864,Z1039⟩⟩,⟨⟨(R u65 Z128 65),(R Z1418 u20 20),(R (R Z2883 u55 55) u64 64),Z4042⟩,⟨(R u65 Z446 65),(R u39 Z1751 39),Z3321,Z4163⟩,⟨Z719,(R u109 Z2091 109),Z3651,Z719⟩,⟨(R (R Z1155 u31 31) u55 55),Z2488,Z3907,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z200 1),(R u61 Z1467 61),(R (R Z2959 u123 123) u125 125),Z4064⟩,⟨Z531,(R u44 (R u34 Z1814 34) 44),Z3445,Z531⟩,⟨(R u18 (R u1 Z836 1) 18),Z2170,Z3760,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1196,Z2621,Z3936,Z1196⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1514,(R u44 Z3091 44),Z4099⟩,⟨Z612,(R u34 Z1917 34),Z3506,Z612⟩,⟨Z961,(R u44 Z2235 44),Z3816,Z961⟩,⟨Z1273,Z2679,(R Z3967 u79 79),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1381,Z2778,Z4023⟩,⟨Z403,(R (R Z1656 u95 95) u128 128),Z3220,Z4149⟩,⟨Z679,(R u39 Z2017 39),Z3615,Z679⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z2343,Z3874,(R (R (R Z1074 u81 81) u86 86) u117 117)⟩⟩,⟨⟨Z172,(R u84 Z1428 84),Z2898,Z4048⟩,⟨(R u65 Z452 65),Z1780,Z3328,Z4167⟩,⟨Z723,(R u109 Z2102 109),Z3683,Z723⟩,⟨Z1168,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3915,Z1168⟩⟩,⟨⟨(R u1 Z211 1),Z1490,(R (R Z2964 u123 123) u125 125),Z4073⟩,⟨Z547,(R u98 Z1829 98),Z3463,Z547⟩,⟨Z917,(R (R Z2217 u108 108) u123 123),Z3764,Z917⟩,⟨(R u84 Z1214 84),Z2633,Z3944,(R u84 Z1214 84)⟩⟩,⟨⟨(R u39 Z310 39),Z1529,(R (R Z3119 u123 123) u128 128),Z4118⟩,⟨(R Z616 u108 108),(R u98 Z1932 98),Z3542,(R Z616 u108 108)⟩,⟨(R u84 (R u82 Z999 82) 84),(R u44 Z2242 44),Z3830,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u84 Z2683 84),(R (R Z3976 u79 79) u117 117),(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1392 u95 95) u123 123),(R u127 Z2837 127),Z4031⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1668 1) 34),(R (R Z3224 u125 125) u128 128),Z4155⟩,⟨Z700,Z2025,Z3619,Z700⟩,⟨(R u18 Z1093 18),(R u109 Z2362 109),Z3896,(R u18 Z1093 18)⟩⟩,⟨⟨Z176,(R u84 Z1438 84),(R Z2910 u128 128),Z4054⟩,⟨Z512,(R (R Z1793 u97 97) u103 103),Z3339,Z512⟩,⟨Z814,(R Z2114 u97 97),Z3716,Z814⟩,⟨(R Z1179 u95 95),(R u34 (R u18 Z2561 18) 34),(R Z3919 u79 79),(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1498 u125 125),Z2992,Z4077⟩,⟨(R Z559 u79 79),Z1852,Z3488,(R Z559 u79 79)⟩,⟨(R Z941 u20 20),(R Z2222 u123 123),Z3789,(R Z941 u20 20)⟩,⟨Z1218,(R Z2644 u123 123),(R Z3956 u117 117),Z1218⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1548 u86 86) u90 90),(R u63 (R u61 Z3125 61) 63),Z4122⟩,⟨Z620,(R u98 Z1943 98),Z3560,Z620⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u109 Z2307 109),Z3847,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u18 Z1293 18),(R u84 Z2693 84),(R Z3980 u79 79),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1349,Z2710,(R Z4007 u117 117)⟩,⟨(R Z377 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u61 Z3139 61) 63),(R Z4137 u112 112)⟩,⟨Z652,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3579,Z652⟩,⟨Z1023,(R (R u109 Z2325 109) u125 125),Z3860,Z1023⟩⟩,⟨⟨(R u65 Z125 65),Z1401,Z2875,Z4036⟩,⟨(R u65 Z437 65),(R u98 Z1739 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4160 u117 117)⟩,⟨Z713,(R (R Z2059 u103 103) u112 112),Z3639,Z713⟩,⟨(R (R Z1151 u31 31) u55 55),(R u127 (R u109 Z2420 109) 127),Z3902,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z194,(R u61 Z1456 61),Z2947,Z4061⟩,⟨Z525,(R u44 (R u34 Z1801 34) 44),Z3395,Z525⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2160 98),Z3726,(R (R Z826 u79 79) u112 112)⟩,⟨Z1190,(R (R Z2616 u55 55) u59 59),(R Z3931 u112 112),Z1190⟩⟩,⟨⟨(R u65 Z239 65),Z1504,(R (R Z3016 u90 90) u114 114),(R Z4093 u117 117)⟩,⟨Z565,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3498,Z565⟩,⟨(R u84 Z952 84),(R u44 Z2230 44),Z3800,(R u84 Z952 84)⟩,⟨Z1235,(R Z2670 u20 20),(R Z3964 u79 79),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1367 u31 31) u59 59),Z2753,Z4018⟩,⟨Z400,(R Z1653 u95 95),(R u61 Z3186 61),(R Z4143 u117 117)⟩,⟨(R u109 Z664 109),(R u39 Z2013 39),Z3602,(R u109 Z664 109)⟩,⟨Z1063,Z2329,Z3866,Z1063⟩⟩,⟨⟨(R u65 Z129 65),(R u84 Z1425 84),(R (R Z2884 u55 55) u64 64),(R Z4045 u117 117)⟩,⟨(R u65 Z447 65),(R u39 Z1763 39),Z3324,Z4164⟩,⟨Z720,Z2093,Z3661,Z720⟩,⟨Z1158,Z2512,(R Z3909 u112 112),Z1158⟩⟩,⟨⟨(R u1 Z205 1),Z1478,(R (R Z2960 u123 123) u125 125),Z4065⟩,⟨Z541,(R u34 Z1815 34),Z3452,Z541⟩,⟨(R u18 (R u1 Z838 1) 18),(R u44 Z2179 44),Z3761,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1197,Z2623,Z3937,Z1197⟩⟩,⟨⟨Z300,Z1515,(R (R Z3093 u59 59) u64 64),Z4101⟩,⟨(R Z613 u108 108),(R u34 Z1918 34),Z3536,(R Z613 u108 108)⟩,⟨Z962,(R u44 Z2236 44),Z3823,Z962⟩,⟨Z1274,(R u84 Z2680 84),(R Z3970 u79 79),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1388 u95 95),Z2793,(R Z4025 u112 112)⟩,⟨Z404,(R (R Z1657 u95 95) u128 128),Z3221,Z4151⟩,⟨Z681,(R u39 Z2019 39),Z3616,Z681⟩,⟨(R u18 Z1081 18),Z2344,Z3875,(R u18 Z1081 18)⟩⟩,⟨⟨(R u84 Z173 84),(R u84 Z1429 84),(R Z2906 u128 128),Z4049⟩,⟨Z486,Z1781,Z3333,Z486⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u109 Z2103 109),Z3684,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1171,(R u34 (R u18 Z2551 18) 34),Z3916,Z1171⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1495 u95 95) u125 125),Z2965,(R Z4074 u117 117)⟩,⟨Z548,(R u98 Z1837 98),Z3464,Z548⟩,⟨Z935,(R Z2218 u108 108),Z3765,Z935⟩,⟨(R u84 Z1215 84),Z2639,Z3945,(R u84 Z1215 84)⟩⟩,⟨⟨(R u39 Z315 39),Z1530,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4119 u117 117)⟩,⟨(R Z617 u108 108),(R u98 Z1936 98),Z3543,(R Z617 u108 108)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u44 Z2247 44),Z3831,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2690,(R Z3977 u79 79),(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1393 u95 95) u123 123),(R u127 Z2841 127),Z4032⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1669 1) 34),(R (R Z3225 u125 125) u128 128),Z4156⟩,⟨Z701,Z2026,Z3620,Z701⟩,⟨(R u18 Z1094 18),(R u109 Z2363 109),(R Z3897 u79 79),(R u18 Z1094 18)⟩⟩,⟨⟨(R u84 Z184 84),Z1439,(R Z2911 u128 128),(R Z4056 u112 112)⟩,⟨Z518,(R (R Z1794 u97 97) u103 103),Z3341,Z518⟩,⟨Z815,(R u44 (R u34 Z2128 34) 44),Z3719,Z815⟩,⟨(R Z1180 u95 95),Z2594,Z3923,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2994,Z4078⟩,⟨(R Z560 u79 79),(R u39 Z1855 39),Z3489,(R Z560 u79 79)⟩,⟨(R u84 Z948 84),(R u44 Z2224 44),Z3791,(R u84 Z948 84)⟩,⟨(R u84 Z1225 84),(R Z2645 u123 123),Z3957,(R u84 Z1225 84)⟩⟩,⟨⟨Z329,(R (R Z1551 u86 86) u90 90),(R u63 (R u61 Z3126 61) 63),Z4123⟩,⟨Z621,(R u98 Z1948 98),Z3572,Z621⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u109 Z2309 109),Z3848,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u18 Z1297 18),(R Z2694 u114 114),Z3983,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
