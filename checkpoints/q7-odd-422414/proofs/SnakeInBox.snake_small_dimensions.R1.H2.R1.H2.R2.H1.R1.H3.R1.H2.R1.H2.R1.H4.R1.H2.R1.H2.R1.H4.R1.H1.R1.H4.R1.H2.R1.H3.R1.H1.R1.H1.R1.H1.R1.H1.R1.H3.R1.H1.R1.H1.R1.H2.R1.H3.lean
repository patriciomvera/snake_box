import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1872003 : Store4 := (node (node (node (node (node (lf 548871) (lf 117661167575174) (lf 3408215) (lf 548871)) (node (lf 12282159239) (lf 118761685926038) (lf 117657408552976) (lf 12282159239)) (node (lf 1417385) (lf 1612345848116297766) (lf 15436464230) (lf 1417385)) (node (lf 8929061900174174208146) (lf 1693419988130136120) (lf 136354475212896) (lf 8929061900174174208146))) (node (node (lf 11208417415) (lf 15906513101) (lf 3514795) (lf 11208417415)) (node (lf 1270030489893355530) (lf 1794139) (lf 119856968712216) (lf 1270030489893355530)) (node (lf 7046897705) (lf 136904835915977) (lf 16241836146) (lf 7046897705)) (node (lf 101167352135846) (lf 1990843) (lf 138554169589866) (lf 101167352135846))) (node (node (lf 9731956875) (lf 132506252353741) (lf 3375473) (lf 9731956875)) (node (lf 990895282651873428) (lf 139103322218709) (lf 131951865233436) (lf 990895282651873428)) (node (lf 8633913990596238000266) (lf 132507057873069) (lf 14362001475) (lf 8633913990596238000266)) (node (lf 102816351084699) (lf 3449251) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 15944596496403) (lf 7852433429) (lf 3449251) (lf 15944596496403)) (node (lf 53328528744465) (lf 63229100089443) (lf 15704342563) (lf 53328528744465)) (node (lf 1450033) (lf 1666395641519816754) (lf 14362124374) (lf 1450033)) (node (lf 680003) (lf 3277107) (lf 680003) (lf 680003)))) (node (node (node (lf 1138823) (lf 15638012103) (lf 3539287) (lf 1138823)) (node (lf 1253401) (lf 66526963769431) (lf 131951059927056) (lf 1253401)) (node (lf 1026919682631073954) (lf 127558852821158) (lf 16644423800) (lf 1026919682631073954)) (node (lf 12416622771) (lf 136905641107641) (lf 15705350250) (lf 12416622771))) (node (node (lf 40133852274697) (lf 1504246261309063182) (lf 3424615) (lf 40133852274697)) (node (lf 102814874558603) (lf 1558295504352788506) (lf 133051108442136) (lf 102814874558603)) (node (lf 12416589993) (lf 9150634525732254580904) (lf 14362820694) (lf 12416589993)) (node (lf 1515577) (lf 1135040162709586106) (lf 138554706460786) (lf 1515577))) (node (node (lf 11745222795) (lf 1728595) (lf 3482023) (lf 11745222795)) (node (lf 10335993998) (lf 139103053652125) (lf 1425571) (lf 10335993998)) (node (lf 11879686315) (lf 62129722695761) (lf 16643981379) (lf 11879686315)) (node (lf 846779546229620890) (lf 3522841) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 954862087519273109) (lf 14832836821) (lf 3391869) (lf 954862087519273109)) (node (lf 319523) (lf 1089997568963535010) (lf 16241680498) (lf 319523)) (node (lf 132503030849709) (lf 1099011914909499570) (lf 131955757547606) (lf 132503030849709)) (node (lf 1679561) (lf 3522881) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1335435) (lf 15638143177) (lf 3473755) (lf 1335435)) (node (lf 119309428007061) (lf 66526963769369) (lf 85772107743256) (lf 119309428007061)) (node (lf 127005875314855) (lf 66528037642343) (lf 1491022) (lf 127005875314855)) (node (lf 12416622741) (lf 136905573990584) (lf 128658296356966) (lf 12416622741))) (node (node (lf 10403045515) (lf 62127843434573) (lf 3342697) (lf 10403045515)) (node (lf 14698111115) (lf 53332555816989) (lf 11678220316) (lf 14698111115)) (node (lf 1342096881098178570) (lf 1630361895557480490) (lf 1876154) (lf 1342096881098178570)) (node (lf 101717107974297) (lf 1711436585126035516) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10403094675) (lf 50033618214931) (lf 3424627) (lf 10403094675)) (node (lf 10335993998) (lf 1585320401054597152) (lf 1335363) (lf 10335993998)) (node (lf 12684992653) (lf 132507057660081) (lf 15435874382) (lf 12684992653)) (node (lf 103916399665309) (lf 3178789) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 10268893331) (lf 16443416725) (lf 3383707) (lf 10268893331)) (node (lf 1368227) (lf 893029) (lf 1523886) (lf 1368227)) (node (lf 1466419) (lf 68727329415253) (lf 123159932829786) (lf 1466419)) (node (lf 1876173) (lf 3342661) (lf 1876173) (lf 1876173)))) (node (node (node (lf 9597689991) (lf 120410282221707) (lf 3375457) (lf 9597689991)) (node (lf 972878684850667656) (lf 123709622493337) (lf 12483493912) (lf 972878684850667656)) (node (lf 127005875298439) (lf 66528037642281) (lf 1876150) (lf 127005875298439)) (node (lf 101717107957927) (lf 2072795) (lf 138553901154406) (lf 101717107957927))) (node (node (lf 918828891648401546) (lf 62128917192783) (lf 3506539) (lf 918828891648401546)) (node (lf 85837127663781805736280084) (lf 68725987057693) (lf 117658213859356) (lf 85837127663781805736280084)) (node (lf 102816082649227) (lf 68726792478765) (lf 16241868914) (lf 102816082649227)) (node (lf 136901614297241) (lf 3187075) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013756563) (lf 1089990970954121427) (lf 3309941) (lf 12013756563)) (node (lf 2214830097) (lf 15101296856) (lf 14631067738) (lf 2214830097)) (node (lf 96768768688294) (lf 132506990543024) (lf 16643981390) (lf 96768768688294)) (node (lf 499769) (lf 3326247) (lf 499769) (lf 499769))) (node (node (lf 118209782161559) (lf 1540279456911474710) (lf 11678122000) (lf 118209782161559)) (node (lf 10773348927599370633250) (lf 1941733) (lf 14631157850) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 9298262528114529304756) (lf 131956025983066) (lf 133602945179827)) (node (lf 56630687948871) (lf 3457359) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 548875) (lf 126457260597382) (lf 3424599) (lf 548875)) (node (lf 14429642887) (lf 118761685827734) (lf 119856431841296) (lf 14429642887)) (node (lf 1482921) (lf 1612345848116068390) (lf 15704899690) (lf 1482921)) (node (lf 1482805) (lf 1693419987324829752) (lf 138553498501216) (lf 1482805))) (node (node (lf 13355901063) (lf 14027432077) (lf 3342691) (lf 13355901063)) (node (lf 10537361555) (lf 1558296054712647754) (lf 123155503644696) (lf 10537361555)) (node (lf 11879653543) (lf 136905372803273) (lf 16912924796) (lf 11879653543)) (node (lf 101167352135830) (lf 1925339) (lf 133057014022256) (lf 101167352135830))) (node (node (lf 96216999387275) (lf 132506252353737) (lf 3408241) (lf 96216999387275)) (node (lf 990895282651873420) (lf 123709890928797) (lf 136349911810076) (lf 990895282651873420)) (node (lf 1417261) (lf 139104396091565) (lf 827459) (lf 1417261)) (node (lf 12550824107) (lf 3482023) (lf 12550824107) (lf 12550824107))) (node (node (lf 46731190542357) (lf 14564368595) (lf 3187075) (lf 46731190542357)) (node (lf 6509830169) (lf 106993846205060452603936802) (lf 15704809578) (lf 6509830169)) (node (lf 3288702993) (lf 1666395090623021106) (lf 15369683030) (lf 3288702993)) (node (lf 811075) (lf 3350935) (lf 811075) (lf 811075)))) (node (node (node (lf 1204359) (lf 13490512009) (lf 3359067) (lf 1204359)) (node (lf 48929945346069) (lf 53332287348761) (lf 133050571571216) (lf 48929945346069)) (node (lf 1368103) (lf 127558852591782) (lf 16912859260) (lf 1368103)) (node (lf 12685058227) (lf 136904835801273) (lf 16108003440) (lf 12685058227))) (node (node (lf 1138699) (lf 1504246261309030414) (lf 3457383) (lf 1138699)) (node (lf 12550627475) (lf 990912328639266970) (lf 136349643374616) (lf 12550627475)) (node (lf 15637815465) (lf 1925227) (lf 14631256154) (lf 15637815465)) (node (lf 3825639449) (lf 2072701) (lf 138555109113976) (lf 3825639449))) (node (node (lf 11745222791) (lf 50033618231379) (lf 3506545) (lf 11745222791)) (node (lf 1261718) (lf 1843297) (lf 1491107) (lf 1261718)) (node (lf 12684992683) (lf 1657386792527921232) (lf 14362001486) (lf 12684992683)) (node (lf 8389107741) (lf 3244315) (lf 8389107741) (lf 8389107741))) (node (node (lf 1237015) (lf 16443449557) (lf 3416479) (lf 1237015)) (node (lf 352291) (lf 1089999767986790562) (lf 16644333688) (lf 352291)) (node (lf 132503030849705) (lf 2007157) (lf 133055269191766) (lf 132503030849705)) (node (lf 1745097) (lf 3547567) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1335443) (lf 50033081294923) (lf 3490139) (lf 1335443)) (node (lf 972861642219094152) (lf 123709622509781) (lf 10939990040) (lf 972861642219094152)) (node (lf 100617059360903) (lf 66527500755017) (lf 14362787926) (lf 100617059360903)) (node (lf 16443187381) (lf 136904768684216) (lf 131956831289446) (lf 16443187381))) (node (node (lf 11476787339) (lf 44535523155985) (lf 3359083) (lf 11476787339)) (node (lf 14698373275) (lf 68725718605909) (lf 12215091228) (lf 14698373275)) (node (lf 102816082665643) (lf 1941613) (lf 15436562534) (lf 102816082665643)) (node (lf 136901614297269) (lf 16980549853) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013707411) (lf 63228026183699) (lf 3473779) (lf 12013707411)) (node (lf 18143888220177) (lf 12986944727638820388896) (lf 1335374) (lf 18143888220177)) (node (lf 97318524477583) (lf 132506789224625) (lf 15704342606) (lf 97318524477583)) (node (lf 103916399599773) (lf 3309861) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 100615582834835) (lf 1761367) (lf 83572547584016) (lf 100615582834835)) (node (lf 1400995) (lf 958565) (lf 1425475) (lf 1400995)) (node (lf 1378130076700524562) (lf 68727329415221) (lf 15369715802) (lf 1378130076700524562)) (node (lf 125358554317000) (lf 3359055) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 10134610055) (lf 7315496973) (lf 3408225) (lf 10134610055)) (node (lf 1269787) (lf 136904298930377) (lf 10201096216) (lf 1269787)) (node (lf 8486285992611741450374) (lf 108807751488355205353373736) (lf 15436529766) (lf 8486285992611741450374)) (node (lf 101717107957911) (lf 2072763) (lf 131957099724906) (lf 101717107957911))) (node (node (lf 1171471) (lf 53331750412305) (lf 3539307) (lf 1171471)) (node (lf 85837127663781805736280076) (lf 123709890978005) (lf 119857237147676) (lf 85837127663781805736280076)) (node (lf 129205167055019) (lf 68727060930637) (lf 16644522104) (lf 129205167055019)) (node (lf 1116994424494424216) (lf 3227907) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 14161240211) (lf 1089988771796639890) (lf 3252619) (lf 14161240211)) (node (lf 53328528777233) (lf 15101296848) (lf 15033720928) (lf 53328528777233)) (node (lf 96768768688270) (lf 132506722107568) (lf 16912449614) (lf 96768768688270)) (node (lf 1441184869865881632) (lf 3162411) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 12282159251) (lf 1540279456911376406) (lf 12214992912) (lf 12282159251)) (node (lf 1384611) (lf 2007269) (lf 15033811040) (lf 1384611)) (node (lf 102816619585683) (lf 9298276040562678857908) (lf 133055537627226) (lf 102816619585683)) (node (lf 47834057990151) (lf 3490127) (lf 47834057990151) (lf 47834057990151))))) (node (node (node (node (lf 548883) (lf 7047094345) (lf 3473751) (lf 548883)) (node (lf 14429905047) (lf 118211594469526) (lf 126453501706256) (lf 14429905047)) (node (lf 1482925) (lf 1612345298024710182) (lf 16107552880) (lf 1482925)) (node (lf 7852171315) (lf 136905641238745) (lf 15435874405) (lf 7852171315))) (node (node (lf 13356032135) (lf 15906611405) (lf 3359079) (lf 13356032135)) (node (lf 10537361547) (lf 1558296054712647706) (lf 126454038577176) (lf 10537361547)) (node (lf 12416524455) (lf 136905372803241) (lf 1523779) (lf 12416524455)) (node (lf 101167352037526) (lf 1925307) (lf 138554572243056) (lf 101167352037526))) (node (node (lf 9731956871) (lf 1008921229187940496) (lf 3441009) (lf 9731956871)) (node (lf 8117414155484147122316) (lf 139103322218701) (lf 138548935098396) (lf 8117414155484147122316)) (node (lf 7315234859) (lf 8855504637150434525356) (lf 15435874371) (lf 7315234859)) (node (lf 12550824091) (lf 3547567) (lf 12550824091) (lf 12550824091))) (node (node (lf 954862087250813074) (lf 14832804051) (lf 3219847) (lf 954862087250813074)) (node (lf 6509830161) (lf 133606435250403) (lf 16107462768) (lf 6509830161)) (node (lf 3288670225) (lf 16309313715) (lf 126458199326806) (lf 3288670225)) (node (lf 598083) (lf 3408193) (lf 598083) (lf 598083)))) (node (node (node (lf 1335431) (lf 14564335817) (lf 3391835) (lf 1335431)) (node (lf 84628054252200188107210772) (lf 48934106505241) (lf 136349106503696) (lf 84628054252200188107210772)) (node (lf 1324080283297005574) (lf 127008761233574) (lf 1523894) (lf 1324080283297005574)) (node (lf 12148170901) (lf 136905574121688) (lf 16241279077) (lf 12148170901))) (node (node (lf 2885804043) (lf 1504245711217672206) (lf 3506535) (lf 2885804043)) (node (lf 14698111123) (lf 1810525) (lf 138548666662936) (lf 14698111123)) (node (lf 15637881001) (lf 59930565173323) (lf 15033909344) (lf 15637881001)) (node (lf 3825541145) (lf 1711436585663037532) (lf 3825541145) (lf 3825541145))) (node (node (lf 1204243) (lf 63227623530515) (lf 3359091) (lf 1204243)) (node (lf 1261710) (lf 1585320401323098144) (lf 1523747) (lf 1261710)) (node (lf 12685025453) (lf 1657386792527724592) (lf 14630469710) (lf 12685025453)) (node (lf 68723570810909) (lf 3326235) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 47830433718291) (lf 16443482325) (lf 3441021) (lf 47830433718291)) (node (lf 417827) (lf 827491) (lf 16912769148) (lf 417827)) (node (lf 132503030849681) (lf 68727597867123) (lf 136353804124246) (lf 132503030849681)) (node (lf 1876169) (lf 3178821) (lf 1876169) (lf 1876169)))) (node (node (node (lf 89070240874630) (lf 58829979639883) (lf 3539291) (lf 89070240874630)) (node (lf 972878684850667668) (lf 136904298930391) (lf 11678187544) (lf 972878684850667668)) (node (lf 127005875364007) (lf 66527500754985) (lf 14631223386) (lf 127005875364007)) (node (lf 12685058197) (lf 2072819) (lf 133056342933606) (lf 12685058197))) (node (node (lf 11476885643) (lf 62127843434569) (lf 3391851) (lf 11476885643)) (node (lf 8043618171440365453450) (lf 68725718605901) (lf 12483526684) (lf 8043618171440365453450)) (node (lf 129204361732267) (lf 68727060930667) (lf 15704997994) (lf 129204361732267)) (node (lf 101717107875993) (lf 1139544861982818492) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10403111059) (lf 120410953375891) (lf 3506547) (lf 10403111059)) (node (lf 2214830105) (lf 123709890961617) (lf 14362001443) (lf 2214830105)) (node (lf 96218744414351) (lf 132506990739664) (lf 16107044942) (lf 96218744414351)) (node (lf 139100905906333) (lf 3326245) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 10268893319) (lf 48934106587159) (lf 85771570872336) (lf 10268893319)) (node (lf 1466531) (lf 1876195) (lf 1425486) (lf 1466531)) (node (lf 102816619602099) (lf 112434528969722038816768052) (lf 126458467762266) (lf 102816619602099)) (node (lf 1630279) (lf 3408207) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208351879) (lf 15906480331) (lf 3440993) (lf 11208351879)) (node (lf 50029725442067) (lf 8265118743802991411352) (lf 10201186328) (lf 50029725442067)) (node (lf 3825541159) (lf 136905372803303) (lf 15704965226) (lf 3825541159)) (node (lf 101717107859607) (lf 1990891) (lf 133056611369066) (lf 101717107859607))) (node (node (lf 43431850270731) (lf 62127843434513) (lf 3309933) (lf 43431850270731)) (node (lf 846763051944411276) (lf 123709890977997) (lf 123155772080156) (lf 846763051944411276)) (node (lf 129204361715851) (lf 68727060930605) (lf 16912957564) (lf 129204361715851)) (node (lf 12685107379) (lf 3260675) (lf 12685107379) (lf 12685107379))) (node (node (lf 14161436819) (lf 1089990970819895442) (lf 3375481) (lf 14161436819)) (node (lf 6509830173) (lf 15101264080) (lf 15435874339) (lf 6509830173)) (node (lf 96768768655502) (lf 1990771) (lf 119861129461846) (lf 96768768655502)) (node (lf 581699) (lf 3162419) (lf 581699) (lf 581699))) (node (node (lf 14429642899) (lf 1540278906820018198) (lf 12483428368) (lf 14429642899)) (node (lf 1417379) (lf 1892455) (lf 1425509) (lf 1417379)) (node (lf 133603213631667) (lf 2039929) (lf 136354072559706) (lf 133603213631667)) (node (lf 56630151012359) (lf 3539279) (lf 56630151012359) (lf 56630151012359))))) (node (node (node (node (lf 9518817198302440800262) (lf 14564270279) (lf 3490135) (lf 9518817198302440800262)) (node (lf 118209782145159) (lf 1777753) (lf 128652524994576) (lf 118209782145159)) (node (lf 1876141) (lf 127558852821190) (lf 16241770610) (lf 1876141)) (node (lf 7852171285) (lf 136905641238713) (lf 15704342629) (lf 7852171285))) (node (node (lf 13745036271623) (lf 1504246261309063238) (lf 3408231) (lf 13745036271623)) (node (lf 12550643867) (lf 1558296054712582170) (lf 128653061865496) (lf 12550643867)) (node (lf 11342766217) (lf 8855486620552901755048) (lf 1523790) (lf 11342766217)) (node (lf 100617260679318) (lf 1794235) (lf 136355683172466) (lf 100617260679318))) (node (node (lf 11745239183) (lf 1080978823225868432) (lf 3457393) (lf 11745239183)) (node (lf 10403111055) (lf 139103053717661) (lf 1425443) (lf 10403111055)) (node (lf 7315234829) (lf 9298226494919463764140) (lf 15704342595) (lf 7315234829)) (node (lf 12550758555) (lf 3383707) (lf 12550758555) (lf 12550758555))) (node (node (lf 954862087519248530) (lf 16443416787) (lf 3375485) (lf 954862087519248530)) (node (lf 1335331) (lf 1053968771944571042) (lf 16241279011) (lf 1335331)) (node (lf 7583703057) (lf 16309182643) (lf 128657222615126) (lf 7583703057)) (node (lf 11953940565911115726914) (lf 3473729) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1204363) (lf 15638077641) (lf 3440987) (lf 1204363)) (node (lf 84628054252200188107210760) (lf 66526426882073) (lf 138548129792016) (lf 84628054252200188107210760)) (node (lf 100617059377319) (lf 1908841) (lf 1491011) (lf 100617059377319)) (node (lf 12685090997) (lf 136905574121656) (lf 16913309820) (lf 12685090997))) (node (node (lf 9597722763) (lf 1712209) (lf 3309929) (lf 9597722763)) (node (lf 12550627467) (lf 68725987057755) (lf 10940022812) (lf 12550627467)) (node (lf 1400875) (lf 1630362445917470794) (lf 1523813) (lf 1400875)) (node (lf 8120639513) (lf 1711436585662906428) (lf 8120639513) (lf 8120639513))) (node (node (lf 10134659219) (lf 63228026216531) (lf 3391859) (lf 10134659219)) (node (lf 1228942) (lf 1585320401323032608) (lf 1523875) (lf 1228942)) (node (lf 15906250925) (lf 1657386792259289136) (lf 1876046) (lf 15906250925)) (node (lf 68723570745373) (lf 3522845) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 47830433718279) (lf 14832803989) (lf 3473789) (lf 47830433718279)) (node (lf 811043) (lf 860261) (lf 1491118) (lf 811043)) (node (lf 1080961228892078224) (lf 66528306159669) (lf 138552827412566) (lf 1080961228892078224)) (node (lf 1745101) (lf 3293509) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1543626759) (lf 50033081278475) (lf 3318163) (lf 1543626759)) (node (lf 7969822186296669536392) (lf 136904298930389) (lf 12215058456) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 66528037642313) (lf 15033876576) (lf 127005338427527)) (node (lf 16443220149) (lf 2072811) (lf 136354877866086) (lf 16443220149))) (node (node (lf 95118293049483) (lf 44535523123217) (lf 3457387) (lf 95118293049483)) (node (lf 1286173) (lf 68725718605853) (lf 10469621788) (lf 1286173)) (node (lf 102815948431499) (lf 68726792478797) (lf 16107651184) (lf 102815948431499)) (node (lf 136901614297257) (lf 3162371) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 12013723795) (lf 133605092909203) (lf 3539315) (lf 12013723795)) (node (lf 53328528777241) (lf 123709823844560) (lf 14362632278) (lf 53328528777241)) (node (lf 792729753094504590) (lf 132506990739632) (lf 16241279054) (lf 792729753094504590)) (node (lf 1135011022027194524) (lf 3211559) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 12282175639) (lf 1540279456911474758) (lf 10939924496) (lf 12282175639)) (node (lf 1859747) (lf 1908965) (lf 14362722390) (lf 1859747)) (node (lf 100617462112403) (lf 139104933028021) (lf 128657491050586) (lf 100617462112403)) (node (lf 47834058006599) (lf 3440975) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 13355835527) (lf 14832771277) (lf 3490145) (lf 13355835527)) (node (lf 50029725442059) (lf 9150562459341049888920) (lf 117657945423896) (lf 50029725442059)) (node (lf 7046766631) (lf 132506789404873) (lf 16107618416) (lf 7046766631)) (node (lf 100617327796375) (lf 1990875) (lf 136355146301546) (lf 100617327796375))) (node (node (lf 43431850270727) (lf 62128917192721) (lf 3285391) (lf 43431850270727)) (node (lf 990878240020267148) (lf 139103322218715) (lf 126454307012636) (lf 990878240020267148)) (node (lf 129205167022219) (lf 110016382146554406048989228) (lf 639043) (lf 129205167022219)) (node (lf 12685107355) (lf 3350935) (lf 12685107355) (lf 12685107355))) (node (node (lf 7748434236364146507923) (lf 1744981) (lf 3424633) (lf 7748434236364146507923)) (node (lf 2214797329) (lf 1859683) (lf 15436374118) (lf 2214797329)) (node (lf 96218677297294) (lf 1666395641519816786) (lf 123159664394326) (lf 96218677297294)) (node (lf 614467) (lf 3195187) (lf 614467) (lf 614467))) (node (node (lf 118209782145171) (lf 118761685926086) (lf 9664315408) (lf 118209782145171)) (node (lf 1482915) (lf 1612345848116297798) (lf 1876142) (lf 1482915)) (node (lf 133602945163411) (lf 1693419988130267224) (lf 138553095848026) (lf 133602945163411)) (node (lf 127008023044231) (lf 3359063) (lf 127008023044231) (lf 127008023044231))))))
set_option maxRecDepth 65536 in
private def p1872003 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b60ee81e305fd 0xfa22d7c4710849 0x118422f43c5878a 0x117c230844487d3) (w 0x118420e4445869e 0xb442d9c45f0b63 0xdfa2dbc3810b6b 0x105c1e945b98622)) (q (w 0xf4e0f380f907de 0xc14215c3c30855 0x16f623884408b77 0x16e22dfc13b02bd) (w 0xc440b3823f088a 0xf7623183dc888b 0xdea2e0c08501a1 0x16f4212437b8326))) (q (q (w 0x170e08a8308884b 0x1716234846b0835 0x522e3c4d70029 0x13bc26585c98092) (w 0x13b42e4850a8b97 0xfe622483f88b93 0xfea2e6c24305b9 0x11c420543fb8842)) (q (w 0x522e8c4190b9f 0x13b400a44d989b2 0x136e26d801489db 0x294267c4cf0029) (w 0xb1416081f28ba7 0x175e23084028bab 0x521ffc47107fd 0x175c1fb44cb8996)))) (q (q (q (w 0x176e08a81a68bb3 0x11a22eec3ff0831 0x135c084446988d6 0xfb40f344d78ac6) (w 0x3e41df83d48ac7 0xf5602480cc877f 0x177e05580710195 0xa022f0c0b301a1)) (q (w 0x12427a425584aa 0x3c407a81a68bc7 0x2bc05584d88bcb 0x12406845e78166) (w 0x2ac26545e9815e 0x11c41f944cb815e 0x8ac2f6c4190bd7 0x1036235840c8bdf))) (q (q (w 0x17ce15285f18802 0x57a2fac42b0809 0x93c2ba45f7822a 0x4e40af45f98b2a) (w 0x12c40e5850a8bf7 0x132626480148bfb 0x522f2c5e50029 0x63403344d389a6)) (q (w 0x46e078811a8bff 0xd641ab820f0651 0xbdc17d838e8c03 0x18160bd81a28c07) (w 0xf0c223460780e6 0x13dc14485088787 0x160c15b8570888f 0x11c421944bd897a))))) (q (q (q (q (w 0x114623084508867 0xd5a226c4710899 0x1f406544718666 0xebc1e0846c8ae3) (w 0xbe41a343c188be 0x11b603580ce88bf 0x113a2c1c463076d 0x11ac213460988d6)) (q (w 0xd8c182844f889e 0x18361b6855a8c17 0xede1dc83b7000d 0x5021dcc4690885) (w 0x5060af815d0292 0x50407880f302bd 0x110e1b683ae8283 0xba2307c06b01a1))) (q (q (w 0xe0a174c0f705ea 0xfca169c2d30b66 0x112421b43f38b7a 0x52c0a6815a8b7b) (w 0x48e091815a8297 0x18460a0803502bd 0xd1221ac46b0869 0xc44169434586a2)) (q (w 0x2b426742d3847e 0x11ae19a83b086a3 0x80a309c3ff0881 0xa141408615840e) (w 0xd3619a834c8c2f 0xa12214c4610851 0xca2230c021004a 0x18661aa83590256)))) (q (q (q (w 0xe341c9819306f1 0x186e14783808327 0x10961a784250605 0x46a09ec13d02bd) (w 0x69c30ec1a3024a 0x124e24980148c3f 0xf1e1e384670761 0x79c003858307d9)) (q (w 0x184014802707db 0x34c046808f00c6 0xa607d8014804f 0x332031c24303e5) (w 0x87c16c40418082 0xc3c1c7408d85ba 0x34e17a82e6811f 0x112a07dc23f05a1))) (q (q (w 0x5f40d3421f8842 0x5de0bb81a28487 0xb9e109821707d9 0x102a112c225068d) (w 0xcba1a3c2a3078e 0x177416843c7866a 0x92c1f6440b84f6 0x90403143ed84a2)) (q (w 0xd540a7822480c7 0x1124208422586b6 0x90619882a3086e 0x16d41c14437842a) (w 0x57a224c3110522 0x174416641238246 0x87c20f444b854a 0xb442f68226843f)))))) (q (q (q (q (q (w 0x160e15884b0883f 0x100e20185b10599 0x101a1f8c3f103cd 0x8bc16e44078842) (w 0x16d62ea82d88b63 0x188613f80230501 0x1886310820304fd 0x188e01280230349)) (q (w 0xc22312c5d1059d 0x9410041118222 0xe32313c3070612 0x8bc16d4629863a) (w 0x79e1f781e68c57 0xc6a1f7c5b306fd 0x18b617f8305023e 0xb3a310c2950c41))) (q (q (w 0xb422f6c2290bda 0x108420945ef8bde 0x108604284ee8827 0x89a317c0b309e1) (w 0xc741aa463183f2 0x18d608583008c67 0xa8a31bc031019d 0x14c2ff4639881a)) (q (w 0x34e07b80d28bff 0xde20c0c0f50301 0x3dc175437985f6 0xdee17d837a85d7) (w 0xca2193c2f7064d 0xbbc18d432985ee 0xdd617983748637 0x432076c0ed02e5)))) (q (q (q (w 0xbc419f40e981d2 0x4c60758130821b 0xd12077c0ef05c5 0x12409e417385f2) (w 0xb8e0ef82e6827b 0x1a173c1e107d9 0xef4003433f8776 0x3e61e880f8800f)) (q (w 0xf3a1a2c3eb0791 0x118c1ed43bb87d6 0xf2623283de877b 0x1a19fc45b067d) (w 0x105c0f34007887e 0xf361f183cc83cf 0x521e7c3e307b1 0x3fc00a40f181e2))) (q (q (w 0x3de07b801481ff 0x52073c0e70029 0x3d400a40f381e6 0x3f607e801481eb) (w 0x521e8c4d10029 0x13a400a43d989be 0xf7e272801487b7 0x521f1c4af0029)) (q (w 0x138c00a43eb89d6 0x5623b801487db 0x422006c00d0211 0x4c08440118022) (w 0xbb40f180ee8027 0x42617a82ea81df 0x18c20b9c22102e5 0x10341fa4221842a))))) (q (q (q (q (w 0x404194835a85d7 0xbb630c845f029e 0x3d2194c3a109e1 0xf4a20bc011001a) (w 0x8b2189c313062a 0x17c415443158bb2 0xd6c0a7845e887f 0x1ec07b435b86aa)) (q (w 0x654032445b8102 0x32c05f80c3009e 0x117e10a84f4832b 0x44009800d0991) (w 0x119600580b488c7 0x11de0bf807b0345 0xa12112c31d0449 0xbac15144af83fe))) (q (q (w 0xcd410a834689a3 0xa8c209842c89bf 0x138e10a81f905fe 0x173c23381cb075d) (w 0x93c27a82150546 0x141c156836d09ee 0xcb41d644e58652 0xcb623482a306be)) (q (w 0x13c41d284e50a05 0xaec27c82c30962 0x7cc160850b0a12 0xfe411642c389fe) (w 0xb0c210828089cb 0x13fc0f9826504d2 0x173c22f82a28587 0xab4117834b0882)))) (q (q (q (w 0xe9428182dd066a 0x93c285850509e2 0xb8427184f488bf 0x140427883a50a06) (w 0x13dc127845f0c52 0xaec27c82c1055a 0xe3418783290a0e 0x7cc134826d0586)) (q (w 0xfcc113445f89fe 0xcd410a85b10696 0x13d427883a50a06 0x7d41c6830f0a0a) (w 0x18a431041f584fe 0x142c132845f03ea 0xb0c15d84f90582 0x13fc0f9826904da))) (q (q (w 0x20403d84c883eb 0x9fe0fa82d884cb 0xe0215dc01d01e1 0xdb415b81cb0782) (w 0x4340f3843c8587 0xd2e04080ce821b 0x8a413c803b08d9 0x104420783f90bae)) (q (w 0xfce1b6850a8783 0x32c04d83c10551 0x7dc035806d05c6 0x13f413b827903f6) (w 0x13d427b824f098e 0xfce1cd83f28783 0x11740d784f10702 0x142412f83c107fe))))))) (q (q (q (q (q (q (w 0x8bc14c8495050e 0x9fc14981f505b6 0xca428384ff03e6 0xcf419d83d283eb) (w 0x13e41d384f08527 0xa5c13f41f583ea 0x7d627f81f303ea 0x32a13fc31d0c4d)) (q (w 0x7c14242998842 0xcf627f84628677 0xb1e16382c903e5 0x32604d803b0191) (w 0xeb2164c0e30929 0x83c1ab4335866a 0x21c25743c186b2 0xf4e2e282cc810f))) (q (q (w 0xac1db443d875e 0xcd61b6833488bf 0x82618682090611 0x68a0ffc1ff0505) (w 0xa1c16e430980b2 0x11b60fc827688c7 0xd6a257c3a50a05 0x6020f4c1e9063e)) (q (w 0xc7e0d381a50312 0xe4208cc0810232 0x81c31344c7850e 0xc8c0c944e9860e) (w 0x117c2b144eb83d6 0x7ac107819288bf 0x3e41de81308327 0xef60bd81a68263)))) (q (q (q (w 0x7d60f581ef03e9 0x32a236c24f08d9 0x8340f444ff8136 0xb3e10f82ce8ac7) (w 0xdd22d8c5b30599 0xc2a1bac1e708b2 0x1fc140430b861e 0x8741aa445984ae)) (q (w 0x1dc0d1421d86b6 0xf861f080ec86b7 0x9722d9c07b0195 0xfbc168461984c6) (w 0x1886203845487df 0x8fc07d821f069d 0x18a61278278843f 0x9f2318c24f04ed))) (q (q (w 0xb6a2f8c2a30be2 0xe4214dc29b0baa 0x9b40f9437786ee 0xa6e14d82dc8bab) (w 0x18ee10a84d10441 0xe3c31ec26b06f1 0x69403d81808c7f 0xae421e46418342)) (q (w 0x190e03b80ce887b 0xd7c1b0824d01d9 0x3e421183dd01de 0xc6418b8293077e) (w 0xdfc2dc81cf039a 0xdb41d78335075a 0x106c2348419089a 0x13da077c41d07d2))))) (q (q (q (q (w 0xac422541cd8516 0x9360b6815a839f 0xa4e318824f0be5 0x3320b6c16d02b9) (w 0x8ec20f4317814e 0xb342e882a28633 0x7e418a846c866b 0xdfe05580ca862b)) (q (w 0xeb6127843f08d9 0x2fc06081510071 0x158c112829e8073 0x8f423d40c184d2) (w 0xb6c06080470a3e 0x7e4117851b05ba 0x1c411682290a26 0x14442e5821500fa))) (q (q (w 0x13bc28c803b0036 0x113c1af407d8a3a 0x4040b486008183 0x89630c828282a3) (w 0x69202bc05701e9 0x3c40af4269822a 0xc3c180429f81e6 0xcc421a8426877f)) (q (w 0x7c30a441f860a 0xe3a211c2850502 0x7c18643bf877e 0x1ec2e3443f803a) (w 0x1466068844f8102 0x6940d0808100ad 0x27403080b88a37 0x2760fc822a80c3)))) (q (q (q (w 0x32a28fc23d069d 0x18941534563814e 0x3426745b98562 0x33a2e8c5310022) (w 0x185603a85f38096 0x56a175c2eb0451 0x112a30cc1390092 0xc415d46258512)) (q (w 0x112a0adc15b02b2 0x85429a42bb849e 0x191600985d08c63 0x56a323c13901e5) (w 0x8ec2dc415b82d2 0x1dc06545b9842a 0x192e2d883808c93 0x17b611d82150bd9))) (q (q (w 0x16ca100c2090401 0x562104c1a700b2 0xb3a326c129024a 0x93c312464f8562) (w 0x16ee2dd84108c4b 0x194601d85ed0a21 0x18e61fa824f0c71 0x194e0af81350281)) (q (w 0xe0a0a8c34302a1 0xb4420e83e90616 0x7fe28481ff088e 0x13dc22381f90bdd) (w 0x7c0ff85010506 0x3320ffc03b003a 0x1dc03a80710b96 0x92422540718196)))))) (q (q (q (q (q (w 0x143430a84ca80eb 0x1552185c07109de 0x1312225c23b047e 0x57a262c2af0562) (w 0x16e429546558226 0x14d4293847d096a 0x26c05780b10caf 0x2ac05686568cb3)) (q (w 0x16e42f346578136 0xfb426983e3099e 0x26c32c8657002a 0xac4167834e8b73) (w 0x14ac188823f01ca 0x14dc299847d096a 0x2ac05180ad0a76 0x12d4327852a859f))) (q (q (w 0x39405280b1069e 0x11f42678311047e 0xb3c29d85370a66 0xd3e321830a859f) (w 0xd0608383410c01 0xc440b3823d0849 0x14a40fc83410a6e 0x4540a985330846)) (q (w 0x149c29d81a70216 0x14f40a885368683 0xa9c18182b70622 0xfd41fb840d0852) (w 0x108c29481f9045a 0x26c08581150a66 0x1c401d810700ee 0x149c18581b90a76)))) (q (q (q (w 0xd0429a8215034e 0x11f429384b50a56 0x28c02c80ad00b6 0x11c0da81b90156) (w 0x1c41a7830b00ee 0xd3c025804901fa 0xb0c1cd850a81fb 0x7d40338093050e)) (q (w 0x141c25885090352 0x21e043842280cf 0x7fc27b828700ea 0x13ec158823b0c4a) (w 0x90c06c850700ce 0x11400e84f508f2 0x6c404d81a90032 0xc2c0dc850900ee))) (q (q (w 0x2bc264862f09f2 0x13c405384b10156 0x661a780fd00e2 0x11605585310025) (w 0x17ca033c04b0bc9 0x2bc2f2833d00ee 0x1c400c80450ba2 0xc2c03b81b50362)) (q (w 0x116025815c8033 0x33a038c155034d 0x4542784075810a 0x16c0d380750846) (w 0x18dc04285e500b2 0x8ec2f74075810a 0x36611f84488127 0x1d604280750195))))) (q (q (q (q (w 0x6ec0898189034d 0x13c207ec01909e2 0x1160948125008a 0x13ec28280e101b1) (w 0x142424a84790a02 0x1d402280fc81b3 0x194c2e840fd810a 0x6cc27881130096)) (q (w 0x24005804501fa 0x15c2022c50d00ea 0x12400a40758156 0x89200ac04b008e) (w 0x34207ec461004a 0x54604181258096 0x69a0d8c4e50821 0x12c2e541b58226))) (q (q (w 0x33404184ca8373 0x20e03a81b9019e 0x19e0428067019d 0x19c0ffc0af0195) (w 0x11403a8083010a 0x20e0df80ca80cf 0x72405780fd0bc9 0x66404280750106)) (q (w 0xe841d3806709de 0x8940434083808a 0x2bc05985e5003e 0x20c1de82430196) (w 0x11403384ef010a 0x19c2778085019e 0xcc00f85e48107 0x179423081a6810f)))) (q (q (q (w 0x21c2e080af0382 0x21e03a8085050a 0xa6207ec0750089 0xe8412e429980ce) (w 0x69c012828304c6 0x2bc05981c10bca 0x20c04380fd0532 0x19c02284ef010a)) (q (w 0x19e268822c808b 0x131425d82b90afd 0x21e30685568107 0x3f6247836d0915) (w 0xa9a14cc4030c51 0x71c0af41b18362 0x13bc30a8496838f 0x3342ef85ca8617))) (q (q (w 0xc2e18584cb092e 0x17b219ec0af0199 0x2ac06640db81b6 0xd3e0fc80928683) (w 0x100e27781b90199 0x132c0678021038d 0x100c27781b909de 0x100e025815e8373)) (q (w 0x14521a0c3410371 0x1f2070c0e10ca2 0x145429082150c72 0x38403ec5170a26) (w 0x11ec28880750616 0xeac2778341008e 0xe941d0851d074e 0x3860dc80ab0196)))))))) (q (q (q (q (q (q (q (w 0xb6c28b82af0a29 0xab405f80390446 0xe9c065804f01c2 0x11c0dc80ab001e) (w 0x148a01cc4ef0682 0x1f201cc0390736 0x147428a82b701b6 0xe941d383a10196)) (q (w 0xe4259839b0a46 0xec0dc80750156 0xd04023847b0a22 0x20c25e403989de) (w 0x1d61178462809f 0x15c00d802102b9 0x7ac03181e88043 0x18e10a82a680af))) (q (q (w 0x3e203ec0c105fd 0xc840f9408387ba 0xb1c0ea83b4817f 0x36e12785f08183) (w 0x252070c44709f5 0xa3c24c40958032 0x3c428d41b98a76 0xa2414784a283ab)) (q (w 0x12ac145858083d3 0xa4424f41e983d2 0x1ec10442238abe 0xb6410785d48413) (w 0x91a046c2dd011a 0x91e16b81eb03de 0x7a60f482230ad9 0x86615e82190555)))) (q (q (q (w 0x68c024805d0bc9 0x2142e081510502 0x574019815882a3 0x18a431083628447) (w 0x2ac2f242a7849e 0xaf604285c1015e 0x102a163c07b0c09 0x2ac07842d783f2)) (q (w 0x16ec15442db815e 0x5ca185c21505c2 0x214227414f829e 0xc86009841682e7) (w 0x14621a0c1ed09d5 0x2c08c43dd8b82 0xbce17983748233 0x302046c2f70119))) (q (q (w 0xbbc18940c1820e 0xc4e298864485df 0x73a19dc01b0675 0xec30741cf849e) (w 0x344004846486eb 0x5de03d81768817 0x189220bc2150629 0x17430b4425855e)) (q (w 0x17602281a30bca 0x111e2ad81f90b31 0x16ca101c2030505 0x5fc0d342838146) (w 0x1ec079444f80f6 0xd3e1a7848c88c3 0xb5a231c03502ad 0xab431542d78472))))) (q (q (q (q (w 0x5de0bb801288cb 0x125e2cc83110b55 0xc2603d83090b65 0x3c2251c047019d) (w 0xa7a255c51b0226 0xe3a259c07b0102 0xc442d344bb832e 0x4c14f44bd8b2a)) (q (w 0x806100830c898b 0x33a265c07b01a1 0xdb42b744d18092 0x85419844e58ad6) (w 0xbb611782ec89d7 0xe0a289c0450345 0x109427645178b62 0x1e40d1442587b6))) (q (q (w 0x4400980f68a33 0xc8217ac2f5001a 0x4c078451d82ea 0x99e13383788abf) (w 0x15c62d2836d0b45 0xd3623583b90699 0xee60e881750391 0x422077c0ef0599)) (q (w 0x6c0d2457f874a 0x5d41bc401d803a 0x2a41dc437982fa 0x72402a81a28153) (w 0x93c27143b982f6 0x160603f81a289c7 0x16ae16685c50885 0xbd22d8c08504d1)))) (q (q (q (w 0x3ca17ac1b3036e 0x134a2ddc013001a 0x153c0098011001a 0x138e17084e28a9f) (w 0x14cc29584170a51 0xeb220bc5350a72 0xac426c45c5842a 0xdea2e5c3e309b6)) (q (w 0x8542c8426b84d6 0x1756115822903f2 0x18642f6c2c70955 0x17ce023824c8bdf) (w 0x3b2300c35d0c81 0x4d417a40838106 0xbd602380cc826b 0xd6a302c0a50081))) (q (q (w 0x1c41ee435b8032 0x35c21e407182e6 0xe3e18e838e81af 0xf760b5816909ad) (w 0x147a21ec30f08e1 0xe2416c447182ce 0x1dc26884aa8713 0x684111802089a3)) (q (w 0xd8a010c11504d2 0x1cc2e344d785c2 0x446096811080e7 0x4b60c5818f0341) (w 0x190228fc30f0c69 0x78413e460d821e 0xabc1d7460f83ba 0x11fc11c84888c43)))))) (q (q (q (q (q (w 0x9b41bc444b8896 0x11fe00885ba84db 0x13d4283846d0a01 0x10641ff85bb89f2) (w 0x169415785788c4b 0x123c15784828c5f 0x18d618e8392891f 0xe42093c1270349)) (q (w 0xf2c050463786f2 0x39423a433f867e 0x7442a743cb81ba 0x4c1ef41d1896e) (w 0x182a25bc011001a 0x262305c1f905c2 0x52423f4099824e 0x4400684d8824f))) (q (q (w 0x162c25b40138026 0x4e2b98012896f 0xdda31cc2910a75 0x18e424c43778366) (w 0x15b427283ae8c73 0x9bc03246458ade 0x185a032c0bd0186 0x960d28285004a)) (q (w 0x2f6008800d0abd 0x1e428c83670501 0x126414585288187 0x5cc14c84d884df) (w 0xa1603d806b07b6 0x15a1b3c0850a25 0x7b40c9405783da 0x176042805c8327)))) (q (q (q (w 0x432075c0eb0261 0x8340c9410d85e2 0x64e04084608263 0x83619d801f0449) (w 0x172c2e382bb07b5 0x2bc04d82cb0bce 0x87e188821e844b 0xaee211840b0c2d)) (q (w 0xc4184801d0bc9 0x214178c0cb019e 0x1034304832c8677 0x102e0fc8526865b) (w 0x14a2153c2e1054d 0xadc25a41b98372 0x7e42ba440d8a56 0x1502230c27b0c52))) (q (q (w 0x5ec07a45138c1e 0x16641b6859481eb 0x192c07e857105a6 0x125c1b684bc85a7) (w 0x10742db83e90706 0x18bc07dc0fb047e 0x14b2169c2d3091e 0x14dc299847d043e)) (q (w 0x14a4144852c843f 0xf821f4c21f0707 0xdb406b4007800e 0x142c27d84950962) (w 0x145c29640d78a0e 0x12415e43e18a76 0x5ec0d284ab0226 0xaf60428367008a))))) (q (q (q (q (w 0xfba20ec17906cd 0xdb41888291047e 0x14cc24c852d08fa 0x40c306423f8a72) (w 0x123e049847c87df 0x3ba1c1c3830a75 0x11419d40ef8572 0xcee099847e8573)) (q (w 0x14ec29e823f0a6d 0x125e0878222847f 0x95225ec17f0b01 0x6bc249425580fe) (w 0xb2c0d780d88a2f 0x17f406b40d9892a 0x132416580d90c0a 0x16ca06bc2cb03d2))) (q (q (w 0x13c406b80d98156 0x67c0e981c881af 0x1864091815f02de 0x146605780490272) (w 0x145c19ec0490679 0x35c16581e905a6 0x110c25442d3874e 0x12b60d781d9095a)) (q (w 0x334112c0a70449 0x11c1d382cb03d2 0x15c2169c0d705a6 0x112c2db80fd01f6) (w 0x2ac0d480d1008e 0x7a416982c700f6 0x5207dc0d70596 0x38c24942d381ca)))) (q (q (q (w 0xb4c06680af0897 0x35e06b80fb01b2 0x181407dc283099d 0x14e411f80ef096a) (w 0x14dc2978525099a 0x35c16581e90a7a 0x8fe071849881df 0x90a06bc0d701de)) (q (w 0x35a077c17d0c3a 0xe7c29542438742 0x6bc18883e1055e 0x14f429b85330932) (w 0xb2c0f482430596 0xe8411f424381ae 0x187a06bc0d70486 0x35a121c17b00fe))) (q (q (w 0x177c26440d78572 0x33a0ffc07703fe 0x13b41b68445002a 0xb1c2f483db07b2) (w 0x560ff801900ee 0xc4616385e907bd 0x7fc00a801900ee 0xb4c067401581ae)) (q (w 0x26408d41ff80ee 0x1dc1438019034a 0xb1c2f485e48133 0x6400a809900ee) (w 0x1e42f2401581ae 0x561d080148133 0xa1c0a8411b89e2 0x59c22283e9059e))))))) (q (q (q (q (q (q (w 0x1dc251847d01ca 0x14dc299853906da 0xb4e16580190a7a 0xf4e15783d30c41) (w 0x5406b82d30235 0x11f40b3821e8237 0x11dc25181ff043f 0x13c400c853700ee)) (q (w 0x46c00a80d70596 0x14a400c80c285a7 0x46c16982870512 0xef200ac0d7002a) (w 0xa62061c17b0c3a 0x17a42e340d78562 0x7a400c8077058e 0x46e15e82cb0512))) (q (q (w 0x149a00ac39b0029 0x12640d784490472 0x128c10f42b18a66 0x13c416582b100ee) (w 0x59c167421f802a 0x1dc0a884a308fa 0xa1c31c83830032 0x28c25a41518596)) (q (w 0x8fc06e864903fe 0x542788151043e 0x1ec19e83de802b 0x17a41bf83de82a3) (w 0x5429b850502a2 0x1ce03c8072802b 0x1e605580a707c5 0x14a20a8c6490925)))) (q (q (q (w 0x87e14382890502 0x2b605681730bc9 0x1ce02a80730925 0xa0605280770921) (w 0x6ea04cc0990925 0x75401480ff0112 0x38c0a840298132 0x16c14182ba8133)) (q (w 0x14a40b98029015a 0x3fe0ff844a815b 0x169a0a8c0150a11 0x1dc0f480d70742) (w 0xaf42f4856d00d6 0x35e0a880150596 0x130c2f486050a31 0x35e0a8801501ae))) (q (q (w 0x5406b83a70af9 0xec023834e81af 0x6406881e90ab2 0xaf4163807b0ada) (w 0x165c06b83eb0596 0x17020a8c151002a 0x2440dd41d58092 0x69c02f810f0322)) (q (w 0x5fc12b84bd08b2 0x54429d407f80fe 0x35c29d4091802a 0x2ac1f540d7802a) (w 0x246048801501ae 0x35e1b4839504d5 0x24600a80910a75 0x1234141860507d5))))) (q (q (q (q (w 0x24406e80e50986 0x18941664015802a 0x24616580e109ee 0xe84048858309f1) (w 0x85418c409187aa 0x13dc27a847903f2 0xb2c28080e10a06 0x31613880c481c3)) (q (w 0xbdc17c824506a9 0x5a400881ed03e2 0x12430c80a90246 0x24430280e10272) (w 0x155a070c2cb002a 0xe94070415183f2 0x2a40b4801281c3 0x4e402486190246))) (q (q (w 0x5404880e109f2 0x7ac13182028027 0x3bc211809184ba 0x3c2e081d5010a) (w 0x10c12640138026 0x132403d80c28153 0x3be12784d681c3 0x1752070c01301c1)) (q (w 0x139404380fd0476 0xec02384ad0c96 0x106c06885eb08d2 0x3f616682850832) (w 0x3f415785b309d9 0x4c1cd811b0c92 0xe9407082bd01c2 0x24c24140e18742)))) (q (q (q (w 0x3440fc803b008e 0x46c03d855d0a9a 0x13642ba84f9057a 0x13c2009c0e10026) (w 0x5442ca409387aa 0x185a070c62904f6 0x4c27840918122 0x24e009809281fb)) (q (w 0x192a08dc16b092d 0xabc1e9812383b2 0x54629c853d06da 0x344293803b082d) (w 0x14a414484cf00f6 0x5420bfc0130126 0x14a40bf8289072e 0x176049805d0026))) (q (q (w 0xec02381f9091d 0x14a403d80d10a4e 0x17429984cf00fe 0x5fe009809301fa) (w 0x5fa03fc07f0051 0x17403f85290512 0x176009809301fa 0x1fe0b5810f02b1)) (q (w 0x4e009805d0a55 0x17612a81d50051 0x13c4049c3a70025 0xdb409185aa81fb) (w 0xc3c20582fe8247 0xaac1b3821d0a52 0xd7c1b0824902e2 0x117411785af089a)))))) (q (q (q (q (q (w 0x12640d783810b6e 0x48c17082ad0c92 0x14e429e853506da 0x4c04983a30a66) (w 0x1742944123802a 0x48c14380930512 0x4c1cc801301fa 0x81c105809680bb)) (q (w 0x4c1cf805c8127 0x171a02ec0af0027 0x26c05584d9084a 0x25c0558028812f) (w 0x14aa02ec01300ba 0x214048409782a2 0x17602e83a881fb 0x2cc091c0b106a1))) (q (q (w 0xe9402ec01300ba 0x14a204bc09702a3 0x3c04b828901fa 0x16c01440fd82a2) (w 0xa442948073043e 0x4c07e80970512 0x17602e83a302a2 0x4c05780290449)) (q (w 0x171a039c0130156 0xa2400980af0052 0x2cc00980ab00e6 0x2a42dc40738026) (w 0x2d401a84f1012f 0x174c03980150026 0x12d2054c0730026 0x14a429c852b039e)))) (q (q (q (w 0x3c13980ac816b 0x87c04d80a3016a 0x4c054805500b6 0x3e02e839700e6) (w 0x3e007839900b9 0xd404b405d8742 0xbb2039c4cf014a 0xdec2db81eb03de)) (q (w 0x68c1b582fb0352 0x16402a805b06d2 0xa24278839500e6 0x3c00980150a52) (w 0x13c2039c05d01a6 0x10742e8409780ba 0xa401a811b02b6 0x3c04b80730026))) (q (q (w 0x160200ac05d002a 0x16402d845901ae 0x3c0098073002a 0x3e007839d01a6) (w 0x4e06580770591 0x10407280e308e5 0x16cc065809900ee 0x4e009800e802b)) (q (w 0xa605780dd00f1 0x33c06e80e30501 0xa427840318062 0x3a009c013001e) (w 0x11c1e54015802a 0x3fc02a80a3019e 0x4c00780150062 0x57c094833a801f))))) (q (q (q (q (w 0x2c106401382ba 0xa60d782c2802b 0xc606a80df08e9 0xd32023c04902bd) (w 0x72c235405582ce 0x1761d9838c80b7 0x1ce05580af07bd 0x15204bc3a70a61)) (q (w 0x35425a40558396 0x8541e340998932 0x15611e80548153 0x2b610a82eb0545) (w 0x1952043c0870ab1 0xfc17340b58036 0x8841168233007a 0x5201ec1f9042a))) (q (q (w 0x15fc10040158036 0x843208149016a 0x602010c11504d2 0x12aa029c18d00a6) (w 0x6403b86070bd2 0x44c0bd80f081a7 0x20a06bc1a50346 0x20e1b1835f030a)) (q (w 0x27604e85d908d9 0x34206ec1150619 0x1a402f40df838e 0x854033405f84b2) (w 0x3961b6861a80d3 0x3c60a2818501d5 0xaa207ec2b90071 0x3426240ff849e)))) (q (q (q (w 0x17d4070400d8022 0x68c085806b0602 0xeb208dc18b025a 0x16d2064c3150192) (w 0x9fc24241498b9a 0x56e127827c82a3 0x59e0058081063d 0x18d20b5c18f0975)) (q (w 0x14320bfc38f0c7a 0x8c41f841818072 0x1774314418b846a 0xc420c6c28b05a2) (w 0x44c08784b7031e 0x6ee08980728323 0x7e415b824f00d1 0xec1d385550af2))) (q (q (w 0x166c15e80d10ad2 0x6ec1d085a3074a 0x164c0c881d30982 0x1a61cd85a5022a) (w 0x4cc0e481990621 0x3420c8c0690226 0x64428e81c902aa 0x1cc034810f0b16)) (q (w 0x53425b40698226 0x6460c781590c9a 0xf7a064c2150191 0x1a40d3817b0806) (w 0x4941ef41998bd2 0x69c2f4817b0382 0x17da034c0690332 0x18641ef4125887e))))))))) (q (q (q (q (q (q (q (q (w 0x666034807b0102 0x5ba094c4b70252 0x4e4111815f0086 0x6ee25980688087) (w 0x6ec00d807b07bd 0x40c034819d0086 0x31c0e4401b8252 0x6742c580130322)) (q (w 0x4cc08280690336 0x1cc0e440138036 0x1a405a815f033e 0x4c1dc83df0092) (w 0x12ca00dc069016a 0x54c0a6816f0082 0x6fc0d0810f0332 0x4c034801b037a))) (q (q (w 0x1a409c81928027 0x18fc1c940138026 0x10e03d83bc8037 0x77c0f1832f0a8d) (w 0x7ac108863680d3 0x5d40be801b064e 0x5640b4832080e7 0xde203fc17500fe)) (q (w 0xa541c8826d048e 0x5f419080730042 0x66c301807f02ea 0x57a010c19f0272) (w 0x98c1c840738386 0x56a05ac26704b6 0x4c282410383f2 0x3d604080f48253)))) (q (q (q (w 0xde203fc13900fd 0x192062c26d018a 0x1dc0bd81d3006e 0xc9419080f5015e) (w 0x66c301817d0036 0xa6427c406582ea 0x13ec018850709ee 0xe9c0278041092a)) (q (w 0x1dc0cf807f00d6 0xc60be8085015e 0x66c30180f5052e 0x13e2027c065050e) (w 0x13dc2818501054e 0x7cc14e82190a0e 0x1ac0b8804f050e 0x5ec05a80af00ee))) (q (q (w 0x2140cf807f0646 0x180c00d80f5074a 0x5f40cd817502fe 0x12540e684fa809f) (w 0x1fc03b803100cb 0x180c07a8085033e 0xdc06240318336 0x7d4018403783a6)) (q (w 0x13c1c88379006e 0x5f400d83250642 0x66c301807f02ea 0xe6c07a80af033e) (w 0x8e4071818c8063 0x13dc28284f909f6 0x1ac27a84950a0e 0x5f40188077010a))))) (q (q (q (q (w 0x11e09c8046806f 0xde07a819f006e 0x18a4027c61308e1 0x16542ba8551090a) (w 0xbfc170848680ff 0x10141e1842b08e2 0x154a05ac46103f2 0x2d605a854d054e)) (q (w 0x15ec245804f01c1 0x13e03f80b50aae 0x8200dc39b0035 0x4e40ab812b0736) (w 0x3d40578041033e 0x6c1c2808c8043 0x5f40ba819b006e 0xe44143804e80ff))) (q (q (w 0x5d400d830f00fe 0x66c07a80af0082 0x4a40b8817d00d6 0x42400482010062) (w 0x5f40cf80f5010a 0xec01084f6809f 0x8f422085eb0452 0x1574240821508e2)) (q (w 0x13c2b385690a96 0xdc020801b061e 0xc40cd817502fa 0xe9407a80af010a) (w 0x8f4115401b874e 0x2421f86528043 0x71a004c1150402 0x149c055829f0226)))) (q (q (q (w 0xc606884f50a22 0xc402580d909a5 0x17a428884f50a4e 0x149a018c52709ea) (w 0x1ec26985e30bf6 0x13d428880310102 0xa3c1c88558806f 0x5ac043404f850e)) (q (w 0x46c200830f065a 0x65c15b804f0c52 0x15342a781d1049e 0x154c1d3814b05c2) (w 0xe6c1d281c90ab6 0xdc087819f033a 0xe842fb85570aa2 0x12742f180af0272))) (q (q (w 0x20403d807709a6 0xaf42a5803100d6 0xc627a85110a4e 0x6e0d0801b0349) (w 0x1e201bc08101a1 0x2c121404f815e 0x1fe0d8803080f3 0x30a033c0670061)) (q (w 0xb5c018400b8016 0x2361858030810f 0x14b2007c37d001d 0x6bc29d40b5847e) (w 0x72c29e40c38932 0x5c42ed40c5896a 0xd7416f82e906c6 0x3861b5838e81b3)))))) (q (q (q (q (q (w 0xc9a07ac3890769 0x2fa08dc20f06a6 0xb6416282c1020e 0x2fc08d82dc817f) (w 0x17616c805d0202 0x18cc18784e30909 0x18ec0a840bf86aa 0x123405f822f0262)) (q (w 0x173c19984670886 0x42412782a3068e 0xcac1d583a10916 0x122a05fc481042a) (w 0x122426f824f0742 0x11e415e8481017e 0x72c15b847b08fa 0x48408e8300817f))) (q (q (w 0x41e218831a8203 0x2ac08dc04b07b1 0x14042f480cb019e 0x72c25f411d8a66) (w 0x1cc0d341218b32 0x4a61d080c480e7 0x4ae03d808107c5 0x12c424a80290a11)) (q (w 0x119c22185088053 0xa8c28285cf063a 0x17f410a82b709be 0x4c61d585030962) (w 0x7c01180df0231 0x37e08a80dd0402 0x4ce28683a10a41 0x6a406180e10a6d)))) (q (q (q (w 0x119c0ed805b075e 0x13ac21d8433078a 0x14d425a840d0132 0x5842fb812f0272) (w 0x3dc11180490252 0xc4150808100ee 0x454084844f05be 0xd942ed405b8756)) (q (w 0x14e202dc10900b6 0x4cc02d82e5074a 0x30e194850680b7 0x5e42ed405b80b6) (w 0x494011811108fe 0x45410080090c46 0x262e182f701ba 0x49a070c0450b61))) (q (q (w 0x4440ae85db0312 0x188c092801f0046 0x170c17b80e10402 0x16c061811501ba) (w 0x38406f401f8266 0x15c0f480288047 0x13a431385050682 0xd74281813109be)) (q (w 0x12c415b84f7049e 0xe94014c3ab0bfa 0xd7401184f10032 0x24a02bc031003e) (w 0x1dc1ad81eb0bfe 0x4c40148627060e 0x13dc1278057074a 0xd7401184f10062))))) (q (q (q (q (w 0x3f42784029803e 0x7c1ae80230052 0xa42bf84f08053 0x56202bc01f06ba) (w 0x3940b0853b026a 0x11341e2845d03b6 0x126412780d908ae 0x6a406285290132)) (q (w 0x42409e845b0032 0x3da02dc3ab06ba 0x16c2df83bd0096 0x38409e851b08b6) (w 0xa40848057022a 0x7e0c0801f06ba 0xe84014c1090045 0x12c0a04057874a))) (q (q (w 0x5b423e405b81ee 0x8b40c5803f0a6e 0xcfc1e681fb044e 0xfec20980630142) (w 0x13ac12582510872 0x1242fb812f086e 0x2416f805b0056 0x14d40148215089e)) (q (w 0x14bc26681150062 0xfe07085290a4a 0x9f2004c2e50011 0x85c19f81fb00de) (w 0x101c20982a3054a 0x3dc06c804d08aa 0x8c08c824f08b6 0x6424c80090a72)))) (q (q (q (w 0x14a401f813d0a36 0x38402b84cd0a4a 0x2605b8031022a 0xcd2011c3a509e1) (w 0x9e201fc4fb00ca 0xec03580ad00ea 0x16e05383170196 0x16c27d80e3007d)) (q (w 0x93c151840f0bae 0x85424a84f109ee 0xca428380fd0062 0x29c32480230a06) (w 0x13c2004c00909e2 0x2400f40238ac6 0xbc13240098302 0xc5c32480cb032a))) (q (q (w 0x13c427d80a703ea 0xf5402584ce805f 0x12c1a5403f819a 0x19605284cf00b7) (w 0x45402b8209007e 0x2415682af005e 0x192004c01f0302 0xdc267401f8146)) (q (w 0x3ea01bc01f0996 0xf5428680370096 0xf5200fc50d003e 0x18ac1104037814e) (w 0xab415783f909b6 0x85413e85f1080a 0xf6c1f681f9049e 0x1ac03d808102e6))))))) (q (q (q (q (q (q (w 0xe841d280cb0062 0x15e00f8037014e 0x46a032c039003d 0xdc02b83170506) (w 0x7e004801f00ca 0xf640fb81fb08bd 0x1ac03d808101b6 0x1841d78371023a)) (q (w 0x10542e783bb08ce 0xd1c15180d5066e 0x34c15b8215094a 0x12fc2ca85910bf2) (w 0x15142c284dd0242 0x2401882a10aca 0xe841d582bd003e 0xdd42f84037874a))) (q (q (w 0x10f4181405780ce 0x10a408581530762 0xfdc1de801308d2 0x8b41ed805507ea) (w 0x128c01d804b0916 0x72c01885e901a2 0xcdc14682f280cb 0xec41d7827b035e)) (q (w 0xf1423485d703b6 0x19e1fe83f507ee 0x19c11082370079 0x7240a581d70306) (w 0x57c0b0848b033e 0x12409c86190082 0x1ac03d808107b6 0x92c2c684e700ca)))) (q (q (q (w 0x85402b81e1049e 0xadc1d0801f0756 0xdc0fc80d50396 0x23c181403d8062) (w 0x42c0ce836b0b3e 0x11a40af83af0886 0x100402481390856 0x20413e83ed080a)) (q (w 0xc40fc806b00f6 0xec4146810c8083 0xfe423480270042 0x10242028401068a) (w 0x272010c03104fa 0x1bc171828d046e 0x2f412f81430042 0x5540e4818f00be))) (q (q (w 0x1340bd83bd021e 0x12c24381a907da 0x34425180d70076 0x84c10b80410bd2) (w 0x16242ce824f00ae 0xf427085470b0e 0x7c01882a103f2 0xdc1d283a1057a)) (q (w 0x8604481cb056e 0x20c080816503b5 0x10ac22880bf00c2 0x103c2f983c50776) (w 0x4bc0a284150822 0x90415183470026 0x3540e582b709be 0x9e018821505c2))))) (q (q (q (q (w 0xf60ac851f06ad 0x65c322810b077d 0x724234812d031e 0xf740ed817507ca) (w 0xcbc199803d02c2 0x15ac170842b0b7a 0x7f420f403d857a 0x3e4075810b076e)) (q (w 0x59404f837302b2 0x76c03183af02c2 0xf41f3841108de 0x13542a085610396) (w 0xdc1d0856b05c2 0xadc02a8013042a 0xe941d582bd0ace 0x70c03840418062))) (q (q (w 0x58c0ed404d8272 0xe8401e804107ce 0x13410a81cb006e 0x159c15b80550026) (w 0xc41d283ab057a 0xcbc19c80ea807b 0xc04213843509d6 0x42c0e4816b061e)) (q (w 0xf7400d802b02ea 0xb1c2f7856d0956 0x6a40d781ab035a 0xadc02a8013007a) (w 0xc410a82e101aa 0xe942b3802704a6 0x15ac01b856109aa 0x127c15e804d0742)))) (q (q (q (w 0x4e15e848101a6 0x129c127821500ad 0x124200dc0310952 0x4aa00dc01b056e) (w 0x18b2013c0cb07aa 0x10bc21a84290152 0x8b40f383f507ee 0x32401d828d051e)) (q (w 0xacc15a82e101a2 0x8540fc824f00ae 0x84013402b8062 0x7c01881f90036) (w 0x192401b83a50742 0x6c00984b88037 0x4e15e801f05ea 0x2bc027812b0369))) (q (q (w 0x69c08982da8037 0x9e0fc80da8043 0xfb41ed821502e6 0xadc010806b0102) (w 0x2ac05781c50036 0xe841d280370026 0x4e01c801f0062 0x81417082ef05e5)) (q (w 0x9840c3821b028e 0xc1418183b1075e 0x119c05c80bb0442 0x173c1dd83f90856) (w 0x7e403184150822 0x16cc01f401b8062 0x2e4045827c806f 0x105420783bb0bae)))))) (q (q (q (q (q (w 0xf61278293054a 0x1fc085803b0c21 0xe7429a82150036 0xdc04d803d0a72) (w 0x149426680990932 0x314150840d096a 0xae429481f9003e 0x4c299850d0756)) (q (w 0x134200dc0310012 0xfe286801908ee 0xa1c04a805306b5 0x1dc15c85290526) (w 0x1dc01f84ff0a72 0xae429481f90036 0x4c299850d081a 0x2401882a1003e))) (q (q (w 0x2bc00e84c88027 0x13bc2ef86490c86 0x6e00984f10032 0x924127802509ed) (w 0x13dc30584ae803f 0x740b8810b0122 0x7c0d181a50016 0x13bc01882a101a2)) (q (w 0x2e1ae84f10a02 0x15c00ec215095d 0x108427b81f9049e 0xadc27885010062) (w 0x7e00480130962 0x11427b802b095d 0x24280801f0016 0x125427984fd09e2)))) (q (q (q (w 0x4c06180130036 0x7e00980c28017 0x9601881f90079 0x7c01282b909ed) (w 0x125406a800b0136 0x12c42fe82b70036 0x2428084ef0756 0x542e0400b8026)) (q (w 0x13dc04280790122 0x30c1ae84f109de 0xab4157802e802b 0x6e005801309de) (w 0x1404035801d004d 0x29c06180150062 0x2400984f10016 0x2c011801b0542))) (q (q (w 0x45c20140098026 0x15ec00485a88017 0x4e29c83a70736 0xe840094015873e) (w 0x1284147857c8037 0x7613d827d049e 0x4a00fc2d501e9 0x2429e4023872a)) (q (w 0xae1ae8108804b 0xc7a009c17d0025 0xd7420b402f86ba 0xfe1ae85ba807b) (w 0x59a020c35d07dd 0xd74014404d86ba 0x13e1ae80de8053 0x14e28a80090a45))))) (q (q (q (q (w 0x1562bb80090b41 0x179c1cd800909d9 0x142c00484f880af 0x96012852a80bf) (w 0x17da003c185000d 0xaa030c5db0382 0x3dc10040638b7e 0x134a005c13b0016)) (q (w 0x179c07f83ed042a 0xaa032c09b0156 0xae0258201074a 0xac08a83a700a5) (w 0x18c027402b8736 0xae0158039022a 0xac01cc3a700bd 0xe6c2c7402b8736))) (q (q (w 0x14c404b85730012 0xa6a008c01100a7 0x14c0bb406380a6 0x36029800c80cf) (w 0x1492029c0530291 0x6c292406f874a 0x18542f483d080e3 0x149427980770bbe)) (q (w 0xf2407640758a1e 0x47c074836f07ae 0xc142d6835f06c6 0x1014200842b0c12) (w 0x1d424d828f04ee 0x151429282bd0a82 0x1400081e303ba 0x1524279850f03c2)))) (q (q (q (w 0x1bc014400580e2 0x1be28784f300e2 0x47c0744005800a 0x78c0ee83050b5a) (w 0xd2408340018002 0x4034811f079e 0x10ac2de8227060a 0x1f41af845307f2)) (q (w 0x7840f181df03ba 0x3c2000c07103ca 0x1a41988363023e 0x16f430483050b5a) (w 0x77420284010856 0xc2a181e303be 0xe2a3807103c2 0x5c401d802101a1))) (q (q (w 0x114c1fd8363045a 0xc3c17f842b085a 0x9dc0358287071a 0x41b580030a26) (w 0xaf42a28541074a 0x78c0ef81dd00de 0xdf4279807103c2 0x14fc00285250a1e)) (q (w 0x133c06384628003 0x42c104804d005e 0x14d401182e1060a 0x7e42788037072e) (w 0xc428682b90a52 0x14b405a80868007 0x53400f805c800b 0x18c1cb8003029e)))))))) (q (q (q (q (q (q (w 0x9ec202842b000a 0xae429481f90032 0x9a001c0310a1a 0x14d4011852b042a) (w 0xb641cb82ad057e 0xc143826f0a5a 0x143415c85290062 0x42c04640038032)) (q (w 0xf4295820904ea 0x1240118123099e 0x26c29a803b0096 0x13c401b8397019e) (w 0xae429481f905fa 0x1603580310a1a 0x63429640038006 0xe6400280530a56))) (q (q (w 0xe1c06080990046 0xd641ab822f0716 0x14dc0b483430782 0xae429484f10006) (w 0xe00c84990a1a 0x143401183970051 0x93c046400589e2 0x2c4300852b0216)) (q (w 0x26c29a84ab0046 0xc01b83970612 0xc4c002853303f2 0xae429484f10062) (w 0x171401140038a1a 0x2c429a85330a56 0xdc1cb80050136 0xae429484f10062)))) (q (q (q (w 0x19c14384ab0a1a 0xc08283770366 0x48a001c50d09e2 0x13c4286803700b6) (w 0xe5c31883ac800b 0xd42fb85330046 0x6e403d8081099e 0x14a40188643019e)) (q (w 0x14012852b0572 0x13c428680370136 0xa1c04a81b8803f 0x133c02880c70572) (w 0xdc00f804b0092 0x272013c4f10a1a 0x8c0fc829308ca 0x14cc007852d004e))) (q (q (w 0x31c26780590bb6 0x7c01d804b0092 0x13c401880370136 0x14ac28682b90a52) (w 0x3e29d8005004a 0xe00280250006 0x10401180150049 0x13c42868003036e)) (q (w 0xe6c01c4003801e 0x4f400540058006 0x1416381150052 0x2e001801b0006) (w 0x2a007c3a70005 0xe6c001400b8572 0x7e2f08002802b 0x13aa011c39b00bd))))) (q (q (q (q (w 0x9620284f90b7a 0x9e18285f50205 0xa600185ed0009 0x111c2cc82e1004d) (w 0x9e01880090ade 0x101c13d84c70039 0xb840fc8305085a 0x65c01385750aba)) (q (w 0x72402a814b001a 0x1241cd83a70036 0xc41d280290272 0x1ac15c800b0006) (w 0x14087810b00ee 0x12aa005c2f1033e 0x14163800b015e 0x11c014400b8006))) (q (q (w 0x2e00280030016 0x2ac057808100ad 0x1b4003400d8006 0x3bc1af8017005a) (w 0x114411684eb04fa 0x103c1fc85bd0bae 0x93c10a82e10822 0x39c24983ed00ca)) (q (w 0xc05580af0bce 0x6000803103f2 0xc089804b00e5 0x2c00c83a50002) (w 0x82000c00d0006 0xc00680010026 0x401180028003 0x8a000c0030166)))) (q (q (q (w 0x472003c0030166 0xc040804b00c2 0x3dc02783d8801b 0x2ac057800b008a) (w 0x4003800d0006 0x15ba000c0030036 0x42ae8009002a 0x2c02280030166)) (q (w 0x57a003c0d10003 0x1c03d819d0c8e 0x11427b805b0006 0x16cc2e340078016) (w 0x16c00080070092 0x1e005804509ee 0x4e402d820901e5 0x2426c400d8006))) (q (q (w 0x114015801a8013 0x92009c0030016 0x6c00f803f05c2 0x140400380030062) (w 0x186c1f9801a802b 0x1ac13d83ff08ba 0x4c28081f9002a 0x1c0d48031051e)) (q (w 0x2c00c8495025e 0x34001813f0a06 0x6dc0d98010800f 0xc09b80070a12) (w 0x342003c00d0016 0x34000800704ca 0x99400080ca800f 0x1e00680070066)))))) (q (w 0x12402180090b91 0x16c007839b02be 0xe0018007000a 0x2c001819d0195) (w 0x1810002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872003 : (runProg 5 (evenMask 217) (s1872003,get4 s1872003 0) p1872003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h103 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have good : Claims4 f s1872003 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1794 u97 97) u103 103),Z3718,(R u1 Z11 1)⟩,⟨(R u79 Z555 79),(R (R Z2219 u111 111) u123 123),Z3907,(R u79 Z555 79)⟩,⟨(R u82 Z906 82),(R (R Z2616 u55 55) u59 59),(R Z4028 u23 23),(R u82 Z906 82)⟩,⟨Z1286,(R (R Z3094 u59 59) u64 64),Z4139,Z1286⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1943 98),Z3763,(R u65 Z128 65)⟩,⟨(R (R Z639 u15 15) u29 29),Z2276,Z3930,(R (R Z639 u15 15) u29 29)⟩,⟨(R u18 Z985 18),Z2681,(R Z4047 u27 27),(R u18 Z985 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u125 Z3163 125) 127),Z4161,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),Z2051,Z3826,(R u79 Z328 79)⟩,⟨(R Z720 u80 80),Z2367,Z3957,(R Z720 u80 80)⟩,⟨Z1074,Z2783,Z4081,Z1074⟩,⟨Z1490,Z3333,Z1490,Z1490⟩⟩,⟨⟨Z460,(R u34 Z2137 34),Z3861,Z460⟩,⟨Z795,Z2499,Z4007,Z795⟩,⟨Z1182,(R (R Z2934 u59 59) u61 61),Z4116,Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3559,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u98 Z1828 98),Z3724,(R u65 Z24 65)⟩,⟨Z565,Z2229,Z3914,Z565⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2642 u119 119) u123 123),(R Z4032 u23 23),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1316 82),Z3113,Z4144,(R u82 Z1316 82)⟩⟩,⟨⟨Z159,(R (R Z1982 u47 47) u55 55),Z3787,Z159⟩,⟨Z652,(R (R Z2302 u47 47) u61 61),Z3937,Z652⟩,⟨(R u82 Z1007 82),Z2697,(R Z4054 u29 29),(R u82 Z1007 82)⟩,⟨Z1394,(R u125 Z3175 125),Z4166,Z1394⟩⟩,⟨⟨(R u79 Z340 79),Z2064,Z3830,(R u79 Z340 79)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2375,(R Z3982 u23 23),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1103 82),Z2871,Z4099,(R u82 Z1103 82)⟩,⟨(R Z1494 u95 95),Z3439,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z511 u66 66),(R u98 Z2154 98),Z3874,(R Z511 u66 66)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2538 u97 97),Z4012,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1212,(R Z2962 u123 123),Z4120,Z1212⟩,⟨(R u98 Z1735 98),Z3619,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1839 98),Z3738,(R u65 Z29 65)⟩,⟨Z607,Z2242,Z3918,Z607⟩,⟨Z952,Z2652,(R (R Z4038 u27 27) u103 103),Z952⟩,⟨(R u82 Z1328 82),(R (R Z3120 u123 123) u128 128),Z4153,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z231 65),Z2014,Z3800,(R u65 Z231 65)⟩,⟨(R u79 Z659 79),Z2333,(R Z3943 u23 23),(R u79 Z659 79)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2726 u55 55) u61 61),(R Z4058 u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1423,(R (R Z3201 u61 61) u64 64),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z437 65),Z2077,Z3837,(R u65 Z437 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2460 u47 47) u64 64),Z3991,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2901,(R Z4108 u103 103),(R u82 Z1119 82)⟩,⟨Z1532,Z3488,Z1532,Z1532⟩⟩,⟨⟨(R u79 Z539 79),(R u98 Z2163 98),Z3881,(R u79 Z539 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u18 Z2560 18) 34),(R (R Z4018 u23 23) u29 29),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,Z2971,Z4124,Z1235⟩,⟨(R u98 Z1740 98),Z3641,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1887,Z3758,(R u65 Z115 65)⟩,⟨(R Z616 u80 80),Z2262,(R Z3924 u29 29),(R Z616 u80 80)⟩,⟨Z963,Z2665,(R Z4043 u27 27),Z963⟩,⟨Z1369,(R u127 (R u125 Z3153 125) 127),Z4157,Z1369⟩⟩,⟨⟨(R Z296 u66 66),Z2019,Z3808,(R Z296 u66 66)⟩,⟨Z694,Z2345,Z3950,Z694⟩,⟨Z1063,Z2762,(R Z4062 u29 29),Z1063⟩,⟨Z1430,Z3318,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z449 65),(R Z2111 u97 97),Z3848,(R u65 Z449 65)⟩,⟨(R u32 Z791 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3998,(R u32 Z791 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2909 u119 119) u128 128),(R Z4112 u103 103),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3506,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩,⟨⟨Z548,(R (R Z2193 u47 47) u59 59),(R Z3900 u23 23),Z548⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u82 Z2586 82) 98),(R Z4024 u23 23),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,Z3016,Z4129,Z1265⟩,⟨Z1763,Z3684,Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1795 u97 97) u103 103),Z3719,(R u1 Z14 1)⟩,⟨(R u79 Z556 79),(R (R Z2221 u111 111) u123 123),Z3908,(R u79 Z556 79)⟩,⟨(R u82 Z907 82),(R (R Z2619 u55 55) u59 59),(R Z4029 u23 23),(R u82 Z907 82)⟩,⟨Z1288,(R (R Z3096 u59 59) u64 64),Z4140,Z1288⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1944 98),Z3774,(R u65 Z129 65)⟩,⟨(R u79 Z645 79),(R (R Z2297 u47 47) u61 61),Z3931,(R u79 Z645 79)⟩,⟨(R u82 Z997 82),Z2690,(R Z4049 u27 27),(R u82 Z997 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u125 Z3164 125) 127),Z4162,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z329,Z2054,Z3827,Z329⟩,⟨(R Z721 u80 80),Z2368,Z3959,(R Z721 u80 80)⟩,⟨Z1076,Z2794,Z4087,Z1076⟩,⟨(R u125 Z1491 125),Z3335,(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨Z472,(R u98 Z2145 98),Z3866,Z472⟩,⟨(R u32 Z796 32),Z2511,Z4008,(R u32 Z796 32)⟩,⟨(R u32 Z1196 32),(R (R Z2938 u59 59) u61 61),Z4117,(R u32 Z1196 32)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3613,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u98 Z1829 98),Z3733,(R u65 Z25 65)⟩,⟨Z569,Z2230,Z3915,Z569⟩,⟨Z917,(R (R Z2645 u119 119) u123 123),(R Z4033 u23 23),Z917⟩,⟨(R u82 Z1319 82),Z3117,Z4146,(R u82 Z1319 82)⟩⟩,⟨⟨Z194,(R (R Z1983 u47 47) u55 55),Z3789,Z194⟩,⟨(R u79 Z656 79),(R Z2324 u111 111),Z3938,(R u79 Z656 79)⟩,⟨(R u82 Z1009 82),Z2700,(R Z4055 u29 29),(R u82 Z1009 82)⟩,⟨(R u32 Z1406 32),Z3177,Z4167,(R u32 Z1406 32)⟩⟩,⟨⟨(R u79 Z343 79),Z2065,Z3831,(R u79 Z343 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2435,(R Z3984 u27 27),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R Z2880 u55 55) u64 64),(R Z4103 u103 103),(R u82 Z1107 82)⟩,⟨(R u32 Z1516 32),Z3445,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z512,(R u98 Z2157 98),Z3875,Z512⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2539 u97 97),Z4014,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1215,Z2965,Z4121,Z1215⟩,⟨(R u98 Z1736 98),Z3620,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1854,Z3739,(R u65 Z31 65)⟩,⟨(R Z613 u80 80),Z2250,Z3921,(R Z613 u80 80)⟩,⟨Z960,Z2655,(R Z4039 u27 27),Z960⟩,⟨(R u82 Z1329 82),(R (R Z3122 u123 123) u128 128),Z4154,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),Z2015,Z3801,(R u65 Z232 65)⟩,⟨(R u79 Z660 79),Z2335,(R Z3944 u27 27),(R u79 Z660 79)⟩,⟨Z1051,Z2753,(R Z4059 u29 29),Z1051⟩,⟨Z1424,(R u125 Z3209 125),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z440 65),Z2083,Z3839,(R u65 Z440 65)⟩,⟨Z788,(R Z2461 u64 64),(R Z3994 u103 103),Z788⟩,⟨Z1161,Z2904,(R Z4109 u103 103),Z1161⟩,⟨Z1534,Z3495,Z1534,Z1534⟩⟩,⟨⟨Z541,Z2170,Z3895,Z541⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u18 Z2561 18) 34),(R Z4020 u23 23),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2972,Z4126,(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3680,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1924 34),Z3759,(R u65 Z125 65)⟩,⟨Z618,Z2266,Z3926,Z618⟩,⟨Z966,Z2673,(R Z4044 u27 27),Z966⟩,⟨Z1370,(R u127 (R u125 Z3154 125) 127),Z4158,Z1370⟩⟩,⟨⟨Z300,Z2020,Z3809,Z300⟩,⟨Z695,Z2356,Z3951,Z695⟩,⟨Z1064,Z2767,(R Z4063 u29 29),Z1064⟩,⟨(R Z1446 u96 96),Z3321,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2114 u97 97),Z3854,(R u65 Z450 65)⟩,⟨Z792,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4000,Z792⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R Z4113 u103 103),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3517,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2195 u47 47) u59 59),(R Z3901 u27 27),(R u79 Z550 79)⟩,⟨(R u82 Z901 82),(R u98 (R u82 Z2587 82) 98),(R Z4025 u23 23),(R u82 Z901 82)⟩,⟨Z1273,Z3017,Z4130,Z1273⟩,⟨Z1764,Z3686,Z1764,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u34 Z1811 34),Z3721,(R u1 Z16 1)⟩,⟨(R u79 Z557 79),(R (R Z2222 u111 111) u123 123),Z3912,(R u79 Z557 79)⟩,⟨(R u82 Z910 82),(R (R Z2620 u55 55) u59 59),(R Z4030 u23 23),(R u82 Z910 82)⟩,⟨(R u18 Z1297 18),Z3111,Z4141,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1948 98),Z3784,(R u65 Z130 65)⟩,⟨(R u79 Z646 79),(R (R Z2299 u47 47) u61 61),Z3934,(R u79 Z646 79)⟩,⟨(R u82 Z998 82),Z2691,(R Z4051 u29 29),(R u82 Z998 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u125 Z3165 125) 127),Z4164,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z331 79),(R Z2059 u103 103),Z3828,(R u79 Z331 79)⟩,⟨Z722,Z2369,Z3960,Z722⟩,⟨(R u18 Z1083 18),Z2802,Z4091,(R u18 Z1083 18)⟩,⟨(R u125 Z1492 125),Z3339,(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z2148 98),Z3868,(R Z509 u66 66)⟩,⟨(R u32 Z797 32),Z2525,Z4010,(R u32 Z797 32)⟩,⟨(R u32 Z1199 32),(R u125 Z2956 125),Z4118,(R u32 Z1199 32)⟩,⟨(R u34 Z1714 34),Z3615,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1836 98),Z3735,(R u65 Z26 65)⟩,⟨Z588,Z2232,Z3916,Z588⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2646 u119 119) u123 123),(R (R Z4034 u27 27) u29 29),(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1322 82),(R (R Z3118 u123 123) u128 128),Z4147,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1984 u47 47) u55 55),Z3791,(R u1 Z206 1)⟩,⟨(R u79 Z657 79),Z2329,Z3939,(R u79 Z657 79)⟩,⟨(R u82 Z1011 82),Z2706,(R Z4056 u29 29),(R u82 Z1011 82)⟩,⟨(R u32 Z1411 32),(R (R Z3198 u61 61) u64 64),(R u32 Z1411 32),(R u32 Z1411 32)⟩⟩,⟨⟨Z406,Z2074,Z3833,Z406⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2458 u47 47) u64 64),(R Z3985 u29 29),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2883 u55 55) u64 64),(R Z4104 u103 103),(R u82 Z1113 82)⟩,⟨Z1519,Z3449,Z1519,Z1519⟩⟩,⟨⟨Z516,(R u98 Z2160 98),Z3876,Z516⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u18 Z2551 18) 34),Z4016,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1218,Z2966,Z4122,Z1218⟩,⟨(R u98 Z1737 98),Z3632,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1866,Z3741,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z614 u80 80),Z2255,(R Z3922 u23 23),(R Z614 u80 80)⟩,⟨Z961,Z2656,(R Z4040 u27 27),Z961⟩,⟨(R u82 Z1331 82),(R u127 (R u125 Z3151 125) 127),Z4155,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z237 65),Z2017,Z3803,(R u65 Z237 65)⟩,⟨Z669,Z2337,(R Z3945 u29 29),Z669⟩,⟨Z1053,Z2755,(R Z4060 u29 29),Z1053⟩,⟨Z1428,(R Z3229 u128 128),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z443 65),Z2103,Z3840,(R u65 Z443 65)⟩,⟨(R u32 Z789 32),Z2472,Z3995,(R u32 Z789 32)⟩,⟨Z1167,(R (R Z2906 u119 119) u128 128),(R Z4110 u103 103),Z1167⟩,⟨Z1546,Z3496,Z1546,Z1546⟩⟩,⟨⟨(R u79 Z543 79),Z2174,Z3896,(R u79 Z543 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2577 82) 98),(R (R Z4022 u23 23) u103 103),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1262,Z2989,Z4127,Z1262⟩,⟨Z1746,Z3682,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1937 98),Z3760,(R u65 Z126 65)⟩,⟨Z625,Z2271,(R Z3928 u103 103),Z625⟩,⟨(R u18 Z972 18),Z2678,(R Z4045 u27 27),(R u18 Z972 18)⟩,⟨Z1375,(R u127 (R u125 Z3161 125) 127),Z4159,Z1375⟩⟩,⟨⟨Z304,Z2021,Z3816,Z304⟩,⟨(R Z718 u80 80),Z2357,Z3952,(R Z718 u80 80)⟩,⟨Z1065,Z2768,(R Z4064 u29 29),Z1065⟩,⟨(R u125 Z1480 125),Z3323,(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2115 u97 97),Z3858,(R u65 Z452 65)⟩,⟨(R u32 Z793 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4005,(R u32 Z793 32)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2912,Z4114,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3553,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2196 u47 47) u59 59),(R Z3902 u29 29),(R u79 Z551 79)⟩,⟨(R u82 Z902 82),Z2594,(R Z4026 u23 23),(R u82 Z902 82)⟩,⟨Z1274,Z3071,Z4131,Z1274⟩,⟨Z1765,Z3688,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1827 98),Z3722,(R (R u1 Z18 1) u2 2)⟩,⟨Z558,Z2223,Z3913,Z558⟩,⟨(R u82 Z912 82),(R (R Z2641 u119 119) u123 123),(R Z4031 u23 23),(R u82 Z912 82)⟩,⟨(R u18 Z1308 18),Z3112,Z4143,(R u18 Z1308 18)⟩⟩,⟨⟨Z146,(R (R Z1979 u47 47) u55 55),Z3786,Z146⟩,⟨(R u79 Z647 79),(R (R Z2300 u47 47) u61 61),Z3935,(R u79 Z647 79)⟩,⟨(R u82 Z999 82),Z2696,(R (R Z4053 u29 29) u103 103),(R u82 Z999 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u125 Z3166 125) 127),Z4165,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),(R Z2060 u103 103),Z3829,(R u79 Z334 79)⟩,⟨(R u79 Z761 79),Z2374,(R Z3981 u23 23),(R u79 Z761 79)⟩,⟨(R u18 Z1095 18),Z2804,Z4093,(R u18 Z1095 18)⟩,⟨(R u125 Z1493 125),Z3341,(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2151 98),Z3873,(R Z510 u66 66)⟩,⟨Z830,(R Z2537 u97 97),Z4011,Z830⟩,⟨(R u32 Z1202 32),(R u125 Z2957 125),Z4119,(R u32 Z1202 32)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3617,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1837 98),Z3737,(R u65 Z28 65)⟩,⟨Z590,Z2233,Z3917,Z590⟩,⟨Z948,Z2647,(R Z4036 u27 27),Z948⟩,⟨(R u82 Z1325 82),(R (R Z3119 u123 123) u128 128),Z4152,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z221 65),Z2011,Z3799,(R u65 Z221 65)⟩,⟨(R u79 Z658 79),Z2332,Z3942,(R u79 Z658 79)⟩,⟨Z1023,(R (R Z2721 u55 55) u61 61),(R Z4057 u29 29),Z1023⟩,⟨(R u32 Z1413 32),(R (R Z3200 u61 61) u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z434 65),Z2076,Z3835,(R u65 Z434 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2459 u47 47) u64 64),(R Z3986 u29 29),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2884 u55 55) u64 64),(R Z4107 u103 103),(R u82 Z1115 82)⟩,⟨Z1520,Z3458,Z1520,Z1520⟩⟩,⟨⟨Z521,(R u98 Z2161 98),Z3877,Z521⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u18 Z2557 18) 34),(R (R Z4017 u23 23) u27 27),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1234 u96 96),Z2969,Z4123,(R Z1234 u96 96)⟩,⟨(R u98 Z1739 98),Z3639,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1867,Z3756,(R u1 Z99 1)⟩,⟨Z615,Z2261,(R Z3923 u27 27),Z615⟩,⟨Z962,Z2664,(R Z4041 u27 27),Z962⟩,⟨(R u82 Z1332 82),(R u127 (R u125 Z3152 125) 127),Z4156,(R u82 Z1332 82)⟩⟩,⟨⟨Z281,Z2018,Z3806,Z281⟩,⟨Z671,Z2339,(R Z3949 u103 103),Z671⟩,⟨Z1057,Z2761,(R Z4061 u29 29),Z1057⟩,⟨Z1429,Z3317,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z446 65),Z2106,Z3841,(R u65 Z446 65)⟩,⟨Z790,(R (R Z2482 u111 111) u128 128),Z3996,Z790⟩,⟨(R Z1176 u95 95),(R (R Z2907 u119 119) u128 128),(R Z4111 u103 103),(R Z1176 u95 95)⟩,⟨(R Z1552 u96 96),Z3500,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2191 u47 47) u59 59),Z3899,(R u79 Z544 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2583 82) 98),(R Z4023 u23 23),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1264,Z3004,Z4128,Z1264⟩,⟨Z1751,Z3683,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1942 98),Z3762,(R u65 Z127 65)⟩,⟨Z627,Z2273,Z3929,Z627⟩,⟨(R u18 Z974 18),Z2679,(R Z4046 u27 27),(R u18 Z974 18)⟩,⟨Z1381,(R u127 (R u125 Z3162 125) 127),Z4160,Z1381⟩⟩,⟨⟨Z307,Z2031,Z3823,Z307⟩,⟨(R Z719 u80 80),Z2358,Z3955,(R Z719 u80 80)⟩,⟨Z1069,Z2776,(R Z4079 u103 103),Z1069⟩,⟨(R u125 Z1483 125),Z3328,(R u125 Z1483 125),(R u125 Z1483 125)⟩⟩,⟨⟨Z455,Z2117,Z3860,Z455⟩,⟨(R u32 Z794 32),Z2488,Z4006,(R u32 Z794 32)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2933 u59 59) u61 61),Z4115,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3555,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z554,(R (R Z2217 u111 111) u123 123),(R Z3906 u103 103),Z554⟩,⟨(R u82 Z903 82),(R (R Z2615 u55 55) u59 59),(R Z4027 u23 23),(R u82 Z903 82)⟩,⟨Z1277,(R (R Z3092 u59 59) u64 64),Z4132,Z1277⟩,⟨Z1792,Z3716,Z1792,Z1792⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872003 ok1872003)
