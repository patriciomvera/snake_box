import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 132503030849681) (lf 66526963769429) (lf 3211569)) (node (lf 7674566190327676371080) (lf 136352328261784) (lf 1612345848116297798) (lf 3457383)) (node (lf 1269787) (lf 6912925767) (lf 1657386792527921232) (lf 138548666662936)) (node (lf 126456052433063) (lf 6510223433) (lf 8389501021) (lf 133053792796736))) (node (node (lf 13355786375) (lf 133053122240658) (lf 1117012018828214424) (lf 3408193)) (node (lf 12013707411) (lf 846779546229620890) (lf 108807456308923179341512744) (lf 3277173)) (node (lf 51129237069837) (lf 7047159881) (lf 64329148424243) (lf 12214255651)) (node (lf 11745452171) (lf 12470512451469814947906) (lf 1958111) (lf 138552827412566))) (node (node (lf 1138699) (lf 101717107957927) (lf 1810525) (lf 3342667)) (node (lf 47832447000599) (lf 139100906021021) (lf 15906463915) (lf 3391869)) (node (lf 19193348118) (lf 1486229663507824650) (lf 68727597867093) (lf 126455514972206)) (node (lf 1548429) (lf 6241820693) (lf 3326217) (lf 133057014022256))) (node (node (lf 10537279629) (lf 31339772715033) (lf 53332555800657) (lf 3244381)) (node (lf 1253401) (lf 106115490054304) (lf 16980484301) (lf 136349106503696)) (node (lf 1315106070263562274) (lf 13758980237) (lf 1693419988130267192) (lf 105565599039546)) (node (lf 1071952929991475342) (lf 1540279456911376406) (lf 3195173) (lf 1071952929991475342)))) (node (node (node (lf 1204359) (lf 132504104607889) (lf 66526963769369) (lf 3359031)) (node (lf 7674638256168252833928) (lf 4094124059) (lf 128108608643271) (lf 3309929)) (node (lf 3959644179) (lf 127008023060679) (lf 1657386792259289136) (lf 102265050841116)) (node (lf 2751782921) (lf 62128917192781) (lf 68727329235005) (lf 786499))) (node (node (lf 11208417415) (lf 4094107701) (lf 14832787659) (lf 3522881)) (node (lf 14161207443) (lf 35738222026781) (lf 132506789404873) (lf 3375481)) (node (lf 10478164998020038606868) (lf 14564270279) (lf 13651113095330339110962) (lf 786467)) (node (lf 1400971) (lf 16309199059) (lf 3227907) (lf 16241279072))) (node (node (lf 5033385995) (lf 828762948696850582) (lf 53332555702301) (lf 3490127)) (node (lf 5838659591) (lf 16980091037) (lf 130857723248842) (lf 85771570872336)) (node (lf 88521223381137) (lf 1679437) (lf 139104933028083) (lf 138550143057966)) (node (lf 1433647) (lf 16443416787) (lf 3391763) (lf 138554706460786))) (node (node (lf 79174434898054) (lf 66524816023605) (lf 193520556769360) (lf 3440993)) (node (lf 101715094462613) (lf 614467) (lf 16980517101) (lf 95667712540696)) (node (lf 56628540153895) (lf 15906611405) (lf 136905641238713) (lf 12483076154)) (node (lf 35737416622097) (lf 122610110881943) (lf 3162407) (lf 35737416622097)))) (node (node (node (lf 1543577607) (lf 63225878470707) (lf 136903762043081) (lf 3506487)) (node (lf 1812127763) (lf 11584825526706189451290) (lf 131407143526567) (lf 3285391)) (node (lf 10537361555) (lf 117661167575174) (lf 1085498367919587504) (lf 10469769244)) (node (lf 3825541129) (lf 132505178579089) (lf 139104664395965) (lf 16643981379))) (node (node (lf 9740205152083657170950) (lf 7852171285) (lf 14967005339) (lf 3227973)) (node (lf 86321931657363) (lf 68723839311925) (lf 131957033582792) (lf 3506553)) (node (lf 121508719763613) (lf 15638077641) (lf 133605898215603) (lf 16912449571)) (node (lf 12550758539) (lf 16309182611) (lf 3350935) (lf 16107044965))) (node (node (lf 13624270987) (lf 100617260679318) (lf 14832803997) (lf 3293523)) (node (lf 100615582834823) (lf 175926223011896) (lf 130857051963562) (lf 102264245534736)) (node (lf 88521156264080) (lf 7315529805) (lf 138555110105330) (lf 117659958689846)) (node (lf 166029477404710) (lf 16443482325) (lf 3391773) (lf 166029477404710))) (node (node (lf 1187857) (lf 94300641405253634983526424) (lf 16309346531) (lf 3539297)) (node (lf 101715094446217) (lf 11953940565911115726914) (lf 16175194343) (lf 10201096216)) (node (lf 88858040197222780681601030) (lf 5436432455) (lf 136904768684216) (lf 136351925076026)) (node (lf 62126769446953) (lf 999917878962077846) (lf 3162411) (lf 62126769446953)))) (node (node (node (lf 4764917767) (lf 133602945163411) (lf 136903761928345) (lf 3391803)) (node (lf 5570453523) (lf 102816351084699) (lf 1071983720075411622) (lf 3482023)) (node (lf 12550627475) (lf 5436416071) (lf 1990771) (lf 133051376877596)) (node (lf 32438747488267) (lf 131955422757008) (lf 139104597278908) (lf 126458199326806))) (node (node (lf 110511187435657) (lf 1396146674501828646) (lf 122060556353690) (lf 3162439)) (node (lf 1677910035) (lf 106115557187741) (lf 16040960203) (lf 3277179)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 133605831098546) (lf 11677491246)) (node (lf 1941675) (lf 7852433491) (lf 3547567) (lf 131956831289446))) (node (node (lf 7453250302387237781643) (lf 66524279136309) (lf 139103053717661) (lf 3473751)) (node (lf 118209782145159) (lf 106115557171361) (lf 1639378441399468108) (lf 9664503824)) (node (lf 352291) (lf 7315496973) (lf 2039929) (lf 131953610063926)) (node (lf 1071953480082866342) (lf 48934106587159) (lf 3473695) (lf 1071953480082866342))) (node (node (lf 114908697059465) (lf 136902151184537) (lf 893029) (lf 3309923)) (node (lf 7969822190145161576596) (lf 14228750536) (lf 16040911023) (lf 126454038577176)) (node (lf 127005875364007) (lf 22414966854) (lf 207816020082746) (lf 12885688384)) (node (lf 11879702673) (lf 53332287348809) (lf 3440943) (lf 11879702673))))) (node (node (node (node (lf 155659) (lf 12953460881) (lf 53332287332377) (lf 3162419)) (node (lf 7674638247921714299016) (lf 1531963) (lf 1612345848116297766) (lf 3506535)) (node (lf 1946378259) (lf 5839052807) (lf 1657386792527921200) (lf 10469269532)) (node (lf 126455515504774) (lf 7584096337) (lf 8389500989) (lf 136352327729216))) (node (node (lf 10134610055) (lf 133053390676114) (lf 14967087315) (lf 3440961)) (node (lf 14161191059) (lf 102816283967642) (lf 108807751456828358694338600) (lf 3309941)) (node (lf 51131384569883) (lf 5973286921) (lf 7718330419) (lf 12482723875)) (node (lf 1433771) (lf 12470512450370236071954) (lf 1949918) (lf 827488))) (node (node (lf 1812045835) (lf 101717107957911) (lf 68725987057749) (lf 3359055)) (node (lf 3691175955) (lf 12953559197) (lf 16040878283) (lf 3416479)) (node (lf 2342938) (lf 1679563) (lf 68727597867061) (lf 131953073193006)) (node (lf 1941693) (lf 7852433429) (lf 3457297) (lf 136355548954736))) (node (node (lf 13758603405) (lf 66524279136297) (lf 1585320401323098192) (lf 3293533)) (node (lf 10330573028832560988180) (lf 106115489988768) (lf 2072813) (lf 138548129792016)) (node (lf 1368103) (lf 14832771277) (lf 1693419988130136120) (lf 12482797626)) (node (lf 1450033) (lf 1540278906820018198) (lf 3260709) (lf 1450033)))) (node (node (node (lf 1204363) (lf 1466419) (lf 103972048106303450790821912) (lf 3408183)) (node (lf 1204243) (lf 3959840811) (lf 128108608643239) (lf 3244397)) (node (lf 3959644171) (lf 118210990497927) (lf 132507057856689) (lf 105563585773596)) (node (lf 7046766631) (lf 53331750395921) (lf 14020088509751603462204) (lf 15435874371))) (node (node (lf 13355901063) (lf 3825639445) (lf 14832787611) (lf 3547567)) (node (lf 12013756563) (lf 68723839311931) (lf 136904835915977) (lf 3424633)) (node (lf 10478164998020038606860) (lf 15638012103) (lf 134706483716307) (lf 16107044899)) (node (lf 102816082649227) (lf 16309215443) (lf 3285391) (lf 16643981408))) (node (node (lf 5033517067) (lf 101167352135846) (lf 68725987057693) (lf 3539279)) (node (lf 5838921751) (lf 1581121) (lf 130857723248810) (lf 9663963152)) (node (lf 106113677893785) (lf 5436448843) (lf 136905641320661) (lf 102266795671606)) (node (lf 1360113478899417126) (lf 14832836821) (lf 3424537) (lf 138555109113976))) (node (node (lf 95667176464522) (lf 35737953443865) (lf 1585320401323098192) (lf 3473761)) (node (lf 101715631349911) (lf 680003) (lf 16175177933) (lf 100065759117336)) (node (lf 30239724199943) (lf 14832738445) (lf 136905574121688) (lf 126456320278586)) (node (lf 62126769446959) (lf 999917878962176198) (lf 3211559) (lf 62126769446959)))) (node (node (node (lf 2617319431) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3522871)) (node (lf 3422740499) (lf 103916399648939) (lf 1071984270166999238) (lf 3375473)) (node (lf 102814874558603) (lf 126457260597382) (lf 1085498367919390896) (lf 10469810204)) (node (lf 7046897705) (lf 132505178546321) (lf 139104127525053) (lf 16912449603))) (node (node (lf 84122371432583) (lf 1499191) (lf 14966939803) (lf 3260741)) (node (lf 117108525703317) (lf 68723839311901) (lf 136355080093896) (lf 3539321)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 134156727894226) (lf 100067235512366)) (node (lf 1450155) (lf 1089988771796639890) (lf 3449251) (lf 16241279077))) (node (node (lf 11476885643) (lf 1515577) (lf 16980353229) (lf 3342675)) (node (lf 118207768879239) (lf 175926223011888) (lf 1941613) (lf 105562780467216)) (node (lf 105563922071704) (lf 5436448781) (lf 136355885498580) (lf 12214599734)) (node (lf 166029410254886) (lf 16443416725) (lf 3359007) (lf 166029410254886))) (node (node (lf 1225023082331250700) (lf 106115288719513) (lf 16242229475) (lf 3162467)) (node (lf 101715631349897) (lf 1679561) (lf 16175194287) (lf 117657945423896)) (node (lf 88859811084653856798556166) (lf 183623811153990) (lf 1024115) (lf 138550948364346)) (node (lf 62126769446929) (lf 999917328870719638) (lf 3309867) (lf 62126769446929)))) (node (node (node (lf 4765048839) (lf 133603213598867) (lf 977398781112287384) (lf 3277117)) (node (lf 82814444134824463330082835) (lf 103366643826858) (lf 1908841) (lf 3506545)) (node (lf 12550627467) (lf 5973286983) (lf 7852679267) (lf 136349911810076)) (node (lf 1342097980609806346) (lf 131955422724240) (lf 139104060407996) (lf 131955757547606))) (node (node (lf 83572548509830) (lf 1396146674501828630) (lf 122060556288154) (lf 3211591)) (node (lf 1677910023) (lf 139101174472891) (lf 16040960171) (lf 3309947)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 2007157) (lf 117659421818926)) (node (lf 1548465) (lf 6241853525) (lf 3383707) (lf 133056342933606))) (node (node (lf 9731940491) (lf 35737953558569) (lf 139103053652125) (lf 3490135)) (node (lf 819738705199775878) (lf 106115557105825) (lf 16980517101) (lf 126453501706256)) (node (lf 417827) (lf 14027432139) (lf 66528306077753) (lf 133053121708086)) (node (lf 8781442908838841073806) (lf 48934106488855) (lf 3490079) (lf 8781442908838841073806))) (node (node (lf 114909770817679) (lf 105565532897432) (lf 958565) (lf 3342691)) (node (lf 7969822186296669536392) (lf 1630279) (lf 1974385) (lf 131951596797976)) (node (lf 127005338427527) (lf 1712209) (lf 2072701) (lf 12885729344)) (node (lf 16174686383) (lf 66526963769431) (lf 3457327) (lf 16174686383))))) (node (node (node (node (lf 9518817198302440800262) (lf 16174817457) (lf 66526963769417) (lf 3277107)) (node (lf 7674638256168252850316) (lf 4094124083) (lf 1612345848116068390) (lf 3539303)) (node (lf 1946378251) (lf 6912794631) (lf 13577312604388730732592) (lf 95667980976156)) (node (lf 126456052375686) (lf 6510223377) (lf 8389369917) (lf 138551351017536))) (node (node (lf 11208351879) (lf 3825639475) (lf 14967087307) (lf 3473729)) (node (lf 10403111059) (lf 1548349) (lf 108807751488355205353373736) (lf 3342709)) (node (lf 51131384569877) (lf 7047028745) (lf 7718199347) (lf 12885426211)) (node (lf 12550758539) (lf 14430150867) (lf 3162371) (lf 15435874400))) (node (node (lf 2885787659) (lf 101717107859607) (lf 53332555767837) (lf 3440975)) (node (lf 5838659603) (lf 16980123837) (lf 16040681643) (lf 3383707)) (node (lf 2342934) (lf 13758980235) (lf 112434528969722038816768052) (lf 133052584837166)) (node (lf 1941645) (lf 14564368595) (lf 3490065) (lf 138554572243056))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 193520556802136) (lf 3318163)) (node (lf 10330573028832560988168) (lf 106115221553312) (lf 1941709) (lf 85772107743256)) (node (lf 30239724216359) (lf 15906513101) (lf 1693419987324829752) (lf 117660227125306)) (node (lf 35737416622121) (lf 119311441748167) (lf 3309861) (lf 35737416622121)))) (node (node (node (lf 9799024774) (lf 32439284441139) (lf 136903762043093) (lf 3424567)) (node (lf 1812111379) (lf 3959840795) (lf 131407277777095) (lf 3309933)) (node (lf 10404224881745549475850) (lf 127007083520135) (lf 132506789224625) (lf 10469531676)) (node (lf 3825606697) (lf 62128917192777) (lf 139104664527069) (lf 16107044931))) (node (node (lf 13356032135) (lf 7852204085) (lf 14832722075) (lf 3178821)) (node (lf 14161240211) (lf 68723570860061) (lf 136905372803273) (lf 3449251)) (node (lf 88521223397525) (lf 13490512009) (lf 134706483716275) (lf 16241279011)) (node (lf 12550791339) (lf 14430134419) (lf 3293443) (lf 16912449632))) (node (node (lf 10403045515) (lf 101167352135830) (lf 12839492372788570325020) (lf 3162451)) (node (lf 100615582834835) (lf 35738222010417) (lf 130857723052202) (lf 95667175669776)) (node (lf 106113677893777) (lf 6241755211) (lf 139104664576213) (lf 105565330604086)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3522841) (lf 1360113478899417126))) (node (node (lf 95667176464518) (lf 66524816023593) (lf 1859683) (lf 3490145)) (node (lf 119307817394327) (lf 811075) (lf 16980484301) (lf 102264782405656)) (node (lf 56628540203047) (lf 15906480269) (lf 136905574121656) (lf 131953878499386)) (node (lf 62125695688721) (lf 8191327264458147414166) (lf 3309863) (lf 62125695688721)))) (node (node (node (lf 4764803079) (lf 102816619585683) (lf 136903762043033) (lf 3211577)) (node (lf 5570224147) (lf 103916399648923) (lf 1071984270166999206) (lf 3441009)) (node (lf 10537361547) (lf 126458200121478) (lf 1085498367650955440) (lf 126454307012636)) (node (lf 7046766601) (lf 131955422757064) (lf 139104597410012) (lf 14362083414))) (node (node (lf 110510650499207) (lf 31339772796951) (lf 14161633435) (lf 3293509)) (node (lf 116558702747794) (lf 11658900734477227950108) (lf 136355549880520) (lf 3187075)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 134156727894194) (lf 102266258800686)) (node (lf 1548459) (lf 1744981) (lf 3482023) (lf 16643981413))) (node (node (lf 13624369291) (lf 35737953558581) (lf 14832738461) (lf 3359063)) (node (lf 118209782161559) (lf 175926222979120) (lf 68727060930637) (lf 117657408552976)) (node (lf 105563922071696) (lf 7315628109) (lf 138554908754132) (lf 12214640694)) (node (lf 96218744414351) (lf 9003002018649834406036) (lf 3408159) (lf 96218744414351))) (node (node (lf 1225023082331250696) (lf 136902151184567) (lf 827491) (lf 3228003)) (node (lf 6789122479188201341064) (lf 1745097) (lf 1958119) (lf 10201333784)) (node (lf 88859811120682653817520134) (lf 22415016010) (lf 1024059) (lf 12885450816)) (node (lf 11216124826914795094032) (lf 1777753) (lf 3359023) (lf 11216124826914795094032)))) (node (node (node (lf 9597689991) (lf 102266796662930) (lf 1117012018962530456) (lf 3350935)) (node (lf 10134659219) (lf 103366643826842) (lf 66528037642343) (lf 3539313)) (node (lf 837755303000948874) (lf 5973352521) (lf 7852679251) (lf 138548935098396)) (node (lf 1342104577679573002) (lf 1728595) (lf 1139544861982818492) (lf 133055269191766))) (node (node (lf 109960827576454) (lf 1396146674501730326) (lf 120960373571738) (lf 3162443)) (node (lf 3691192343) (lf 12685107357) (lf 15906660555) (lf 3342715)) (node (lf 8117414157133615890572) (lf 1663051) (lf 68727597867123) (lf 11677728814)) (node (lf 1450125) (lf 5973385237) (lf 3178761) (lf 136354877866086))) (node (node (lf 10537246859) (lf 35737953558553) (lf 1135028616360984732) (lf 3539287)) (node (lf 963853893275631750) (lf 106115288670369) (lf 16175177933) (lf 131951059927056)) (node (lf 811043) (lf 14832738507) (lf 66527500640313) (lf 136351656640566)) (node (lf 1071953480082866318) (lf 1540279456911474758) (lf 3522847) (lf 1071953480082866318))) (node (node (lf 114909770817673) (lf 136352328261814) (lf 1892455) (lf 3359079)) (node (lf 7969822190145161576584) (lf 5839069255) (lf 62129722499121) (lf 133051108442136)) (node (lf 127005875298439) (lf 6510223437) (lf 8389566557) (lf 126456722931776)) (node (lf 106114751783057) (lf 53332287348761) (lf 3506479) (lf 106114751783057))))) (node (node (node (node (lf 1138823) (lf 16174686353) (lf 53332287234073) (lf 3326259)) (node (lf 7674638256168252850312) (lf 4094124075) (lf 1612345298024710182) (lf 3211625)) (node (lf 3959660571) (lf 98531217821732469624815622) (lf 1657386792527724592) (lf 100066027552796)) (node (lf 3825541159) (lf 7583965201) (lf 68727329366109) (lf 14362001475))) (node (node (lf 13355835527) (lf 7852171315) (lf 14967087259) (lf 3506497)) (node (lf 12013723795) (lf 35738222026805) (lf 136905372803303) (lf 3252619)) (node (lf 51131384569869) (lf 14027399367) (lf 63228563054643) (lf 14362001443)) (node (lf 1532075) (lf 133605092925651) (lf 3187075) (lf 16107044960))) (node (node (lf 2885902347) (lf 100617327796375) (lf 68725987057741) (lf 3457359)) (node (lf 3691175943) (lf 139101174472861) (lf 15235375275) (lf 83572547584016)) (node (lf 19193348118) (lf 1663115) (lf 112434676543674628493180980) (lf 136351119769646)) (node (lf 1062952877965000844) (lf 14832804051) (lf 3522833) (lf 136355683172466))) (node (node (lf 96216999387271) (lf 35737953542169) (lf 193520556802128) (lf 3375457)) (node (lf 84122774184073) (lf 581699) (lf 139104396091597) (lf 10200834072)) (node (lf 56628003282983) (lf 14027432077) (lf 136905641238745) (lf 12483035194)) (node (lf 62125695688745) (lf 119311441748119) (lf 3326245) (lf 62125695688745)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 119311441764505) (lf 3473719)) (node (lf 3422724115) (lf 3959775259) (lf 131407277777063) (lf 3342701)) (node (lf 102814874558611) (lf 127008023044231) (lf 1085498367919587536) (lf 117658213859356)) (node (lf 7046832169) (lf 62128917192721) (lf 139104664527037) (lf 16241279043))) (node (node (lf 7305658333200028598407) (lf 7852236853) (lf 14967005387) (lf 3195205)) (node (lf 14161436819) (lf 35738221977629) (lf 136355549880550) (lf 3473785)) (node (lf 121506840682651) (lf 14564335817) (lf 134706483585203) (lf 16643981347)) (node (lf 11745452171) (lf 133605092909203) (lf 3326211) (lf 15435874405))) (node (node (lf 11476787339) (lf 101167352037526) (lf 16980353237) (lf 3277139)) (node (lf 118207768879251) (lf 1441187618913452080) (lf 129757540335786) (lf 100065222246416)) (node (lf 106113677861009) (lf 6241787981) (lf 139104933028053) (lf 12214362166)) (node (lf 166029477404714) (lf 14564368533) (lf 3244315) (lf 166029477404714))) (node (node (lf 95667109314694) (lf 66524816023577) (lf 13060808269526108487714) (lf 3514795)) (node (lf 101715631349909) (lf 696397) (lf 1974511) (lf 105563317338136)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 136905573990584) (lf 133053390143546)) (node (lf 35737416572945) (lf 999917878962176150) (lf 3326247) (lf 35737416572945)))) (node (node (node (lf 2617434119) (lf 133603213631667) (lf 136903762026649) (lf 3359035)) (node (lf 5570256915) (lf 103916399583387) (lf 1071984270166769830) (lf 3457393)) (node (lf 12550643867) (lf 1646665) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 1400875) (lf 114912656949392) (lf 139104597409980) (lf 14362124374))) (node (node (lf 110511187370119) (lf 31339772698647) (lf 122060556353738) (lf 3342661)) (node (lf 1237015) (lf 12953559227) (lf 16040960227) (lf 3219847)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 134156727763122) (lf 105564793733166)) (node (lf 1400973) (lf 6241820755) (lf 3514795) (lf 16912449637))) (node (node (lf 13624500363) (lf 31339772813337) (lf 16980353181) (lf 3424599)) (node (lf 118209782145171) (lf 106115557171377) (lf 1639371844329701452) (lf 9664462864)) (node (lf 319523) (lf 6241755149) (lf 138555110105300) (lf 126456051843126)) (node (lf 792729753094504590) (lf 1761367) (lf 3440927) (lf 792729753094504590))) (node (node (lf 88520417992841) (lf 136901614297241) (lf 860261) (lf 3260771)) (node (lf 7969714099905612644488) (lf 1745101) (lf 1958063) (lf 10201374744)) (node (lf 100617059360903) (lf 22415016006) (lf 942139) (lf 117660629778496)) (node (lf 12953460911) (lf 53332287348821) (lf 3408175) (lf 12953460911)))) (node (node (node (lf 11208302727) (lf 133053390700723) (lf 1117012018962432152) (lf 3375425)) (node (lf 10403094675) (lf 103366643761306) (lf 62129454243881) (lf 3359091)) (node (lf 1286173) (lf 5436416009) (lf 7852679219) (lf 11677319203)) (node (lf 12550791339) (lf 63227757764691) (lf 1139544861982818492) (lf 136353804124246))) (node (node (lf 109961364447366) (lf 1396146124410372118) (lf 122059885199514) (lf 3244363)) (node (lf 5838675991) (lf 16980091067) (lf 15906660523) (lf 3375485)) (node (lf 19193348118) (lf 5167996939) (lf 66528306159669) (lf 11677769774)) (node (lf 1941681) (lf 7852499029) (lf 3293449) (lf 138553901154406))) (node (node (lf 13758472331) (lf 66524816023607) (lf 1827031) (lf 3211609)) (node (lf 963870385950048390) (lf 106115490054320) (lf 1974509) (lf 133050571571216)) (node (lf 434217) (lf 15906480331) (lf 1693419988130267224) (lf 138550679928886)) (node (lf 1071953480082833550) (lf 1540279456911474710) (lf 3178789) (lf 1071953480082833550))) (node (node (lf 6493974569610265067656) (lf 136351858475160) (lf 57731273252903) (lf 3424615)) (node (lf 7969822190145161560200) (lf 6912811079) (lf 62129454063665) (lf 136349643374616)) (node (lf 100067236438150) (lf 7583965261) (lf 8389566525) (lf 131954281152576)) (node (lf 132504104607919) (lf 66526426882073) (lf 3522863) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf23e6c3ab07d5 0x13623e7c6d703da 0x7cc39b47d188f2 0x7ac36947d383da) (w 0xdca3e9c7d30d9a 0xbb424047d58706 0x57424147d785ce 0xcbc17c47d982ae)) (q (w 0x1f760f986e08fb7 0x187c3efc6c50cf9 0x174a3f1c4870fc3 0x1f9e30f87e58d8a) (w 0x1ab42fc47e98282 0x1eaa3f6c67f0fd7 0x1be23f7c7a5093a 0x1b1430f47f18812))) (q (q (w 0x1e9c20486fa8fe7 0x16e431447f58f86 0x19fc35685d68c53 0x1ef43f887a48fef) (w 0xb542db86268fe3 0x40414e47f98bb6 0x1ff635686aa8ff7 0x20062b087ff8c46)) (q (w 0x1ab434a480385aa 0xcbc21046958d56 0x158c2dc86b2900b 0x11c424948078bba) (w 0x202e20982f89013 0x19a2406c6c50be9 0x2046355880f8d5a 0x20562b1881388d2)))) (q (q (q (w 0x199a40bc49d0abd 0x206e0a288198fca 0x199a40ec6c50d51 0x1f7c354481f8d8a) (w 0x208624e88170902 0x1a0230bc6c50c2d 0x1fcc2fa48238b6a 0x209640e86088fe7)) (q (w 0x1f6a413c2530499 0x1b14349482986b6 0x20b61b782f89057 0x1772417c8110ac5) (w 0x20ce0a188318b72 0x136431886a70d15 0x19bc2e244d985e2 0x20d60d681e08b8b))) (q (q (w 0x40441bc197053d 0x174c2fa8143039e 0x85c12648398b76 0x3440bb824e9077) (w 0x20fe29584c8907b 0xa6a420c101053d 0x7ac16a4843842e 0x17ec34c85d8908b)) (q (w 0x21261548716908f 0xfc2425c0cd0499 0x1574284484d81a6 0x199c34982d508d2) (w 0x86c006484f8c3e 0x180e35a860290a3 0x19f2429c25f0471 0x14426648559056))))) (q (q (q (q (w 0x50a42cc1dd10af 0x21760e9885b908e 0x1fea42fc2870512 0xb440a187fb854a) (w 0x16ec2da861f0bb2 0x5122ddc5f50bf6 0x6e42cb45f5817a 0x52c3bc4861836a)) (q (w 0x219626d850e90c7 0x1322433c5490a6d 0x1f9c0a2486989b6 0x19b2436c2d310d7) (w 0x21c6313886f8cde 0x1a64323487388ce 0x1926337864890eb 0x16cc30648778bfa))) (q (q (w 0x21ee40c846690f3 0x21f608881150019 0xb4a30cc6c30c31 0x6ec172487f90e6) (w 0x16c431b488185c2 0xb8a441c5e705e2 0x2216162859b037e 0xb4a207c40f1015)) (q (w 0x16d42fd480b90e2 0x221e31281d10bf7 0x158a444c6c50c11 0x222430f488b8ffe) (w 0x223e2db8610911b 0x195a448c5db047a 0x22562eb88938d5a 0x1b1432a489787c2)))) (q (q (q (w 0x174a44dc6a91133 0x21e42eb45d39056 0x14242dc869c913b 0x176c447823e913f) (w 0x228e05280de9143 0x19122dcc5b90bfd 0xddc1f088a59126 0x22a60d081dc914f)) (q (w 0x1e7a455c1f705c5 0x22b63bb875104be 0xbe2457c17904a1 0xfec3ae48b188a6) (w 0x199a459c7530ea2 0x1b0c36048b59132 0x22de2db85da8d83 0x1d4c3bc825f0f55))) (q (q (w 0x185435b85e09173 0x225c09f461582c2 0x7442db85fc827f 0x16ac30245b78bb6) (w 0xbc22d5c5e30426 0x16c42f345db8c5a 0x8ac31b85b182c2 0x1340f045e785e2)) (q (w 0x2ac120800d1177 0x22f60cf829f0536 0xa7a45fc5490add 0x6cc14d48c18236) (w 0xa72461c2b705be 0x203433348c58576 0x23260d5800c918f 0xeb41f748cb8e7a)))))) (q (q (q (q (q (w 0x233e0d681d8919b 0xb7a468c1ad0999 0x142437d48d383fe 0x235e23884ca91ab) (w 0x190a46cc88705a5 0x237633388db8d8a 0x129c3e248df86ee 0x19fc24248e18f7e)) (q (w 0x23962a4856a91c7 0x238a473c8750bb1 0x129c3cc48e38b66 0x139c28948e98f36) (w 0x1fae3f5860c91d7 0x23b6162820505c5 0x1912477c8970289 0x13e424b48f18d5a))) (q (q (w 0x5e40f048f382f2 0xaac154871c91eb 0x1dac154871491ef 0x1c64154876e91f3) (w 0x23f624e848491f7 0x9c247fc7f90289 0x18563da82718c2a 0x16840d588bb053d)) (q (w 0x229e45387769177 0x512480c4550269 0x12ca481c1d1108e 0x241628985110662) (w 0x241e3b581070e29 0x242606682150499 0x242e19783350a29 0x1d1a486c5b50d2d)))) (q (q (q (w 0x1332487c73b07f6 0xb52488c1b50386 0xe7421f491383d2 0x1b1434f4915867a) (w 0x245e1d282f88d3f 0xb42235c81108d5 0x1fac0e949198c3e 0x247635a85a49237)) (q (w 0x247e0b080050bbe 0x158a490c49b0ac1 0x1fcc16949238812 0x16940024925839e) (w 0x20942b245a58b4e 0x97c37f45a7847a 0x97c39b492784ba 0x20da495c7331253))) (q (q (w 0x9942b1492d854a 0x248e1328922925f 0x121a235c40908d6 0x16d4307493182da) (w 0x13c02884d09267 0x24de12f82d4926b 0x132a49cc49d0ac9 0x20ac321493b89b6)) (q (w 0x189249ec5091057 0x14ec2ca45b58b6a 0x16d62da8696927f 0x1a5e29d82a50b31) (w 0x22c24a0c4db0b29 0x250e21b88b1889e 0x251608c83ad087d 0x8ea4a3c3cd0aa5))))) (q (q (q (q (w 0xfb2446c2d1111a 0xa7a4a4c40f019e 0x14ec2cc494b8856 0x46421c494d8882) (w 0x6d40dd81dc929f 0x24ce499868092a3 0xeca4a9c5530b29 0x134c2cd49558792)) (q (w 0x12a42874957854a 0x16cc306823892b3 0x5b411c45b38416 0x256e1e8859a8c1b) (w 0x1202326c6b50c99 0x1ad431e495d8936 0x257e15d85988c7b 0x25863a181e90db9))) (q (q (w 0x25824b1c1c903d6 0x9943c149618fa6 0x259e1d5843e92cb 0x1c2a4b4c6ad0cfd) (w 0xb41f942ad855a 0xf2c17c496b8052 0x207640e864292db 0x7324b7c4b30a1d)) (q (w 0x15542b547eb8fd6 0x25ce1ff856292e3 0x8f24bac8890d25 0x15c2499c4851266) (w 0x12c42b549778936 0x25ee1a3843e92f3 0x17fa4bec5fb039d 0x60c12845ff913e)))) (q (q (q (w 0x25fe43c823a913f 0xbc4002891d0c59 0x26062c88556923b 0x260e02e82c30265) (w 0x9424c2c27f05c1 0x85c1514987842e 0x262e15b829e9313 0x166a441c88302c1)) (q (w 0xf342ca498d854a 0x202e4058464931f 0x1a6a4c8c38f08d1 0xeac1f749938cde) (w 0x114c1a1843a932b 0x2136207884c932f 0x10e44ccc3d10a65 0xff4232499b8752))) (q (q (w 0xfcc19483ee933b 0x16ae2d58160933f 0x1f024d0c2270a3e 0x235a4d1c5770756) (w 0x22541ef48d789ea 0x70c2ca49a58282 0x11924d4c599134f 0x11040a089ab9032)) (q (w 0x117c4b384370202 0xd7421c49ad8756 0x2fc0a049af887e 0x26ce10b85389363) (w 0x26d61988327092d 0x5124dbc4710a65 0xb424dcc23b113a 0x14bc2a949bb8566))))))) (q (q (q (q (q (q (w 0x222e44582d0937b 0x14cc24d853b0abd 0x129c28a49bf8926 0x11a24e1c5a11383) (w 0x271e1f089c5916a 0x14524e4c14b05c1 0x15940f189cb8936 0x11a24e6c26f05aa)) (q (w 0x27460a189cf9032 0x41c0a049d3870a 0x1024409856493ab 0xff444b4813893a) (w 0x13224ebc9b1017e 0x264c33649d989c2 0x152c26f84b49327 0x27761a384d093b7))) (q (q (w 0x8724efc4710b42 0x11c44ef85390362 0x23741b949e18016 0x223c32d49e388d2) (w 0xa9414f488f8476 0x227644e823a93cb 0x137c4bc49e78282 0x15b4129823a93d3)) (q (w 0x184434184810936 0x27ae1f0865b0cde 0x1ba24f6c20b0e66 0xc044f684170182) (w 0x27a41fa840d0e76 0x152c299853708da 0x11924f6c7410e66 0xf84407c657101e)))) (q (q (q (w 0x243c4f8c0cb13df 0x1cec39e84410602 0x1d044f6845f087a 0x5124f6c73313c2) (w 0x27d61ef89f3912a 0x27a24fbc9cf0281 0x14024fcc54b081a 0x3044f549fb8706)) (q (w 0x27a41fa84170dd2 0x1d042a585370416 0x32c09f49eb8e66 0x1cec487810113fb) (w 0x1cec18089eb0e7a 0x1344236873308be 0x1d042d089ed00a6 0x26dc4fc49e193c2))) (q (q (w 0x6c44c449eb8a96 0x27e60d489de93db 0x1d224ffc38108d1 0x10f42278a018aea) (w 0x27b4502c7351407 0x275c3744a0793c2 0x152c4f484170e7a 0x27e43a083010202)) (q (w 0x12040c581709413 0x196c3378683090e 0x17b432983a307ba 0x16b42d786650c3a) (w 0x1ce406480c5000a 0x404020813f0e3e 0x1cf4487873b0602 0x11b411983b50a32))))) (q (q (q (q (w 0x1d042d0805309a2 0x1cec5038a0913f2 0x62e1a389e108be 0x214429c84bf0545) (w 0x15d439a49e1940a 0x15343a4811913f3 0x344f080ab0a6e 0x21444fc49e18316)) (q (w 0x14cc2a687490a72 0x62e0c589e1097a 0x1cf421e810113ad 0xf2c374873b0602) (w 0x152c4f589e9082e 0xae44e449e18e82 0x27ae488829a93d3 0x27e64d98217097e))) (q (q (w 0xdf431bc63705e1 0x28062a68a00940b 0x52448881c50279 0x274c37486cd0166) (w 0x40408e842713ae 0x2400385a11406 0x168439989f90e6a 0x5024fcc73b0602)) (q (w 0x11042324a038202 0x281c501843c940f 0x1b1435686670bae 0x32c1f086550cae) (w 0x1cec180890f13f2 0x62c4f0845f0e7a 0x280439a46578e82 0x1c124f0c5331366)))) (q (q (q (w 0x162c495844b0572 0x1b1435486bf0ac6 0xa7c1f082a50caa 0x2784399821d0196) (w 0x1cec39e8301121e 0x1d1c3a4845f0866 0x14e429d854b0a9a 0x195c25e84c10a66)) (q (w 0x62c00484d30e82 0x124c01684948cab 0x1954238853313b6 0x13420c5c5a10316) (w 0x207c304465588da 0x1202304c23b08ca 0x12741c1850110aa 0x1afe337865a8caf))) (q (q (w 0x50242ac31307d5 0x18a44dd49db9032 0x18ac30949e18ce2 0xfac01583ee8c27) (w 0x14cc25b85a293f3 0x12de0c5843707a2 0x12dc500c4b90b45 0x264c231418b8316)) (q (w 0x20ac28044b78a02 0x8fa415c3830faa 0x27e442a4a098c26 0x282e1c1850690ab) (w 0x60a506c3f508c9 0x283e125824d0052 0x62c508c4e505f1 0x62c1d48a108317)))))) (q (q (q (q (q (w 0x284606581408317 0xbc433986b50c59 0x284e1d482f88c5b 0xf7a50ac49d0901) (w 0x94250bc6691126 0xbc250cc4990056 0xb418846318c62 0x28762498a1b892a)) (q (w 0x15aa50fc4b50925 0x9d41274a21894e 0x28962a485949447 0xc4c1f980b71359) (w 0x1cca513c85507ea 0x26b405b80bd130e 0x289c2ba896b0e6a 0x1054374885507ea))) (q (q (w 0x10dc458874910aa 0x117c39e82f90686 0x32c43d8a02935b 0xd0c21b84410706) (w 0x1cec3a182f9135e 0x289e4d6873d0e66 0x1d24514c8b11449 0x9dc068824c9457)) (q (w 0x85c00689d70dd2 0x15d439a811b0232 0xbe44d781010e76 0x1d044d6873b0602) (w 0x62c515873d144e 0xf8445a8462935b 0x28b60d38734944f 0xbe41a184cd0aea)))) (q (q (q (w 0x28ac4d685a10316 0x18d417849ad8316 0x120433282ff0c6b 0x14cc0b0846d0bca) (w 0x14ec2a08543031a 0x1a6c40b85650a12 0x19b433786b10d06 0x15061c1849d08c6)) (q (w 0x1104336c343086d 0x1cf442a83f50a82 0x1d0439f871f0e72 0x1d1c3a182f90692) (w 0x155c2994a2b935a 0x28c64b5824e945f 0x110439e890f0a81 0x1ce45158343086e))) (q (q (w 0xd243a0873f0e3e 0x26b43a3874305f2 0x205c220893e9457 0x24fe33386a908c6) (w 0x28ac3a483431285 0x100426c4a2b85f2 0x1a4c49f8501080a 0x1d2424e873f0e72)) (q (w 0x28ce408855e927f 0x165c220853b08c6 0x161c2314a358b36 0x19f43628667127e) (w 0xe0c24086571042 0x1324487846d0602 0x117c39d83430e7a 0x1d1c24e8a2b0b42))))) (q (q (q (q (w 0x1d040c58743135a 0x1ba249fc2f90692 0xfd420483ef019e 0x2dc2ee8144935b) (w 0x237423345dd8c56 0x144a51bc3751457 0x17640a14a398366 0xddc323c6470d32)) (q (w 0x10f451ec1011477 0xc0451c837b06c6 0x13342d1845f0e76 0x168a51cc4ef0686) (w 0x237c2344a3f89de 0xbe451c893e9483 0x10da49fc7410316 0x130c4bc8a398796))) (q (q (w 0x46c21f4a4389de 0x291e2278a24948b 0x152c2998a430b45 0xb1439b4a43927e) (w 0x292e05f89c69493 0xfd420b8a4d8dd2 0xc043a189790706 0x1a0c4ae4a4f8e82)) (q (w 0x196c1bd866f0a1e 0x1ba405f83e1138e 0x8ea32dc3f5082e 0x85c399866f8196) (w 0x183c10585750e6a 0x94c24086810d32 0x196c2b5856f0936 0x1cec39e8301149e)))) (q (q (q (w 0x1684523845f0e92 0x14cc29b846d1486 0x24fc3a0818b0a96 0x1a06277896e8cb7) (w 0x20763ea881d102d 0x13bc4b7837b13c5 0x243c180881d0e86 0x10dc19e88550e76)) (q (w 0x1d0432d87470316 0x24fc1e883cd0a76 0x135425b4a438e7a 0x293e2618436948f) (w 0x24fc1e585330b46 0xe0c2314a519486 0x10dc220873d121e 0x120433e86c50cce))) (q (q (w 0x1d0c39d849d0602 0x1d0427784c310aa 0x14cc236865b0e8e 0x1652521ca511486) (w 0x294e3a48a51889e 0x1192521ca430b45 0x28543a149e193c2 0xe0c5234a558e82)) (q (w 0x20822a0c49d0a82 0xc042a086570b0e 0x19fe478867e8a83 0x20863a18a550faa) (w 0x1ce43a1854114a5 0x14cc236873f0e3e 0x16543a448f18e82 0x19f640f867c948f)))))))) (q (q (q (q (q (q (q (w 0x25bc1cb82071209 0x1cf448788f1103f 0x1cec2d0874705ee 0x62c49f865b1486) (w 0x11b419e84c891e3 0x15061808541103a 0x1ce42a0881f0e85 0x16843a0873f0e3e)) (q (w 0x15343a4873d121e 0x290c39d88f10a76 0x62c49f82f70e8e 0x1506521845f0cb6) (w 0x144232dc2b90539 0x10da40fc1e30936 0xc043ea48f186c6 0x243c24d855e927f))) (q (q (w 0x32521c747143a 0xfbc4fc8a53814e 0x1b143548a4308be 0x1d0c19e87d50c86) (w 0x190e02b8a1f05f6 0x19a4289837b08d1 0x290c35586ad0366 0x190c2d1845f121e)) (q (w 0x14ec39e83cd0a96 0x132446b85390a66 0x150427a818b08e2 0x1aae1a182f88c87) (w 0x11c427a84c90c86 0x143a2a0c18b0a82 0x226c1ee4643894e 0x287e137888a8d8b)))) (q (q (q (w 0x92a521c25d05a9 0x15ba52bc24d0052 0x28405a4a5984ea 0x259e22f896694b7) (w 0x26024b0c2cb12c1 0x5640cd498187a2 0x128623b84a08337 0xc1a2a3c47b0a8d)) (q (w 0xba41a0430785ce 0x6760ac819c8683 0x1292251c4770945 0x11ec2a244a588ee) (w 0x84e0ad82128a8b 0x135a0b8c15702e1 0xbac1d144d788f2 0xe8617583a08747))) (q (q (w 0x5ca0bac15702e9 0x574237417382ae 0x11be397861482bb 0x1230ac47b1341) (w 0x16bc00245ad8b5a 0x162d480048b5f 0x58204dc5c90135 0x17840b045a98bbe)) (q (w 0x177e2f181608b93 0xbc20b0c5e502c1 0x18cc17845e18c5e 0x178e35c857885e3) (w 0x15e22f2c6bb0af1 0x1b0c2e845798d7a 0x26e361809a8ba3 0x170a2e5c6ad0b95))))) (q (q (q (q (w 0x18ac2e345c38d32 0x173631585cc8b8f 0x18e2315c6b50ce5 0x1ad42f4462f8d6a) (w 0x17c635a85f08bd3 0x17822e4c6b70b91 0x1a9c33a45e18d6e 0x1635380048c67)) (q (w 0x19da318c6a70c61 0x1a442ef46398d22 0xbc634882f08bbf 0x19422dfc6650b7d) (w 0x199433146518cca 0x16b633285ac8cc7 0x170231ac6650c69 0x18742f745c18c3a))) (q (q (w 0x181e30e86068bdf 0x5722d7c61d0b5d 0x26f20aec47505da 0x56c30a461d8792) (w 0x199636288168c2b 0x144a339c2a905a1 0x2a444f467586d2 0x6d414e46778012)) (q (w 0x141a34cc2a30d23 0xf7a353c2d30b6a 0x1592356c5631136 0x266235ac5d70ffa) (w 0xf2429c46b7878e 0x191c1bc46b98a6a 0x1af627885a28d77 0x16ba361c1c30b31)))) (q (q (q (w 0x1b160a280c9018a 0xb8a4ccc54b1441 0x243428349a18586 0x29762ab8536937b) (w 0x159252fc5af0cf5 0x126c3ffc2d50ffe 0x2986289850f03c6 0x125a531c8310289)) (q (w 0x191c1ba4a6582c6 0x32533c3870c8f 0xaec2cd4a6982fa 0x85c348898894d7) (w 0x29b605f89a48d23 0xdca537c30f07e5 0x18a41684a7185f6 0x1ab606086ac94e7))) (q (q (w 0x166253ac4d30991 0x29c41f54a778792 0x29e60dc84d094e3 0x140253dc0c107bd) (w 0x940064a7d89a6 0x1ab613286ac94ff 0x158a540c6350d11 0x1aa434bc2d10d2e)) (q (w 0x2a0e32e88990c52 0x135e26b86350d19 0x1a362e486870941 0x32542c301027d) (w 0xfbc4fc8a87814a 0x29402a800c9513 0xfbc4fc84370872 0x2732546c3a51517)))))) (q (q (q (q (q (w 0x175c3f287fd0c3e 0x2a3e069800c939b 0x94c4dd49499292 0x2a4e2a789a89523) (w 0x165254ac1010875 0xcf421b4a978a9e 0x137c2884a99873a 0xb542da85089537)) (q (w 0x2a7e1808480953b 0x291e29d853d148d 0xa7233bc0af0ced 0x9c1f94aa18416) (w 0x2a9624d850e9547 0x1cda553c1930941 0x116c17c4aa985a2 0xf2c4c74aab88b2))) (q (q (w 0x2ab62548492931f 0x143a557c20905c5 0x1442558c32b064e 0x2022559c5130662) (w 0x82428a480989ea 0x2ade2388a2e956b 0x13d455cc4710991 0x159411685469577)) (q (w 0x2fc3744abd8abe 0x14441038396957f 0xbd417b84ef0a1e 0x14ec2af849b12a6) (w 0xe8a560c7470b2a 0x2561ee83e1012a 0x2b0e0c584a91011 0x166c562c1b511ad)))) (q (q (q (w 0xc5c1784ac789b6 0x2541ce864f0a82 0x1d1439c873f07ba 0xbe41d485409593) (w 0x2b36186800c9597 0xe1428982070d99 0x21bc2348acf86f6 0x1d2426d8ac10d62)) (q (w 0x158a568c90f0882 0x10f2553c55f154e 0x161c2af4ad3897a 0x198422645878a02) (w 0x103c54446618c62 0x10dc21c83470686 0xd0c2644ad588be 0xf345464ad789ba))) (q (q (w 0x117c26d894112a6 0x2b6610482e4951b 0x219256dc3610101 0x364537486589de) (w 0x14041aa84d894df 0x6d426544d9893a 0x13bc26d859b15bb 0x1ce439f84d90e86)) (q (w 0x11cc3a484410e8e 0xeac5454adf88fa 0xd0c5654a8b88be 0x2b0c2548ab915c3) (w 0x203c1ee4ac39012 0x1172407c2fb073a 0x1192571c967022a 0x19c2572c2d110e2))))) (q (q (q (q (w 0xbd42a04ae794e6 0xcd41f54ae9956e 0x2bae2a083091012 0x2b8a576c45f0b45) (w 0x15041a382f305ea 0x25241f64ae38756 0x2b5418488b09293 0x259a56ac45f07d6)) (q (w 0x3544ca4aef822a 0x2bce419867095e3 0x110421c810113a1 0x2bde4848a6895eb) (w 0x1cd44bdc11b12f5 0x2bdc24b4af98aee 0x158c2af82530936 0x2bf627a85a295f7))) (q (q (w 0x147c24d8a6510a5 0x1ccc49585630aca 0x46c1a3843a94cb 0x1cdc27a8a6495ff) (w 0xf7428e881694cb 0x199c33488990ffa 0x146c4118a549603 0xe741ee86650cb2)) (q (w 0xe0c580846315ea 0x1d041808a3f0e86 0x243c39d874715fa 0x168456746658e8a) (w 0x16845684acf89b6 0x1332568c7450ae6 0x2c0e2128af5834e 0x118c33487fd1582)))) (q (q (q (w 0x243c26d8acf15a2 0x15dc39a85730e92 0x2b0633285a10e8a 0x15cc3a484e3148d) (w 0x46c1a3843c948f 0x1cd45238afa959f 0x130414f4ad18aee 0xaec501859b087a)) (q (w 0x2b443998a650196 0x1cd456785730e92 0xbec1bb4a658aee 0x184c46d87fd14ca) (w 0x19c433386691062 0x2b461c1844108d2 0x158c1298af7049d 0x2dc065851d0e66))) (q (q (w 0x299417d8a2707ba 0x20c42bb8735159e 0x199c44c86710c26 0x299623186690ffa) (w 0xa7c24d84bf0925 0x2bde26985930a02 0x2bdc26685771459 0x15dc39a85730e92)) (q (w 0x296c07d4a2d8e8a 0x1ccc2b18253049a 0xf7405b80cb0a3a 0xbec194832d144e) (w 0x115c2128427145a 0x1ff4532844f1162 0x19ac3348899121a 0x1d1c56884630cce))))))) (q (q (q (q (q (q (w 0x15cc3a4890f0e76 0xe0c33285a10e8a 0x11a2196cac10e86 0x299605f8a2d9036) (w 0x82c2944ad18706 0x6c426882a308da 0xbec3998a4715f6 0x1ff41ef83dd0196)) (q (w 0x199c33488990d3e 0x108c217843108d2 0x2b44374832d073a 0x1d1c56087430706) (w 0x15dc39a890f0e76 0xcb633285a10e8a 0x132417a842512a5 0xe0c3a184db12de))) (q (q (w 0x14a623985a106f6 0x136c264833d13c5 0x1d0c58084688d3f 0x11cc18085290d3e) (w 0x19942d0832d0e82 0x1d24487873b0e8e 0xdd2196c7450ae6 0x280c21c4529867a)) (q (w 0x226406583df073a 0x199633886671062 0x2b3234fc51d07bd 0x2ae4268818b0362) (w 0x2b2a4b7c4f508e2 0x25bc1a18347159a 0x2ba42ba83b10e6a 0x13d45618ac70e92)))) (q (q (q (w 0x11c453c8ab892df 0x157a560c4f5148f 0x32c2be83df1136 0x5f4399866508c6) (w 0xc3440484990936 0xd0c1a38acb001a 0xe741d88ac1085e 0x1cec3a3874915d2)) (q (w 0xe0c27a8471121e 0x1996196896f0e86 0x202244dc30d0931 0x5f444d4ac78936) (w 0x11c410c800d1137 0xbec4df4acd89ea 0x19a446d87fd0faa 0x10f419e84690cce))) (q (q (w 0x14e41c184f50156 0x14c21e4afb88e2 0x87456689df068e 0x11c42a0853915f6) (w 0x140417d8ac693bf 0x19ac44c890d07ba 0x138c55c4ac78cce 0x13d457e89df085e)) (q (w 0x1acc0b18a0893bf 0xc3406589bf0932 0x2b3c10588510e66 0x11c42a085391366) (w 0x2b1c234430d89ea 0xe742178ab909a6 0x13d44ef8afd061a 0x25bc3a186650706))))) (q (q (q (q (w 0xcb4487873b0e8e 0x2ba42148ac0861b 0x126419584948ccb 0x2ae421285a292df) (w 0x11c427a85330b1a 0x1d0c1c184b6937f 0x202456184d30936 0x26fc214880f1572)) (q (w 0x13d418684410cca 0xc36196890f0e76 0x502332c2bf0b35 0xa7a407c0b71062) (w 0x24ac54149df857e 0xaec14f4a098e6e 0x2b0e15f829c9573 0xe0c129882f08c5))) (q (q (w 0x12443a1853b0496 0x85c4d986bd0a6e 0x164414e44918b46 0x285c232482f8a6e) (w 0x26a429d881c942f 0xcf42d184ef0e86 0x10da563c741103b 0x2aca40ec741103a)) (q (w 0x1d0c26d859b0376 0x4040a14acd8706 0x19c421e883115d3 0x2b344f18469067a) (w 0x150440e85a115f7 0xc0439a85750e92 0xbd42ab481d8e82 0x85c29b8541158e)))) (q (q (q (w 0x27f43994ac78e8e 0x10e421b8101158e 0xc3440e87410602 0x1d1c39d890f065a) (w 0xbd457d8556958f 0xc0410b85370a82 0xcb4186881d0e82 0x16843a3873b121e)) (q (w 0x2a942404afb958e 0xbd4517846d097a 0x6e414f4aa58a82 0x282415d859b1603) (w 0xdcc3a1837b154a 0x280c21e833d127e 0x196441888751046 0x1ccc06583e10cba))) (q (q (w 0x207456385a115f6 0xc04196890f0e8e 0x207639d830d0e82 0x118a504c8db06ed) (w 0xc04552c38311be 0x2bee08b829c958f 0xbd429b845d1302 0x1cd42a0821705e6)) (q (w 0x1d0a582c7490aea 0x1104583cac7147e 0x1cec487830d0e82 0xaa44054b09903a) (w 0x2c2c10287369617 0x13bc26d8ab303c6 0x25764ae88649617 0x1cec58289f10e65)))))) (q (q (q (q (q (w 0xf824f8c441121e 0x85c44c87330196 0x1cd4232882f0cce 0x22c422b87051616) (w 0x1d0c584842713e2 0x243c40e8441158e 0xc343a08301065a 0x155c29a481d8e76)) (q (w 0x85c21d82a3098e 0x27c62258464905f 0xb42584c1170e0a 0x1cdc49585630afe) (w 0x2264354865d0c52 0x82426f8ab2961b 0xe1427786cd161a 0x24fc1b98acb0e86))) (q (q (w 0x10ec417833d0686 0x21d419683a90e8e 0x15d439a8b090cb2 0xf7444986690e92) (w 0x1d04180881d073a 0x20be487873b061a 0x126c234837b0a1d 0x11b425f8a550902)) (q (w 0x85c2ab82a30a6a 0x2c362d087410e8e 0x24ac587c49b1569 0xe142b1855f0d9a) (w 0x1194234857d06f6 0x226435488930cd2 0x2b1a366c5a10e8e 0x1d0c1c1849d0b0e)))) (q (q (q (w 0x2c244178b0d0d9a 0x1d1c3a485750e6a 0x2434411832d0752 0x1aa444986690cb2) (w 0x20741ce83dd1132 0xc343a08301121e 0x13bc56645878e76 0x2b2c49f83730e86)) (q (w 0xc0421d8997067a 0x136c41f89408d9b 0xe0c1bb482f89de 0x20bc495c743107f) (w 0x196443a86cd086a 0x1d04180839d07ba 0x11b453a85008d9b 0x1d0c52a8383093a))) (q (q (w 0x16842178741105e 0xcb43a385870d9a 0xf7432c890d1046 0xc04487881d073a) (w 0xcb639d830d0e82 0xcb42208423160d 0x1cec1868741103a 0x2dc1f9430d921e)) (q (w 0xcf44f189f705f6 0x117c21c84370202 0xe942718952865b 0x2a343a18383065a) (w 0xc343a285730e92 0x1a4c56f84668b0f 0xdcc43a88db0cd6 0x3406983ed05f6))))) (q (q (q (q (w 0x2b5408c833d0e82 0x1d0c1c18439086e 0x1d2422f8aff151a 0x207618783f08d9b) (w 0xfc2417c2210545 0x138417c890f8616 0x341fa85730e92 0x117c2bb873515fe)) (q (w 0x3406989530e8a 0x1ba436683ad074a 0xfd420284010812 0x1d2439a8aff0b0e) (w 0x1d1c3a285730aee 0x27da2c3c30d08be 0x219405b87430706 0xca4197833507e6))) (q (q (w 0xfd42ba87490a82 0x199c58446cd8202 0x21940a087490fca 0xe0c1f98743016e) (w 0xcb4194832f066a 0x40454583f50a82 0x1cd422f83ab0872 0xeac54584390d9a)) (q (w 0xcb6186845f0b0e 0xfd42c3cab107d5 0x1d242778b0b09b6 0xbbc55e46cd8aea) (w 0x16c434786a50fa2 0x205c2b2818d045a 0x19a448687fd0a12 0x127423184b70cd6)))) (q (q (q (w 0xbbe43d8140845b 0xfd41f780b7020e 0x1b343a18383045a 0x22c422b87410e0a) (w 0x1d143a483ab137e 0x1c7c39f85770aea 0x2192347c44108be 0x28fa366c32f066a)) (q (w 0x26fe186870588be 0x17a415d892902e1 0x63418285a9146a 0x159452a848309a6) (w 0x146c29f85090a02 0x2bf43a08817093a 0x15cc3a4871f0e7e 0x24343fe87430706))) (q (q (w 0x199c33586690fbe 0x1d0c1c1853f88c6 0xcf451587d49253 0xc2c0068119087e) (w 0x1024374894905f6 0x117c57c892907ea 0x14fa494c7430706 0x1d0c1c187450882)) (q (w 0x6c4426800c8a7f 0x127428084d3099e 0x243457e874108e6 0x252622084670cd6) (w 0x6c424e8a7d099d 0xc24006874108e6 0x19ac48689490616 0x14fc20486e908ce))))))))) (q (q (q (q (q (q (q (q (w 0xe0c49483ad0852 0x22c422989bf0e86 0x117c3a285730e92 0xcb434787350882) (w 0xa8a29fc747061a 0x143a494c30b10a2 0x24a41f5832f066a 0x45c4b384c7097a)) (q (w 0xbcc17a8a2f08ba 0x117c2a084ef15c6 0x1b342c349498756 0x8ea2c3c4ef09b6) (w 0x82c10b873304ca 0x25242c388b0937f 0x204a4a4c3ab08be 0xfac20986e904ca))) (q (q (w 0x259c19e882105f6 0x28bc22e846d022e 0x2bac17982f50e82 0x1d1c58287330a82) (w 0x1d0c1c183ab08be 0x1d0424887329043 0x14dc29d881708d6 0x19a430987fd137e)) (q (w 0x2dc23186e90ce2 0xfac1f983f50826 0x8b2235c3830882 0x1d041c1871f0e7e) (w 0xd1c4b3422d8e86 0x26b4006811b0923 0x11ac1858309045a 0x1d0c410857b1162)))) (q (q (q (w 0x14fc28c83ab1292 0xcb4220868f0e6a 0x8b6186874708be 0xc360d88113053d) (w 0xcb621d80ad0765 0x1342235c8090e81 0x69c14f453f834e 0x1402410c2b70d1f)) (q (w 0x10ea26ac37f09aa 0x85c1254949867a 0x26fe2548864935b 0x3f407f809d0169) (w 0x8b6116873c813b 0xb4251ac44b08cd 0x114417c4a5584a6 0x29e42644a7d88aa))) (q (q (w 0x2a3631e85da94f3 0xe0c563c30106ed 0x1d0c2568864959b 0x128a56ac37b0706) (w 0x9d416f44a39502 0x124c016817e95bf 0x88c1284aeb892a 0x2c161fa856e95f3)) (q (w 0xbe2583c593053d 0x103417c4b09895a 0x36440e440d8822 0x124c1948a1c9617) (w 0x106420b82f8961b 0x2c4e13c82e49623 0x129c51083d112e1 0xf2c1b187da92e3))))) (q (q (q (q (w 0xcf42148a708fb7 0x29c62aa856e9443 0x166a196c32d086d 0x15c258ac4e31222) (w 0x63c2514b1784f2 0x2c6628085070642 0x166a58dc1110871 0xd0c4ec4b1d858e)) (q (w 0x1996271866493b3 0x163427a8b0315f9 0x199445884ab0ad6 0xa5c2674b1f845a) (w 0xd0c4cb84e10b36 0xa7c05582209643 0x1cd2592c29b1647 0x15cc3a485770cca))) (q (q (w 0x14043a14b278e8a 0x133a594c49b095a 0x15ac2c68b2b834e 0x2c7c5638740965b) (w 0x2b54233866711b6 0x2cbe220822d1162 0x8b459484d31655 0x1cec22f8a21165a)) (q (w 0x19ac46d890d165e 0x22c456a84670cce 0x2c7c2398b270882 0x1d242bb87350e7a) (w 0x288611687450ae6 0x2c7e4ec85a11641 0x168c590c4f508e5 0x2bdc5814b27963e)))) (q (q (q (w 0x280c3a084f515fa 0x292c418890d0602 0x1cec338866b017e 0x104423187430dd2) (w 0x2b5436683290832 0xfd433284411162 0x15dc3a487351442 0x1d14116873d0ae6)) (q (w 0x288610a82509407 0x166a56ac37b1385 0x219257bc4e30592 0xf942a04b038936) (w 0x11c427a8329161a 0xdec28943e59012 0x2cb619583ea9653 0x69c14d4b2f8a82))) (q (q (w 0x2cba599c2171663 0x2b02597c3ab08be 0x14e2570c4ab15c2 0x62c5144b358762) (w 0x2ce61038516966f 0x50259dc99308cd 0xd7c21b4b3d817a 0x114c5124b3f86d2)) (q (w 0x3440be824e9683 0x117c59f840c9687 0x85c14e4b3f8756 0x117c59688b0968b) (w 0x1502596ca8b0756 0x280c11683ab0822 0x1324277892a968f 0x21d4411848108da)))))) (q (q (q (q (q (w 0x1d0418083dd0cb2 0x2b2c1ce83431576 0x126c19a85410316 0x1cec50183f50e7a) (w 0x1064526492b968e 0xdda526c3f50a82 0xf7432c8b4990ea 0x1cf41c18a4d073a)) (q (w 0xf943a0830107ea 0x1cec501822d1256 0x106455f4a4d968e 0xf741f0839d0a82) (w 0x137c2874abf87ea 0x2d361fa84689697 0x19a45a6837b1695 0x1d0c2778abf1126))) (q (q (w 0xf943a08301149a 0x1cec501873d045a 0x28921f2c92b168e 0x2cfc5a0492b89c6) (w 0x1b0c5124a4d881a 0xc0423546c38882 0x2afe1bb846b85f6 0x11ac55f84611591)) (q (w 0x18b40ae4abf8a32 0x1a4c24084d50c5b 0xddc32288db12d2 0xc0455283f907ee) (w 0x1cfc1c18ae10e82 0x126c3a485190e72 0x2bd226acb2f0e76 0x13bc565818b0686)))) (q (q (q (w 0x2824349418b895a 0x1d042c083010a02 0x1d0c570838309aa 0x126c597873b0316) (w 0x62e3a485750e6a 0x259c29c84c71251 0x15041f58a8910a2 0xeac22f8ae313f2)) (q (w 0x244414f44d59516 0x1cec235883e8a83 0x1d242ba873509aa 0x280c1f2873d0316) (w 0x1cf41c18a2b045a 0x24a62778b4a8e83 0x14b40dd8a3d0541 0x137c0d384cb0a22))) (q (q (w 0x13bc2b5892906f6 0x1cec23587410e86 0x1d242ba873509aa 0x280c39e83e50316) (w 0xe0c5a444d5845a 0x9544d687328e83 0xb440b185b104a6 0x57439b849f090e)) (q (w 0x19e458b85011632 0x18d437489690d26 0xff432288db0c6e 0x19645648abf07f2) (w 0x1cfc1c187410c4a 0x14642ac871f0e72 0x16042c285750e6a 0x1cec23584470886))))) (q (q (q (q (w 0x1d2426a84411516 0x8b439e83e50316 0x2714564449f9406 0x2c5c3148aa88e3f) (w 0xff41bb86e90c96 0x94c494837b0e3e 0x11ac24f87430ae2 0x110c2238a8b0e76)) (q (w 0x62c26a84410b0a 0x8b450185190e92 0x29220c5c3e50e7a 0x18a42cb82a505a2) (w 0x118c25b867109a6 0x21cc168446b84a6 0x140224fc253054a 0x127c2cb84d31676))) (q (q (w 0xff437482790e6e 0xe0c596873b08d6 0x15ac24d856f0e7a 0x62c50183e50a92) (w 0x13a42cb446b845a 0x15ac2568b36893f 0x62c50183e50a92 0x139c51243e5845a)) (q (w 0x12de1d488b105f2 0x1b0c23583e50e85 0x8b4501818b0a92 0x8b615b82de8317) (w 0x16a21f2c217141d 0x25e2235c15d0c56 0x60a26ac2f50a9e 0x138c2cb46c3894e)))) (q (q (q (w 0x1c7e10385128dd3 0xff453d473589be 0x15c413b8aea8e7f 0x1d0e54982f88e83) (w 0x24a64588a9705f1 0x1b160a181050d89 0x11924e2c0b70289 0x7c42d848119022)) (q (w 0x1486290823a9407 0xb82504c0cb0289 0x1a8c2a24a3d84ea 0xd744b64a498c6a) (w 0x2a2610182e294f7 0xfba549c11b13d9 0x14ca54bc3af01ae 0xea42994aa58a96))) (q (q (w 0x1b344c782f89553 0x86c151498f89b6 0x1a8e31a86a2957f 0x1406280899308d1) (w 0x2c6a564c3fb08d1 0x28cc2344acb8762 0xbdc27389529467 0x2b86117856092a7)) (q (w 0x222a571c9930a11 0x1f6c2b54af58a7a 0x2f44dc4b198b2a 0x2cb605783b29637) (w 0x139c2ca85670a1d 0x2cde1e68554965f 0x2b8c2344b3b8ada 0x2d062368482967f))))))) (q (q (q (q (q (q (w 0x2d1e01480a90019 0x179a5a4c1ab053d 0x4a40c68353077a 0x112c4f045e78256) (w 0xacc225880a93c3 0x2d36137875c9697 0xa8a5a7c67108cd 0x11c42684b51835a)) (q (w 0x2d562ba874a96a7 0x2d5e204826f15c9 0x16ba3f9c7f3039d 0xb425acc1090216) (w 0x16a25adc2690562 0xe444754b5d83ca 0x2d7e0f2816091d7 0xa7a5b0c26d0b61))) (q (q (w 0xf142994b63822e 0x6b414f43c5879a 0x2d9e23883c496cb 0x7825b4c1fb03b9) (w 0x10da5b5c1df0366 0x23ba5b6c43b015a 0x23741ba4b6f817e 0x107417a841e96e3)) (q (w 0x107e3518abc883b 0xa72351c2031341 0x12743ff4abd8436 0x214459a47ff83d6) (w 0x2ac14d4b73801a 0x6ec2894b75853e 0x2de6333846496ef 0x15cc3b382170f51)))) (q (q (q (w 0x105437a4b7b8aea 0x10e25bec25d1172 0x58c0e84b7f9162 0x141a5c1c5b91703) (w 0x58c2d34b8589a6 0x2e1e24984990936 0x7425c4c1fb1209 0xd6c1cb45ff8bfe)) (q (w 0xbe41e584389717 0x2e3e12382a2971b 0xc4a5c8c21d0a71 0xfcc1f783138652) (w 0x14e25cac3ad1727 0xeac5c84b978756 0x2e364d78b8c9733 0x1d925cdc179049d))) (q (q (w 0x2e7615282ab053a 0x1d4a5cfc17f0931 0x115c3874b7d96fa 0xbe25d1c2a91743) (w 0x60c57c4ba58612 0x2ea60f686d0974f 0x8b2521c1eb1485 0xcac1f84bab840a)) (q (w 0x222411c4bad866a 0x10d41f94baf8c3e 0x28e62618a389763 0xc4a5d9c5910aa9) (w 0xc4e1f983ef004e 0xd0c21d8369099d 0x940138498976b 0xfbc1848b8c976f))))) (q (q (q (q (w 0xc241f84b8d87e6 0xecc1e3843a8613 0x66448f4bb9948a 0x2ef61e383b29777) (w 0x2dfa5dfc16d0f49 0x2dfa5e0c2f90752 0x29de17a844f14ee 0x272a5e1c4a70929)) (q (w 0x12b428749cb86f6 0x10a414984ce978b 0x252a5e3c5950b2e 0x168421d494b8b26) (w 0x10bc2d14bc989a2 0xa545e44bcb8972 0x16624a5c94b0b32 0x12ec14985a30846))) (q (q (w 0x8745e38bcb1296 0x152429a8533015e 0x132c1af84d09297 0x2f1e1c1850886bf) (w 0x12c25e4c3870a11 0xe0c2804bcd866a 0x2efe5df87528a03 0x2dc61c18b7108d1)) (q (w 0xacc0f580cb10d9 0x1eb438887790f2a 0xf7a5e7c7a70ea6 0xacc3884bd18196) (w 0xd0c2728b2a97a7 0x2cae057821d05f2 0x19645eac87506f1 0x2f6618083dd17af)))) (q (q (q (w 0x21d41ba4bdb87ea 0x5b41c182390c1e 0x1d4439d879b0f2a 0x1cfa5edc25317b6) (w 0x1d5c37c80c1111e 0x2f6c39fc7990f4a 0xcf421785a309ee 0x2f6e129839d0416)) (q (w 0x1d4a306c60d0315 0x21d43068759107e 0xf7432e86590c26 0x11a25eec3f50602) (w 0x18341c1861110de 0x2f743a8879b0f2a 0x2f6c29f84f70e7e 0x82c1d58b2b0832))) (q (q (w 0x94c1e283f5073a 0x2bc5e6856d043a 0x1c5a306c5350a66 0x1eb239fc76d020e) (w 0x2f6e3b38b2b8aea 0x2bf427a842f148d 0x872306c60d0a66 0x28fc277842f0a7e)) (q (w 0x14d429980af0c1a 0x13bc26f84ca8a7f 0x2f7606589b88c1b 0x13442658bcb0a65) (w 0x14cc057821d034e 0xeac2994bcb8a6a 0x1d34065877697bf 0x18a441882d1028a)))))) (q (q (q (q (q (w 0x2f8e1c1837497c3 0xde25f2cbe10c96 0x2fa63dc8be78602 0x2f843258be50f36) (w 0xa9415e818b179e 0xcf421a8821053e 0x2bc10e81a704a6 0x2f865ee8758979f)) (q (w 0x2f964fd88330d39 0x2fae3a98bdd0f29 0x2fac5f28be10f35 0x70c14f810104a6) (w 0x2f7c5e784cf09a6 0x18345e584f709ea 0x15ac10e849b034e 0x82c4a5853f0ade))) (q (q (w 0x14fe29a8533015e 0x132c5e5c1c3053d 0x24fc4718644979f 0x16b42f948e38602) (w 0x7640268a7e97c3 0xa7c5ba8a7f83ba 0x29fa5f5c19f17cb 0xf442a94bed8232)) (q (w 0x2fc62cd8bef8b2e 0x2fce0bb80d104a1 0x1ae629a86b90aad 0x158a5fac4f303b1) (w 0x25bc18848119022 0x2fde23884988623 0x2fe63be83010eed 0x19925fdc4710929)))) (q (q (q (w 0x2fbe15f84e317de 0x120a5fec2fb0931 0x23742344bff8fbe 0x300e110829a9803) (w 0x154a602c2bf1649 0x6e42cd495b92b6 0x2e262798b88980f 0x138c2654c0989d2)) (q (w 0x303627b81a31817 0x303e0cf8951053d 0x14422a8c95b0aa1 0xebc5c9495b89b6) (w 0x304e1c284689823 0xa7a60ac4f5092d 0x15242cb4c17809e 0x20d627b88349833))) (q (q (w 0x36a513c3fd144d 0x77a60dc3ef13f2 0xb3a60ecbb702f6 0xa40ef4baf975e) (w 0x294c2d08c1f8046 0x166a610c24f0496 0x13dc5f54c239162 0x309e0e181bf184b)) (q (w 0x11cc614c1a30c19 0x2f342b74c2b8432 0x12c42b84c2d8ada 0x30b42aa83cd05ea) (w 0xc8c0098030985b 0xe64179839a985f 0xe6e1c184668733 0x7ac618c49d0a05))))) (q (q (q (q (w 0x30d629684729867 0xdce1ee88a506e5 0xb7a452c2c116c5 0x255c2834c378576) (w 0x19ac314890d05a6 0xc24abc4690ce2 0x11a41bb8323002a 0x256200ac38500ea)) (q (w 0x13c4288495989e2 0x13bc5594c39894e 0x30f622b81509877 0x22c261fc0550239) (w 0xe4c17c4c418726 0x311608b84389887 0x311e19a83291011 0x325c6c45f1719))) (q (q (w 0x21dc0e84c49868e 0x1ab61ff86ac90ef 0xbe2625c4410b35 0x9d41164c4d8956) (w 0x2aac164859e989f 0x314619884b48b3f 0x1bd2629c2750ae1 0x1eaa62ac3fb07fe)) (q (w 0x315e62a86ff07fa 0x31663ca84090de5 0x316e29780af0445 0x317662b8c590f3d) (w 0x215262fc3390105 0x1ea2630c3eb0656 0xb7a631c6fd07fa 0x319e0fb8c65858a)))) (q (q (q (w 0x88a634c04f03b1 0x31ae127824b014e 0x1e0a636c4f70b45 0x6bc42c4c6f87f6) (w 0x77e63481de90b3 0x31a61f5832b0ae1 0x31c61fa857118b9 0xa7414f81ab14a5)) (q (w 0x31d627c85a298e7 0x128a63bc4410871 0x128e23b82e705fa 0x31e613c82b905c1) (w 0x31ee26e83430999 0x1c1a63ec3830eb1 0xe0c2344c7f820e 0x21fe154887e9903))) (q (q (w 0x1f325d9c3d11765 0x13bc56b47cd88be 0x234627b88d095af 0x3162321c4f10c85) (w 0x6246174c5598aa 0x30be0a58c788313 0x256a528c54d14a1 0xb2c5be495b89de)) (q (w 0x216627b885896fb 0x292262cc41118d1 0xff45254a4988f6 0x128e18084a29497) (w 0x1ae035800700d9 0x2c9a036c453163d 0xe141bb4b1f88a6 0x8c5514b278602)))))))) (q (q (q (q (q (q (q (w 0x1c004811c9547 0x23d627c88f498d3 0x286e40484711435 0x5c263cc27f05bd) (w 0xe14371401b8036 0x320e1c286c882e3 0x1e82642c3010909 0xc043df4c878aea)) (q (w 0x13cc0bc89049913 0x3236011824e9917 0x68610c81a10019 0x12d2647c05314fd) (w 0x23ca25ac49512de 0x12743e54c9185f6 0x6cc46b4c938f7e 0x325e1c386d6992b))) (q (q (w 0x32663dd849d0f8d 0x1662188c3110931 0xf241f74c9b88ae 0x327e05280da993b) (w 0x542650c1a317e9 0x90414d4ca3825e 0x329e1028c4e994b 0xa721f4c3e90835)) (q (w 0x136c5354ca9814a 0x32b6274859a9957 0x127a657c42b0b35 0xa6a658c4e90aa2) (w 0x32940eb4cb38372 0x32d60cb829a994b 0x155265bc1f70459 0xe1c36f4cb98792)))) (q (q (q (w 0x186e2ef861a9977 0x2d8a65ec49d0ac1 0xeac4fc4b638572 0x41408185ae997f) (w 0x330e05d85ae9983 0xb82662c1170875 0xf445674cc7856e 0x332e08d82a29993)) (q (w 0x782666c2bd053d 0x2c842674ccf80ce 0x2941514b21899a 0x93a669c24d19a3) (w 0xa41264cd58056 0xfca4d6c217135a 0x10ac2cc4cd788be 0xca44b6461d8c3a))) (q (q (w 0x2f224b6c3ef07e6 0x210c5f74cd98936 0x108266dc2b7034e 0xa9414d4cdd8652) (w 0xf2c2b74cdf8416 0x34407d4ce18a9e 0x32360128c8c99c7 0x3396198832f0ae1)) (q (w 0x782673c2170aa9 0x8546694ce982ee 0x33ae27b84d099a7 0x132a676c1bf17e1) (w 0x35c1264cef837e 0x33ce0bc824a99e3 0xdda67ac39d18ed 0x2cec6294cf786f6))))) (q (q (q (q (w 0x33e650685709677 0x33ee2b68b370ae1 0x9941ff80c10b4d 0x14c02b89668b4f) (w 0xd5c0c8888280af 0x1cc03a82d508ce 0xfdc2e1861f0cce 0x274c2ec87e507f2)) (q (w 0x220a67ec3850286 0xd5c0c8832307ee 0x1d416a846908ce 0x170c30f866700e6) (w 0x2dd2191c5d90fca 0x139c1cb4cff833e 0x308a680c5110a2a 0x139e2a782f909ce))) (q (q (w 0x5423f6c7ed03a1 0xb7a681c24f01a2 0x341e1628d05840a 0x1292684c5490ad9) (w 0xe4417c44a59502 0x342e2788aea9503 0x24ea686c2bb0535 0xaec2cb4d0f89de)) (q (w 0x32c05e86f29a23 0xb8c6208c3c9a27 0x9e42cb85690a2e 0x13a416282051a0e) (w 0x24ce0b68932987b 0x13a41628c3d0b35 0x1bb405f8764987b 0x1bac05f87509883)))) (q (q (q (w 0x2f437c4d139a26 0x231c0e74d1582da 0x34660b689029a2f 0x346e3ae816d0f79) (w 0xeac4d7896d0871 0xcd43e64d1d88be 0xcbc3e64d1f8656 0x206c1cd4d21864e)) (q (w 0x1b5c0f482d29a47 0x32c11e4d258ef2 0x34a60838b3c9a4f 0x302a695c0cb1141) (w 0xcf432a4c0b834e 0x34b61808be7090e 0xb42697c1eb05a5 0x83c11f4d3184ba))) (q (q (w 0x9d4125420f8122 0x2a3e0678a8e9a67 0x1eb469ac5730f51 0x34e63098d269a6f) (w 0x23fa69dc45f0f29 0x32c3ca4d3d83d2 0x181c3524d3f88be 0x1e8464d870e8c0f)) (q (w 0xccc03c803c9937 0x258c3e9877e9a83 0x258e0fe82e28fa7 0x350e14d824103b1) (w 0x14da6a2c1a51085 0x8242894d47842e 0x18d26a4c4ef09b6 0x9bc1684d4b8886)))))) (q (q (q (q (q (w 0x353e15885b09a9b 0x2f1e312890d178d 0x119a235c57708d5 0x354e1c48d5189b2) (w 0x355620084050c6e 0x57433c8d530c69 0x158420084050a36 0x1ff4486886f0aca)) (q (w 0xb4431186250c4e 0x146e13482a7093a 0x8bc2a38a030d49 0xb442b285610802) (w 0x355e08d800c9aa7 0x356622384430c6d 0x352a4ffc40513fd 0x5e425a4d4b888e))) (q (q (w 0x21141538b609ab7 0x16c25b0c1eb05a6 0x326aec26304b2 0x1604233410f821e) (w 0x21bc312890d0a0e 0x6c44604d5f8c4e 0x35861d8894e9183 0x120a6b1c0d101f1)) (q (w 0x6e24e8a150036 0x6c2b285ef1aa9 0x1f7c3fe890d10de 0x187c31186250c4e) (w 0x17a400d4d65893a 0xa9c35485a90fbe 0x7ac6b282d11aa6 0x11a26a9c49d03e2)))) (q (q (q (w 0x1f7c43786931aaa 0x16a42f4801b0d06 0x7ac6a982691406 0x112c3874d5383e2) (w 0x16c42a1858a9aab 0xdf4200863709ae 0x1884360846708ca 0x3596313886f13fe)) (q (w 0x15b26b3c10b0b49 0x15d43b24d69894e 0x35b6083870e9ad7 0x2f226b7c441086d) (w 0x58c11f4d7183e6 0x26860a589a09ae7 0x26826bac4f30b45 0x31c2d249a183ee))) (q (q (w 0x2c444cc82f89aef 0x26664e183910726 0x312a4e1c2c90f41 0x21bc283846709a6) (w 0x312e3128627121a 0x30642cc83691621 0x24826bcc5490ade 0x35ac4e149218a76)) (q (w 0x35f61c787949af7 0x1e846bfc4e30b35 0x100431b4d819ad6 0x35ec22b8d809b07) (w 0x50a6bdcd6b0f42 0x361e30f8d858fca 0xaa41698d89820e 0x35ec387877703c6))))) (q (q (q (q (w 0x2acc4584d8b8eca 0x1e826c7c5931b1b 0x1e624d3cd6b134e 0x21bc46b83831aa2) (w 0x10043128627121a 0x222c16881b5080a 0x15242c7879f115a 0x1e843cb87870a76)) (q (w 0x1d9438782a91ad6 0x21fa2c7c7950eee 0x136c6c64d518706 0x364e2798cad1b23) (w 0x168c6cac4230a6d 0x21bc1cd4d979afe 0x152445682d10c4e 0x35fc22087951b2e))) (q (q (w 0x365e3bb870f0552 0x144a6ccc0250309 0x2c4426d894106c6 0x94c45685490ade) (w 0x36766c382d09b37 0x35ac3d084f31b36 0x1d9438781070552 0x365463a4d9b8eee)) (q (w 0x25440ec8025030a 0x163c27b89a7036a 0x362c6bd8d9b0f36 0x1e6c27b8d968b1f) (w 0x35ec6c5858f1b26 0x163e6b587a10eca 0x269e3f2828d0281 0x5042eb828512fd)))) (q (q (q (w 0x34c26c5c28912ff 0x2cf46c9c7e50c3e 0x1c3c15481071b2f 0x1d942c786f31af6) (w 0x1e722c7c7770ea2 0x136c61c4d7b8aee 0x367e6bd87649b37 0x270c6bf4da18b1e)) (q (w 0x41c0a149c38f42 0x270a6d2c70f1b47 0x22b46ce49c39ad6 0x35ec49581070eee) (w 0x35ac3d089c30e1e 0x71409d49c38eca 0x2e4405580a11b3b 0x16642cd852d18b6))) (q (q (w 0xa94154870f043e 0x1e843b28da11386 0x1e7210fc7771ad6 0x1d9410582110b1e) (w 0x31c5f0458f8ea2 0x1144ea819b0186 0x185c2e882910256 0x41c30f86210fca)) (q (w 0x15bc2298b10808b 0x94c4568d7b0a92 0x1c3c022877705a2 0x1d44393878708ae) (w 0x1ddc5d184410392 0x1c3c154888c808b 0x1bcc689825d08ae 0x1d942c7821f008a))))))) (q (q (q (q (q (q (w 0x1ddc6b587a10ea2 0x66e29d8940808b 0x15aa10fc5490b31 0x12b44858ab30b1a) (w 0x20c422b8da48b1f 0x204a30bc4670ce2 0x34a45d046218706 0x317423286711062)) (q (w 0x1e5422087510de6 0x2e862798d909387 0x36045d1c2c50f41 0x119a694cd6b008a) (w 0x1e6c1c78d8195e6 0xb8c0a786d51742 0x26843878107058a 0x34a40fb84411386))) (q (q (w 0x1d946b587a1008a 0x35ac5d149c38f2a 0xe3c30b4ba1808a 0x1e6c22081fd0daa) (w 0xbba30bc795187a 0x115c38781070706 0x2e8416f82791a26 0x1e6c3b287950c2e)) (q (w 0x110402289c3187a 0x1166b587a11a52 0x1e7430bc4e31831 0x321c3b249c38aee) (w 0x2e8e25585709743 0x144c485836905f1 0x32542858d0a9217 0x8dc0a2450b88e2)))) (q (q (q (w 0x98c0b282389a53 0x36460b681d29ad7 0x35da6b3c1091acd 0x5742414d778186) (w 0x36960ae84869b43 0x2224429828b1b21 0x5b4168861f101a 0x1d443bb879f115a)) (q (w 0x11442e873a9b4f 0x5b442ec28d0516 0x1d94022873b0ea2 0x256c2568a289b53) (w 0x78c0f5879b09b6 0x2c442708a289b57 0x22fc3798dad8832 0x36ac5d7825304ba))) (q (q (w 0x369c2bb879d1b52 0x1cec3a8876502da 0x2ebe3bb8ba1008a 0x1d44429885d0ec9) (w 0x1e7c168861f1112 0x2aa242ec777115a 0x58c4b782f90a9a 0x11c44ec885d1553)) (q (w 0x1d942bb879d09ea 0x21765d787991742 0x1e746d3c4711295 0x2ebc3cc885d0aee) (w 0x151a42ecba10eca 0x25d44294baf877e 0x214a4bac16d1866 0x11c44b781630fd6))))) (q (q (q (q (w 0x7ac4ba879909ea 0x136c270879b05f2 0x16642cd854d09a6 0xa14143879d08ae) (w 0x1cec3a8879f0aee 0x1c3c1528ba1008a 0x1ddc3b2885d0552 0x326c2a4879c8fd7)) (q (w 0xa9415487eb0aee 0x15ec3b2877710ba 0x26d44ac47eb9742 0x2944540485d89e2) (w 0x24124bac5131566 0x2a0626d89b589de 0x12140ae801914bd 0x1a842a340198906))) (q (q (w 0x15940ae84010c72 0x256a52fc4830ac2 0x126c24e879b040a 0x1ff44b48a5e9867) (w 0x326c2fc8d909937 0x8340b6879f0af6 0x17f445b8146841b 0xa340b681d31937)) (q (w 0x30cc145820d046a 0x2e843ca87eb0aee 0x1e7c3b280450e76 0x30c00c420d8ea2) (w 0x1d440b687270f0e 0x16b26d4c0450e76 0xa3c6d483050136 0x19441d081d30332)))) (q (q (q (w 0x57420082310cf2 0x12142b0856514be 0x17ec41186a90906 0x8e4307860b1112) (w 0x1e542bd87270f0e 0x11439d875102da 0x1e7c3b285771866 0x26e1068ba10fd6)) (q (w 0x8fc107810b0031 0x186443c89690522 0x1e1c6c885f70bf2 0x74200cc16d0e4e) (w 0x35dc11f420f83c6 0x57424186850c26 0x6646ae85a90cf6 0x26c12c82630032))) (q (q (w 0x1e1c0b68c33041a 0x1cec3a887270f2e 0x1e7c3f58ba1008a 0x1cea00cc7650aee) (w 0x126c575409b83a6 0x26c2fc87fd0ac2 0x8363cc847109ea 0x8d464d80450135)) (q (w 0xa2c29a853b041a 0x1143a8820b051a 0x15dc3ce879908e2 0x9642d4409b8eca) (w 0x184c0a382391aee 0x79c5f1864b1062 0x2d4c49d833d0f36 0x74c0cb8199051e)))))) (q (q (q (q (q (w 0x1c9c3cb878703a2 0x1e7423884f50f2a 0x359c2d441998aee 0x1c9c3cb87870522) (w 0x96406380c31776 0x21e46b58239047e 0x6642fb85f90c32 0x1c9c3cb87870136)) (q (w 0x1e7c5d0873b0ea2 0x1143b280190f32 0x13d423889d91552 0x15dc3ce80190f32) (w 0x270a00ccba10eca 0x1d9400c809b858a 0x368200cc7eb1742 0x8720ccc5191866))) (q (q (w 0x15342cc420d815e 0x297a118c8b105f2 0x222441186a915c2 0x74a11ac2390c1e) (w 0x19ec0cc86850b72 0x5b461982351aba 0x15ec3a887270f2e 0x115c57b41998f3a)) (q (w 0x58c4b78230846b 0x13d423889d910be 0x11439d81990f32 0xa943f587951742) (w 0x1e7400c8287050a 0x1e7a00cc7650aee 0x1d943f580190136 0x13bc28940199742)))) (q (q (q (w 0x211c0e7404589b6 0x6660d184cc8137 0x8c62f0865f0815 0xc160d981bf0999) (w 0x144c28a84eb1611 0x102e1c88c428743 0x2e0412744eb8742 0x21b430f80b7101a)) (q (w 0x307c52945f785a6 0x5e45cd824b03be 0x68c6458bf48c17 0x194600c84db03f6) (w 0x166a0efc1df1841 0x19443cd465f88ae 0x1fae5598c228ca3 0x26a2328c6511741))) (q (q (w 0x21bc233885f8882 0x1c3c15482d10c4e 0x2acc2b4837b0b3e 0x7ec27485110a26) (w 0x24a22cfc76504a6 0x22fc2398a5f95ae 0x93405b89f707ea 0x343878c2b020e)) (q (w 0x308461181770592 0x11442c8ab306f6 0x28fc26d81fb0c16 0x1e6c2cf80190eca) (w 0x2e843bb87950ca2 0x19462388d7a8b3f 0x6a554c0cd0019 0x9a42e4846b0bd6))))) (q (q (q (q (w 0x1a7431482d504da 0xe0c42785090fbe 0x8cc3b287270f2e 0x280a00dc49d0032) (w 0x354c0ae867b0a36 0x1e6400d85770706 0x1d9439387970f0e 0x6e3cf80190466)) (q (w 0x1d9400d86511ab5 0x13ec00c873b0f2a 0x167c5d087770af6 0x1094512401b8e76) (w 0x11ae27181a3099a 0x6ec16a83831895 0x11cc0bc81d903c6 0x138c0d184cb08d6))) (q (q (w 0x146e00c85a304a6 0x17ae45f8bcd1a11 0x194627d87651af6 0x342410f83351555) (w 0x146c328467b917e 0x31ac23585a28ca3 0x1e5428d865102f2 0xfd44bb446b8032)) (q (w 0x167c235801a8a37 0x6e5d087770e76 0x115c387838510fd 0x81c2cd86d50882) (w 0x1e543b281e30376 0x24145d084db0eee 0x32c2235cba109b6 0xe4c4ac459f836a)))) (q (q (w 0x2acc0da8c228ca3 0x136c64a88d71557 0x2e843b2846b1af6 0xa945e382d288d7) (w 0x115c6a8870e95c3 0x1212584c59b0882 0x2b845844bbb82c6 0x1d943cc849d09c6)) (w 0x7ac5d0879f0f2a 0x6c3bb846b0f36 0x15c3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(10,7140235206648326674794322409488401),(12,117660227911766),(13,8781614054971603075118),(34,139104395854000),(43,133605092581515),(53,11678122127),(54,139103389196475),(74,103375628089503363965288518),(77,157783140196394),(78,65289816507427531120648328),(135,842259452384067718),(159,396364600662245398),(174,23757471843),(176,1819509228529057826),(184,1134986279256858705),(185,10847144907794660253702),(186,10847144912192706764806),(196,1188999232510689289),(197,1425454),(204,130857723052207),(205,139104395952245),(206,163831125205002),(208,8965941876972687024262),(239,71939314343690258917744806),(262,116010960470195),(263,166038134448166),(265,11289920815357093109778),(271,1139547611231649980),(278,106115422945456),(280,2434136767347830231678982132613144),(282,2072733),(312,297135834677153679077911314456),(342,7084252354570109820987),(375,436899746758737942),(376,14794739153262386675778),(386,15973564593),(387,12027736550504451858438),(388,8523395679932774949014),(390,103366643654795),(392,8781690634858845749382),(393,8486502191235264069775),(401,390660774542793824806364689483518691262481),(406,8929224051753341321418),(416,181424519471114),(431,130857051988138),(441,3247018815225808371782),(460,16107839632),(461,193521630584924),(464,9187564047073665482928),(465,1522279351851835410),(482,133605831155925),(498,8966153550553824026798),(500,8228225254555254980759),(517,132505379938449),(518,136903762043084),(519,119311441690777),(526,136354006220952),(527,511805285337479959051515661745160391819330),(565,74962293218724908780437590),(567,74957828291419568188227608),(584,133605092442251),(591,139104597450940),(592,13282160193960348811304),(593,36271648796553706417479720),(594,2434166482744992868098160277864488),(602,9150666055327894225062),(603,9335174031211086110920),(618,9335174029561080512725),(619,33853944789823832900304962),(620,500916249596007452038377671161135122415682),(627,9335174032310597648572),(629,9187564047073665220753),(640,508966138500882520),(645,8966203114338846646446),(653,136901546549337),(656,93696068076206599713513494),(660,22416023632),(671,1121530463943147702),(672,1071967774539333786),(674,13724918087124272185396),(675,13724936101522781667380),(680,1117027414004564156),(700,224308694499386),(707,9335137990867450216649),(711,76473745654672369569570992),(719,1139547061408899243),(722,14351864145614343323654),(723,4464580488031405129753),(724,1747451634491129890),(725,282280554242613596177530372114),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226665910306),(729,1896113853172211750),(730,3023169),(731,157783140196390),(732,3547439),(733,1364693503376367672),(735,3318025),(736,3350793),(737,3481873),(738,3514641),(739,3547409),(740,1769969632627982370),(741,3449113),(742,3547417),(744,3416349),(745,3023135),(749,14315123807345938333762),(750,3547287),(751,1805998429646946338),(752,14499591248083033849922),(753,219910647988282),(754,222109671243834),(755,25942769225122153660684405521167855167062856146970),(756,3186983),(757,9335174031211019157688),(759,3350823),(760,3186987),(762,19193585689),(763,6789226013595078623279),(765,3481903),(767,4169432579003291918374),(769,3186995),(771,3055923),(772,29319845722911877269700630),(773,8781690611767021273263),(774,16175087786),(777,3547447),(778,526953045662433298),(779,139104933011644),(780,3416379),(781,1427696060947824674),(782,9335169510015715664027),(784,4464621029226963206169),(788,3547457),(789,3187043),(790,34458075653734221088358466),(791,3187015),(792,14647165200672710262850),(793,3252579),(794,14942313105852063088706),(795,15052993570294320398402),(796,3285347),(798,3187019),(801,1121528814205984976),(803,5369315354),(804,3514703),(806,3187027),(808,1085497268072161425),(810,130855441088611),(811,36574175493948582075834438),(813,869297544366366874),(815,139104060145821),(816,307039356319737415769300418588),(817,3318109),(818,16980345019),(822,122060556353741),(823,1396163716999209010),(825,1441187618846343197),(826,8892402621749313249456),(827,1035943925054292115),(829,9335174031207529119901),(830,2941281),(831,2941263),(832,9150670557827942711496),(838,277330306866276256178634031138),(839,12617998490),(840,133603213631642),(842,3088753),(843,931027632943218496799532130360),(844,12550815898),(847,12618099930801560543254),(849,106113610784913),(851,4169450593402942357552),(853,14228742344),(854,4464634531228745654297),(858,1292599620488855608),(859,133605831188693),(860,1135043461848514738),(861,4966629402),(862,16175128798),(863,3514711),(864,3416445),(865,9187564044322335940742),(866,15090724729621026455581),(870,139104395927753),(884,16980541628),(898,1974487),(911,1085498367919390865),(922,132507124760721),(927,1080966175620202523),(928,616566079210716153310124294297),(929,1139547609688015048),(998,133605160050886),(999,783705507583754289),(1000,200119438647372),(1001,8855301942176215605295),(1002,1504264404458881094),(1003,196819561537603),(1004,196819561537571),(1005,14832836817),(1006,9150233644884560453681),(1007,3383655),(1008,2941249),(1009,1445712111812001830),(1010,3383583),(1011,2629919),(1012,21542158358),(1013,9335137999664952344752),(1014,197365558796326),(1015,1117019159009239136),(1016,1117019161626460249),(1017,176474837868586),(1018,1117024659184681049),(1019,2941215),(1020,157784281120816),(1021,102816283074587),(1022,3449209),(1023,36574175471422335386845231),(1024,1445722008624889912),(1025,4464634540573453647920),(1026,1117012018828288152),(1027,1292599621294161976),(1028,133606233923782),(1029,3579082729848245289008),(1030,3383599),(1031,29059375130),(1032,4464634536726975152184),(1033,36574175471427284195803161),(1034,4464634536726706651192),(1035,13872496542763753201752),(1036,2892063),(1037,2891798),(1038,8523395679932774531207),(1039,1085498367918546993),(1040,12953542810),(1041,3481959),(1042,3088695),(1043,100617260548153),(1044,119311240405195),(1045,4169450606599229489222),(1046,71334740879533037279838348),(1047,8929066404872709161106),(1048,3547423),(1049,3547162),(1050,102816082608270),(1051,103366643630123),(1052,1860090012746776623),(1053,1094477526137757846),(1054,828762948495417479),(1055,183626025934918),(1056,103366643761179),(1057,1094478076094898346),(1058,1441214007528063023),(1059,2482463),(1060,8855139778499468304443),(1061,828762948696744083),(1062,8191322754810400415879),(1063,124523824041332732282282032),(1064,1094477525801844870),(1065,11437526296992653131814),(1066,8486502191785355919560),(1067,1071986465095934091),(1068,129754184671371),(1069,2482202),(1070,1085497268072161446),(1071,16980541533),(1072,16980541611),(1073,725165861937872960),(1074,139104396050640),(1075,1139547611231568050),(1076,1139543212849643722),(1077,2629654),(1078,35738154827798),(1079,3514721),(1080,2892097),(1081,176478126571600),(1082,3481935),(1083,184171419263014),(1084,3449143),(1085,157786428899408),(1086,10537361542),(1087,29319845686888028321480733),(1088,12953518240),(1089,247613398103517356856889901090),(1090,139102986444960),(1091,176474837868582),(1092,3383607),(1093,4464634531777360658488),(1094,2398346976349900914710),(1095,1544765462205054998),(1096,1292563883072208918),(1097,3449175),(1098,2810143),(1099,1292581477405999126),(1100,3383639),(1101,8781690634857973473415),(1102,1292563883072307222),(1103,8486326530506415587462),(1104,1292563332980850710),(1105,963870386218524806),(1106,139100771664029),(1107,64684615295467717686460438),(1108,1071953480082636939),(1109,106115489980576),(1110,9150548936445525671993),(1111,1040432131183337622),(1112,16980353224),(1113,1117010367546597430),(1114,2892119),(1115,3514655),(1116,1116998272918749241),(1117,8228094636420488282251),(1118,71938023085116998112632966),(1119,1139547611231617208),(1120,12617998475),(1121,106115422945458),(1122,1139516821147631770),(1123,2892079),(1124,842269349062525062),(1125,6899852479376994861102),(1126,999917878961684627),(1127,1071959527463968934),(1128,129755929600175),(1129,1085473625686343855),(1130,111230030526305587991805976),(1131,133606502359210),(1132,292766964349526054),(1133,3383631),(1134,2892111),(1135,23690084422),(1136,9298280537558256320614),(1137,34155991790804699544371238),(1138,1139547611231748312),(1139,2744607),(1140,9187528005075795230806),(1141,9335137999662871871633),(1142,139104395731104),(1143,48384350666774),(1144,999914580024598730),(1145,1044962120432017583),(1146,1040432130981970062),(1147,1134992872366907451),(1148,8486340029205837258813),(1149,8929061886975671803965),(1150,13208413754460270542886),(1151,35737886392342),(1152,7563885732483294199948),(1153,26391433494550),(1154,9150670558927857172656),(1155,1035930179346415643),(1156,842274297670213779),(1157,72846562277375322411892912),(1158,3481969),(1159,8191327264457543041159),(1160,15973564605),(1161,1441187618644942865),(1162,122056126128203),(1163,118211661627592),(1164,226503757889592),(1165,170977212579878),(1166,2028448957264014187361744988487686),(1167,247607957051741242705001398278),(1168,1693488165703065656),(1169,13872496542762679066649),(1170,292766964349526058),(1171,1116976274834137143),(1172,1139547610761756872),(1173,139104933011676),(1174,102814672461867),(1175,13872496542762075086873),(1176,13208332681418425950255),(1177,31435871654542306642878486),(1178,130857051480203),(1179,1441218405574565936),(1180,13872496541113814548536),(1181,1139543212849643690),(1182,1508768004556062768),(1183,12322934004627232448586),(1184,139104597450972),(1185,1139532765609935048),(1186,999917328333758611),(1187,136355885498585),(1188,122060555894859),(1189,1139547611231699126),(1190,139100838338653),(1191,999920077649698963),(1192,130854568714382),(1193,9335169527061703000269),(1194,1103514963975757970),(1195,626464154967882281909660164144),(1196,1085497268072218825),(1197,139104396050608),(1198,108208195993492474487914566),(1199,1139544860908855483),(1200,1080959577744744497),(1201,869298093920878737),(1202,9150449786876590481433),(1203,133605092835482),(1204,3449191),(1205,999917328870465671),(1206,8191349782456284315798),(1207,1071983720075436198),(1208,76171514204273961841959128),(1209,13872496542762007986201),(1210,76473524293743486061379729),(1211,136903694680169),(1212,9187577558973267247304),(1213,122059885076619),(1214,233649442512938),(1215,2250768520160596934678),(1216,136355885326525),(1217,7121163874714264961163),(1218,9150454358654328242328),(1219,1094477526070509718),(1220,1094477526070542490),(1221,106115422830746),(1222,139104060407869),(1223,139104395927756),(1224,1585329197751664657),(1225,3023201),(1226,1094496769738989718),(1227,139103120760986),(1228,616567590700032063271412637841),(1229,1094498969164882074),(1230,1585320401323089945),(1231,999917328870744214),(1232,106114617417881),(1233,1080982122229792827),(1234,396364601467551766),(1235,227053110976534),(1236,16980541660),(1237,157786428899416),(1238,1094477526137757831),(1239,122059885224090),(1240,157236001456153),(1241,1094498968359362743),(1242,1117025214578606256),(1243,134156727935186),(1244,30790016974870),(1245,1441220604597829661),(1246,1914091971287842864),(1247,1139543212379734217),(1248,9187564047074940551344),(1249,9335174015264609714235),(1250,2343063),(1251,3579064714900986707990),(1252,869298094524833945),(1253,1085498363892015185),(1254,710650429112027053534472577049),(1255,157786428866640),(1256,53332220182554),(1257,53332219740177),(1258,157234122432534),(1259,436896997308579865),(1260,139104194674893),(1261,23689642006),(1262,130857051701387),(1263,139100771664026),(1264,4612122915974116999197),(1265,436897547735875654),(1266,102815746965565),(1267,252231819058167830),(1268,869297544769020057),(1269,1071967774539399338),(1270,1094477526070411403),(1271,3579082729849721765910),(1272,1585335794821431325),(1273,2809878),(1274,48384350765078),(1275,436897547735482390),(1276,999917878962176135),(1277,1657386792527921249),(1278,396364600662482970),(1279,193522167455817),(1280,15906619595),(1281,123616834470152191827386402),(1282,123314123386402266510065730),(1283,193528878342232),(1284,19193847863),(1285,1657386792527863856),(1286,193528609906780),(1287,1035929081647349934),(1288,157236001693722),(1289,133604824416456),(1290,13208413754460270772294),(1291,3579082729849721864214),(1292,71939609680746622754275463),(1293,8966189604093008986312),(1294,8781695141208057888968),(1295,4464634531777360658457),(1296,842273746773524627),(1297,1121502422369616022),(1298,1139547611231781084),(1299,29319845718421472788291606),(1300,1139547611231781064),(1301,184174707966032),(1302,53332220182550),(1303,9298276039463033012434),(1304,67103316034420703403098247),(1305,4464634540575601393744),(1306,1585335794821365789),(1307,53332488618058),(1308,8818566106408933826770),(1309,5369282586),(1310,1121502422705299616),(1311,1974494),(1312,53332220182598),(1313,11806425149669825175577),(1314,999914579554689163),(1315,133606636576970),(1316,297140974714950986839901093940),(1317,436896997980028953),(1318,1139547611231625431),(1319,1076485120411271378),(1320,139104530301141),(1321,98416425255046),(1322,175934276116540),(1323,101167352135815),(1324,1121530462130938039),(1325,116560246309013),(1326,9298276039462093471922),(1327,9335174030111239061704),(1328,596759038729620380977033912376),(1329,3547158),(1330,436897548205686809),(1331,62127373238289),(1332,1040432130444902538),(1333,1139540462862344379),(1334,396364601467551769),(1335,8523395679382683443335),(1336,9298280542512233480376),(1337,238048629981240),(1338,130857051963501),(1339,1139532765811146906),(1340,15973761226),(1341,121510599155912),(1342,14832697501),(1343,8781442908838840983698),(1344,1139547061341700272),(1345,103674724075314193145274424),(1346,463919145969467414),(1347,85222285721734),(1348,106115489857681),(1349,133605428494551),(1350,12212194982943049449538),(1351,118207768879242),(1352,1441253593973268509),(1353,133603213631627),(1354,122060556288027),(1355,8966117537701804040339),(1356,122060555313227),(1357,132507124957360),(1358,4169432579004432842800),(1359,1612345848116297815),(1360,103366643630131),(1361,999917328870269063),(1362,1121529913046376658),(1363,931039717331005828323848421448),(1364,824242854582894726),(1365,9335137999664952246443),(1366,8892402627248079315142),(1367,1085473625686147217),(1368,1085498367919333575),(1369,1085498367919333552),(1370,8892402627796627103889),(1371,9298276039463368556754),(1372,1139516821147566234),(1373,133606502359242),(1374,1094478076094660755),(1375,1094477525197996179),(1376,16309346506),(1377,139100771729562),(1378,133606502359229),(1379,183625354764368),(1380,1585333595798167632),(1381,1094496770006950035),(1382,1504264404861722711),(1383,120960373448843),(1384,508960090113105945),(1385,1067477921022230682),(1386,9187564043226112720977),(1387,16175087821),(1388,1085473625417711761),(1389,62871706699349633019265160),(1390,130857723248829),(1391,1121502422705299632),(1392,74962182502231669504163926),(1393,1589832797848731696),(1394,3579082729848245289016),(1395,194068164870200),(1396,2343067),(1397,8781695141208057626798),(1398,1949911),(1399,1094492920508293259),(1400,8966117537701804040345),(1401,2891802),(1402,37783396492985339442855992),(1403,16980344989),(1404,8929061901822569136274),(1405,103366643826845),(1406,1892574),(1407,122060556165259),(1408,130304745889946),(1409,139104395853929),(1410,136905573728345),(1411,9335119975917305544858),(1413,8523395679932774801543),(1414,8781695141208057913558),(1415,8892402614601480544361),(1416,136903761952921),(1417,1121502421899804825),(1418,139104194625738),(1419,1121523865061171353),(1420,9335174031760506552529),(1421,30790016974873),(1422,1139540462862344349),(1423,1139543761531543739),(1424,133056746307754),(1425,8929070911221921112234),(1426,1089974476467519658),(1427,1504258906900848657),(1428,1085498367919128657),(1429,16912220219),(1430,1089988771796639923),(1431,626472924403076050965243756749),(1432,12617998514),(1433,133603280773303),(1434,133605830836371),(1435,138554908754137),(1436,1085497268139327633),(1437,76171514204269011489194167),(1438,157233853972505),(1439,4169432588351825379376),(1440,1612413468148555814),(1441,1040432681274515591),(1442,1094478076094898330),(1443,116009685147786),(1444,846779546028163211),(1445,4612122915974116933661),(1446,9150404751430072582169),(1447,237501021913168),(1448,102816284008602),(1449,1094505566838538410),(1450,102266796220470),(1451,4464548965583463874585),(1452,15089733922307694616582),(1453,1441220608355999797),(1454,117269494144196338226946082),(1455,122105197422654854925770786),(1456,8296297846092851304669252933771298),(1457,106115422830749),(1458,103366643802266),(1459,133606166700245),(1460,1085498363825438862),(1461,130853629116558),(1462,122060556288147),(1463,48384350666777),(1464,62128917250122),(1465,1094498966815457414),(1466,103366643761299),(1467,1085498367919390909),(1468,226505905635416),(1469,100617327452256),(1470,8006855301971831169081),(1471,1139532765609918618),(1472,166037463367727),(1473,238055474987055),(1474,1657454962584191024),(1475,4827785482278861670450123736801302),(1476,1117025214578606255),(1477,114912589840528),(1478,1040449725516693654),(1479,6899906535768877908119),(1480,8966135548799832473746),(1481,8486502191235264069766),(1482,8486502191231237513350),(1483,133605831139506),(1484,8966135551548611543186),(1485,1040432681274695830),(1486,64684099083895969310842941),(1487,71939609680754869359984774),(1488,138552827920470),(1489,1121523315305423032),(1490,1040449725651321031),(1491,599232499111764944048062873734),(1492,6862837375892594237487),(1493,132504104689848),(1494,1049460773398061206),(1495,13724936101522781741108),(1496,8191322754260644618390),(1497,134706416558269),(1498,1017935575335125146),(1499,1071983720074961031),(1500,599230082293228958457462407307),(1501,1612380482799722566),(1502,1089992620221554834),(1503,1035927976296177703),(1504,9335146998065966678170),(1505,9187564047074940698790),(1506,9187564047075276095689),(1508,1657386792259026961),(1509,130304678641818),(1511,1071980968678867098),(1512,1540279456911474743),(1513,702630267789516861),(1514,28521873478),(1515,23018946630),(1516,463919145969926218),(1517,16912957536),(1518,47832514355250),(1519,134156727894231),(1520,11031450212346624032774),(1521,183626025934922),(1522,8781496958631842013354),(1523,183625354764362),(1524,12323506031599903498314),(1525,1071960077957988527),(1526,8781492448984833540251),(1527,139104865894587),(1528,1139547061408858300),(1529,824256600088977543),(1530,1085464278964977830),(1531,1094505566838505638),(1532,1035945574924869696),(1533,1094505566905884838),(1534,1071983720075149383),(1535,1860043827621675046),(1536,184174707933264),(1537,8929070911221921038482),(1538,1139543759182545066),(1539,139102986404011),(1540,1139547061341700271),(1541,139104194674875),(1542,16980394159),(1543,1071959527396688014),(1544,73450730043779953600913542),(1545,193520556769297),(1546,127558852591782),(1547,846779544618786955),(1548,1139547611231781052),(1549,67103352950441142543122578),(1550,8781690634856295686279),(1553,139104060244156),(1554,103366643810479),(1555,15906332847),(1556,16175087791),(1558,9298280542513844240568),(1559,1121502422637977753),(1560,13577348635934797389872),(1562,134705611301043),(1563,1139516821147680944),(1564,1121528814205984944),(1565,132506990485680),(1566,139104932995265),(1567,914332989407846546),(1568,963872585039691799),(1570,999920077649698973),(1571,133606166700233),(1572,13624295558),(1573,97025631923314147166126128),(1574,1121524415823773900),(1575,1121502422638190768),(1576,136355549880529),(1577,1121523865061171383),(1578,117657945710681),(1579,136349643120727),(1580,9187478466036227449016),(1581,134704335896755),(1582,136353804386393),(1583,70427603743407104456769676),(1584,8597218688323234226386),(1585,1089954680358510679),(1586,139101174431920),(1587,139101174431919),(1588,102265051635847),(1589,1089973376754573478),(1590,1818799),(1591,9150449805020680085568),(1592,1044952773643403353),(1593,6936818041062713122950),(1594,15503966383),(1595,122059884806237),(1596,9150454358654328373400),(1597,132507124736170),(1598,1080963972637270070),(1599,819740898048262171),(1600,193521630584920),(1601,702640713217220636),(1602,1612345848116207654),(1603,138552827101243),(1604,1135033558256771143),(1606,101167351849095),(1607,8781442908837834277003),(1608,1044962119425318983),(1609,9298276032309361516649),(1610,133606502359217),(1611,79172421288017),(1612,9150675058121249792105),(1614,9039904513996642492566),(1615,819740354534367366),(1616,132502963740838),(1617,995384038738034832),(1618,465521978879489530049099808910),(1619,1121528811319943351),(1620,846779546229465235),(1621,1139543211641413819),(1622,139104395952316),(1623,1139540462258323611),(1624,1139547061408899260),(1625,130304745889970),(1626,103366643826731),(1627,106115422945455),(1628,138554908754131),(1629,1089950282312196177),(1630,13872496542763753201720),(1631,1094496769738989703),(1632,15089733908563463725062),(1633,123615100178949695544115210),(1634,999920077112828061),(1635,106115422945440),(1636,1103499020788523147),(1637,102816283967627),(1638,102815746990234),(1639,8781438402490166026375),(1640,842270998262898835),(1641,842274297670353043),(1642,896317493198766215),(1643,118211594469526),(1644,1657452763560673297),(1645,1139547058120122551),(1646,1117012018828206232),(1647,102815746203699),(1648,1139547609755197624),(1649,65288783485251954930679943),(1650,136903225057464),(1651,9298262511619103187123),(1652,8781474434036232470663),(1653,124258371362986),(1654,1139547061408465073),(1655,130857051758762),(1656,968375087236792467),(1657,1040432681274720431),(1658,122056126210131),(1659,22416072774),(1660,12987629351754437238876),(1661,1135044011537268920),(1662,16617317556464519133319463504135274513),(1663,103366643802259),(1664,76473450493253091390259344),(1665,55617339958289979032076423),(1666,132504104698040),(1667,139104395731128),(1668,1139547611231748280),(1669,8892375605650314936494),(1670,1139516821147631786),(1671,139104396001450),(1672,1139544861982597307),(1673,117659959230487),(1674,8486186851289478258711),(1675,194067023913002),(1676,463901001410535446),(1677,9150620988537844391975),(1678,133605092442262),(1679,133606300901577),(1680,133605092892873),(1681,62128917282838),(1682,11806780977473848311855),(1683,1396163716999208998),(1684,157233988427815),(1685,1292580925502537766),(1686,108211184352500725832146982),(1687,1441214007528095791),(1688,1441187618913443865),(1689,1121502422369714342),(1690,16241369184),(1691,16913416288),(1692,1950106471165780006),(1693,14966063190),(1694,292764765258956817),(1695,122601989398551),(1696,114908562792582),(1697,589316285113278448538756702378),(1698,1094478076094898315),(1699,1099011913835569335),(1700,1139543210836107409),(1701,122408351372412926619615298),(1702,1441218405574606873),(1703,123617277192009961460531234),(1706,7895909093815544946774),(1707,102814740267142),(1708,123315045737123898500644930),(1711,11843372707403870634032),(1712,1094496770007195795),(1713,65288783485255803557019783),(1714,436943330768368017234863737490384722657314),(1715,14351864159359312551942),(1716,1121530463808970936),(1718,963856087936098331),(1719,122059885199453),(1720,1657386792259166225),(1721,1396207697397170198),(1722,16175055023),(1723,14351864157160289263626),(1724,9335174031207529119897),(1725,133055268962363),(1726,963832448436281361),(1727,16980345020),(1728,53332488618010),(1729,1010195645752699359689353789506),(1730,3383322),(1731,2629658),(1732,21542428701),(1733,274752016621166614),(1734,9335137999664952615088),(1735,9335137999663945719984),(1737,1292568831210217497),(1738,1099011914708263090),(1739,292766964819116057),(1740,126456052375695),(1741,1139547611097522352),(1742,8744747586220979339412),(1743,133055269781590),(1745,19193618461),(1746,13209463093723203682342),(1747,1139547611231740086),(1750,1139547611231625369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d841c4838d1b05 0x21bc30f884f08ca 0x166c2fe880d0882 0x58c0cb81b5039a) (w 0x11c427184b511ae 0x1d9439387970f0e 0x35ec3cd81eb0f3e 0x1e543b2846b15c2)) (q (w 0x11ae00d8ba10eee 0x2b8625483930a29 0x112584ca5105f1 0x21bc233837b0376) (w 0xa9422082d30c4e 0x35ec26d8c19144a 0xe444944b618eca 0x7a40228ab30daa))) (q (q (w 0x1e5426d8b6103c6 0x2894220839a96c3 0x15dc5e3c79d09c6 0xb4c313886f0f36) (w 0x7ac3ca8765054a 0x2e8400d8b610f36 0x35ea00dc46b0eee 0x270c3b24b618cf6)) (q (w 0x6e5d0846b0036 0x9dc25584190ae1 0x270e14381ce88d7 0x203434e862905a6) (w 0x1e7c24e884f0a12 0x1cec0f584f50f32 0x13bc3cd838309ee 0x15dc4378bc6979b)))) (q (q (q (w 0x2f1e3b282d30c4e 0x1c3c16a825316c1 0x2f1c15282a91896 0x1e6c0f58383179a) (w 0x1d9427b84ef0e76 0x25de4bb850896c3 0x2e843bb8b610f29 0x86459a401b8036)) (q (w 0x58c05b824e966b 0xcb25e3c14516c3 0xc12196c54f0972 0x214c3ad4bcd80a2) (w 0x7a40e74c1f8f02 0x97c1684c218f0a 0x30ce3c2875f1857 0x1c1a621c1e91015))) (q (q (w 0x15f44454c8b84be 0x35460d68ccc9937 0x304a6a9c49b0d69 0x356e50487e50cce) (w 0x5826aec1171aa1 0xb446b5c25504b6 0x16c40f783229b23 0x35646a58d910562)) (q (w 0x1f94333861f08ce 0x35740aa41ef9412 0x24de0f489369abb 0x24b6169892d039d) (w 0x11a433886290b72 0x45c3a681e9070a 0x96c4414d919ab6 0x7bc47f838b04aa))))) (q (q (q (q (w 0x1e0c3e581e90196 0x22cc3c887b50e5e 0x36441fd83f907ee 0x5541eb8d5d0316) (w 0x65c0b181ca8717 0x40405b829f049e 0xb4c0a18145054a 0x72e31485b91062)) (q (w 0x77c0bb88c91999 0x304a464c1171212 0x62c0f481cb0ce2 0x69c5a948c99192) (w 0x1df42b9833d0f02 0x199c46d8b2706ea 0x2326464838508d2 0x33326aec17703bd))) (q (q (w 0x357400681ab0226 0x19c40b884689b23 0x36440c581e90396 0x232648488c90f0a) (w 0x368608b81b31999 0x15cc3c048c99192 0xf6c2c2886c9b53 0x19c41c2846706ee)) (q (w 0x62c0f481cb0c96 0x1e0c3e58da11b22 0xe2c48488c907f6 0x1624232438b82aa) (w 0x199c2c4c56305a2 0x175c3f287fd0c3e 0x187c35485889193 0x1626308888910de)))) (q (q (q (w 0x97c6c8c8c91411 0x1b4c37186cf1b57 0x20ec36f4daf87f6 0x20c40a28573016e) (w 0x15cc36f483b8ce2 0x144c0dc8ccc9b63 0x11a41bd83830dba 0x5546d081171076)) (q (w 0x1b8c37083fb1b5e 0xaf414e438b8716 0x368608b8ccc9077 0xaf466681b70275) (w 0x119a09dc155022e 0x3bc09d4ccd870a 0x48c16840ef8716 0x21bc30f8a1108ca))) (q (q (w 0x4ee3088889116e 0x46455f85730eb5 0x307a1c5c25f001a 0xa941058af510a2) (w 0x32308c29f0546 0x16243088af58232 0x19c03281630716 0x7e40cf81dd03b2)) (q (w 0x6d4151438b87f6 0x78c28a87c48b13 0x159416a849b09fe 0x1f941bd87fd0c3e) (w 0x18460a089f70bae 0x187c60fc7e51411 0xa741528c331b5f 0x8ec10586110202)))))) (q (q (q (q (q (w 0x1c7412f80cb0276 0xe2e1fd838b0ebe 0x19c46d9c8311411 0x1d746dbc4651b6b) (w 0x3ea6dcc7cb0896 0x1dc0068a530142 0x1a64607806700ca 0xe2c38d8db907ea)) (q (w 0x220a6ddc0ef0292 0x36ec080812b06a6 0x1f942e8866708ce 0x96c12a8a090baa) (w 0x1d7439787b50f22 0xfe43e582b30896 0xe2c38d8db907ee 0x26ea441c0ef0292))) (q (q (w 0x1d744418db99b5e 0x5241c587cb0e36 0x112c6db488381de 0x1c2c3a683fb1b6f) (w 0x16b26ddc7850f06 0x50c06480c5020a 0x5846dec831028a 0x11940f282690ce2)) (q (w 0x112c5a58dbf93c2 0x1d54390874f0e0e 0x173c0864dc187f6 0x23240a2410d800a) (w 0xfec6d58dc08b9f 0x40410586989b57 0x4ec3088dc18476 0x1d7c38e825f0196)))) (q (q (q (w 0x151209dc3fb1b56 0x1a941a8858b0ae6 0x9545af85b10c6a 0x119c4dd854584b6) (w 0x1b0430f866705a6 0xfdc50485d50fca 0x112c1598db707f2 0x1cbc3e5871b0eba)) (q (w 0x62c09d87910f6a 0x3bc0a48dbb1106 0x1a960fc81dc8c23 0x1c62441c1ab00ca) (w 0x1a6410b8db78ae6 0x211e42381d29b87 0x371e0cb8dc5828a 0x9341518163016e))) (q (q (w 0x26b40064dc98496 0x70c5804dcb8236 0xa7c1a389109b9b 0x11cc5e74dcf8362) (w 0x344127817d034e 0x24243488dcf001a 0x27fc1c088de9ba3 0x11cc26848df85fa)) (q (w 0x934127829902fa 0x10cc00689ad01a2 0x37464848dd10236 0x36a26e9c5730f8d) (w 0x37443084dd5842e 0x2ba44f08dc28c23 0xfec12988c904fa 0x1e042188d469193))))) (q (q (q (q (w 0x1ff42b1853b0a7a 0x375423286990cd2 0x23243858dbb0896 0x1a3a464c3fb04a6) (w 0x18a46e1c2d1054a 0x37342894dd58ce2 0x1f146ecc2071baf 0x3754234837b0706)) (q (w 0x1ad40a14dd58f0a 0x1f1410385150936 0x2bcc234837b0706 0xfec4648dd50202) (w 0x2ba434c46b584a6 0x1f9413e8dd3042e 0x1f2c38d89bb0c3e 0x184412986b50f06))) (q (q (w 0xb42077c0ef0292 0xa7415286119b5e 0x22e408b8bdd0416 0x20ea464c7790ea6) (w 0x1eb4464811716f6 0x284241dc15501de 0x187c3f288891b82 0x1d4c45c80cb1376)) (q (w 0x36be3d687790e22 0x344465cdc91195 0x370648482a3049a 0x37563d68b7b0d31) (w 0x242412680d11aad 0x377621989ea9bb7 0x37545bd8ddf834e 0x1eb441d81491b5e)))) (q (q (q (w 0xe1436740ef81de 0xb9c17583e29077 0x13f41a884d69bc3 0x1a3a1a8c58b08ce) (w 0x26c50444d7857a 0x45c26b44fd83d2 0x32c44e8a109bc7 0xad630d82b49bcb)) (q (w 0x15bc07d854b14b5 0x379e238835e8c37 0x2c446f4c4e50999 0x15bc29684d09bd7) (w 0x7e45f64deb9bd6 0x10cc14c8dea9bdb 0x2d7a6f5c0ab0442 0x37ac0774def84aa))) (q (q (w 0x162c23c83509be3 0x162e180893088f3 0x15c26f8cdf11bbd 0x11941cd83f511c2) (w 0x67c0f5818a9be7 0x37de31a85e49beb 0x13ac14d8df50e2d 0xb442a581e3054a)) (q (w 0x187c29b89bb05aa 0x28446f287e50416 0x37e66c389ba9beb 0x10c46fa8dfb8e0e) (w 0x26ec6db4df58202 0x37ec50887e50c3e 0x1efa6fac1011bea 0x7ac0b687c51872))))))) (q (q (q (q (q (q (w 0xa6c0cf81b90316 0xb5416881e3054a 0x82c43c861f1a4e 0x28446f285d70fca) (w 0x37c41298df50ebe 0x378c0aa810101de 0x1764166897c9be3 0x62c0a289b912fb)) (q (w 0xa9414f8197035a 0xd4652483509bf7 0x11941c0837d07ee 0x187c33382d308ce) (w 0x29262ea87e50d82 0x22346fec2551412 0x32c38687131bf6 0x11e26ffc6990416))) (q (q (w 0xfe41fb856f0a76 0x3784169846507ea 0x1b04449861f0cce 0x11e62ea85d70fca) (w 0x2f3a700c1c30995 0x11e45044e03834e 0x14646ff8e058566 0x1c626ffc0cb0ab2)) (q (w 0x32c6ff85731c0a 0x333e0d68cce9bff 0x7ac38a89990e2d 0x78c667818b02da) (w 0x187c11f82d302c6 0x28242eb87e510f2 0x373c105821b001a 0x161438c80cb0d32)))) (q (q (q (w 0x37c46ff844b0ae6 0x37fe0778de302aa 0x14fa702c4790289 0xd0c21e852f0a62) (w 0x381405b861b1622 0x373c10d800d0066 0x1c1c159844b0d32 0x37fc297c5730eb6)) (q (w 0x378c0aa8df101de 0x222430f8dc28a63 0x370e10580cb0476 0xdec1c187350eb1) (w 0x26ec313886f08ce 0x370c383844b1bff 0x14c41298dc38d32 0x14c66f88de302aa))) (q (q (w 0x14b4703cb110add 0x70c48884cb0686 0x30e2704c699053e 0x2822705c1c30376) (w 0x25f606589b912fa 0x65c4be819f0e91 0x1d2610582a5053e 0x37cc1cd816d03e9)) (q (w 0x1f9443c8667047e 0x282443686010bae 0x32c39887b70b92 0x1d24446825b04aa) (w 0x1c406586990416 0xa945508dfa80e3 0xfe41c089c683eb 0x35ac44642fd85fa))))) (q (q (q (q (w 0x1edc34c820b0e92 0x2c42300c0cb0e62 0x18d430047498686 0x1c4222844905fa) (w 0x32c38e87b70f26 0x2a861058bdc8c03 0x55430082530d32 0x378c6f885310ebe)) (q (w 0xcc671453181de 0x15bc67383d3001a 0x74a671c2771212 0x326b5c163008e) (w 0x1d244884df181a2 0x373c0d38ce3053e 0x13aa3a4c69902aa 0x5f42588df3840e))) (q (q (w 0x105c59b824f0ada 0x3467180d10832 0x9dc48482170236 0x2cdc13b8dda966f) (w 0x69c6f44b3782aa 0x1d226fdc34319c7 0x3bc6f18531166e 0xe146da84668a63)) (q (w 0x224c58283e08e93 0x175c1298bf90a5a 0x5046f28b5309a2 0xf5c08082990866) (w 0x3822582c20b0196 0x94c5ee4b37834e 0x82c5828b371c1b 0x2fe4498818a960b)))) (q (q (q (w 0x11c44b481ad0efa 0x14e42eb89eb08da 0x40421984310282 0x15cc3c08b050d32) (w 0x3bc1eb874d0196 0x1a42582c5310f0a 0x38464d68e0f9aae 0x9dc48485730f02)) (q (w 0x3bc2988785160a 0x2c160f4886c8a63 0xa8c0ec820b1ae5 0x78c0c58879035a) (w 0x28244368b050bae 0x34fc0aa811703ea 0x14c43a987790dae 0xc043158da483eb))) (q (q (w 0x9543d28b5d02da 0x187c3d389bb1332 0x1f940f181eb12d2 0x1e8c504886d0bae) (w 0x1ea406582b30e52 0x94c6f68e089b4b 0x1c44159820b111a 0x6b42b987a90ef2)) (q (w 0x37741514ded8f5a 0x36940c581ad1bda 0x52438880cb0ae6 0x1de4077875303ea) (w 0x1ea20fac5310f5a 0x15cc5bd8dc11b96 0x9dc48485310f5a 0x1252077c1f501de)))))) (q (q (q (q (q (w 0x11920facd690a5a 0xfec370453187f6 0x2b22666cccd08ca 0x2b226e0c71b1906) (w 0x370422587cb02e2 0xe0c36e4ccd999a 0xe1436d4ddd870a 0xfd458b8ddd094e)) (q (w 0x2ff2709c46708ca 0x1c541bb8bfd88e2 0x384c2258c830e32 0x199c11f816302da) (w 0x17643f2887910ea 0x384e0658a090bae 0x50c70ac1011041 0x119c70bc6711062))) (q (q (w 0x384c383883b0896 0x32dc0c54e138416 0x384e13c85731c26 0x125c0b981ed11c1) (w 0x1efc17d8303002a 0x2b1c1bb8163030e 0x170c43a8667047e 0x1f942e085ef10f2)) (q (w 0x112431b85d70bb2 0xbf45048bdd088a 0x1b8c0b880cb0e92 0x1e4c3db871d0ebe) (w 0x230c070820b1c26 0x5613c814f0296 0x22cc3678e1513a5 0x1d7a2e0c3d71412)))) (q (q (q (w 0x20c42e045ef9412 0x52c00a8ccd0ce2 0x6cc4c54015829e 0x20c457485c1845a) (w 0x112c2338e138ce2 0x15cc38c86df070a 0x5f46164e15842e 0x2554567800d1a06)) (q (w 0x11a41fa8a59194e 0x85c70a81711c26 0x24240a7814b07ae 0x230c077801504e6) (w 0x2b3e077801504e6 0xfec4e981010b81 0x15cc3e386df185b 0x30b43e54ca7842e))) (q (q (w 0x3332616cca70dc6 0x30b412680b71036 0x9cc0a7814b159e 0x7d2567c0ef002a) (w 0x7dc46741f5894e 0x12543e78cd8919f 0x1e940fa84710f4e 0x58c36b873d02da)) (q (w 0x7d669a8163119e 0x7fc469829317e9 0x24340fa823e8527 0x28242eb85d910f2) (w 0x82c3a980cb0f5a 0x2adc1e9853283eb 0xf8c1fa839d01f6 0xbec015802107c2))))) (q (q (q (q (w 0xf5c23883110932 0x325c14987a6919f 0x58c0b68ac70316 0x1e944678d348527) (w 0x21d411f81630526 0x175c2ec88791126 0x32c3d681f51412 0x82c706820b0ea6)) (q (w 0x65c32a41f58ea6 0x2f9c0e98487067a 0x230a149c16d0602 0x3bc0a78acf03ea) (w 0x195416c8b308cab 0x3bc567814f03ea 0x19565bd87ac85b3 0x3446ed88cb0545))) (q (q (w 0x19541398909049a 0x3be0778acf05b2 0xb66098812f0d1d 0x1822465c0ef02aa) (w 0x1f2c06583fb04be 0x3812304c7850ebe 0x2f2c46848cf8566 0x109c59b48d3835a)) (q (w 0x2adc4678718956f 0x233e06585730882 0x109c4678b370f01 0x242c3ac48cf8ae6) (w 0xf2c3ed81e303d6 0x2dc0c5861b124a 0x38247028197035a 0x86c6e7800d0066)))) (q (q (q (w 0x1d34383875b0566 0x109c2208573119e 0x186e07788cb0292 0x186c3c280710ebd) (w 0x3bc46584270882 0x36ac1c5818a80e3 0x15cc6fe438b9b76 0x1d7415980cb111a)) (q (w 0xe2c3c887b50e36 0x5240388dbb0c12 0x82c07784411196 0xe2e213869880e3) (w 0x1c1a038c0ef00e2 0x1826550874d1bfe 0x5243048bdd0ebd 0x3bc220820b1196))) (q (q (w 0x3bc1c5807104a6 0x182626f851280e3 0x3ba30dc3d119cd 0x338c22e42d985b2) (w 0x186c13b856f0796 0x3bc16c842500e2 0x232e6e880708c37 0x1ad4467cdd30f95)) (q (w 0x1c410b88cb1217 0xe2c30d82d902aa 0x109c2e0407181de 0x3bc038801504e6) (w 0x6b427e873c802b 0x4bc14f86d7032e 0x543bc81310292 0x369439e407181de)))))))) (q (q (q (q (q (q (q (w 0x55438885731bda 0x5406587790f5a 0x2dec3a9407180e2 0x1c600a87ad00e2) (w 0x2dec00a88c91b5d 0xe2c00a87ad00e2 0x19540fa407181de 0x4c415b829c8263)) (q (w 0x54038814f084e 0xcd420d401581de 0x1c62b7856d0796 0x317a077c19f0d49) (w 0x2d34375413199ca 0x259437741f5924e 0x378c0a942d9924e 0x69c306438b802a))) (q (q (w 0x186e2b986fc89fb 0x21b4168826716bd 0x232e2c28d4b1193 0x512493c0bf1035) (w 0x186c3804965817e 0x2b3e0f58758956f 0x21bc2b1894d08c9 0x253631186270ffa)) (q (w 0x2114136826902c1 0x72c1298912966f 0x1f0a5a6c1e90c52 0xafc6594c2d89b6) (w 0x14ec220881098bf 0x1e9a653c5970b36 0xb046034cb383d6 0x554603c8a508ae)))) (q (q (q (w 0x26a4213829e99b3 0x1524671c2bf0372 0x2c8e0dc8b229a6b 0x168400a8d35057e) (w 0x36ae15f8c189a6b 0x4646e8c2bf0d1d 0x5469a8dab0442 0x317c00a4d358b42)) (q (w 0xa726d5cd350b42 0x28926edc59b084e 0x376a512c5491b2a 0x5469a8dab057e) (w 0xe0c4ab4d358b42 0xafc5804d9583d6 0x345e68b84669603 0x166c14f8441032e))) (q (q (w 0x37b60f489249b57 0x1faa6fec37b0089 0xafc580829f0366 0xafc6564dff8b42) (w 0x37fe6ff84271c13 0x1b3a621c2a51885 0x1d72706c6e104be 0x26f42ec4e139412)) (q (w 0x384c0f58383137b 0x97c4034e158f86 0xfec6ca87591422 0x187c3f28a109c33) (w 0x1d6270dc25f05a2 0xa9470d8d959b2a 0x109c70c853b0b32 0x211270cc3fb0202))))) (q (q (q (q (w 0x386e0f583831896 0x73a70ec25f17b9 0x7ac1c1884f101a 0x65c1058e1d0eb2) (w 0x184270fc29f053a 0x164c6ca861184be 0xfec70c8e1f054a 0x14522c9c4d31c2a)) (q (w 0x11a424d837b040e 0x189c3fe886f0aca 0x168412f82d10c46 0x13a42c94d9587f6) (w 0x11044c64e158316 0x32c0f58d2310da 0x255a4c6c75d0f86 0x7ac1c1880b0882))) (q (q (w 0x387c15286110eb2 0x255e4c683fb1c32 0x22c411f86511a35 0x1d746ed859b0416) (w 0x32c2eb8879057e 0x36524c6c75d1c26 0xfec12f8ca7054a 0x73c40f855e994f)) (q (w 0x19a40cb85b90ffa 0x14ec232829f0ce2 0x166c2cb8441084e 0xfec40fc2bf0b42) (w 0x62c70a8957131a 0x107c0af84a09b2b 0x1a1c553851d0a8e 0xdf417885e10d42)))) (q (q (q (w 0x11941db83010706 0x199c5e883e108d2 0x175c3f287fd1126 0x32c50488df07f6) (w 0x1dec3ba87830e9a 0x376a0afc57b1b2a 0xb441528d9598be 0x282410587e50c3e)) (q (w 0x1d4c45c80cb1372 0x301c0aa815f0ef2 0x57e2d080151a6a 0x166c4aa84c10879) (w 0xb0408b8599043e 0x282a260c8a508ae 0x72c34e4a0b83d6 0x294a69ac1eb1416))) (q (q (w 0xe407d80d1034a 0x2d413b8b1105f2 0x109c22983d1053e 0x376e2cd85971bb6) (w 0x11a2709c3470999 0x243443785090a36 0xe0c16986250c4e 0x1684709451b83d6)) (q (w 0x15c464681309c27 0x46c5888743001a 0x71427681bf084e 0x71613b89091602) (w 0x376a3a1c1b1053d 0xafc13b8909038a 0x9dc48484c102aa 0x168400a83d702be)))))) (q (q (q (q (q (w 0x85c5808bf0838b 0x2c0615f84c1853a 0x13046edc4270cc9 0x57c0e282bf0983) (w 0x5520afc5a1002a 0x264c1cd41c5822e 0x264c4fd4e1f9416 0x2b8c1cd49938736)) (q (w 0xacc43649fb8706 0xd4c1c0835095c7 0x119c23283bd0456 0x4a409582d305a2) (w 0x1b0430f86670ae6 0x50c2ea87e50ba2 0x1e8438782b30896 0x1e1c3cb87950eee))) (q (q (w 0x4040e2814908be 0x135c095c55902be 0x7ac4fd41c582aa 0xd461e98a5a8457) (w 0x119c07d85dd0ce1 0x1e6a03ec37b00fa 0xd44115807d0e3e 0x16842b8856f0936)) (q (w 0x13ac3cd407d8292 0x105c5a581e303d6 0x1c3c225807d07ea 0x117c3ca87770f42) (w 0x7140a486991b9a 0x62c0af85a10256 0x37743e98d1680fb 0x37643cd412b8316)))) (q (q (q (w 0x119c1cd810106f6 0x189c3f2886f0286 0x1c3c22589bb0c3e 0xd4e2d087770f42) (w 0x135e38b82b30f89 0x17761cd88711089 0x52469d845f06a5 0x57c03e8253038a)) (q (w 0x244c69481d080fb 0x7a431485b91062 0x8c618d8230838b 0x2d7a18dc5730f39) (w 0x12c2d7471f8c6a 0x119c2c28d591bda 0x30c063837513fe 0xe1469e864b0ce2))) (q (q (w 0x1b543cf88ad038a 0x1e543bb87510f42 0x117c3c387970e4e 0x31c1be891c8187) (w 0x5142338103020a 0x10143f2886f0286 0x278430f86270802 0x22b438789bb0896)) (q (w 0x1ddc3a887a10f3e 0x345e3c387970e4e 0x34a638987030e3d 0x52469d845f1a2d) (w 0x62c0af807d0186 0x2d3a061ccd900fb 0xad25a7c385038a 0x244c169826d04d2))))) (q (q (q (q (w 0x117c3bb4dd98c52 0x20e641c861e9c43 0x19c411b85b903a1 0x8de1c184671a46) (w 0x166c0a184d31379 0xb4c11b84410246 0x7ac1c18e1b1896 0x126c24b8798846f)) (q (w 0x14240b1816d05f6 0x236c48681d106ee 0xb4c30f8625101a 0xe0c0f58237054a) (w 0x1d443878dff0f36 0x117c625c5a10eee 0x382270dcd3b0292 0x168427482071b1a))) (q (q (w 0x20e641c82d49b1b 0x33046c1c37d1b05 0x50c4ff846708ca 0x187c31387e510de) (w 0x1fae2d087ea9c47 0x8dc712cd8d0f35 0xd02713c18b0ea2 0x282c5f1839b06aa)) (q (w 0x112422286369c53 0x119c6c184649c57 0x31c6608e2b1b07 0x21bc0a2814313fe) (w 0xb4430f86270fca 0x22b43878e27054a 0x1e543bb87510f3e 0x389e3c387970e4e)))) (q (q (q (w 0x62c03e8e1b0185 0x1104233407d82be 0x1e84708831a8187 0x36aa708c2771212) (w 0xa94269859b084e 0xe0c28d8d3503d6 0x1ddc7088dff0f36 0x9dc0af818b0f2a)) (q (w 0x37b269ac45f00fa 0xa7c13681971a9e 0x356415e81e91072 0x2d3433889ff08ce) (w 0x1c9c3cb8787022e 0x1ddc0aa8795070a 0x2e0c1274dab8daa 0x33643d04b838ce2))) (q (q (w 0x34d43cf807d1b56 0x60a66cc15f0316 0x261c35c800f08e2 0x2b8c16980b71c46) (w 0x2b8e10b844b0566 0x94c4848dcb1b91 0x7ac0f28d651376 0x15cc3ce821715c6)) (q (w 0x1e1c3d082b30896 0x62c3cf87270f2e 0x19c44ff8d8295c7 0x94c13681cb0b62) (w 0x72e15282af1072 0x388c406801703a1 0x72c169886d0c3e 0x35960f58e248397))))))) (q (q (q (q (q (q (w 0x1c9c3cb87870396 0x360e0c581490e1e 0x16c433389ff1c55 0x20e40a1826d0fca) (w 0x36ae15282af0246 0x41400b85af1c55 0x50c0e889ff0122 0x189c3f2880d10de)) (q (w 0x36ac169886d0c3e 0x1f9433389fe9b57 0x48c5af81430c6a 0x372e2228449055e) (w 0x2b8c6c18d651b55 0x1e7c66c81490e1e 0x1e5c39387950eee 0x57c0c5807d0f0e))) (q (q (w 0x7a46ec407d9a6a 0x1f622f807c82bf 0xaac66cc0cb1609 0x359612985709a6b) (w 0x1d4c36b8d350ecd 0xbf40f74d358f5a 0x1b443b980cb070a 0x1d2c39187630ed2)) (q (w 0x30841438b0483df 0x17642ba85fb0dc6 0x1d7a610c0cb1412 0x7bc6108d838aea) (w 0x2c120f7c01b1a6a 0x1b6a610c1e91386 0x308436f82931b4e 0x15dc4b485fb10ea)))) (q (q (q (w 0x32c50485d70bb2 0x8d40aa4d358b42 0x376603e818b03de 0x2b1a6f6c7ed0909) (w 0x2a426ffc16d10ee 0x5143f284790c3e 0x1c24065844b0566 0x286a548c74b0ee6)) (q (w 0xa4c47087bf15c2 0x25a42fd88750f8a 0x17640f181eb0f92 0x21b42ba85770bae) (w 0x2b862d080cb1412 0x2a465488d8311ee 0x1dac71584a719f1 0x5940b682530b62))) (q (q (w 0x1d8c391890311fe 0x2b543b54cf98ed2 0x349c715816d08ce 0x78c0f282cd0b62) (w 0xabc11b876d19f2 0x1da43b18723054a 0x175c43c80cb05fa 0x8de50487e50cce)) (q (w 0x119423383f71409 0x79412a85b11c56 0x199c11b886d05a2 0x282417e87e50c3e) (w 0x1d8c3b487090196 0x25f211bc74b0e46 0xa4a142c287050a 0x175c4b48ad58b42))))) (q (q (q (q (w 0x28242ec88750bf6 0x22fc1c88b1099f3 0x1ee43dd8e11808a 0x369c6cd87c09c37) (w 0x94c67c8e1b9c36 0x21b416881e303d6 0x15dc3f2861f050a 0x2b1a67cc0cb1412)) (q (w 0x15dc70d804506f6 0x78c0f582530eb2 0x187c1698e1b85a2 0x50c2ec87e510ea) (w 0x33e438382a9020e 0x5240c58a91046e 0x33e41548ae09c47 0x388c3a987670e22))) (q (q (w 0x6c6ec81490316 0xa146154ae180fa 0x17ec30f8c210dc2 0x32c50485d90fca) (w 0x2f4404c86149843 0x7943fe88930ac6 0x282447f8bdd0bae 0x32c3b883fb04be)) (q (w 0x1f2c30f8c328c2b 0x23dc50485750fca 0x25d43e34bd18c2a 0x97c711c7c3185a) (w 0x187c0f181eb05a2 0x15dc14287e510da 0x168430a8bd11412 0x269c48c4bd18196)))) (q (q (q (w 0x22e43b38bdd1b16 0x38aa48cc0cb17a2 0x9b41348bd18b62 0x187c33382d108ca) (w 0x41c46f81430fca 0x1d7445987070552 0x1c843a787530e96 0x246600d89190eaa)) (q (w 0x62c5708dd90292 0xa4c3be4ae180fa 0x17ec43a8d8b9b4e 0x17643c2878112d2) (w 0x28242ba85770bae 0x356a6ecc74d0b42 0x62c6ec878307f6 0x6c36987610e9a))) (q (q (w 0x356e03e8ae10ef2 0x15dc3c28d8b0f01 0x175c4b485a10aea 0x28442ec88750bf6) (w 0x1dfa6c5c74d020e 0xc041c18aa70336 0x110422286350d12 0x27dc232834f0632)) (q (w 0x1e0c6dd83fb13fa 0x32c3ba877b1b16 0x1f9433385d70ffa 0x1d3438581071422) (w 0x1de43b08d5b0292 0x1f400d818b15c2 0x146c2c2822a8633 0x14b456b82f895c3)))))) (q (q (q (q (q (w 0x1db425384ad141e 0x15bc24d854b15c2 0x15cc3b7818b0ae2 0x3b45c1846895c3) (w 0x8d43b94b8387ea 0x9dc0aa8b8315c2 0x1b4418c838503d2 0x6725c1c07d0316)) (q (w 0x74c0a1804717c2 0x19c40b185b91062 0x119412780c9018a 0x2b841fa80ed1c0a) (w 0x1c8c13b844b0566 0x2812570c18b0ec6 0x22dc32483770d8a 0x74448185fd07b6))) (q (q (w 0x1db2502c3f707f2 0x28140f181eb09d6 0x22fc2a78c6b02c6 0x62c2d083f50ade) (w 0x1da43b1872304ee 0x11941c08e2a940b 0x22dc43786c508d2 0xabc0c3827097c3)) (q (w 0x189c16982d503a2 0x58c6424d5b8bfa 0x126c2538c6b0ed6 0x362e13b8571117e) (w 0x126c2998b410ed5 0x152468484b71ad2 0x24ec2538472896f 0x74c0cb84b712b6)))) (q (q (q (w 0x3b420c824f02c6 0x78c0f5876d1b16 0x2f842fe86831ab6 0x16845708773140a) (w 0x9dc2ac823301c2 0x1c243b487630e46 0x6c5c1818b0292 0x139a076c31900fa)) (q (w 0x15c42b784ad0592 0xa2467e44b784ee 0x1edc39886e309cf 0x17dc15582a70f26) (w 0x15d43714ae184ee 0x2b8657081e91683 0x18225c1c8f70bed 0x18262d08ac706f6))) (q (q (w 0x1efc470846b1435 0x50c2ec88750c12 0x1c743e287c9020e 0x78c0f585750aee) (w 0x168457081491706 0x139a304c18b04ee 0x1b7c396878f0f66 0x15dc15282a7043e)) (q (w 0x159c4d444e78bee 0x258425b84191a02 0x55422b84e703c6 0x18240c582770b42) (w 0x1f400d831901da 0xa946bc88fa896f 0x139e13b85f70aee 0x22fc26d84191451))))) (q (q (q (q (w 0x199c42f846495c3 0x22fc2a487e507ea 0x217e39f87c10286 0x2cbc7034d0184ee) (w 0x11a4232837b0882 0x168445f854907ea 0x2b1c3dd4b2f84ee 0x136c0228c3906f6)) (q (w 0x1f9443a8667165e 0x2b8438c4b2f8bb2 0x34045978143020e 0x139c0f181eb0aee) (w 0x62c30484b70292 0xc6413b807d0036 0xb2465640ed81da 0xa9433d87a8896f))) (q (q (w 0x5540f485f70aee 0x38443d446098dae 0x78c0f587a70aee 0x52438882a90bee) (w 0x62c2ba87ad0c12 0x3b43b3831904ee 0xa3c6c240ed80fa 0x182616989250c3e)) (q (w 0x7440a2825316c1 0x18a42dc88311226 0x1b441c284690ce2 0x2b865a587090292) (w 0x524384844b1b7d 0x1c8c57081e90da2 0x2b861fd87690ec6 0x47c234815f0ce1)))) (q (q (q (w 0x1c8c3688155070a 0x206c232415f8ed2 0x93c71580b7165f 0x94c13681630b62) (w 0xb4c16a81d1055e 0x33de46d8cf696c3 0x128433385150602 0x159423286870936)) (q (w 0xabc1668dcb0b92 0x2f8435888df0b42 0x7940f581e307f6 0x11946de86708943) (w 0x2d7c2d88e2b0d63 0x1db425082d104d2 0x17f45b081eb03ca 0x5243848be10c4e))) (q (q (w 0xfec46f8ae102be 0x1dc439187630ed2 0x17ec4e1415f8036 0xa240a149c38bb2) (w 0x182630489c315c3 0x14ec24d837b1465 0x115c4a0895b008a 0x1b841fd85750dc6)) (q (w 0x18240f181e912c2 0x3b40af801b02aa 0x270e03e818b0632 0xa240a18d5312b5) (w 0xb3438d871707f6 0x7ac0f188f70552 0x25d626d89749a03 0x13345598a510d55))))))))) (q (q (q (q (q (q (q (q (w 0x15dc0cb87c7185a 0x8942ba82910f96 0x186430f82d108de 0x41c0a185d50fca) (w 0x11be2d0871b0f86 0x199c1348bd108c9 0x50c31387e505a2 0x1c7446f810717c2)) (q (w 0xfec3c987b70e62 0x30b6022871697a3 0x193431a82e70129 0x157a6a9cb5d16be) (w 0xa426b4c47b08ee 0x354c0ac815b020e 0x237c61684451ad2 0x11a4134837b069e))) (q (q (w 0x187c33382d108ca 0x1f9430c87fd1126 0x7ac0f185d50bae 0x9a4573429187f6) (w 0x359c1bd8b5d08d2 0x1c343898703185a 0x5140a180c9020e 0x15d42bb8bd10522)) (q (w 0x794680846f07f6 0x52430481e303d6 0x62c070815f1386 0xc64119807d0036) (w 0x216c0e740ed81da 0x1eb44ba87a882bf 0x1e9c36b85750aee 0x18240f181eb03d2)))) (q (q (q (w 0x62c2d080ed0ece 0x36b445f40ed80fa 0x15dc3c287810523 0x1d8418c82770aea) (w 0x1df218cc07d01da 0x2c9c1bb816317fa 0x1e042dc88db03a6 0xa3c2bb86710cce)) (q (w 0x16841c289d308d2 0x2c0c3bf446f87f6 0xdec1c1841f0c33 0x11942348449088a) (w 0x1f943c287fd0cce 0x50c2ba85770bae 0x1b4c0a4870b020e 0x1e0c1fd88df08de))) (q (q (w 0x1dec00d818b0632 0x3b43b087790eea 0x2acc5c5407d80fa 0x168426d84cd008a) (w 0x58c129824e81db 0x11be0e882d50633 0x17643f285fb0c3e 0x1f622f807c8e07)) (q (w 0x17da138c75504e1 0x6442d4485b83d2 0x2c8c62f41918b4a 0x270e10380448b4b) (w 0x369c573c1a71649 0xfd423089769607 0x87c2d2859a88c3 0x25de2c28c9a8b4b))))) (q (q (q (q (w 0x1d0a591cddb1ba1 0x44c0874bd1857e 0xb4442284d6821f 0x2ff62d08e028227) (w 0x3f407a83cf14b5 0xf3e08d8af481eb 0x341e785a11b9d 0x8c42344a5b9212)) (q (w 0x3364370423186ee 0x11c0864c2d8eba 0x31430f87e50286 0x249443682d30192) (w 0x16142bf881098bf 0x1245f34c9b859a 0x5140ba8091021a 0x20c446d81d30286))) (q (q (w 0x119433886670b72 0x2d7c5ae8d4b0bd2 0x9a42a1888a99b3 0x15cc6a58a489aa7) (w 0x1ed439787cb16be 0x3784168825f04aa 0x175c3f288930c3e 0x32c50482fd10da)) (q (w 0x19c402388329493 0x352c2f88465033a 0x33665af8b5d19b2 0xc3614e830d10a1) (w 0x33646a580c9165d 0x36c43714cd996be 0x35e62b987c09acf 0x61c1388b4f0d91)))) (q (q (q (w 0x8a40ac82b30b0a 0x20e40e782d303a2 0x112c159847884e3 0x361636786c90196) (w 0x7a416982a504e1 0x17642fd85591b0a 0xb4a138c7e50c3e 0x7a448983230452)) (q (w 0x5c43c987310f6e 0xc8e3f2861f0dc6 0x9c419182bf0b49 0x361608084270286) (w 0x7a4233886f1ab5 0x1c1c367883b0896 0x9c450487550e42 0x49c23342718ab2))) (q (q (w 0x1c1c367883b00e6 0x17f44be85c510de 0x375a093c1cf124a 0x1694229858f072e) (w 0x78c0f489610dc6 0xa7c1058197024e 0x163e0c585a1053a 0x32c6c5c2bf0ebd)) (q (w 0x1b8a6d6c2a510da 0x163c6d681e9057e 0x9c60c582711b0a 0xa7c1058197024d) (w 0x3841384127853a 0x1694159832284e3 0xb4448982a50d92 0x109c0a187e50c3e)))))) (q (q (q (q (q (w 0x112c439458f8202 0x2a84383883b1376 0x2f743674d858d32 0xa7441c820b03d2) (w 0x187c60f86ce9b63 0xa946d682d103d2 0x94c2c78d851b62 0x8c2138c18b04e2)) (q (w 0x192c3388449088a 0x1c3c1c281c5169e 0x1e1c3cb86d50ea2 0x378c0c580e104e2) (w 0x37ac6ef41c58ab2 0x112c38c42318b42 0x110c12a8d2884e3 0x3784168844b088e))) (q (q (w 0x1f94449861f08f2 0x282417e886d0bae 0x109448844798196 0xa9423c85a10a5e) (w 0x18043af44798d1e 0x8c423c868f057e 0x8c60e28de30316 0xa6c3df81b91871)) (q (w 0x2f74693820b02da 0x16946fa84d70ebe 0xb5442282a503c6 0x1f9443c861f05a2) (w 0x40421381430bae 0x16846e144798b42 0x1f945048d8a8a5f 0x1a3c15282d10c3e)))) (q (q (q (w 0x8c412984790a5e 0x8c60e28de30316 0x119c1de83810a89 0x199c09482d308ca) (w 0x1f942e886c10c3e 0x112c15981430baa 0x5140b588a08253 0x1a646bb85ad0416)) (q (w 0x4a40808103020a 0x96c12a81610b52 0x1c3c62587a106a6 0x1e1c3cb87270ea2) (w 0x62c2ac81c50462 0x38242c941039bc6 0x30b2094c18b0b36 0xa9409441619856))) (q (q (w 0x333430f842702c2 0x4040a187e50cce 0x22cc4e941298316 0x4a608081290d9e) (w 0x292438d82b30f95 0x26320b5c5a10276 0x5ac70a8957194e 0x78c289416b8316)) (q (w 0x38646d5837b1c2a 0x1d7423284690276 0x1c843a787071166 0x199c094816b0eaa) (w 0x168408081430fca 0x4a60818de30316 0x1b2c36c84a10dc1 0x5846e081e912c2))))) (q (q (q (q (w 0x187c3338de1125a 0x17643f288930bf6 0x62c0658a090bae 0x49c6d58c4282c3) (w 0x1b3c459875d03d2 0x1d54390874f0e0e 0x255a093c18b02c2 0x1d7409d8e15103e)) (q (w 0x4a4093816b1166 0x40c6f1818b0b42 0x7a46d58b4e824f 0x1e7c3878e270daa) (w 0x1e5c39387511a2e 0x62c08181270f0e 0x7c07a41039bc6 0x3d60688a57049e))) (q (q (w 0x144a093c2b310b5 0x355a094cab31716 0x373c006413b9212 0x9dc07a8a5a82c3) (w 0x5ae0818de300fa 0x1f2a09dc0f50275 0x94c35a871b1376 0x187c2d08ccd0276)) (q (w 0x4040a187e50cce 0xb4415284c0838b 0x187c0e2813b04a6 0x1f408081430fca) (w 0x242407a81608277 0x5ac09d807d0b42 0x359a0b0cde30206 0x242c6668671169a)))) (q (q (q (w 0x16840b08699042e 0x40c0b5813b0316 0x2f8431341619bc6 0x4ec5808160838b) (w 0x4ee0818de302d6 0x2f440b0c31b0f41 0x3408d8dc9042e 0x5ae13b890901ea)) (q (w 0x3f20e5cdab0395 0x363436a423187ea 0x72c0f581e90f36 0x1c3c0b5879f15c6) (w 0x4ec3c387970e4e 0x62c03e8de30206 0x4ee15281c68207 0x5ae3e285750ed9))) (q (q (w 0x3f4040802301bd 0x3f41b78b108397 0x2040448023037e 0x14343e243538066) (w 0x78c16984610b0a 0x15c407e802300fe 0xdec233846907ea 0x1f121a9c03306a6)) (q (w 0x2cc23384eb0b0a 0xa94044813d06f6 0x211416a82d103c6 0x34019835304a6) (w 0x15c209ec0610b42 0xd4e58882f9095a 0x10cc213807d0279 0x199c30f85d9121a))))))) (q (q (q (q (q (q (w 0x44408081430fca 0x62c08181ef022a 0xb4c5048ace827b 0x11a21dec6291062) (w 0x1fc1bd80230462 0x20b2118c0330112 0x224042803900a2 0x16403c80fc88f3)) (q (w 0xe54234835b07ea 0x3423c837b19ca 0xef4338823101be 0x70c0dd81b50166) (w 0x18409c8135054a 0xe467281ca80b3 0x1e622a8a7d1622 0x1640dd80b309d5))) (q (q (w 0x168403c8139026a 0x4c42b8405980c2 0x4d458881bb14fa 0x2c403789010266) (w 0x18402c80090016 0x11a41ed814480b3 0x1f9446d886f06ee 0x22430f862706f6)) (q (w 0xa940dd80f105a2 0x94c0308139026a 0x17746f9816a80f3 0x94c03c844108a2) (w 0x4f40c585a100b2 0x6c0c5807d03de 0x3fa02cc2350206 0xd4c17a80b3007a)))) (q (q (q (w 0x2ac425403d9622 0xf40598d6280f3 0xf613b8b1106a6 0x37e22880b30269) (w 0xce4507824701f9 0x15bc2a782f908d6 0x3c613b8b110ae2 0xb2422d84ed0b35)) (q (w 0x3c433d8c6a81ff 0x3fe13b82c901fe 0x50c00680d10e05 0x4c608081150222) (w 0x3419c80d101f9 0x4e4059805d05f2 0xa1c3b6405d826e 0x4ae0c5812b0456))) (q (q (w 0x110409b80b100b9 0x17dc15281310256 0xf42b887d30936 0xf60c582771622) (w 0xc8c02ec5750da1 0x404098814303d2 0x4d65a086d08257 0x4de0c582a510b6)) (q (w 0x4ac22a80630271 0x9dc09b818b007a 0xcc646807e807b 0x444098800d03c6) (w 0x1ba095c061022a 0x6fc0d98c8d10ae 0xe467280890102 0x18413b85a105f2))))) (q (q (q (q (w 0x146c275816a8263 0x115409c82a50376 0x168409580df0262 0xf4030818b04ee) (w 0x6c03e805901fe 0x2a440f7403d8206 0x28ea02cc01b0316 0x41c58289d307b6)) (q (w 0x1c1c367883b0552 0x386c6ad40df9a6a 0x1f9445b88750c3e 0xaa408381430bb2) (w 0x33e43aa87210e0e 0x38402c823701be 0x1564081801b0316 0x49c3844059807a))) (q (q (w 0x2d0206fc7730da2 0x62c06f88f710b6 0x1b0c2a58c6a81bf 0x13ac20b85710ade) (w 0x1dba07fc2770b42 0x78c07f41278ae6 0xacc28d85f70eda 0x9dc0c587730e12)) (q (w 0x15d407f87c48257 0x23dc5c1851b03c6 0x9dc0c580df0256 0x33f4091846681bf) (w 0x216c6ad82af10de 0x1b4438481e9070a 0x8cc39187630ed2 0x28a40c18c6a81ff)))) (q (q (q (w 0x16842748ab31872 0x78c4b0812b84ee 0x62c07080ff09ce 0x1db207fc2770ab2) (w 0x356c0f181eb0256 0x1da43848a0517c2 0x156407087230ec6 0x3fe0c580ff0466)) (q (w 0x15dc09581eb10bd 0x37c07f84e703c6 0xf402c827701ea 0x40c00d818b00fa) (w 0x16630a874a807b 0x187c3e582851865 0x360c50487e50aea 0x37e00d818b00b2))) (q (q (w 0x37a07fc5a11c45 0x7a436740df846a 0x246402c86091842 0x16600d818b01be) (w 0x11ba06fc94d05a9 0x18a42dc8831138a 0x317c2c284650ce2 0xfec64d412b9696)) (q (w 0x2d7c22586b08263 0x4c46a981e519b2 0x237c1fd82330256 0x16e45b082b48257) (w 0x13a43b641318c52 0x11a422083830b36 0x9b4098867108ca 0x1c8c15280df04d2)))))) (q (q (q (q (q (w 0x37e3b987690ec6 0x37c62f81c505a5 0x1da409588df07f6 0x32b206fc7230ec6) (w 0xa94250870908ae 0x1dcc3b487630e46 0x16b2098c1eb0eda 0x324062824f1ad6)) (q (w 0x20c40a18145016e 0xefc2af41378b72 0xdf428a86350936 0x1acc232846906f6) (w 0x9a45af81370ce2 0x237c1fd85a104a6 0x272c234413d83c6 0x189c3fe886f0aca))) (q (q (w 0x4f609e82d10c46 0x78c0f5876d0262 0x1dc41fd812b01be 0x168439187630ed2) (w 0x4ae304818a81bf 0x15d43e5857701fd 0x7a437081eb03c6 0x62c06f812b0316)) (q (w 0xdf41df866081ff 0x158c5d784648263 0x175c3f287fd0cce 0x1a842bb82890286) (w 0xfec39887b70bbe 0x72e4038142838b 0x115c2cc82890a76 0xa9c15582cd038a)))) (q (q (q (w 0x7941fd82a51a02 0x1e4c09e87c4838b 0xfec2d087310f6e 0x2a9a09ec1eb03c6) (w 0xedc1df83dd0602 0x11941be8e2b089a 0x197433886b308d2 0x16c433181370d0e)) (q (w 0x94c1348b5f0b92 0x237c0f281eb07f6 0x11a40988464826f 0x222c313886f17c2) (w 0x237c1fd813705a2 0x1cac4ba872c8263 0x278a09bc5a10d96 0xb9c174878d1bfa))) (q (q (w 0x1ec46fe8a3283df 0x7bc098847b08ee 0x15dc2ba813d026e 0x78c0f581e9038a) (w 0x37c07f83fb0256 0x40c00d803d00b2 0x37bc168403d8316 0x37e2d088ea80b3)) (q (w 0x1c0c492828f0285 0xf622f803c81ff 0x30e2081c5a10e69 0x1e942538495097e) (w 0x8fc3d3816302da 0x21b443c81e303d6 0x38744be85d70f56 0x82c2d080cb1412))))) (q (q (q (q (w 0x301c3d6412b832e 0xa7c095875316f6 0x45c3ca818b053a 0x1e944cc88b88257) (w 0x187c3d3829305a2 0x7ac4b485fb10ea 0x17643f286d703c6 0x2824582886d0bae)) (q (w 0x4c62d087530196 0x4ae01e82bd0255 0x4640cb821f1805 0x4de49681cf084e) (w 0x1e9c09ec4e90fd5 0x4de09b81e303d6 0x211436b8d8d0f4d 0x4dc3d588b9126e))) (q (q (w 0x187c2ec85fb0316 0xf43a98a090fca 0xacc6d28d24826f 0x4dc6d787ad0ae6) (w 0x1d4c50487e50c3e 0x4de01e87110316 0x340e2c11b17a1 0x9dc0f7c90901ea)) (q (w 0x8ae38882b30f5a 0x7ac41c825303dd 0x85c65841ef8f4e 0x1eb411581ef1b2a) (w 0x320f7c7110566 0x3d648480f51182 0x50c6c681011ba9 0x7a43f287a70dae)))) (q (q (q (w 0xb4441c861f03d6 0x4dc0f780f504a6 0x3d60c5803d00fa 0x1eb209bc5731b49) (w 0xb4445c8137057e 0x2c143f286d70c3e 0xa943a980cb1412 0xa5414b89ea826f)) (q (w 0xafc2d08dd50866 0x4ac38880f5026e 0x3d601e87950316 0x34b2095c91b047d) (w 0xa1409841378b42 0x4c63a985770f52 0x37c26d8ab31611 0x73c26d8cb281bf))) (q (q (w 0x176422b85fb0b36 0xa1c15481430e22 0x15d43d682a50512 0x3fc05b886c83df) (w 0x1e9c06f86d681ff 0x16840f181eb03d2 0x37c0f780fe81bf 0x15dc3d485750f5a)) (q (w 0x1e5407a87670262 0x15ba01ec03d0316 0x117c01e40df99ce 0x3d61cd8758807b) (w 0x2b1a07fc36b0101 0x15f42b1413191b6 0x8ae0b68c8483df 0x8c612f83fb0ac9)))))))) (q (q (q (q (q (w 0x1c6a11bc62b16b9 0x4c434942859916 0xa9e24e82938a12 0x168456e42ab8706) (w 0x14cc1068534856b 0xb3615f8b02841b 0x1dfa191c5a11815 0x134449d833d17c6)) (q (w 0xc8c3b043538b42 0xdae4a587810aee 0x16e443a882315a9 0x34e21dec65d0cb2) (w 0x162c45f868504a6 0x1e0c1b5846d08e6 0xef41f083f507f6 0x1df40b6877917f2))) (q (q (w 0x38843a680cb07ae 0x21d4411813686d7 0x8fc095860f032e 0x2b1a09bc0cb02da) (w 0xbc4341837d0c92 0xe8c236864f0b16 0x4dc10580990a72 0xf8c1fc83f7073a)) (q (w 0xef40658bf907c2 0x15cc3c0845f0eee 0x1dd43bd836b0f0a 0x1d343be87370ef2) (w 0x81c3694137807a 0x16841bd83850a26 0x58c107808685e3 0x2e7c24c8bb7003e)))) (q (q (q (w 0xdec1c286d30b42 0x1cdc1bc837505f6 0xcf4220843c841f 0x8fa1b5c37508c6) (w 0x1d021d1c29b0416 0x1e121dec5a1161a 0x15dc2b987610646 0xbe46fd8760889b)) (q (w 0x14fc3c2854b0aea 0x12ac22687811b4e 0x4dc2d0845f077a 0xb343c243bd807a) (w 0x1e042bb85730ec2 0xf409b83bd08e2 0xe0c30c855e859b 0xf7c234851d06f6))) (q (q (w 0x1f943fe88930cce 0x32c1fd8a090bae 0xef63c1845f0eee 0x136c15a8c950fd5) (w 0x28243bb445188e2 0x1dfc1c189cf08be 0x117c3bb83fb08a2 0x1e0c3a683bd0f02)) (q (w 0x4045fe43bd8ef2 0x1ddc0658471028e 0xa641b544518e9a 0xcf41b8853909a2) (w 0xf7c1f0820f073a 0x224c2fd88750cce 0x16842eb85d90fca 0x83e22f877708e2))))) (q (q (q (q (w 0xfec107845f08a1 0x1d8422f87770196 0x1e142b985750f02 0x1f41668783077a) (w 0x4dc01e874d0ef2 0x1e0401e844c826f 0x1e12107c473007a 0x15dc2b9876117de)) (q (w 0x26b44848e0e859b 0xdae3c285750ec2 0x4dc01e82770522 0xd1c434877e8523) (w 0x334453800d0706 0xef62d080b701a2 0x21d40e9819706a5 0xccc07e43538bf6))) (q (q (w 0x1dfc24d86cd10ca 0x153440b855f05f2 0xf741ce85330a76 0x58c1a986af0cb2) (w 0x16844ec83bd049e 0xfec3be830107ae 0x208c4ae877e86a7 0x229c32c837b0706)) (q (w 0x1df418083d707c2 0xe0c022877e877b 0x74456381e306f6 0x1a1434185b90c92) (w 0x2dc1278163090e 0xc041a9846d077a 0xd4e1b583fb0efa 0xad41b5c4250b35)))) (q (q (w 0x1dfa1dec5a10992 0x208c5638a1505e2 0x1332226c30110ea 0x14ec4308595084a) (w 0x11b422686af0ac6 0x15d43c284e3077a 0x11361fd877d0b42 0x69c48884330545)) (q (w 0x11343b082171666 0x1f42d0835304a6 0x83c14887830ef2 0x388401e8737026e) (w 0x20f807a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(10,76171108290306255799656535),(12,117660227911766),(13,117660630597718),(30,1004408281698082881),(34,139104395854000),(43,133605092581515),(44,8194885791725961331992154069131298),(46,102264246083600),(53,11678122127),(54,139103389196475),(56,9187577548526832779416),(60,828762947153240211),(62,1004408281698148505),(74,103375628089503363965288518),(77,157783140196394),(78,65289816507427531120648328),(97,193528878342224),(111,623997043402050974995499638963),(118,9335137991414588457104),(119,1071959527396614286),(120,626472923037769266239108284569),(122,12987588791864161697846),(127,66800826302568819349110920),(129,132506118127761),(134,163425615864559321056148537350),(135,102814874558598),(137,96723363809133160428929071),(147,133053390233658),(148,8892402629995314675856),(149,2029367053930761338902),(152,227056064061520),(154,138550948528144),(155,1004408282235125913),(157,1062946280492335165),(158,1139543211842699440),(159,396364600662245398),(174,23757471843),(175,26391433527322),(176,138554707198038),(181,138554572750960),(184,1134986279256858705),(185,10847144907794660253702),(186,10847144912192706764806),(196,1188999232510689289),(197,1425454),(200,2028404385679464256615426952339462),(204,130857723052207),(205,139104395952245),(206,163831125205002),(208,8965941876972687024262),(226,16980074635),(229,544999332492279834),(239,71939314343690258917744806),(247,13872514559909699452984),(250,1116992773347090489),(262,1099011914909302966),(263,1035950522728038553),(265,11289920815357093109778),(271,1139547611231649980),(277,13208337187767973240879),(278,106115422945456),(280,113643491624268673533354039),(282,2072733),(283,107295856132375647535620130),(312,8928926761944420720733),(322,9150404801458388541468),(329,4169432591650293153840),(339,4464621029226292314160),(341,4464621029226963460144),(342,7084252354570109820987),(346,129757540507837),(358,1117025761380687936),(364,1116998270905163831),(375,436899746758737942),(376,72846488499392475214520384),(382,53332153016342),(386,15973564593),(387,12027736550504451858438),(388,8523395679932774949014),(390,8965964399367662289030),(392,8781690634858845749382),(393,8486502191235264069775),(396,100615380738087),(397,133055269281878),(401,139103389343931),(406,5132066197919072488653884682371286),(416,181424519471114),(424,134702188167317),(431,130857051988138),(437,1139540463063752892),(441,3247018815225808371782),(453,76171108290309006323621975),(460,16107839632),(461,193521630584924),(464,9187564047073665482928),(465,93698687838172068329078806),(478,139104060457183),(482,133605831155925),(487,12550627462),(498,8966153550553824026798),(500,8228225254555254980759),(517,132505379938449),(518,136903762043084),(519,119311441690777),(526,136354006220952),(527,511805285337479959051515661745160391819330),(560,911199131335221672207444549680),(565,1121523314298642585),(567,96725208226832054089023535),(584,133605092442251),(591,139104597450940),(593,36271648796553706417479720),(594,2434166482744992868098160277864488),(602,9150666055327894225062),(603,139104395952285),(608,9335169516612785496247),(618,9335174029561080512725),(619,9298239962829606625341),(620,500916249596007452038377671161135122415682),(638,16175087803),(640,508966138500882520),(645,8966203114338846646446),(656,93696068076206599713513494),(660,22416023632),(664,1585333595798208599),(671,1121530463943147702),(672,1071967774539333786),(675,13724936101522781667380),(680,1117027414004564156),(700,224308694499386),(707,9335137990867450216649),(708,103916399640730),(709,13208332681419566800943),(719,1139547061408899243),(723,4464580488031405129753),(724,1747451634491129890),(725,282280554242613596177530372114),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226665910306),(729,1896113853172211750),(730,3023169),(731,157783140196390),(732,3547439),(733,1364693503376367672),(735,3318025),(736,106115422945434),(737,3481873),(738,3514641),(739,3547409),(741,3449113),(742,3547417),(743,37783396411920546150154262),(744,3416349),(745,3023135),(749,14315123807345938333762),(750,4169401060404111015983),(751,1805998429646946338),(752,14499591248083033849922),(753,219910647988282),(754,222109671243834),(755,25942769225122153660684405521167855167062856146970),(756,3186983),(757,9335174031211019157688),(759,1288168044107890775),(760,3186987),(762,19193585689),(765,3481903),(767,4169432579003291918374),(769,3186995),(771,3055923),(772,35738087718959),(773,8781690611767021273263),(774,16175087786),(776,544983388030206007),(777,3547447),(779,139104933011644),(781,133051108532248),(782,9335169510015715664027),(784,4464621029226963206169),(788,3547457),(790,34458075653734221088358466),(791,3187015),(792,14647165200672710262850),(793,3252579),(794,14942313105852063088706),(795,15052993570294320398402),(796,3285347),(798,3187019),(801,1121528814205984976),(803,5369315354),(804,3514703),(806,3187027),(808,1085497268072161425),(810,138550747488352),(811,36574175493948582075834438),(813,869297544366366874),(815,139104060145821),(818,16980345019),(822,122060556353741),(823,1396163716999209010),(825,1441187618846343197),(826,8892402621749313249456),(827,1035943925054292115),(830,2941281),(831,2941263),(832,9150670557827942711496),(838,277330306866276256178634031138),(840,133603213631642),(842,3088753),(843,931027632943218496799532130360),(844,12550815898),(847,12618099930801560543254),(849,106113610784913),(850,1071952929991303310),(851,4169450593402942357552),(853,14228742344),(854,4464634531228745654297),(859,133605831188693),(860,1135043461848514738),(861,4966629402),(862,16175128798),(863,3514711),(866,15090724729621026455581),(870,139104395927753),(884,16980541628),(898,1974487),(911,16617053857906804223007045228454862882),(927,1080966175620202523),(929,103366643630219),(932,436899747228737553),(998,133605160050886),(999,783705507583754289),(1000,200119438647372),(1001,8855301942176215605295),(1002,1504264404458881094),(1003,196819561537603),(1004,196819561537571),(1005,14832836817),(1006,9150233644884560453681),(1007,3383655),(1008,2941249),(1009,1445712111812001830),(1010,3383583),(1011,2629919),(1012,21542158358),(1014,197365558796326),(1015,1117019159009239136),(1016,1117019161626460249),(1017,176474837868586),(1018,1117024659184681049),(1019,2941215),(1020,157784281120816),(1021,102816283074587),(1022,3449209),(1023,36574175471422335386845231),(1024,1445722008624889912),(1025,4464634540573453647920),(1026,1117012018828288152),(1028,133606233923782),(1029,3579082729848245289008),(1030,3383599),(1031,29059375130),(1032,4464634536726975152184),(1033,36574175471427284195803161),(1034,4464634536726706651192),(1035,13872496542763753201752),(1036,2892063),(1037,2891798),(1038,8523395679932774531207),(1040,12953542810),(1041,3481959),(1042,3088695),(1043,100617260548153),(1044,119311240405195),(1045,4169450606599229489222),(1047,8929066404872709161106),(1048,3547423),(1049,3547162),(1050,102816082608270),(1051,103366643630123),(1054,828762948495417479),(1055,183626025934918),(1056,103366643761179),(1057,1094478076094898346),(1058,1441214007528063023),(1059,157783073046566),(1060,8855139778499468304443),(1062,8191322754810400415879),(1063,124523824041332732282282032),(1064,1094477525801844870),(1065,11437526296992653131814),(1066,8486502191785355919560),(1068,129754184671371),(1070,1085497268072161446),(1072,16980541611),(1073,725165861937872960),(1074,139104396050640),(1075,1139547611231568050),(1076,1139543212849643722),(1077,2629654),(1078,35738154827798),(1079,3514721),(1080,2892097),(1081,176478126571600),(1082,3481935),(1083,184171419263014),(1084,3449143),(1085,157786428899408),(1086,10537361542),(1087,29319845686888028321480733),(1088,12953518240),(1089,1071959527396614283),(1090,139102986444960),(1091,176474837868582),(1092,3383607),(1093,4464634531777360658488),(1094,2398346976349900914710),(1095,1544765462205054998),(1096,1292563883072208918),(1097,3449175),(1098,2810143),(1099,1292581477405999126),(1100,3383639),(1101,8781690634857973473415),(1102,1292563883072307222),(1103,8486326530506415587462),(1104,1292563332980850710),(1105,963870386218524806),(1106,139100771664029),(1108,1071953480082636939),(1109,106115489980576),(1110,9150548936445525671993),(1111,1040432131183337622),(1112,16980353224),(1113,1117010367546597430),(1114,2892119),(1115,3514655),(1116,1116998272918749241),(1117,8228094636420488282251),(1118,71938023085116998112632966),(1119,1139547611231617208),(1120,12617998475),(1121,106115422945458),(1122,1139516821147631770),(1123,2892079),(1124,8194885791725961331987755015806998),(1125,3568289389565677743199059641352936864568516630),(1126,999917878961684627),(1127,138555110080632),(1128,129755929600175),(1129,111063225196698),(1130,111230030526305587991805976),(1131,133606502359210),(1132,292766964349526054),(1133,3383631),(1134,2892111),(1136,9298280537558256320614),(1137,34155991790804699544371238),(1138,1139547611231748312),(1139,2744607),(1140,9187528005075795230806),(1142,139104395731104),(1143,48384350666774),(1144,999914580024598730),(1145,1044962120432017583),(1146,1040432130981970062),(1147,1134992872366907451),(1148,8486340029205837258813),(1149,8929061886975671803965),(1150,13208413754460270542886),(1151,35737886392342),(1153,26391433494550),(1154,9150670558927857172656),(1155,1035930179346415643),(1156,842274297670213779),(1158,3481969),(1159,8191327264457543041159),(1160,15973564605),(1161,1441187618644942865),(1162,122056126128203),(1163,118211661627592),(1166,2028448957264014187361744988487686),(1167,247607957051741242705001398278),(1168,1693488165703065656),(1169,13872496542762679066649),(1170,292766964349526058),(1171,23690141721),(1172,1139547610761756872),(1173,139104933011676),(1175,13872496542762075086873),(1176,13208332681418425950255),(1177,31435871654542306642878486),(1178,130857051480203),(1179,11806461178466844139537),(1180,13872496541113814548536),(1182,1508768004556062768),(1183,12322934004627232448586),(1184,139104597450972),(1185,1139532765609935048),(1186,999917328333758611),(1187,136355885498585),(1188,122060555894859),(1189,1139547611231699126),(1191,999920077649698963),(1192,130854568714382),(1193,9335169527061703000269),(1194,1103514963975757970),(1196,1085497268072218825),(1197,139104396050608),(1199,1139544860908855483),(1200,1080959577744744497),(1201,869298093920878737),(1202,19193847833),(1203,133605092835482),(1204,3449191),(1205,999917328870465671),(1206,8191349782456284315798),(1207,1071983720075436198),(1208,76171514204273961841959128),(1209,13872496542762007986201),(1211,4612231005115496538168),(1212,9187577558973267247304),(1213,122059885076619),(1215,2250768520160596934678),(1216,136355885326525),(1217,7121163874714264961163),(1218,9150454358654328242328),(1219,1094477526070509718),(1220,1094477526070542490),(1221,106115422830746),(1223,139104395927756),(1224,1585329197751664657),(1225,508966138500882524),(1226,1094496769738989718),(1227,139103120760986),(1229,1094498969164882074),(1230,1585320401323089945),(1231,999917328870744214),(1232,106114617417881),(1233,1080982122229792827),(1234,396364601467551766),(1235,227053110976534),(1236,16980541660),(1237,157786428899416),(1238,1094477526137757831),(1239,122059885224090),(1240,157236001456153),(1241,1094498968359362743),(1242,1117025214578606256),(1243,134156727935186),(1244,30790016974870),(1245,1441220604597829661),(1246,1292595222710714416),(1247,1139543212379734217),(1248,9187564047074940551344),(1249,139104395853969),(1250,2343063),(1251,3579064714900986707990),(1252,869298094524833945),(1254,710650429112027053534472577049),(1255,157786428866640),(1256,53332220182554),(1257,53332219740177),(1258,157234122432534),(1259,436896997308579865),(1260,139104194674893),(1261,23689642006),(1262,130857051701387),(1263,139100771664026),(1264,4612122915974116999197),(1265,436897547735875654),(1266,102815746965565),(1267,252231819058167830),(1268,869297544769020057),(1270,1094477526070411403),(1271,3579082729849721765910),(1272,1585335794821431325),(1273,2809878),(1274,48384350765078),(1275,436897547735482390),(1276,999917878962176135),(1277,508963939007823920),(1278,396364600662482970),(1279,193522167455817),(1280,15906619595),(1281,123616834470152191827386402),(1283,193528878342232),(1284,19193847863),(1285,13577312604388260847663),(1286,193528609906780),(1287,1035929081647349934),(1288,157236001693722),(1289,133604824416456),(1290,13208413754460270772294),(1291,3579082729849721864214),(1292,71939609680746622754275463),(1293,8966189604093008986312),(1294,8781695141208057888968),(1295,4464634531777360658457),(1296,842273746773524627),(1297,1121502422369616022),(1298,9335174031210750664882),(1299,29319845718421472788291606),(1301,184174707966032),(1302,53332220182550),(1303,9298276039463033012434),(1304,67103316034420703403098247),(1305,4464634540575601393744),(1306,1585335794821365789),(1307,53332488618058),(1308,8818566106408933826770),(1309,5369282586),(1310,1121502422705299616),(1311,1974494),(1312,53332220182598),(1313,11806425149669825175577),(1314,999914579554689163),(1315,133606636576970),(1317,436896997980028953),(1318,1139547611231625431),(1319,1076485120411271378),(1320,139104530301141),(1321,98416425255046),(1322,175934276116540),(1323,101167352135815),(1324,1121530462130938039),(1325,8228090131172130234502),(1326,9298276039462093471922),(1327,9335174030111239061704),(1328,596759038729620380977033912376),(1329,3547158),(1330,436897548205686809),(1331,62127373238289),(1332,1040432130444902538),(1333,1139540462862344379),(1334,396364601467551769),(1335,8523395679382683443335),(1336,9298280542512233480376),(1337,238048629981240),(1338,130857051963501),(1339,1139532765811146906),(1340,15973761226),(1341,121510599155912),(1342,14832697501),(1343,8781442908838840983698),(1344,1139547061341700272),(1345,103674724075314193145274424),(1346,463919145969467414),(1347,85222285721734),(1348,106115489857681),(1349,133605428494551),(1350,12212194982943049449538),(1351,118207768879242),(1353,133603213631627),(1354,122060556288027),(1355,8966117537701804040339),(1356,122060555313227),(1357,132507124957360),(1358,4169432579004432842800),(1359,1612345848116297815),(1360,98412129615927),(1361,999917328870269063),(1362,1121529913046376658),(1363,931039717331005828323848421448),(1364,824242854582894726),(1365,9335137999664952246443),(1366,8892402627248079315142),(1367,1085473625686147217),(1368,1085498367919333575),(1369,1085498367919333552),(1370,8892402627796627103889),(1371,138554706690072),(1372,1139516821147566234),(1373,133606502359242),(1374,1094478076094660755),(1375,1094477525197996179),(1376,16309346506),(1377,139100771729562),(1378,133606502359229),(1379,183625354764368),(1380,1585333595798167632),(1381,1094496770006950035),(1382,1504264404861722711),(1384,508960090113105945),(1385,1067477921022230682),(1387,16175087821),(1388,1085473625417711761),(1389,62871706699349633019265160),(1391,1121502422705299632),(1392,19193634875),(1394,3579082729848245289016),(1395,133053524959414),(1396,2343067),(1397,8781695141208057626798),(1398,1949911),(1399,1094492920508293259),(1400,8966117537701804040345),(1401,2891802),(1402,102814740201606),(1403,16980344989),(1404,8929061901822569136274),(1405,103366643826845),(1406,1892574),(1407,122060556165259),(1411,9335119975917305544858),(1413,8523395679932774801543),(1415,8892402614601480544361),(1416,136903761952921),(1417,1121502421899804825),(1418,139104194625738),(1419,1121523865061171353),(1420,9335174031760506552529),(1421,30790016974873),(1422,1139540462862344349),(1423,1139543761531543739),(1424,133056746307754),(1425,16980369595),(1426,1089974476467519658),(1427,1504258906900848657),(1428,1085498367919128657),(1429,16912220219),(1430,1089988771796639923),(1431,53332488683542),(1432,12617998514),(1433,133603280773303),(1434,133605830877331),(1435,1000352270272777460028017074210),(1436,1085497268139327633),(1437,76171514204269011489194167),(1438,157233853972505),(1439,4169432588351825379376),(1440,138548129259536),(1441,1040432681274515591),(1442,1094478076094898330),(1443,116009685147786),(1444,846779546028163211),(1448,102816284008602),(1449,1094505566838538410),(1450,102266796220470),(1451,4464548965583463874585),(1452,15089733922307694616582),(1453,1441220608355999797),(1454,117269494144196338226946082),(1455,122105197422654854925770786),(1457,106115422830749),(1458,103366643802266),(1459,133606166700245),(1460,1085498363825438862),(1461,130853629116558),(1462,122060556288147),(1463,48384350666777),(1464,62128917250122),(1465,1094498966815457414),(1466,103366643761299),(1467,1085498367919390909),(1468,226505905635416),(1469,100617327452256),(1470,8006855301971831169081),(1471,1139532765609918618),(1472,166037463367727),(1474,1657454962584191024),(1475,4827785482278861670450123736801302),(1476,1117025214578606255),(1477,114912589840528),(1478,1040449725516693654),(1479,6899906535768877908119),(1480,8966135548799832473746),(1481,8486502191235264069766),(1482,8486502191231237513350),(1483,133605831139506),(1484,8966135551548611543186),(1485,1040432681274695830),(1486,64684099083895969310842941),(1487,71939609680754869359984774),(1488,138552827920470),(1489,1121523315305423032),(1490,1040449725651321031),(1491,599232499111764944048062873734),(1492,6862837375892594237487),(1493,132504104689848),(1494,1049460773398061206),(1496,8191322754260644618390),(1497,134706416558269),(1498,1017935575335125146),(1499,1071983720074961031),(1500,599230082293228958457462407307),(1501,1612380482799722566),(1502,1089992620221554834),(1503,1035927976296177703),(1504,9335146998065966678170),(1505,9187564047074940698790),(1506,9187564047075276095689),(1507,157242512302119),(1508,1657386792259026961),(1509,130304678641818),(1510,130853763145867),(1511,1071980968678867098),(1512,139100771532939),(1513,702630267789516861),(1514,28521873478),(1515,23018946630),(1516,463919145969926218),(1517,16912957536),(1518,47832514355250),(1519,134156727894231),(1521,183626025934922),(1522,8781496958631842013354),(1523,183625354764362),(1524,12323506031599903498314),(1525,1071960077957988527),(1526,8781492448984833540251),(1527,139104865894587),(1528,1139547061408858300),(1529,824256600088977543),(1530,1085464278964977830),(1531,1094505566838505638),(1532,1035945574924869696),(1533,1094505566905884838),(1534,124259780747418),(1535,1860043827621675046),(1536,184174707933264),(1538,1139543759182545066),(1540,1139547061341700271),(1541,139104194674875),(1542,16980394159),(1543,1071959527396688014),(1544,73450730043779953600913542),(1545,193520556769297),(1546,127558852591782),(1547,846779544618786955),(1548,1139547611231781052),(1549,67103352950441142543122578),(1550,8781690634856295686279),(1553,139104060244156),(1554,103366643810479),(1555,15906332847),(1556,16175087791),(1557,1441218405574606903),(1559,1121502422637977753),(1560,13577348635934797389872),(1562,134705611301043),(1563,1139516821147680944),(1564,1121528814205984944),(1565,132506990485680),(1566,139104932995265),(1567,914332989407846546),(1568,963872585039691799),(1570,999920077649698973),(1571,133606166700233),(1572,13624295558),(1574,1121524415823773900),(1575,1121502422638190768),(1576,136355549880529),(1577,1121523865061171383),(1578,117657945710681),(1579,136349643120727),(1580,9187478466036227449016),(1581,134704335896755),(1582,136353804386393),(1584,8597218688323234226386),(1585,1089954680358510679),(1586,139101174431920),(1587,139101174431919),(1588,102265051635847),(1589,1089973376754573478),(1590,1818799),(1591,9150449805020680085568),(1592,1044952773643403353),(1593,6936818041062713122950),(1594,15503966383),(1595,122059884806237),(1596,9150454358654328373400),(1597,132507124736170),(1598,1080963972637270070),(1599,819740898048262171),(1600,193521630584920),(1601,702640713217220636),(1603,138552827101243),(1604,1135033558256771143),(1606,101167351849095),(1607,8781442908837834277003),(1608,1044962119425318983),(1609,9298276032309361516649),(1611,79172421288017),(1612,9150675058121249792105),(1614,9039904513996642492566),(1615,819740354534367366),(1616,132502963740838),(1617,995384038738034832),(1618,465521978879489530049099808910),(1620,846779546229465235),(1621,1139543211641413819),(1623,1139540462258323611),(1624,1139547061408899260),(1626,103366643826731),(1627,106115422945455),(1628,138554908754131),(1629,1089950282312196177),(1630,13872496542763753201720),(1631,1094496769738989703),(1632,15089733908563463725062),(1633,123615100178949695544115210),(1634,999920077112828061),(1635,106115422945440),(1636,1103499020788523147),(1637,102816283967627),(1638,106394770402078996147478615),(1639,8781492448434473541767),(1640,842270998262898835),(1641,842274297670353043),(1642,896317493198766215),(1643,118211594469526),(1645,1139547058120122551),(1646,1117012018828206232),(1647,102815746203699),(1648,1139547609755197624),(1649,1139544862049951931),(1651,9298262511619103187123),(1652,8781474434036232470663),(1653,124258371362986),(1654,1139547061408465073),(1655,130857051758762),(1656,968375087236792467),(1657,1040432681274720431),(1658,122056126210131),(1659,27717673030),(1661,1135044011537268920),(1663,103366643802259),(1665,55617339958289979032076423),(1666,132504104698040),(1667,139104395731128),(1668,1139547611231748280),(1669,8892375605650314936494),(1670,1139516821147631786),(1671,139104396001450),(1672,1139544861982597307),(1673,117659959230487),(1674,8486186851289478258711),(1676,463901001410535446),(1677,9150620988537844391975),(1678,133605092442262),(1679,133606300901577),(1680,133605092892873),(1681,62128917282838),(1683,1396163716999208998),(1685,1292580925502537766),(1687,1441214007528095791),(1688,1441187618913443865),(1689,1121502422369714342),(1691,16913416288),(1693,14966063190),(1694,292764765258956817),(1695,122601989398551),(1696,114908562792582),(1697,589316285113278448538756702378),(1698,1094478076094898315),(1699,1099011913835569335),(1700,1139543210836107409),(1701,122408351372412926619615298),(1702,1441218405574606873),(1703,123617277192009961460531234),(1704,102816082534554),(1706,7895909093815544946774),(1707,102814740267142),(1708,123315045737123898500644930),(1709,71116131911253092294913902682617126936),(1710,71939314343690258917744775),(1711,11843372707403870634032),(1712,1094496770007195795),(1714,136904768684089),(1716,206716307021912),(1718,963856087936098331),(1719,122059885199453),(1720,1657386792259166225),(1721,1396207697397170198),(1722,16175055023),(1723,14351864157160289263626),(1724,133057014112368),(1725,133055268962363),(1726,963832448436281361),(1727,16980345020),(1728,53332488618010),(1731,2629658),(1732,21542428701),(1735,9335137999663945719984),(1736,309521583406453126157295878199),(1737,1292568831210217497),(1739,292766964819116057),(1740,126456052375695),(1741,1139547611097522352),(1742,8744747586220979339412),(1743,133055269781590),(1744,12550750365),(1745,19193618461),(1747,1139547611231740086),(1748,133053792886848),(1753,29058850871),(1754,23690141751),(1755,133051376967708),(1756,4612077867332855586845),(1760,106394622413788640529014812),(1762,25841342136342),(1763,94011398602774),(1766,15906332826),(1768,16980074650),(1769,136355683213432),(1771,8892402614601078145178),(1774,131951059804241),(1776,188022327369750),(1777,1532061),(1778,391843957598208026),(1779,1094505566838562986),(1780,130855642677418),(1782,3837386676579334479910),(1784,824242854582960266),(1785,1121528814340046993),(1787,307043587818360484003345612858),(1788,562985691307548698),(1791,3800421136335905357871),(1792,130857051857066),(1796,139104395952315),(1797,136905372786877),(1798,9150404794861318774800),(1799,1094477526070345862),(1801,129757338747019),(1803,23691010235),(1807,4169450602750603173935),(1808,122608432103488),(1812,7464798344888952921596390418014218),(1813,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240a148c8b11255 0xd1c58a435383c6 0x1684127824b14a6 0x11ac45882771686) (w 0x3c41a18b14889b 0x11ac2d088b1089a 0x11366d4878481e3 0x10c64d9843117f9)) (q (w 0x10c4228c5750ec1 0x1e1422684710863 0x83c03e803d01e2 0x13a4178407d826e) (w 0x1e02078c3830efe 0x1f601e807d059a 0xef2166c5770ec1 0x1e12178c47109c6))) (q (q (w 0x4dc01e82f10862 0xf6107807d08e2 0xaec61b81b31649 0x4de22f801880fb) (w 0x32c2107c45f0f35 0x117c5d042f1858a 0x113622f879c8863 0x1dac3b68cbd0ee1)) (q (w 0x11e61628a8888b7 0x2b6223dc8810079 0x2ea43b64495829e 0x1c3c2258d228933) (w 0x2dc06a879b0f42 0x132622f86d48943 0x139e0a58da30e21 0x1f246ff850b0f7d)))) (q (q (q (w 0xe142ba85770ebe 0x13ae0f1818b1682 0x1d9a285c44b0e91 0x6d416f451b8aea) (w 0x2442297c20501da 0x4a62d084df0252 0x1dca2a2c14f05b6 0x1d2c36887090a16)) (q (w 0x53c00c84eb0a17 0xb7c22f803d0296 0x11ec0a7852f0a8a 0x36d46e044eb807a) (w 0x319401e45458e0e 0x164e2208d7e8b1f 0x37743f2866708ce 0x1d2a16dc2db029e))) (q (q (w 0xb6c504814318fe 0x163c01e81370296 0x299a09bc47b09d6 0x1c744888107067a) (w 0x16845a085750f8a 0xb6e22f80190a16 0x5941fd84a30a11 0x240c4fb8a3b121a)) (q (w 0x41c22284490bb2 0x1c742f780cb0e92 0x15d45a0875f0f8a 0x117c00c850b1bba) (w 0x4dc16d82df03c6 0x11ec0a7814b09d6 0x2caa09bc03d0316 0x141216dc7670a5e))))) (q (q (q (q (w 0x1e942698c150936 0x58c0b682fb099a 0x74451d833d032e 0x1f3c64b8a67039e) (w 0x24342fd82db0f4e 0x1b5c27381070bb2 0x4dc3a987670e22 0x168423d814b029e)) (q (w 0x3b209bc03d0316 0x23b40a782dd1556 0x1f22076c5a109b6 0x1dca16dc5770aea) (w 0x11c4093c2db024e 0x137c0da860d120a 0x16840a7820905c6 0x4a4171447b84f2))) (q (q (w 0x2aec16d850a8947 0x144c55989051716 0x52c22f84df0032 0x9e423d85a10946) (w 0x81401e813701da 0x4dc0768bdb007a 0xe41ca40ed807a 0x216042807f06b6)) (q (w 0x11cc21782f514b9 0x31441ad8c15072a 0x74013821d0112 0x1440378009004a) (w 0x70448882b5010a 0x53c17182c50386 0x4dc13c80ed0b42 0x41c2a24085807a)))) (q (q (q (w 0x116c22f801915e6 0x377423386690ffa 0xb6e2e98508856b 0x1f3c64b87ef09ce) (w 0x11c415a87670f4e 0x165c220853b0aa2 0x52c27183bd0b36 0x3b412982c505c6)) (q (w 0x21401e813704f2 0x1c740838a66856b 0x142c2ba87c50dc6 0xef65ed845f0032) (w 0x16841618911067a 0x17bc5048b5488b7 0x6466686711062 0xb8c0a58bdb08be))) (q (q (w 0x3b404282b508b6 0x21601e813704f2 0xb7421284330271 0x4dc18281bd05ae) (w 0xad62d08085007a 0xad41de84251109 0xb741018305067a 0x168409b80ed010a)) (q (w 0x2d4c4824085807a 0x69c26f8433164a 0x9e415b85a11042 0x21401e8205045a) (w 0x2084219830481db 0x168409bc2b705be 0x195a15ac085007a 0x1e7c3ca879905f6)))))) (q (q (q (q (q (w 0x54035802f0f36 0x134c0a780eb01e6 0xb8c0c0846d001a 0xc145a984d1099a) (w 0x109c219811b0cca 0x69c5928b7508be 0xad413c82b71042 0x3b4042803d0b42)) (q (w 0xbe225839a802b 0x9cc24a81bb0251 0x1c22035c03d002a 0x295c55440858aea) (w 0x340c52940eb849a 0x41c36440ed849e 0x3ce39f81ed0da2 0x191c079887706e9))) (q (q (w 0xcf407580ed02c6 0x70c0da89111c26 0x52c03585a11bba 0x62c0dd82e5029e) (w 0x2f6c01e801504e6 0x1d92035c03d058a 0x50c66681299ada 0x34120c0c8b710de)) (q (w 0xf400a827300d6 0x53c6ee8374856b 0x139c3b342d78c92 0x7442fe88b705ae) (w 0xcf407580ed02c6 0x6cc0df83051c26 0xb7c0a781e3056a 0x62c03582e11392)))) (q (q (q (w 0xf400a82730b42 0x5413985a1026e 0xadc5444015807a 0x1ae0388598807b) (w 0x542076c14d1511 0x199c50341378406 0xe0c08389d0856b 0xb5e37286fb0dda)) (q (w 0x1f0216ec1290285 0xb7a1dec76d0aee 0x4dc16f445b8406 0x72400a82c505c2) (w 0x125618087b888f7 0x26da251cad116de 0x25cc3e087b90a76 0x1ff42bb839d0602))) (q (q (w 0x1cfc2eb8a6d13ae 0x2b444b287c30eda 0x139e0e4801505ae 0x130427382050279) (w 0x72400a8c5d04a6 0x130623d8275058a 0xe0c2cd84e90f35 0x199c23284690882)) (q (w 0x336c09481430fca 0x9d462e82c50982 0x117c0e4801508f6 0x130613a8cda88f7) (w 0x11ea273c4090ee1 0x2f1c0e8447b846a 0x3882275c5b91062 0x1416338883112ca))))) (q (q (q (q (w 0x141423483fd1c41 0x72400a86ef01e2 0x377423440f188f6 0x141624e877c88f7) (w 0x1f2a285c0ed0d8d 0x1bb2297c7010812 0x259438044e789ce 0x15d449386ec8a8b)) (q (w 0x163e33888310a8a 0x5c22d2c0ed0dc1 0x175c3fe80ed03de 0xe142d2850b12ca) (w 0x163c232846904a6 0x72400a82750862 0x10c622f8c5c83df 0x1e8216ec45f05b9))) (q (q (w 0xb72285c45f1aaa 0x142c23286711062 0x54218858f0b4b 0x259437245c98392) (w 0x542a2844b0ba7 0x112c38d45458392 0x40e08187c48bdf 0xe0c081844b0109)) (q (w 0x1194666808586f6 0x17de2d285c908d2 0x72400a843103de 0x13ac33841ef84ea) (w 0xe14264460183c6 0x5341c2805c8993 0x10c4234817105c2 0xb840a681c9002a)))) (q (q (q (w 0x1184102820e80bb 0x132434e846908ce 0x3772107c1e309d6 0x2352230c469040a) (w 0x31c4102849b1bba 0x13ac34e846107fa 0xf5c0f181c9002a 0x534300805d041e)) (q (w 0x1760f782df05c2 0x2b443e2844b0e2d 0x1bf2107c46505ae 0x13ae37684618aee) (w 0xb8416f805d026d 0x1760e4801503de 0x540a881170b81 0xb8402e845b0392))) (q (q (w 0x1c041fe87a0826f 0x8142d08dd683df 0x11ec2648ccd022e 0x116e234837b04ea) (w 0x1f1223dc5ef0f95 0x158c24d857d156a 0x175c3fe847b0aca 0x3b428583830a8a)) (q (w 0x11a4232837b08b6 0x72400a85a10862 0x4dc13a825300ba 0x83a02ec05d1c2e) (w 0x16842d284691652 0x1bea076c1c9002a 0xe6a017c6e5005e 0xbc1fe879b0a16))))))) (q (q (q (q (q (q (w 0x152c6db402f83de 0xe4423382f90896 0xbc2898ab306f6 0x542d0845f03de) (w 0x3b41fa8a590392 0x72400a82e502a2 0x1b9408386ec805f 0x20c416e814312ca)) (q (w 0x72400a802f0ce2 0x1740e181bb0586 0x11a40428464805f 0x72400a85c90862) (w 0xb0c0dd82e502a2 0x1740e48015005e 0x17da017c05d056e 0xb0c0e480150862))) (q (q (w 0x1740178275056e 0x17614781d2805f 0x119423383830fe9 0x3b61fe86f8810b) (w 0xbc09bc4510f09 0x26ac4b2420f81e2 0x1bbc22f877707fa 0x4e216ec1c9002a)) (q (w 0x1ddc14f838b036e 0x1c2c22f82bd022e 0x1e142d084410896 0x83c078802f05ba) (w 0x3c605b8d22805f 0x230a0dbcddd1459 0x294348420f842e 0xb1410f42dd81ba)))) (q (q (q (w 0x2bf21c5c54900e2 0x2dba1c8c2cb005e 0xff4251445b8602 0xb2c0178391147e) (w 0x6fc32f81508947 0x132617082df0406 0xbc22a2c2b71665 0x9d426442f1987a)) (q (w 0xaec26445a58576 0xa7453b8b2c8b83 0x172608b8457188a 0x199c01f8c590109) (w 0x5041bd87e50106 0x1345c980b705de 0x474634820300b6 0x404220812f02a2))) (q (q (w 0x28c201fc43f086e 0xfc1a3800d01b2 0x2e4a01fc3ab1102 0x16e12783f3005a) (w 0x11040a088190109 0x4be21f84370202 0x10da2f7c3c5145d 0x14dc261855707a2)) (q (w 0x293c1e245f78d72 0x31a4185842114fa 0x34741f983ef1726 0x168c57e85f70486) (w 0xfc5d044218756 0x28fc57e8a0f0432 0xb2c01780e10946 0x9d4210403f8392))))) (q (q (q (q (w 0xb2c017803f1742 0xb7a01fc4a301c2 0x6a426781c3037e 0x314c24683ea8843) (w 0x17de0a686a2891b 0x180606b80d90019 0x1b7a01fc545007d 0xbc51f4615870a)) (q (w 0x15d43e546198596 0x35e43e2462b8ee2 0x2be40168ba68c9f 0xfc09346578cee) (w 0x19861c18a2c8cbf 0x80c62746638f36 0x168c2478b3a8cf7 0x8b2247c24f04ea))) (q (q (w 0x385c23446878406 0x197c01f864f0706 0xcd4538468f8c32 0x9d459d84b105ea) (w 0x1a8e1c1864e8d43 0x1e6c36a890d1791 0x313c24685d903c6 0x19ec2aa83c9028a)) (q (w 0xbc13a856f0b46 0xfd4629849b0596 0xbc13a848f016e 0x14a421d448d8596) (w 0x11ec2ec887d10ea 0xe0c69181450882 0x1041d6800c891f 0x50c042844b021a)))) (q (q (q (w 0x192c46d88310cce 0xfbc1f882fb06ee 0x123c05b80b90176 0x1cbc3e18b0b0706) (w 0x12342978c5d0f22 0xfc07082cb005e 0x10241fa865f0506 0x21630c84a30d1e)) (q (w 0x2143508dd30a5d 0x102401f80e10c32 0xeac02d403f8d1e 0x10e402a8a52810b) (w 0xb1426440bb825e 0xeac05d8a0e891b 0x110406c80b71256 0x1f9433384650177))) (q (q (w 0xbc0e48663028a 0x4ba247c0b70596 0x198c1d58b970986 0x9d412180b701c2) (w 0x186425180e1091e 0xfc165802f0b46 0xb14374448f8722 0x198e4d1876c8cbf)) (q (w 0x123601f80e10919 0x19ee1f78cdd07e5 0x1e643cd86210f3d 0x31a44588af68d1f) (w 0xfbc1f98d1d0652 0xbc350c3ab1726 0x1a3c01f848f0596 0xe44246825304ea)))))) (q (q (q (q (q (w 0x348a246c4a30c32 0x22fc3fa8c5d0176 0xfd4165802f0392 0x164c69140bb816e) (w 0x2ec13a87f5058a 0x21462e40bb816e 0x3172247c3f5117e 0x123e24782750d42)) (q (w 0xbc24683910176 0x186401f80e10596 0x12361118a0e8177 0x12322c9c1c901ae) (w 0x7242c9805b0cee 0x197a246c2cb005e 0x154616284e30aa2 0x164e6cf848d04ea))) (q (q (w 0x60c50780090445 0x128c2c9422398d6 0x2ee1c880bb007e 0x128e4a38c9d0aa5) (w 0x16622a9c5450175 0x2fba251c4a312da 0xfc05d80e10b4a 0x15d4380403f8aa6)) (q (w 0x154e01f80bb8dda 0x7422c9c2c31391 0x50c0b180f381e6 0x2dc2dc8831049e) (w 0x1a3e23481b70ce2 0x119a350cddd0b26 0x1f9402a866718ee 0x34452981450842)))) (q (q (q (w 0xd4419c80fb016e 0x283c2588c5b186a 0x314c2c9856f1bba 0xbc51f86a107ea) (w 0xe442a981c90596 0x53c1018b128843 0x108601f84210176 0x12741c781ed0a11)) (q (w 0x1f2c15587be8d43 0x154a155c5750f8a 0x377434746af8b26 0x1a82347c6af0c32) (w 0x60436a87990d36 0x12841278183197e 0x7240b5862b07f6 0xfd41c882cb005e))) (q (q (w 0x1abc30c84210aa6 0x22020c0c1270d1e 0x6042a98421829e 0x1dac2ba87be8303) (w 0x60413980ba8943 0x154e11a8181807e 0x166c247844101e1 0xbc57e84e305ae)) (q (w 0x186437d85530596 0x11840c0803f058a 0x17aa078c03f0dda 0x35404242d784e6) (w 0xb5c2558290810b 0x1f32148c2731a12 0x11a417d879f07ea 0x21d43338377158e))))) (q (q (q (q (w 0xe0c0a185d90fca 0x41c3e18afd0f7a 0x28fc14887710e36 0xb2c01780f10aa6) (w 0xfec60042d78302 0x3c41398d0688c3 0x10840db448f8302 0x2bcc2dc805c836f)) (q (w 0x377202ec4690ce2 0x93c0b1805d0842 0x3c413981b7016e 0x243426c405d891e) (w 0x2bcc0a1839b0bb2 0x1e1c3cb87990706 0x10141fd81290f36 0x154c2bd805d0802))) (q (q (w 0x6041c8848f05ae 0x216139808480bb 0xe0c094c461158d 0x1db43b58765036f) (w 0xb2c017808500ba 0xe4424782d701e2 0x1f0456687ba80bb 0x1db4566876a810b)) (q (w 0x50a042c0850aee 0x58c440814f01e6 0x20c40a280b7049e 0x367a079c2730b72) (w 0xe44079864b010a 0x154c078805d05e2 0x174139848d0302 0xa4202ec39101e2)))) (q (q (q (w 0xf92042c2731a0e 0x3c613983910392 0x1c0402e85450c35 0x2ef44bd403f807e) (w 0x3c401f40f395fe 0x17ec5c040f180ba 0x50c00685d91a06 0x6fc590810100aa)) (q (w 0x69c410868703c6 0x24244f48881045a 0x17401f827301e2 0x3c62b987a0807f) (w 0x2ae40c0c42d1641 0x83c0df81b314d6 0x130402e803f186e 0x320a01fc05d007e))) (q (q (w 0x1e6a02ec1710896 0x1d92107c6fb07fa 0x1c3a148c6ed07fa 0xf1216bc6e507fa) (w 0xeac65f867b1472 0x7600e8d408723 0x1f4a210c45f197d 0x13d45a944618392)) (q (w 0x123e2d08d5c891b 0x32a2260c4f51435 0x13e43054553814e 0x77e2d081de8c17) (w 0x1722079c00b01e5 0x10b414f45c98582 0x107e6b4841e8c33 0x49a30dc4f7199d)))))))) (q (q (q (q (q (q (q (w 0xe445c940f381e6 0x1fbc14943918756 0x1f3c57e8c970f4a 0xfc69b42938392) (w 0x196e08b865a8d0f 0x1eb42ba85450ecd 0x1daa347c03f0d0e 0x6e455c469b8602)) (q (w 0x542350c2bb17e2 0x40455c45c98b92 0x20c40e78143032e 0x134c281869d0b72) (w 0x78c3d38bf10fde 0x17241398c371756 0x172634782bb007e 0x3174357c45b0de9))) (q (q (w 0x2bf43d285c9029e 0x1d9a2e4c03f0f2a 0x1ea42e486b18aee 0x15dc36845c9807e) (w 0x1bb2360c6df0d6b 0x2bf43d246c38aee 0x31745b786f48d97 0x41c51d46e98f2a)) (q (w 0x53c4318c970e22 0x151418087670dd2 0x1e5451f86cb0f4e 0x17262e4803f0596) (w 0xfd4318839f07b9 0x126c3e885710d16 0x2f24283832506b2 0x224c349807500e6)))) (q (q (q (w 0x192c32288db0b8e 0x1b2c64b8301158e 0x9d40e486d70f9e 0x1ea43ca87a30f12) (w 0x1a1c61e87a70af6 0x1d9a1acc03f0b92 0xd640a785770b4a 0xfc2e487a90d0e)) (q (w 0xe7e05f89d486b3 0xd6434780850715 0x2b1a042c5c904ea 0x1ac43d4435990ea) (w 0x169667682e28717 0x1a1c16280850d0e 0x17241628a3c8b93 0x210a2e4c0850d0e))) (q (q (w 0xe1c563468f8366 0x1ba601f8bda8d97 0x172404282e30d1e 0x1a3e6f087868b93) (w 0x1ba2381c03f0ecd 0xb8a2e4c5c9056e 0x80c14946e98366 0xb8c01f87950f4e)) (q (w 0x23b42e482c5010a 0x205a042c0850b92 0x32149cc310d2a 0x19c0a845c9842a) (w 0xa7c08d8117001a 0x1a560cf8cff194a 0x1cd63b283fb0ecd 0x1c5a3a0cc6d0315))))) (q (q (q (q (w 0x2dba3a4c6fb073e 0x1e4e3d087011912 0x1db23e7c4f70995 0x1e823a4c79b0e92) (w 0x22aa3e9c7ad07f6 0x298c35947eb8586 0x207e2b987c4900f 0x62a416c5730f95)) (q (w 0x7b436d46878d0e 0x151434348398f72 0x14bc3d6483b98da 0x15d4381818a8a5f) (w 0x1eb2381c83b18da 0x1c0c636818b007e 0xb0c0fb82de8e07 0x212e1d584369077))) (q (q (w 0x62a42bc27305c9 0x1874251485b810a 0x13b40dc8d0d0486 0x1a845f88ced045a) (w 0x1514381885b0576 0x1a522a2c1f70947 0xaec2a28c3704e6 0xaec2d284a30e06)) (q (w 0x67c42145458e06 0x1c0c15d84a30a8a 0x62c01f838a8947 0x35426444a38946) (w 0x1c0c04283ab00b6 0xe4202dc4a30316 0x1acc4188145016e 0x1fbc32f853b0ac2)))) (q (q (q (w 0x94c13987a70f56 0x62c042803f00b6 0xb1438184a30b46 0x15dc3b5405b8e06) (w 0x1db2251c7bb010b 0xfec3d344c98aee 0x1dc22a2c7c30f36 0x18763e385a58aee)) (q (w 0x18741fd8d7b0e69 0x1cd43b846958716 0x28fc636805a8d43 0x854678405b95fa) (w 0xeac1a3812e8e07 0x216e03288a88e6b 0x35c29b83cd0cf5 0x217e1d78a970432))) (q (q (w 0x2e52431c0d71199 0x3cc006487781ae 0x253c2208d2281e7 0x2a632780b70152) (w 0x74c2fe886f1901 0x65c054824902c6 0x85432781190546 0x2a662e80f30316)) (q (w 0x1ff442285050ac9 0x11a433886690c52 0x94c0c5864f0d46 0x317402d81270152) (w 0x85408c8b508153 0x49c05480f30493 0x3ce0c189868153 0x2a42d184f705ba)))))) (q (q (q (q (q (w 0x5ac2c78c808153 0x3174054805b0036 0x6c45e58b208153 0x227a16ec11b068e) (w 0x32282c21501ae 0x2a428282dd85ba 0x217c707458f98da 0x4ba2c7c0a90b1e)) (q (w 0x341c88347016e 0x49c57683ab10be 0x2882054c58f0152 0xb74097c0cd0306) (w 0x202a16ecc6d0152 0x383a1c8c57f0afa 0xb742d184f7025e 0xb76093812f8152))) (q (q (w 0x202a2c7c3ab1725 0x1dac14985830b02 0x6a149c5750722 0x16c06a82ab8556) (w 0x16c15543918ee6 0xa4c3b983910b1e 0x16c0c5813703d6 0x31b409780a905ba)) (q (w 0x6a09bc12f02d6 0x4dc1fa83fb15e2 0x16c054812f05ba 0x4be0d58cca8153) (w 0xe0c42787e50289 0x134c2ce413783d6 0x3410a8ac28527 0x65c15289248557)))) (q (q (q (w 0x93a16ec2a3053a 0x2f4405443918306 0x1a8e2e4829c8b1f 0x2cdc23283bf0c69) (w 0x1ff430f8667102e 0x175c3f28389071a 0xaaa1c4c14113ee 0xaae1e780a90b1e)) (q (w 0x2dc37784090cc1 0x2dc0c5805b026e 0xe742208a16826f 0xd1c1c6c43f0876) (w 0x4dc06a801b07f6 0x4de155805b016e 0x1194385810715e5 0xd1c21d844108ae))) (q (q (w 0x163e2bb8780877f 0xefc1fd801b1a3a 0xe0c59f43bf8ec2 0x27ea427c49d03d6) (w 0x12741a3843b0882 0x202a42fc18b03d6 0x202e220845711f2 0x10ec43ec33d16e1)) (q (w 0x1eea453c1eb1016 0x6c1f783ab0aee 0x1dac45383f507f6 0x16c09b83bf10be) (w 0x4de155818b0152 0x6c37780d51199 0xefe1fa83fb0812 0x15dc21f83b10f01))))) (q (q (q (q (w 0x1d841df8b71067a 0x4dc155805b001a 0x217e427818a877f 0xfec00d88630019) (w 0x217e02d885f07ea 0xfd41fd8a970035 0x1eec1d884391016 0x217c3b5800d0aee)) (q (w 0x4dc15580a900b6 0x4de0c583bf03d6 0x1bba1dfc38313a1 0xfec204801b15e2) (w 0x15dc3c083bf07ea 0x6a42fc7610202 0x229e1fa83fb07de 0x1bdc37386f10711))) (q (q (w 0x10da1c4c7ff04de 0x5041ce87e5056a 0xe2406a801b134a 0x94c1c8805b016e) (w 0x217c02a81010ffe 0x4dc02d818b0556 0xe266c382d2856b 0x7ac08082b511f2)) (q (w 0x62c155885f022a 0x13aa15ac13700b6 0xe4605b80d50e6a 0xfbc1f883ab0cad) (w 0xfec204801b0722 0x16c15582b507ea 0x195e088800c856b 0x34405887d16d9)))) (q (q (q (w 0x1b9e0c581eb109e 0x2a1c45380ad0019 0x4dc42f82b50dce 0x4de02d80a90556) (w 0x226415ac30107b9 0x110423286e78cce 0x10ec00d8545073a 0x1f041a38967087e)) (q (w 0xaac3b6805b0aee 0x1c7a37bc1370f72 0x11a4232837d088a 0x1ec43c6872b0712) (w 0x50c3f286670552 0xe443318b928e3f 0x27fc134871f0a8a 0x187c33382d11a9a))) (q (q (w 0x1c5c15481430fca 0x62c37b8101022a 0x4dc3b6805b0efe 0x347400d43918556) (w 0x1bec35d80cd0602 0x1c5c154873f16ae 0x10e419e844108ae 0x15dc3e083b1087e)) (q (w 0x343b6805b0efe 0xaa4413888a819b 0x44429b87170a76 0x2b445385770f82) (w 0x3406680ab014a 0x16c3bf80a90722 0x4dc3dc82ab0eda 0x3360d789dc8153))))))) (q (q (q (q (q (q (w 0x31b4054413789ee 0x6b410a82a28153 0xaae22b8438835f 0x34721c8c3010fc5) (w 0x115c38d46f781ae 0x27b41a38bb88e3f 0x13dc42d47e38016 0x7ac37087470fff)) (q (w 0xe0c43f81e303e6 0x10ec22084570e36 0x1dc42ba83470f96 0x16223f1c7830fc6) (w 0x1f8c00686a3042a 0x162605487c300b6 0xcf41cd88dd127d 0xec421c843f0882))) (q (q (w 0x1f8c00685890c3a 0x2a43de87c30f3e 0x31b43a3458980b6 0x19c431482d303d6) (w 0xa9457f84410736 0x124430e47e38e86 0x6bc28244918fc6 0x141468e861c8a0b)) (q (w 0x1624248800d01ae 0x16c05487830f86 0x356a282c3cf0923 0x16260f58ac70c92) (w 0x78c24387e105a5 0x7840ee846d02c6 0x16243a384f719d6 0x1e7c1c183011496)))) (q (q (q (w 0x1ef43da872f0466 0x2dc06a87348b13 0x250c21b82f312da 0x1c6c15485890756) (w 0x1540268053022a 0x162602d87830f86 0x94c0b1839105a1 0x1e0c3cf824d04a2)) (q (w 0xaa45c987bd00b6 0x44429c871b08da 0x3405580a5015a 0x18742ba87cb0b12) (w 0x1e0c24885050ee2 0x343a054c05b0152 0x137c5c443918b3e 0x14160da8d0e8923))) (q (q (w 0x1a6a2c4cb490d45 0x1c2a2cfcc890aea 0x35ba30ec7850896 0x2b429c469b873a) (w 0xf2c42a40ad8156 0x1d1e51f80a88e6b 0x1aea2c7c58f0ec1 0x139459047e1867a)) (q (w 0x46c5dc47e3834e 0x46c21d480b8016 0x7ac4434827868a 0xeb44a7484f908a) (w 0x14ec152888a90b7 0x6f4043485f8b36 0x2e943e640878102 0x21fe19383ea90fb))))) (q (q (q (q (w 0x2c8207bc0b501ed 0xb643a648a7836a 0x9c01183f09153 0x23361328b869157) (w 0x19d246ac3851b01 0xd74182867586c6 0x237e05e8d2291bb 0x502475c30b1099)) (q (w 0x136c61d48ed9122 0x240606c890e91f3 0x258a167c1eb059d 0x21243bf490b829a) (w 0x243e1c28a369093 0xb440f182a517c9 0xf1e1e387349233 0x1cd63dc816d0eb1))) (q (q (w 0xe6a46ec4ef11b9 0x22440a248c7918e 0x11841c385fe9123 0x224248dc77f0da6) (w 0x246416a4927817a 0x1f44319868a9233 0x5b4493463382ba 0x1f4626d8c228d17)) (q (w 0x2cca496c7e71a5d 0xb1c485493b857e 0x3401181e0858f 0x33a2485c215048e) (w 0xb466a49478046 0x253e0b6812a929b 0x255e26f83050a25 0xf8a4aec89507c5)))) (q (q (q (w 0x2f743ab49638602 0x34643cc49758f32 0x58c481497d8ea2 0x26660f9886c931b) (w 0x268e20184070c6d 0x62a438c87108d1 0xb4412981e30c16 0xd024d2c2d31a5e)) (q (w 0xc0c1bb837906fe 0x19042f481750002 0x8a443a85b10b52 0x21b447f85d9030e) (w 0x7ac05f89651206 0x17a60d181d882eb 0x15c24d5c4f903f2 0x54c03f49c98672))) (q (q (w 0x27761c780749397 0x6ac08d8b8f03ad 0x27ee4738be293d7 0x12c2502c45f07dd) (w 0x117c43b4a07975a 0x283e2798b6890ef 0x247204dc09b0289 0x642046c3c1011a)) (q (w 0x50c04880430022 0x8a40a2807300ea 0x5c0c3891e8023 0x7440e78091008e) (w 0x20c42dc81450286 0x13c44e041918452 0x5c02385ae8453 0x50c0e881cf0122)))))) (q (q (q (q (q (w 0x5e3f2880d028a 0x8a21e0c4e916ed 0x2e4a48ec643037e 0xb4a33bc0090cee) (w 0x64631482d50322 0x11ba18cc31903a1 0x202237c6290b72 0x39e07380b30816)) (q (w 0x323a1b2c3651641 0xe0c438491f8016 0x1ff430f869690e3 0x1f0234bc5d70fca) (w 0x21c442249c1947e 0x229e453859a90e3 0x10dc1d282f909c2 0x57a50bc8b108be))) (q (q (w 0xcf45908197152a 0xa3c2bc4a1b89a6 0x20c400b81cf0286 0x141c34e86930b72) (w 0xdd4396878f1436 0x1a4e1c18a408a0f 0xb4c50582a50525 0x19c43358629121a)) (q (w 0xa4e1c181eb08d2 0x151e2a386070425 0x181e2eb88791a4d 0x267234ec1ed039d) (w 0x1f9430f86671196 0x1bf44b280bf05fa 0x1ecc3a28015005e 0x232e3d4872d0f1e)))) (q (q (q (w 0x286e4f88da10e31 0x1bf463180bf1036 0x286a510c1ad0f52 0x286e2bd8127035a) (w 0x25540068cc90aa9 0x9dc2b7883d1212 0x1e741fa83fb0f8e 0x11cc066455588be)) (q (w 0x20f44848b9b001a 0x26ec3c04a298b42 0x1c64514825304e6 0x206c31480b71b42) (w 0x28842aa8a1b0ce2 0x49c22f81ad0f3a 0x9dc5f745558af6 0x1e040f1886c9437))) (q (q (w 0xa7c55c860b054a 0x2dc066811b08e6 0x20f44848a29001a 0x24260d685a11436) (w 0x267422484450c69 0x1bf405f881b05fa 0x17943ce87191212 0x1e3c3d9845f114a)) (q (w 0x6b414185550f92 0x109e2138dd08aab 0x11ca2aac5550f51 0x138c0ec87cf02f2) (w 0x155409385a10346 0xc140dd836a8bcb 0x17941b5c5a109c6 0x33422aac555024e))))) (q (q (q (q (w 0x2f340f045e5842a 0x13dc0d5824703b2 0x242645a83e0914b 0xc3250dc02f0ef1) (w 0x5f450c410f821e 0x25740a3430d8b42 0xfa600a83e89433 0x283a510c0210105)) (q (w 0x2e8c2394a0f8346 0x22a60fa88a89453 0x191a518cc610ad5 0x10dc5bf833d0202) (w 0xf8c54c83789473 0x175c2ec889310ea 0x1aea51dca090196 0x290619e8a3d8202))) (q (q (w 0x297a524c43716fe 0x19cc3884a4f89b6 0x2faa52bc7790ece 0x2a7252cc4f303f6) (w 0xc9c2494a5d83d6 0x2fc1ef4327943a 0x168425a449387fe 0x1a960d186a4943b)) (q (w 0x26c252fc5a11bcd 0x18a441882d10ff6 0x16840d18e008ff7 0x29b626988d09363) (w 0x1436286848b03b1 0x268439d803f0f29 0x29c608b801b0032 0x29de3cd82070111)))) (q (q (q (w 0x11a2543c1170031 0x199c2b282d509fe 0x175c3f287fd0c3e 0x29c46a8801889ff) (w 0x2a4612985dc9513 0x4cc05887430019 0x29c400c82bd00c2 0x18409947438292)) (q (w 0x29c400c82bd0267 0x348c3cd4a958292 0x18409c80e70882 0xaf43ca80b7152a) (w 0x39e0a48a710032 0x3f43cd8a910eed 0x11043ed840b0406 0x18409c808100fe))) (q (q (w 0x39c09981490166 0xaf43ca87430066 0x2a24538873b0032 0x524099407f8292) (w 0x29da040c019057a 0x1e6a073c37b0706 0x78c0f580890816 0x39c23386710322)) (q (w 0x1e5c01980670e76 0x32019c7870e4e 0x17dc3bb8033182e 0x2c403081390882) (w 0x1fc54380810166 0x640a48795057a 0x187c02c886c8067 0x3da02cc1450fca))))))))) (q (q (q (q (q (q (q (q (w 0x2f9203fc2f5065e 0x2060cf82b703ee 0x15c2058c0150835 0x382c52c40b384f6) (w 0x4ce23889b081cf 0x313209cc1c31589 0x14fc5758a5f0a96 0x11c457e84f5034e)) (q (w 0x22fc5888070865f 0xcbc00c47438a92 0x297e0df88d6865f 0x2d9467f819f14fe) (w 0x6409c832f09f2 0x7ac3f988448273 0xc8e2388322865f 0x2c6c3f9c0150de5))) (q (q (w 0xc8c23886b90416 0x6409c875115fa 0xc8c13287f28647 0x2bf409c879f0ea2) (w 0x6b461388d68273 0x4e600c81390647 0x1fce0ee8d9903b1 0x6ec182843316c9)) (q (w 0x6b43f980190b42 0x29c609c85a10032 0x25f40a181051aed 0x29de3a887870e4e) (w 0x22dc019870f0b52 0x96c12a85fd0de6 0x7ac42781d104ba 0x11f439387970eee)))) (q (q (q (w 0x96e39d875102da 0x30dc3d0844b11bd 0x1bcc689897d03c6 0x1e540a6814f0e1e) (w 0x11f400c825b198e 0xc212dc73b0ea2 0x27742ff8195064a 0x7442fe85c5071e)) (q (w 0x29dc2de879503da 0x5b40e885fd116e 0x7b44be80bd018e 0x11f439d825b0daa) (w 0x35f400841958ea2 0x27a43bb884f11b2 0x25f468981950e1e 0x1e1c39387970032))) (q (q (w 0x17f445b85c508fa 0x96c36a81ed03a2 0x4639d875102da 0x443cc81390635) (w 0x65403e87a0832b 0x443cc80190272 0x344c12e88fe80fb 0x8820cac7510de6)) (q (w 0x2bf43cc425b815e 0x540ca40118022 0x1f43bb81eb0022 0xe3c23340118e76) (w 0x26440c489dc80fb 0x2f46bb85bd0f2a 0x34f434e884f008e 0x1d443c387270286))))) (q (q (q (q (w 0x187c40687e503d6 0x189c43786250b86 0x1cec0088253108a 0x190471441898daa) (w 0x73c06380471982 0x1e1c39388ff0286 0x236c40687e503d6 0x21bc312890d0c3e)) (q (w 0x1c3c3ca88450c4e 0x1cec00882530ea2 0x512023c1890066 0x187c3f280471a26) (w 0x94c39d8047908a 0x53c01e40c78022 0x7b46be85fe8313 0x6243cf86d5093a))) (q (q (w 0x344c448419584f2 0x1e640b68195039f 0x94c39d87510272 0x6406387770022) (w 0x31c3bb82bb15ce 0x306459240c78032 0x1d420cac1b3037e 0xe3c2ff41cf839e)) (q (w 0x53c3ca86d503da 0x17e42d9829a8637 0xc6c17181e303a2 0x2c9218dc73b093a) (w 0x1d4418d87990272 0x9e43cf801904a6 0xc6e00c81a70022 0x5b43cc813902c1)))) (q (q (q (w 0x1cec3a8831b0273 0x4e43a8431b818e 0x8f2063c0c70e76 0x31c0e741399a26) (w 0x31e00882530636 0x6209cc6130271 0x1dda063c0c7056e 0x4412980c7008e)) (q (w 0x13dc48c40118e76 0x28a44944047835a 0x126c6b840c78f9e 0x168c5388160839f) (w 0x64591801109ee 0x1a32008c01118da 0x20044dd418f831e 0xc6e2ac8777115a))) (q (q (w 0x200a192cc050031 0x144c28781e30936 0x640d383248b67 0x1af44da432582c2) (w 0x814683827f002a 0x6415d84e914b2 0x16f6008879b187a 0x10ae4af842b0a6d)) (q (w 0x1fe199815500fd 0x1b543ca8873126d 0x16cc220837b0816 0x1e7c45684ef0b36) (w 0x306429d854d0e76 0xafc274849f14b2 0xc94008879b0ea2 0x16f62de87770032)))))) (q (q (q (q (q (w 0x84c0ae86390c09 0x8e411e84830126 0x2b5c509460582da 0x1a362548471136e) (w 0x120c23681b50c19 0x126c346879902da 0x1e844dd861f0fbe 0x1a3615e870f0eee)) (q (w 0x97437980150b45 0xc943a887770d1a 0x64008879b0b7a 0x150c302468d8392) (w 0x1ff443c89690ac2 0x6415b868c8a87 0xfd44f887948d1b 0x16f43d088ad0ade))) (q (q (w 0x1e6c0fd87f29003 0x1a340c581ad0022 0x4cc63a48038032 0x1a340c583251006) (w 0x4ce008879b09de 0xadc15e831b0e1d 0x4400c88e90f3e 0x14ec24d85bd0f42)) (q (w 0xbd4259468d8266 0x11f409985bd0aae 0xd6c1d044b38d1a 0x152c17c81bb1222) (w 0x443cd84b3095a 0x1e6c2778133064a 0xa0c2a141338022 0x74c57488368967)))) (q (q (q (w 0x5b425985f90bae 0x1cec00a86bd0f32 0xc9428c875114b2 0x443cd85bd0f42) (w 0x94c00c81330936 0x1e7c09982df04fe 0xcc49b86d48967 0xc6c359870f0c52)) (q (w 0x16f43d087510ac2 0x1832019c7770936 0x188c2a1879908e2 0x201c2b0431b8a32) (w 0x344c43582d10afe 0x1e7c24d85bd0f42 0xc6a2a1c8ad0eee 0xcc2bf82d1034e))) (q (q (w 0xc9414187510a86 0x443cd85bd0f42 0x1ddc3cf849b0032 0x13cc5f54033915a) (w 0x1e6c25980330316 0xc6e09980190022 0x180c3148b5d05a9 0x24c30282130d0a)) (q (w 0x24e0b6823d0472 0x183430f846d17fd 0x12ce15882d1034e 0x120c16a823702b9) (w 0x183c44488230c3e 0x1c9c3cb84b30126 0x3312049c16d0506 0x1c3c33a84b38686))))) (q (q (q (q (w 0x15bc4008b11002a 0x443cd84ef0032 0x11b4241868310de 0xb2c0b681c90a7e) (w 0x24c129825d0de6 0x1e8424d831b11d2 0x1e6c19285190b7a 0x24e00c87510022)) (q (w 0x137c1d08367038d 0x13bc2a582f9034e 0x94c13c8138838f 0x1ddc24182df0d0a) (w 0x71c29f809308da 0x4cc24d8019064a 0x1d440b6879b095a 0x24e008831b11d2))) (q (q (w 0x1e6c0498a590315 0x24e09980190022 0x5b423687ed0905 0x7ec39d81b30c1a) (w 0x78c24d875111d2 0x4ce008879b0126 0x443cd82050065 0x62a019c1330126)) (q (w 0x1e6c049803303f6 0x7ec3cd40338022 0x11c468540938022 0x8143cd41338f32) (w 0x4cc3cd41398022 0x24c01983250022 0x4042db81428267 0x78c0b681b30542)))) (q (q (q (w 0x71c15288d8838f 0x640b6877703c6 0x1cec3a881330272 0x28343ca40198126) (w 0x8e43cf82530ae2 0x17f443c886f10a6 0x23640e885850bf2 0x4cc0b680190416)) (q (w 0x24c39d81390eee 0x16f43d0875103c6 0x13bc54d40198066 0x6401980110f36) (w 0xfdc1fc86368023 0x1d7449c87568033 0xee428e80948067 0x199a049c65307ba))) (q (q (w 0x10e2099c4690262 0x355a09cc437187e 0x71e0bb858916ea 0x16240e381ab15e9) (w 0x37e20e3c2bf02ee 0x40414a824d04a6 0xadc3bf81c70f8a 0x193a165c2bd0e2e)) (q (w 0x71c0da82cb1312 0x71c0bb8588838f 0x93c0e3c177079e 0xc6e0dd81d88597) (w 0x1684040432589ee 0x71c511805b06cf 0x1f9442081428743 0xc6c0f182d50c3e))))))) (q (q (q (q (q (q (w 0xb2c0e3825303b2 0x13dc0d683a10efe 0xb2e3f482d0838f 0x90c0cf83250535) (w 0x91612581c7048a 0xa8c12281771aad 0x1dfa122c1c70bca 0x7640f181f710da)) (q (w 0xa94122824709ee 0x242a122c1c7016e 0xc9612381e1009a 0x91414d829f09ee) (w 0x1d820e3c1ad038e 0x732122c77104be 0xadc6a141cd83d6 0x168465b81f7033e))) (q (q (w 0xee62da8a0a8743 0x189c437839b0f51 0x24921fcc4411a5e 0xd0229fc15f0512) (w 0x18222a1c63d0082 0xa1c496456183d6 0x16d60f5853f0286 0x237a2dbc35b15b5)) (q (w 0xee469745bd8882 0x179601b80fa8773 0x19c22fcc2f311d5 0x18160f5839b0322) (w 0x974306c0bd11fd 0x19d619e8a6c8ca7 0x1cb40c8864b0a0d 0x2c6a283c7b30f1e)))) (q (q (q (w 0x1dc07c468d84ba 0x65c0af407781f6 0xb7414d810101f3 0xa9449681428dab) (w 0x7ac16e86d50202 0x1b5629d881085bb 0x1ab628f85250d59 0x1cee0b687ed0b15)) (q (w 0x1d460f488871225 0x1e5e065895d1411 0xe041be862d0901 0x18b643a882306ee) (w 0x78c0f480890dc5 0x62c01f86548fd3 0x182c0dd8c728cab 0x37a305c04d0046))) (q (q (w 0x33ec25882f5066a 0x1fb612180df842e 0x1fb4400c1fb17e9 0x6ac12382430c16) (w 0x123c0d989468357 0x182e12185a10b92 0x1abe3d286af0f29 0x33ec3f6c4731815)) (q (w 0x91c10b8335182a 0x172412185a10056 0x339c25587ec9007 0x85c401856f0ae2) (w 0x1fb617a82430b42 0x1bf43ce8c6308b5 0xfd426a48038f76 0x1eb44ec86af05f2))))) (q (q (q (q (w 0x1ee422d879a906f 0x153c1fa82930df6 0x276445882f909aa 0x1e8464486928527) (w 0xbc14987c503de 0x1e4a149c5a1106e 0xa4a2a7c7ad03de 0x62c2b9854f149e)) (q (w 0x3443f6860b1006 0x85c2e480d908e6 0x200e45886648527 0x1edc39881750e01) (w 0x5d42b988ca82eb 0xbc119864f02c2 0x129c0c588031a6e 0x1fb4149847d182a))) (q (q (w 0x34412382170c16 0xbe2e4802b01b2 0x90c2d184f501bd 0x37e0178a3f005e) (w 0x16520b0c3fd0d8d 0x10e421d89550972 0xa7c262843e82eb 0x338403885910766)) (q (w 0x16340c0417582ea 0xcb42cc407180e2 0xa5414c80710b36 0x85c2d180df02ea) (w 0x3640688243042a 0xd92017c5c9005e 0x13c45e1407186b6 0x103458880dc81bf)))) (q (q (q (w 0x83e10787a682eb 0xbc08d8bd10355 0x6ac0dd89ea8357 0xbc003811b0b12) (w 0x117c06e41ab8316 0xf9c5224247802a 0xcb6460802e8527 0xd963bf84d705a5)) (q (w 0x12e63e281eb0f09 0xd741f482931015 0x15b40ba83cb066a 0xa4e0038bb30ade) (w 0x5d42b78bd11971 0x1c12388270872 0x72419682950526 0x854121802f0356))) (q (q (w 0x239c1bc402f842e 0x2f4c3bc4175828a 0x377464b87a68357 0x91e08089e48487) (w 0x69408d8dcd1c25 0xe8410b8686834b 0x85c13a8bee8527 0xa4c1d080150b82)) (q (w 0xcb60d687ce8527 0xa4e14982b71661 0x1b521aec5a115d9 0xd7462e8c6704a6) (w 0x166c2208c6704e6 0x108c29943a18b2e 0x138c16283a087d3 0x1e7c1cf871e8743)))))) (q (q (q (q (q (w 0x1dc423286711062 0xe8422086ff0526 0x138c2cd835d18ba 0xe866338273058a) (w 0x10c41cf881913e1 0x135e22f879f0dfe 0x7f426b814f10ad 0x112c08388d50dc2)) (q (w 0x10c41c28a6489af 0x5340a586e10dfe 0x1e7c26b871b0fd6 0xa4c3b887cb08be) (w 0x324c47144d78742 0x1e8419e87c50f7e 0x1a4a2c4c5751222 0x1a843b685918602))) (q (q (w 0x24142c4876b0eca 0xe842d082df0386 0x162622f81f70526 0x1d94620830113dd) (w 0x11b435c45958ed6 0xc042bb84870aaa 0x170623286670fbe 0x20c42e089650df1)) (q (w 0x17a22e0c4650ce2 0x9cc2e0460b8b42 0x182c0b185890482 0xe8426b81f707f6) (w 0x17061d0845f190e 0x9cc0ef81630b11 0x7dc2e086a10b2a 0x17a20efc29308be)))) (q (q (q (w 0x16840ef858982f2 0x7dc30541df83ee 0x284c21e459582f2 0x2164028833b09ca) (w 0x1a41cc803b123e 0x239c5f4403b8b42 0x1bea19dcb710e92 0x20541c1837116de)) (q (w 0xcf448882df04a6 0xec429b853b0676 0x194285800d0432 0x10c420e803b0bee) (w 0x124425784730882 0x68c0ec8177062a 0x165422f81f70b42 0xa4c1d084d703be))) (q (q (w 0xdc642c80688077 0xb9416f814f0386 0x5dc01d82730733 0x7dc2d081a303b2) (w 0x9cc41e83988077 0x5dc034439983ee 0x16840d180cd03b2 0xcea066c03b03ee)) (q (w 0xfec1cc84d1067a 0x77c285845f0076 0x17dc14983a109ae 0x68c0ec81790922) (w 0x1a1201dc1f70b42 0xc0469d41df9066 0x1e9c08381df11fa 0x1d9c3d587110f4a))))) (q (q (q (q (w 0x58c0bc84910076 0xa4c2d081a303b2 0x77406685f703ee 0xee0fb85a10346) (w 0x144c03d8b8b1221 0x1ee0e185a11566 0x3362858be317d1 0x11942338383041d)) (q (w 0x1a419e814f019a 0x1ec42c845f1222 0x1f9433385d910ea 0x70c24782e51076) (w 0x5e44a8827518ce 0x168456f81b503b2 0x1c7203dc03b03ee 0xdc2066c7731b46))) (q (q (w 0x51422f8c41029e 0x70c0fb82e50aea 0x20ec2d08951019a 0x9d456f848f18ce) (w 0xec03d81f70526 0x1ee6338b2a8077 0xa4c01d876704ea 0xa4c03d87668677)) (q (w 0xb14595407b8076 0x15941ae8c5486e3 0x34ea1aec5d70ffa 0x1eb21ccc767073e) (w 0xe643888575046a 0x1eac3b387ef06ba 0x94c13985890dea 0x7dc2d087a700f6)))) (q (q (q (w 0x1ee19d82930076 0x15d43d682c50279 0x7dc01d876700f6 0x21d4294403b8526) (w 0x51456f85d9060a 0x22040a88c970586 0x2fc3d382750b42 0x5437a845f0f2a)) (q (w 0xdc416f407b8076 0x1d9c13a807b0406 0x341c595407b8526 0x9d4149876700f6) (w 0x1ee01d818b007e 0x138c2cd84251581 0xe2c2ba87ad058a 0x117c3b38c5d0d5e))) (q (q (w 0x62c03d803f002a 0xdda09ec2930076 0x2edc5b54151870e 0x9ce0bc84f90622) (w 0xff4149c0c107c1 0xcee055800c8587 0x93a02dc13d00b5 0xac4c3435d805e)) (q (w 0x154c0064371805a 0x1e0c4b986ee8733 0x1f943fe861f05a2 0x2c442f243a18bae) (w 0xa5c5f6441d84ee 0x123e15f85988863 0x3ea257c45312a5 0xd7412544d19392)))))))) (q (q (q (q (q (q (w 0x135e44c869e86bb 0x2402285c3011475 0x272a294c2f9081a 0xe9417c88eb006a) (w 0x50a2a9c8ab13f2 0x3720f9c1f3137a 0x35141cc40dd8756 0x3761d880dc8733)) (q (w 0x23622c4c0bf13e9 0x522cac18b12c2 0xb0457d45c199e6 0x179622f88628583) (w 0x2fea2f4c45f1095 0x117c42d45f789ea 0x1a1e00488768c9f 0x255a357c4ef18f5))) (q (q (w 0x309c19646d589de 0xf1e17a83c68e93 0xc920c7c477031d 0x6ec0ca42998532) (w 0xc96278850c832b 0x28e20f9c38703e5 0x13dc0ee450d9162 0x15643a34765835a)) (q (w 0x19de06b86768ab3 0x108220ec0d10839 0xc043cb47eb882a 0xf0c04785468fdb) (w 0x24bc071823b044e 0x17341ff80c104ca 0x2264354865d0c26 0xaec215829c811f)))) (q (q (q (w 0xf0e1fd8810844f 0x2d2215c3ff0b11 0x27ec0a2412d825a 0x16260f1898c8a8f) (w 0x20423f7c0cb12c5 0x313c02d480384ca 0x17ac63382229017 0x2b7a2f5c05b04ea)) (q (w 0x2bf2413c05b058a 0x1ee02d85eb00f6 0x210c0df818114d5 0x1ec15d81b31572) (w 0x2dec699407b904e 0x62c01f87ad00b6 0x1ec32a418180f6 0x78c405851a8bd7))) (q (q (w 0x17ac12680b71206 0xfc3d6818102c6 0x1ec02d82750316 0xfc01d8c6c807f) (w 0x120201dc13d147e 0x278a01fc7df0b3e 0x33bc0ee405b87fa 0x1bb4137877080f7)) (q (w 0x6060d187f2827b 0x9d61d7821b0a71 0xebe004800b00d1 0x1f0a122c2450e95) (w 0x146e3ac877f04be 0x1dfa2f5c26f1025 0x1df43c186ef0c42 0xf342ab46558ef2))))) (q (q (q (q (w 0xdd45f18c969017 0x1ffe0fc87fe9027 0x23dc38482b30ee5 0x209e12f888c8567) (w 0x19fe1bb867f11f9 0x1d6a419c0cb0ead 0x320241bc74b0aee 0xe0c525483b8cce)) (q (w 0x138422988a69083 0x114c58a484b8686 0x32c33048538686 0x21661fa838b10af) (w 0x10342088343142d 0x1abc0d180b090b7 0x28fc4c786cd05ee 0x62a17bc12710b6))) (q (q (w 0x1dbc2aa86cd8ac2 0x128a431c03b0f02 0xe0c4318afd0266 0x1f0442c875b0716) (w 0x49c42d82f71b3e 0x2b1c25142f787ea 0x199c46d838315fa 0x212e425812690b3)) (q (w 0x367c1fa88591901 0x263c3b6884b081a 0x15dc093884b0716 0x8d4093485985ee) (w 0x1db4620866090b7 0xfd4093898f1622 0xe2c22f82f70aee 0x21642d0885310b2)))) (q (q (q (w 0x270c1de42f7824e 0x11a41bd83850d82 0x259433087e50cce 0x5427583fd017e) (w 0xe2c22f8d9f024e 0x1c64163878090a7 0xa2408386291a62 0x3204163c9f70ce2)) (q (w 0x15dc4e187c10706 0x18544e785f490b3 0xb1c23448638716 0x20dc431885906f6) (w 0xe2c09385770aaa 0x117c6cf80bf10a6 0x2166516838a858f 0xe143b689c30d81))) (q (q (w 0x21641bd86c18706 0x367c09380bf058e 0x49a163c38b08be 0x31a360c38b0d82) (w 0x218e13b80c789c6 0x1b0642c837b0d81 0xe0c30a89c30f81 0x17b40c381728c2b)) (q (w 0x184c2d6866f047e 0xa3408483010606 0x27dc4e386710216 0x1cb43c780cb08d2) (w 0xdec30a41098aee 0x32c36085770212 0xb1c2758863106e 0x367c42582f7024e)))))) (q (q (q (q (q (w 0x214c0e4838b08be 0xbdc06381268213 0x2f8c3b640c79096 0x23b20b9ca630c96) (w 0x58c4dc8173051a 0x15a40ec895b067a 0x94c4d4836b162a 0x218c41b80cb018e)) (q (w 0x212c08483fd09d6 0xe2c22f8d9f0b42 0x68c09382f710a6 0x138c59040c790a6) (w 0x109409388530346 0x14941ef40c7818e 0x49c27189288213 0xff427541879096))) (q (q (w 0x199c41b846304ee 0x24fc47188db02da 0xcf421483eb1b3e 0x26a42b78b210882) (w 0x138c06382f710c2 0x246a163c383024e 0xb140e085530b2a 0x166c00682a50376)) (q (w 0x446308429075a 0x88c41b816d11c6 0x216c590833d068e 0x128c1c5849b077a) (w 0x49c606818b09c6 0x237c41b422388e6 0x2a3c300830389d6 0x118e0d483bd140e)))) (q (q (q (w 0x118c6cf8a2b158d 0x88c0da859b0882 0xe0c0c582c70ad2 0x11cc2518c0d09c6) (w 0xe2c0c384ab0656 0x212c17b81270936 0x289a0c3c3bd018e 0x17743b042238182)) (q (w 0x1e0447d83f8858f 0xcac2bb82c68657 0xb1e1c5844110b6 0xb1c01d8b170605) (w 0xef417b857104a6 0x62c1c58441030e 0x138c0da859b0346 0x31c57e4303824e))) (q (q (w 0x216c16381388657 0x30340c583bd018e 0xc5400483b308e6 0x138c49482f50656) (w 0x88a1d9c84b024e 0x13ac220838b0706 0xecc1628b170b36 0x61c1de82f71b3e)) (q (w 0xbec41b812709c6 0x8f45ea860e8447 0x341d683ef016e 0xbdc17d82230616) (w 0xcf44258929018e 0x138c1818b21068e 0x11cc606818b02da 0xcac2518837024e))))) (q (q (q (q (w 0xb1406980b28447 0x10a41d6859b001a 0xe2a1d9c3f107d6 0x1e021fcc33d127e) (w 0x148c2758279108a 0x8f411c858b0182 0x1914314861312d2 0xecc6cf83f90c96)) (q (w 0x30340c5816d0446 0x20dc19584730946 0x61c1de80c705ee 0x138c1818b21068e) (w 0xb3a111c253024e 0x49c163859b054a 0x240400642c78b1e 0x128c1fc8d9f0bca))) (q (q (w 0xb1c30f88db15fa 0x88c01d8c6d0316 0x24a41de80c705ee 0xc0c59083471096) (w 0x15c4129812709c6 0xb52063c18705ee 0x119c33886291aca 0xe2c0dd859b0882)) (q (w 0x2f14559837b03c6 0x136c2c78929095a 0x212c0638c3d09de 0x1d7a063c12705ee) (w 0x15d43c2418796aa 0x13bc17a8df28447 0x152c46e82f8858f 0xec00842cf818e)))) (q (q (q (w 0x185c063401b8036 0x1d9c1cf871085ef 0x189c3f2886f08ca 0x104400d83f50c3e) (w 0x2bf42c8877c8607 0xc0c1688a570efe 0x104400d83f504a6 0x1bbc57286f48607)) (q (w 0x106416482c50606 0x22c451f844107ea 0xc0e17b8253054a 0x1bd463685dd0315) (w 0x18ca195c6fb0dde 0x2974240850306fe 0x31b40c5830103d6 0x21bc4ce87a70f4a))) (w 0x189431387df121a 0x15ec28c82d10c3e 0xdfe06388e50936 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696149510),(8,14362787926),(10,14966702233),(11,15238852613418789494818),(12,123314123386405015691821122),(13,14362820694),(14,14026924169),(23,1121499123834839191),(25,931005871429744064899861381174),(29,1581239),(30,106115422748817),(31,1022614643262699829323285413975),(34,139104395854000),(35,1441254696840339512),(43,133605092581515),(44,1000285777286424603647468126230),(45,3579060207452665987097),(46,9297861653862831333457),(53,76473745668169972097417368),(54,139103389196475),(56,133054934393002),(59,65288783350142316842197135),(60,828762947153240211),(61,1071980967873560718),(62,1585329197751697425),(63,517519692027976959992907579536),(64,130854837248175),(66,126456320385126),(67,936836693155233928),(70,16617236399593237087901235419493253126),(71,849264348114804446113095409689),(73,15054083459546891345990),(74,103375628089503363965288518),(77,26391433527318),(78,65289816507427531120648328),(84,74962256289212361784475745),(86,133605830647955),(88,8228225255655572308142),(89,9187523502581048852632),(93,138550948593688),(97,193528878342224),(99,16712089786),(102,1288168044376588412),(110,1094490718129545350),(111,1121528813870399654),(115,1121528813870080175),(117,828762948696744074),(118,8486186877131357364311),(119,1071959527396614286),(120,138552827338838),(121,73450729886136376067539078),(122,12987588791864161697846),(123,534854175943384603354314457224),(124,94011465785370),(127,66800826302568819349110920),(129,9298163430225458724976),(132,12618090908758831423510),(134,163425615864559321056148537350),(135,1094478076094685318),(137,96723363809133160428929071),(147,16913416378),(148,544992186270933072),(149,2029367053930761338902),(150,954851642091675794),(151,102816284008587),(152,227056064061520),(153,463924093839401040),(154,138550948528144),(155,15168037003),(156,8191345276106266869906),(157,1062946280492335165),(158,9150422813657874776121),(159,396364600662245398),(168,183626025713681),(174,23757471843),(175,26391433527322),(176,5608458770086332391440),(181,138554572750960),(184,1134986279256858705),(185,8855274878242556166166),(186,4966629398),(192,1071983167366627503),(195,138550948839478),(196,106115422691473),(197,1425454),(199,33853797224871843798065186),(200,130869909619371662828232738),(202,1139547607473242289),(204,130857723052207),(205,139104395952245),(206,163831125205002),(208,8965941876972687024262),(210,14966808715),(213,864776898751496253),(215,842273747377537171),(219,544997684231807063),(226,16980074635),(227,1080966727188471920),(229,544999332492279834),(230,11142342363015744405542),(231,1657452763560812561),(239,2940954),(247,9298122867041077305433),(249,508966135883055121),(250,1116992773347090489),(262,1099011914909302966),(263,1080981568514555993),(265,11289920815357093109778),(271,1139547611231649980),(273,138551350526011),(275,9335151513209727836338),(276,1121528813870252208),(277,13208337187767973240879),(278,106115422945456),(280,113643491624268673533354039),(282,2072733),(283,107295856132375647535620130),(289,16107307089),(290,9150449853955188408377),(291,102815746203675),(292,102816619552915),(301,133055068422323),(312,8928926761944420720733),(313,1040455773099319471),(314,1094498968694907027),(322,9150404801458388541468),(328,7896044216647773003834),(329,12617969311017995788313),(332,71937986173611153112129687),(339,4464621029226292314160),(341,1139532765609566362),(342,7084252354570109820987),(345,1135009371148263485),(346,1540287703315832914),(352,139100771729565),(353,12618009843414642122777),(355,136905372541073),(357,292766964886224918),(358,105565599457344),(359,9187582063122046320826),(363,7895909108658951888924),(364,1116998270905163831),(365,1292595222442278960),(366,842270994436988975),(375,436899746758737942),(376,139104463233217),(379,139104932561082),(382,53332153016342),(385,76473745569094630532137145),(386,15973564593),(387,12027736550504451858438),(388,8523395679932774949014),(390,8523413698177427456135),(392,8781690634858845749382),(393,8486502191235264069775),(396,11142657661719575658543),(397,1071960626908446886),(401,133606166454447),(402,72846377854976078946623658),(403,8781695141208057888977),(405,72543740396021175036608536),(406,129757540212911),(407,508942495779250218),(413,98416693690502),(416,181424519471114),(424,134702188167317),(425,97309933486102),(428,233653133828176),(430,1121499123901980838),(431,130857051988138),(434,96723363809152957745594416),(435,122608500039855),(437,16980369585),(440,1094484123408851079),(441,3247018815225808371782),(447,23112771409781411508886407196524100790568595423257),(452,35738154827802),(454,67102836166825372690341910),(456,1139547061408899298),(460,8965964399369407094918),(461,193521630584924),(463,1288077326143430681),(464,710652543034858720026270597176),(465,93698687838172068329078806),(471,9866182799),(476,4169450602748791193647),(479,62128917250074),(480,1139543212849496253),(481,4464634536726975143992),(482,133605831155925),(483,1035949974918717653),(487,12550627462),(498,8966153550553824026798),(500,1099011914909606109),(517,132505379938449),(518,136903762043084),(519,119311441690777),(526,75263159447916880306798727),(527,62476231120297846563851675032787419202),(528,133605160050823),(531,139103188000955),(533,66526292623385),(536,8781501462231469383835),(550,133055873171542),(552,105565599539264),(557,56630755123225),(560,1080969473349263407),(565,1121523314298642585),(567,15975704609032015052847),(572,139101174235281),(573,9298275991627162722397),(582,133606166577322),(583,139104597278907),(584,136355616964783),(585,1540297598853333017),(586,1080990361923018823),(588,8855274904080005603375),(591,139104597450940),(592,138553901662310),(594,2434166482744992868098160277864488),(599,1139547061408899277),(601,999920077314154653),(602,9150666055327894225062),(603,139104395952285),(604,9298239982621621100591),(608,1094502268303753416),(612,131953878524016),(616,75263602169775199091867796),(618,9335174029561080512725),(619,15237537589268316872726),(620,500916249596007452038377671161135122415682),(627,9150422813660022513722),(638,16175087803),(639,86744892178375571109584952),(640,508966138500882520),(642,139104396001469),(643,40213650112156814018516253871794683951),(645,999920070468231223),(646,1139532765609918544),(653,9150666030035837517881),(656,93696068076206599713513494),(660,75263823593769874975285383),(663,1135043455740772441),(664,1585333595798208599),(671,292766414593712170),(672,1071967774539333786),(673,213864340357195),(674,1117024663345430617),(675,62128917135382),(679,1135033564297101436),(680,139104865894593),(682,1089993717652512882),(684,8486502173637977514081),(688,62126769528879),(700,224308694499386),(707,9335137990867450216649),(708,97317986623510),(709,13208332681419566800943),(711,133053793386560),(712,508963389251977303),(713,106115221397657),(719,1135033562417520711),(722,136351925076083),(723,4464580488031405129753),(724,1747451634491129890),(725,282280554242613596177530372114),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226665910306),(729,596759038729620380978912960568),(730,508942495980576794),(731,7564079388915934544008),(732,3547439),(733,1364693503376367672),(734,995357646565859353),(735,3318025),(736,8523400165938068603033),(737,3481873),(738,3514641),(739,3547409),(740,842273747645841542),(741,3449113),(742,3547417),(743,37783396411920546150154262),(744,3416349),(745,1288115265536188444),(749,14315123807345938333762),(751,1805998429646946338),(752,14499591248083033849922),(753,219910647988282),(754,118761685704851),(755,25942769225122153660684405521167855167062856146970),(756,133605428486346),(757,36574175471427284195876889),(759,9298276039463033053394),(760,3186987),(762,19193585689),(763,133606233923750),(764,999917328266371207),(765,3481903),(767,4169432579003291918374),(768,118209782145162),(769,3186995),(770,279804675603069025610187005986),(771,1292580925569687590),(772,35738087718959),(773,122607359090854),(774,292764765796040729),(776,544983388030206007),(777,3547447),(780,995407130697097386),(781,842269348726972551),(782,9298023790046486437952),(784,4464621029226963206169),(788,3547457),(789,138555109621880),(790,8620306363316788786553096195588162),(791,3187015),(792,14647165200672710262850),(794,14942313105852063088706),(795,15052993570294320398402),(796,3285347),(798,3187019),(801,1121528814205984976),(803,5369315354),(804,3514703),(806,3187027),(807,120960708993171),(808,1085497268072161425),(809,35737819283481),(810,74962256289195867029110840),(811,86322065784966),(813,106115422896285),(815,16980541633),(816,62128917250070),(817,1080982122230399088),(818,16980345019),(822,122060556353741),(823,1396163716999209010),(825,1441187618846343197),(826,102816082141259),(827,8486502191233452327059),(829,74961592138866218084008086),(830,2941281),(831,4464621029225822470182),(832,9150670557827942711496),(835,126458267099283),(837,463901551636111385),(838,35737819299865),(839,188030850195478),(840,133603213631642),(841,62128917250118),(842,1117025762857664601),(843,86749762600709384699387960),(844,12550815898),(845,122059347435603),(846,1360149213027319825),(847,12618099930801560543254),(848,1117010367815032890),(849,6936818045460759527558),(850,130853628944526),(851,4169450593402942357552),(853,14228742344),(854,4464630027627306311705),(855,16174915754),(856,12483190880),(858,102264246001680),(859,133605831188693),(860,1135043461848514738),(861,4966629402),(862,16175128798),(863,3514711),(865,102264782872600),(866,15090724729621026455581),(869,1504264404861640721),(870,95665095450683),(874,16174940362),(883,1589827299216908370),(884,106115489947808),(891,1094492919233200275),(897,968376736571383955),(898,1974487),(911,1139547059998621724),(922,8855473083357954695207),(925,3800470679780097130543),(927,1080966175620202523),(928,1818670),(929,76473745663670222505738424),(931,9150621010532305518689),(932,15168135343),(936,292764765259087889),(946,102816149790862),(969,9298194958721854963800),(971,47834259308599),(998,133605160050886),(999,129757540114602),(1000,139104395788476),(1001,1135024762164027481),(1002,1504264404458881094),(1003,196819561537603),(1004,196819561537571),(1005,14832836817),(1006,9150233644884560453681),(1007,3383655),(1008,13623672858),(1009,133054665932987),(1010,3383583),(1011,2629919),(1012,5111682251538762150512594428239919),(1013,1121529912307687559),(1014,56630687973431),(1015,1540287703248683063),(1016,1117019161626460249),(1017,8781686107067412504746),(1018,1117024659184681049),(1019,2941215),(1020,157784281120816),(1021,130873119857255742324539417),(1022,3449209),(1023,11745239179),(1024,132502896591014),(1025,36574286124867380446683161),(1026,1117012018828288152),(1027,3088406),(1028,133606233923782),(1029,138555110105305),(1030,3383599),(1031,29059375130),(1032,4464634536726975152184),(1033,183628106440778),(1034,4464634536726706651192),(1035,13872496542763753201752),(1036,2892063),(1037,2891798),(1038,8523395679932774531207),(1039,138554572169328),(1040,12953542810),(1041,3481959),(1042,3088695),(1043,4464404832802530803734),(1044,119311240405195),(1045,4169450606599229489222),(1046,138555109081203),(1047,8929066404872709161106),(1048,3547423),(1049,1035927976699158551),(1050,102816082608270),(1051,133053390700598),(1052,8855473062466562695215),(1053,226506979418200),(1054,828762948495417479),(1055,183626025934918),(1056,508960090045857817),(1057,1094478076094898346),(1058,1441214007528063023),(1059,157783073046566),(1060,8855301932278463569979),(1061,16242024634),(1062,8191322754810400415879),(1063,508942495779250214),(1064,1094477525801844870),(1066,8486502191785355919560),(1067,508960090113105975),(1069,16241868957),(1070,1085497268072161446),(1071,626471715292707876371197075512),(1072,16980541611),(1074,139104396050640),(1075,1139547611231568050),(1076,1139543212849643722),(1078,35738154827798),(1079,3514721),(1080,4169401058205087760431),(1082,3481935),(1084,3449143),(1085,157786428899408),(1086,8966158070098450612428),(1087,8191327264458147504329),(1089,1071959527396614283),(1090,139102986444960),(1092,3383607),(1093,4464634531777360658488),(1094,2398346976349900914710),(1095,1544765462205054998),(1096,30790016876566),(1097,3449175),(1098,2810143),(1099,1292581477405999126),(1100,3383639),(1101,8781690634857973473415),(1102,1292563883072307222),(1103,8486326530506415587462),(1104,1292563332980850710),(1105,963870386218524806),(1106,6899906540717217079435),(1108,1116998272919207993),(1109,999917878961627271),(1111,1040432131183337622),(1112,16980353224),(1113,1117010367546597430),(1114,2892119),(1116,1116998272918749241),(1117,8228094636420488282251),(1118,71938023085116998112632966),(1119,1139547611231617208),(1121,106115422945458),(1122,1139516821147631770),(1123,166583595704412),(1124,8194885791725961331987755015806998),(1126,4827785482278861670450123669446678),(1127,138555110080632),(1128,129755929600175),(1129,111063225196698),(1130,53332488175633),(1131,133606502359210),(1132,292766964349526054),(1133,3383631),(1135,508960090381279257),(1136,9298280537558256320614),(1138,1139547611231748312),(1142,252231818252861462),(1143,48384350666774),(1144,999914580024598730),(1145,1044962120432017583),(1146,1040432130981970062),(1148,139104395796656),(1151,35737886392342),(1152,8191327264457543311495),(1153,26391433494550),(1154,9150670558927857172656),(1155,1035930179346415643),(1156,1589819052812451862),(1158,3481969),(1159,53332488568849),(1160,15973564605),(1162,122056126128203),(1163,118211661627592),(1166,136905372786896),(1168,1693488165703065656),(1169,13872496542762679066649),(1170,292766964349526058),(1171,30790016876569),(1172,1139547610761756872),(1173,139104933011676),(1175,13872496542762075086873),(1176,13208332681418425950255),(1177,31435871654542306642878486),(1178,130857051480203),(1181,139104529899703),(1182,1508768004556062768),(1183,12322934004627232448586),(1184,139104597450972),(1185,1139532765609935048),(1186,999917328333758611),(1188,122060555894859),(1189,1139547611231699126),(1190,109413756493959),(1191,3800277004654618165270),(1196,1085497268072218825),(1197,139104396050608),(1199,1139544860908855483),(1202,19193847833),(1203,133605092835482),(1204,3449191),(1205,999917328870465671),(1206,8191349782456284315798),(1207,1071983720075436198),(1208,76171514204273961841959128),(1209,13872496542762007986201),(1210,8486466144289054720050),(1211,4612231005115496538168),(1212,9187577558973267247304),(1213,122059885076619),(1215,2250768520160596934678),(1216,136355885326525),(1217,7121163874714264961163),(1218,9150454358654328242328),(1219,1094477526070509718),(1220,1094477526070542490),(1221,106115422830746),(1223,139104395927756),(1225,508966138500882524),(1226,1094496769738989718),(1227,139103120760986),(1228,508942496047480849),(1229,1094498969164882074),(1230,1585320401323089945),(1231,999917328870744214),(1232,106114617417881),(1233,123314123386405014953541657),(1234,11806956639300933394492),(1235,227053110976534),(1236,16980541660),(1237,127005338419345),(1238,1094477526137757831),(1239,122059885224090),(1240,124259780763823),(1241,1094498968359362743),(1243,134156727935186),(1244,30790016974870),(1245,1441220604597829661),(1247,1139543212379734217),(1248,133055806062704),(1249,139104395853969),(1250,2343063),(1251,3579064714900986707990),(1254,710650429112027053534472577049),(1255,157786428866640),(1256,53332220182554),(1257,53332219740177),(1258,157234122432534),(1259,436896997308579865),(1260,139104194674893),(1261,23689642006),(1263,139100771664026),(1264,4612122915974116999197),(1265,436897547735875654),(1266,102815746965565),(1267,252231819058167830),(1270,1094477526070411403),(1272,1585335794821431325),(1273,2809878),(1274,48384350765078),(1275,436897547735482390),(1276,999917878962176135),(1278,396364600662482970),(1279,193522167455817),(1280,15906619595),(1281,123616834470152191827386402),(1282,118761685926038),(1284,19193847863),(1285,13577312604388260847663),(1287,16174669966),(1288,157236001693722),(1290,13208413754460270772294),(1292,391858252255805462),(1293,1004408282301333551),(1294,9150666051479267958950),(1295,4464634531777360658457),(1296,62871485216815312027091079),(1298,9335174031210750664882),(1302,53332220182550),(1303,9298276039463033012434),(1304,75264635318068610969821394),(1305,4464634540575601393744),(1306,1585335794821365789),(1307,53332488618058),(1310,10402480198),(1311,1974494),(1312,13624369222),(1313,11806425149669825175577),(1314,999914579554689163),(1315,133606636576970),(1316,9335052421374682923078),(1317,436896997980028953),(1318,1139547611231625431),(1320,139104530301141),(1321,98416425255046),(1322,175934276116540),(1323,11806781000567619321912),(1324,132503769145519),(1325,8228090131172130234502),(1327,133606166372522),(1328,596759038729620380977033912376),(1331,62127373238289),(1332,1040432130444902538),(1333,1139540462862344379),(1335,8523395679382683443335),(1337,238048629981240),(1338,130857051963501),(1340,15973761226),(1341,121510599155912),(1342,14832697501),(1343,8781442908838840983698),(1344,1139547061341700272),(1345,103674724075314193145274424),(1346,463919145969467414),(1349,133605428494551),(1350,12212194982943049449538),(1351,118207768879242),(1353,133603213631627),(1359,1612345848116297815),(1360,98412129615927),(1361,999917328870269063),(1362,1121529913046376658),(1363,931039717331005828323848421448),(1366,8892402627248079315142),(1367,1085473625686147217),(1368,1085498367919333575),(1369,1085498367919333552),(1371,138554706690072),(1372,1139516821147566234),(1373,133606502359242),(1374,1094478076094660755),(1375,1094477525197996179),(1376,16309346506),(1379,183625354764368),(1380,1585333595798167632),(1381,1094496770006950035),(1382,1504264404861722711),(1385,1067477921022230682),(1387,16175087821),(1392,19193634875),(1396,2343067),(1398,1949911),(1399,1094492920508293259),(1401,2891802),(1402,102814740201606),(1404,8929061901822569136274),(1406,1892574),(1407,122060556165259),(1411,9335119975917305544858),(1413,8523395679932774801543),(1415,8892402614601480544361),(1416,136903761952921),(1417,1121502421899804825),(1420,9335174031760506552529),(1422,1139540462862344349),(1423,1139543761531543739),(1424,133056746307754),(1426,1089974476467519658),(1427,1504258906900848657),(1431,53332488683542),(1432,12617998514),(1433,133603280773303),(1434,133605830877331),(1436,1085497268139327633),(1438,157233853972505),(1442,1094478076094898330),(1443,116009685147786),(1448,102816284008602),(1451,4464548965583463874585),(1452,15089733922307694616582),(1453,1441220608355999797),(1455,122105197422654854925770786),(1457,106115422830749),(1458,103366643802266),(1459,133606166700245),(1461,130853629116558),(1462,122060556288147),(1463,48384350666777),(1464,62128917250122),(1465,1094498966815457414),(1468,226505905635416),(1470,8006855301971831169081),(1471,1139532765609918618),(1474,1657454962584191024),(1475,4827785482278861670450123736801302),(1476,1117025214578606255),(1477,114912589840528),(1478,1040449725516693654),(1480,8966135548799832473746),(1481,8486502191235264069766),(1483,133605831139506),(1484,8966135551548611543186),(1485,1040432681274695830),(1486,64684099083895969310842941),(1487,71939609680754869359984774),(1490,1040449725651321031),(1496,8191322754260644618390),(1498,1017935575335125146),(1501,1612380482799722566),(1503,1035927976296177703),(1504,9335146998065966678170),(1511,1071980968678867098),(1515,23018946630),(1516,463919145969926218),(1517,16912957536),(1518,47832514355250),(1519,134156727894231),(1521,183626025934922),(1523,183625354764362),(1524,12323506031599903498314),(1525,1071960077957988527),(1526,8781492448984833540251),(1527,139104865894587),(1529,824256600088977543),(1530,1085464278964977830),(1531,1094505566838505638),(1532,1035945574924869696),(1534,124259780747418),(1538,1139543759182545066),(1540,1139547061341700271),(1541,139104194674875),(1542,16980394159),(1543,1071959527396688014),(1544,73450730043779953600913542),(1545,193520556769297),(1546,127558852591782),(1548,1139547611231781052),(1549,67103352950441142543122578),(1550,8781690634856295686279),(1554,103366643810479),(1556,16175087791),(1557,1441218405574606903),(1559,1121502422637977753),(1563,1139516821147680944),(1564,1121528814205984944),(1568,963872585039691799),(1570,999920077649698973),(1571,133606166700233),(1572,13624295558),(1578,117657945710681),(1579,136349643120727),(1582,136353804386393),(1584,8597218688323234226386),(1585,1089954680358510679),(1588,102265051635847),(1590,1818799),(1591,9150449805020680085568),(1594,15503966383),(1596,9150454358654328373400),(1598,1080963972637270070),(1600,193521630584920),(1604,1135033558256771143),(1606,101167351849095),(1608,1044962119425318983),(1609,9298276032309361516649),(1612,9150675058121249792105),(1615,819740354534367366),(1616,132502963740838),(1617,995384038738034832),(1621,1139543211641413819),(1623,1139540462258323611),(1624,1139547061408899260),(1626,103366643826731),(1629,1089950282312196177),(1632,15089733908563463725062),(1633,123615100178949695544115210),(1634,999920077112828061),(1638,106394770402078996147478615),(1641,842274297670353043),(1643,118211594469526),(1647,102815746203699),(1649,1139544862049951931),(1653,124258371362986),(1658,122056126210131),(1659,27717673030),(1668,1139547611231748280),(1670,1139516821147631786),(1671,139104396001450),(1672,1139544861982597307),(1673,117659959230487),(1674,8486186851289478258711),(1676,463901001410535446),(1677,9150620988537844391975),(1678,133605092442262),(1679,133606300901577),(1680,133605092892873),(1681,62128917282838),(1683,1396163716999208998),(1685,1292580925502537766),(1687,1441214007528095791),(1695,122601989398551),(1699,1099011913835569335),(1700,1139543210836107409),(1701,122408351372412926619615298),(1703,123617277192009961460531234),(1708,123315045737123898500644930),(1711,11843372707403870634032),(1712,1094496770007195795),(1714,136904768684089),(1716,206716307021912),(1721,1396207697397170198),(1722,16175055023),(1723,14351864157160289263626),(1732,21542428701),(1735,9335137999663945719984),(1736,309521583406453126157295878199),(1737,1292568831210217497),(1739,292766964819116057),(1741,1139547611097522352),(1742,8744747586220979339412),(1744,12550750365),(1745,19193618461),(1747,1139547611231740086),(1753,29058850871),(1754,23690141751),(1756,4612077867332855586845),(1762,25841342136342),(1763,94011398602774),(1768,16980074650),(1777,1532061),(1778,391843957598208026),(1780,130855642677418),(1782,3837386676579334479910),(1784,824242854582960266),(1785,1121528814340046993),(1787,307043587818360484003345612858),(1791,3800421136335905357871),(1796,139104395952315),(1798,9150404794861318774800),(1807,4169450602750603173935),(1813,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de43be83fd0b21 0x1104195837f0efe 0x12ac12982a5147e 0x347c00d82f7058a) (w 0x31c18188e51162 0xe6c33e84808657 0x1df44a5846d17f2 0x126c220877f0ef2)) (q (w 0x18b21bfc0c711ca 0x1ec43c687b9092a 0x119423383f70706 0xe2c54f87a48717) (w 0x189431387df10de 0x14641bf82d10c3e 0x6c472849b0882 0x9dc063894b08da))) (q (q (w 0xa9451f8d1f0656 0xb1447284ab04a6 0xbdc06388b10606 0x342419a88be858b) (w 0xb1606388b1058a 0x52438085750521 0x119c4ce84650486 0x2fc1f042f78036)) (q (w 0x2674181c6671132 0x6c2cf844107fa 0x2ec06384ab1a3e 0xcae1628bdb058a) (w 0x171c0c880750da5 0x90c23084670ce2 0x341a384ce80eb 0x22406881bf0366)))) (q (q (q (w 0x1d40a4806101fa 0x2cd433c85bf0062 0x11d40ae816702de 0x1f64240848508da) (w 0x38418b85190fae 0x271407e40318076 0x1a0c418886f05ee 0x11745ed80310d0a)) (q (w 0x28fc2208c6d0316 0xcd424d82f505e6 0xcc42cf84a10672 0x12ac1628d1f0036) (w 0x16aa018c32b018e 0xa3c04b82250ed2 0x51c11f83e302b2 0x20c430986bf03a6))) (q (q (w 0x1a14341818d0b72 0x5b449984851bda 0x15d43b440758196 0x1d43a040978f6e) (w 0x6c2cf8031030e 0x126c2558d1f0942 0xc616280c70a32 0x11b423884810941)) (q (w 0x3861c1877e80eb 0x167c00d84110f99 0x59e06382fb1012 0x6a0b7c34715dd) (w 0x104423280bb0606 0x2f6c2b883f50832 0xb1401881670882 0x19c441880cc8063))))) (q (q (q (q (w 0x29f42ba816b0736 0x2f6c51f80310882 0x347400d40cd858a 0x50c50480b70202) (w 0x31c01d81871a46 0x2f6c1cd86711062 0x1d84302874085ef 0x1d8c391809705ee)) (q (w 0x3340b5809797b6 0x3361628a3f0882 0xf2c1e889b712f1 0x28fc063845d0752) (w 0x74a17bc2c514fa 0x62c0b682390516 0x1e1401d8c6d030e 0x18a42dc86130ce6))) (q (q (w 0x94c2ba839b0ce2 0xd0c1b48abb0942 0x1c745ed80cd05ee 0x5ac22080c714fa) (w 0x3361628575147e 0x18a41298ae105a1 0x8e61cd86711062 0x9e40c388df0175)) (q (w 0x5ac11c87850076 0x28fc2208bdb0aea 0xc616280cd0062 0xbec2cf87cd0035) (w 0x5ac2208096819b 0xc61628031147e 0x51406280c90219 0x12423386711062)))) (q (q (q (w 0x25e46a890f070a 0x31406480490219 0x236c0a1814506ea 0x119c33886671062) (w 0x1b44163876d0706 0xbd422e811f012e 0x1c8c3b18bdb05e6 0x1104018845f0036)) (q (w 0x436484899c812f 0x2c417c83690331 0x109422f85a10796 0x29e208fc031012e) (w 0x9dc126856f0a5a 0x2dc0658c41030e 0x31c22f801b0b42 0x1d433e839a8473))) (q (q (w 0xb3c24d876d14f2 0x1104063856f0ae2 0x2f6c04b84250b42 0x1fca04bc11f0062) (w 0x5413b81a3060a 0xa4408642c58b42 0xb12086c01b0176 0x110404b810d148e)) (q (w 0x2f6c063845f0b42 0xc4212811f0472 0x25c523859e812f 0x117c00d85a1084a) (w 0x306204bc0c70062 0x1db2086c4e31222 0x1684086411f8706 0x31c04b80310473)))))) (q (q (q (q (q (w 0x8e204bc031084a 0x8e60638031084a 0x5c41c182c70f89 0x15d405d841b1496) (w 0x26dc2cf8bdb012e 0x31c22f801b0846 0xa461e580310472 0x126c01fc03f16f1)) (q (w 0xfd414882c50ada 0x109422f801b0882 0x12841f4846d17b6 0xc421180c7136e) (w 0x7bc01f42918472 0x15bc2b582c50936 0x26dc23684a10522 0x117c00d844107d2))) (q (q (w 0x108c04b8575018e 0x8e40188bdb084a 0x29f42558808807f 0xf8438e82fb0b3e) (w 0x199c418889913aa 0x7bc05f84650ce2 0x117c00d84410176 0x2f6c04b8575018e)) (q (w 0xb3a04bc2390062 0xdda148c03f095a 0xe0c03a86830c92 0x126c148816b14f2) (w 0x291c2cf82c50ae2 0x109422f801b0b42 0x31c11c803117b6 0x16442504291812e)))) (q (q (q (w 0x159c16784c102d6 0x25c148841907ea 0x6c11c8bdb007e 0xc6063803108be) (w 0x199c44c859f07b9 0x17c08e403f88d2 0xfc1bd836f00c6 0x13940638ac117b6)) (q (w 0x10ec21b839d16da 0x6c1fa83430062 0x37a201fcb11082a 0xfc2d080b10346) (w 0xd0c20b8419082a 0x1d456b403f9622 0x2dba02fc49b0962 0x2d9c2cf80bb07ea))) (q (q (w 0x31c01f83d70836 0x25e22d84a080c7 0xfc05d83f508b5 0x31c0318c470942) (w 0x17a41a1840c807f 0xc4063803f0036 0x18e26185a2807f 0x3f2058c16d0e81)) (q (w 0x2ea01bc037025a 0xcf41bc405b80b6 0x2f6c19e805a81fb 0x34413b803680b7) (w 0xb1c0b54037883a 0x4b61c28383026a 0x2a2c00d8bdb00b6 0x16e0638031007e))))) (q (q (q (q (w 0x6c2cf84ab02cd 0x31c018803f1516 0x3401b805b02cf 0x18c5528b9105f2) (w 0xd1c1a180c7007e 0x2f6a031c0310872 0x2a2c00d80bb13ae 0x2b423880cd0202)) (q (w 0xfc018843900c6 0x9dc2684239818e 0x27c052803f0472 0x2ac29b854b05f2) (w 0x31c018843900c6 0x2c4243409f8686 0x11b407e864512d2 0x2b423880cd0942))) (q (q (w 0x10e4031809f030e 0x18e0638031007e 0x191444980bf07c5 0xfc545801b01fa) (w 0xbe40b3839d0062 0xd0c06380630752 0x126c5dd409f8176 0x11ac2b8824f0942)) (q (w 0x61a058c03f04ee 0xf8c05b80b10196 0x3f4322889312d2 0xea417c8167013e) (w 0x2a2c00d8063073a 0xd0c0638031007e 0x6c065817480c7 0x59c19e80311516)))) (q (q (q (w 0x16a04fc03f018e 0x15c404f818704ee 0x1f3a02dc167007e 0x2ec03a80150346) (w 0x191452584d312d2 0x5ac3ea83831056 0x59c02d849b095a 0xc401f8a8b0036)) (q (w 0x18c5ed833d018e 0x2fc1fe83e080b7 0x9dc34180bb0d7e 0x33424d821d0902) (w 0x15bc2b580a10942 0xf5423684710a6e 0x16c17c8aa50a96 0xd0c031842f17b6))) (q (q (w 0xc401f8a8b0036 0x17c17c405b818e 0x10f441184a70752 0xe0c080865902d6) (w 0x2fc52589d707c2 0x2a2c00d83fd00b6 0x2f6c0638031007e 0x21040b5405f8176)) (q (w 0x6c5ed805f095a 0x31c018803f1516 0x15d438e405f8176 0x4b452540638e12) (w 0xc401f8a8b0036 0x152c17c4075818e 0x13bc287856b09ba 0x31c1bd838302d6))))))) (q (q (q (q (q (q (w 0x17c03a8a4b007e 0xfc545801b17b6 0x17e05d80c70062 0x16c03acac10199) (w 0x17e063803f00be 0x16c063803f00e9 0x16c56080c680eb 0x2860658a18813f)) (q (w 0xbcc01b80b1830e 0x17c01f8a8b0036 0x10ec0808b6d00ea 0x16c21b83a9073a) (w 0x2c201bc0c70062 0x12c42b880b184ee 0x2a2c00d84ef006e 0x40403a805f007e))) (q (q (w 0x16c21b839d0876 0x29e404f80c70062 0xfc2b7403780b6 0xc402d84370a56) (w 0xdc058c0b1018e 0x31c01f8a8b0036 0x10ec080807500be 0xc402d8437073a)) (q (w 0xc402d8b6d001a 0x2dc13b824e806f 0x60c0508a19030e 0xfc545801b19d6) (w 0x40403a805f018e 0x1c04f8437073a 0xc421d803700a6 0x2a2c00d80b100b6)))) (q (q (q (w 0x1d402f80c7007e 0x10ec21b839d0202 0x1fca01bc05b0062 0x68c1828a7f00f2) (w 0xb142b7852b087a 0x168400a8a7908e2 0xfc02d805f006e 0xc44958031018e)) (q (w 0xc044194031818e 0x320201bc3df07ba 0xe046ac403f8dce 0x179a029c46508d2) (w 0x26b4079405b863a 0xfec210801a80bf 0x7b46ff407587ea 0x27e24a89fc80f3))) (q (q (w 0x132a050cd5f05a9 0x16842888513064a 0x119c02d84648163 0x187c33382d305a2) (w 0xaa42ea87e50ba2 0x1c6c6d1877080b7 0x2422f8c10818f 0x3ce374829e819b)) (q (w 0x2264444852107bd 0x352c2c2805881fb 0x1f4090807280b3 0x4861c785c510de) (w 0x1d4a096c4710159 0xd642ec41679bca 0x263a0c1c145070a 0x20c42fa4239895e))))) (q (q (q (q (w 0x14f42b186b30523 0x11a41bd88650f0a 0x159424d80e10812 0xa4433886b308d2) (w 0x22a43a687830812 0x219407042918dde 0x23618f808c8553 0x1dfc5fc84db0ca1)) (q (w 0x37ca162cbe306f2 0x14c4070878309de 0xb1446d866708ce 0xb161eb890f0da6) (w 0x672163c4f517ed 0x16a42d585f10006 0xfd43e68776859f 0x176443a89d1158e))) (q (q (w 0xeac55142f78286 0xcf436a430388be 0xbdc1bd80e117ce 0x1ddc0a185d910ea) (w 0x9c16383030efa 0x2f5c15a4317804a 0x190400c8341063b 0xad40188c6e8033)) (q (w 0xdf456386451126 0x1d845ac810b0032 0x1dec3cb874d130e 0x119200cc7250eea) (w 0x20c4333814507b2 0x11041bc864b11b6 0xe7421f8439067a 0x5430d86d2863f)))) (q (q (q (w 0x1e0c37781830062 0xcae1fd83fd07b2 0x19c36983850265 0xcac5b786ef002a) (w 0xc5c0808019063e 0x1df43bb8023001e 0x9c163830317f2 0x195a00cc779004a)) (q (w 0x21445a84317809a 0x640378451063f 0x14415587850657 0xcc600c8317087e) (w 0x1d343a389ed0061 0xf5c00c8bf90f2e 0xec4006877908fa 0x6418b8331073a))) (q (q (w 0x21d41a58ac6862f 0x368c35d85d90682 0x3242d78641020e 0x1dd40838a19018a) (w 0x1d32062c70b0e4a 0x1d844c483318f2e 0x10fc1ce8bf9018a 0xf5c020804f00a2)) (q (w 0x22c2020c31708fa 0x1e143bc844f058a 0x10fc220833d0656 0x10400683b10872) (w 0x14c43c140418032 0x2db401884410ef2 0x1aec3f2833d0cce 0xf5c5fc87611b46)))))) (q (q (q (q (q (w 0x464006870b08fa 0x104080804d001a 0x88a020c019062e 0x4641008761008a) (w 0x1bc034837b01c2 0x40402682f7001a 0x11f400c83150ef2 0x8040228784809f)) (q (w 0x38400a86d30aea 0xbdc377837b070a 0x2fe43bc810713ae 0xaa2062c3d708fa) (w 0x1204563849b06f6 0x17640ae896910ea 0x178c36286390bae 0x1c943ba87850af2))) (q (q (w 0xaa61eb847d17f2 0x1b4c00a8065063d 0x2b1c4ce83850dde 0x17643f288750cce) (w 0x1d32162c7790032 0xb1217bca090d22 0x1d8417b82a90896 0x1464385804f018a)) (q (w 0x6402083150ef2 0x43a020c3d708fa 0x13e00c8761057a 0x13c2ba82350f09) (w 0x138c11140418082 0x86c0ea876111ae 0xec429c831100de 0x13d42388935001a)))) (q (q (q (w 0x641eb80410efa 0x29c0968d1c8083 0x11c449a8b97001a 0x1043bb801909ea) (w 0x340528312809f 0xeac22f8019009a 0x13e02780410eee 0x22a43bc84091021)) (q (w 0x14dc018853b0f06 0x294c18f86f70dde 0x1104037800d151e 0x34744b3843900a2) (w 0x1ddc22f83ab009e 0x150200cc0190082 0xbe2020ca79097e 0x23c2027cb67188e))) (q (q (w 0x34841d583971716 0x3160f4819080df 0x1e92087c3fb07b9 0x7563cc87bd1592) (w 0xb5416881e30275 0x7a662a8a1e8277 0xaca111c2fb0585 0x27e2154c2a5053e)) (q (w 0x5ec25a42bd8bde 0x5f60be84b4858b 0xbde10e89810a6d 0x1e92188c87f10a9) (w 0x169c3d540ed81da 0x1e72189c7530dea 0xc5e06583158e0a 0x27c218fc0ab1041))))) (q (q (q (q (w 0x4842fe432b87f6 0x4860f6869d02be 0x2f459e82651139 0xec18f8220866b) (w 0x7b40b685fe863f 0x1f0465d87bb1932 0xec3ad84ef15fa 0x62400a85a30dbe)) (q (w 0x32c3ce43598e8a 0x5b418b890286df 0x1eea18bc03b0eb6 0xb7c0f1831715fa) (w 0x9e43a28015056e 0x32d4090431786b2 0x1ea415b83170f82 0x30bc0c487190dbe))) (q (q (w 0x48618f874506b2 0x8f40f38225059d 0x1cb44818dc5047e 0x5142eb88790f66) (w 0x1ea463186608313 0x2f457e845f0f3a 0x1eec37e803b0eb6 0x1d6c05e818902da)) (q (w 0x48437e82830076 0xc520c4c7450f82 0x20c44b241e798c6 0x119438286710f3a) (w 0x112c17887c8844b 0x1bf43d481e7044a 0x196c38c81210312 0xc42a84121863e)))) (q (q (q (w 0x1d12090c121024e 0x4843c0826f10e2 0x217c4a041898812 0x11044bb87c909b6) (w 0x15fc24f87c883cf 0x20445ab853b054a 0x10240c487c103ce 0x4843c086fd04de)) (q (w 0x2bb44b2879c8313 0x16c42bc41e789de 0x99c70f8583044b 0xb3e4228d2f04d6) (w 0x18a441881e70f82 0x1ecc39684650ce2 0xa0c09087810e8a 0x1cb416741e78062))) (q (q (w 0x4843c087450f66 0xc414186291382 0x28fc1cd87c0859f 0x1e7422f82cf0ce2) (w 0x1f1c37e81e718c6 0x161428341e78312 0x4843c081eb0882 0x160411242cf8e8a)) (q (w 0x9ac13382cf0772 0xc414187b30e5a 0xe0c3a281210f02 0x28433287c8844b) (w 0x1d14090878103d6 0x2fc481426b8706 0xd7422f81630f3a 0x7ac1358253044a)))))))) (q (q (q (q (q (q (q (w 0x110409087810e8a 0xd4c11442258062 0x11a460a837b02c6 0x1eec33382fb094e) (w 0x259422d87e516de 0x2bb43ce83fd017e 0x1d1411287c109de 0x78c6cd87ba844b)) (q (w 0x164329816d0f92 0x1e74689889105fa 0x1ecc3c7872d08be 0x8943ad825d0e8a) (w 0x16609087810dfa 0x12f43e48cc504e1 0x129c06f8c3912b6 0x11040b1816d0f76))) (q (q (w 0x37c0f1860c81bf 0x1e0412e8745124e 0xc402c87c70242 0x1f1c0f382250eb6) (w 0x37da02cc6fd0312 0x2841aa8403080e 0x1e3c1c18a0b1902 0x4843c081eb0f66)) (q (w 0x189c486886f0e8a 0x1643e08a430c4a 0xa0c112875b04ba 0x6243e381e70062) (w 0x4843c086fd0e8a 0x112c28340598f52 0x1cb41c186050882 0x543d487b30f1e)))) (q (q (q (w 0x4843c081eb00b2 0x25245f140a18e8a 0x644302864b0882 0x28438c885b022e) (w 0x1ea43d9878f0e5a 0x1e040f58059002a 0x26a050c7450242 0x11468781e3032e)) (q (w 0xc041fd83e081bf 0xcf42208a368243 0x10da0c4c43f0872 0x1f9419e86670186) (w 0x62408081430c8e 0x16400a8a3e8187 0x32c202cc0a10f82 0x157425240a18782))) (q (q (w 0x8f20c9c1930642 0xffc14941e784ca 0x9ae6c78940844b 0x1f42138c42d0b35) (w 0x6d4192429391f2 0x1141498905181a 0x136c02c84f312b6 0xa0c02c81fb0062)) (q (w 0x932167c5750f92 0xa0c018431584ee 0x117c1b7875a862f 0x320218fc0590aaa) (w 0x1f9433380310d2a 0x1f043d483d70286 0xb3e226876f059e 0x1f02190c059035a))))) (q (q (q (q (w 0x70c19e80b117c6 0x2c9423989110376 0x21d42d080590e92 0x155418f81410bb2) (w 0xb3c19087a900b2 0xd041fb8a8c859f 0x119c234804306ae 0x21d4333807306ea)) (q (w 0x5142ec87e50b86 0x2d940934043870a 0x2c42a387c080e7 0xc7c48887f3067a) (w 0x6d40dd87a90aaa 0xc7e02c85a10386 0x41c38c823500e5 0x168402c8beb0ede))) (q (q (w 0x1ce18f82cf0202 0x1dbc2ba836b0f91 0xc7c03981b3053e 0xc9a039c2cf0202) (w 0x3672167c91d094e 0x5e42ac431f87a6 0x1cc636432182ee 0x41a0405980b2)) (q (w 0x18bc31e830706ea 0x112426c85db06ee 0x11a423389ff0802 0x189c46d890d10de) (w 0x61c1861f0c4a 0x13e40bc81fb03b1 0x7640dd829a80e7 0x24f2192c4f902f2)))) (q (q (q (w 0xe1c60a83750936 0x22f419e86d3004e 0x20d40dd830503f2 0x5e427c81d903c6) (w 0xec0d680730efe 0x3234452800c804f 0x20d410a80271736 0x9e0d6832502f2)) (q (w 0x13e40bc830503b1 0x1ce00688f500a2 0x1cc00581f900d1 0x13e40bc88f503b2) (w 0xb1c2c740738346 0xec45780730056 0x163a015c02702f2 0x9e01d8737004e))) (q (q (w 0x5e40ec8c1d0341 0x6cc52f407389f2 0x9c015847100e6 0x162013c03b0e6e) (w 0x1ce17d802b858e 0x30920d0cb9700b1 0x3012163c1f70576 0x31e2192c03b034e)) (q (w 0xec43081b30a92 0x6544c243278576 0x65615d803b05c6 0x29ac10f81bf18f1) (w 0x1d7210fc2bb0076 0xd4e0b383c31bca 0xd562b188250cdd 0x165c105853b06a5)))))) (q (q (q (q (q (w 0x6fc08084410536 0x2214374825304f2 0x4417082e301e6 0x72a170c03b0576) (w 0x2cc20e5c16707f6 0xaec00881cb0416 0x1d4a0e5c03b04a6 0x29ac22083c317ba)) (q (w 0x2ae446281b90416 0x94c00881cb0202 0x2bcc29841cb8076 0x82c4c5810102ce) (w 0x257c11388610882 0xc9400881cb0a76 0x1f0a0b3c2530076 0x65c68d869d0d7a))) (q (q (w 0x21e42fd829b1a4e 0x26e42eb85d90416 0x1d7437080cb028a 0x44129827902ce) (w 0xec0c580150576 0x59e170814f058e 0x165c30c852d099d 0x30dc0d981bf14d6)) (q (w 0xc9415d81671186 0x80c651821e82cf 0xc9c4c58195186e 0x197a0cac32502ce) (w 0x59c0ca827f0a92 0x1e9a0b3c03b064a 0x1e943a986d700f2 0xe8a03cc2430e7a)))) (q (q (q (w 0x37142eb819710f2 0xc4a0cac16d028a 0x2efc3d287a7093a 0x198424a41cb8f56) (w 0xc041c289c68407 0x349c0c681d0843f 0x17ec2eb887902ca 0x37fc3de41658bb2)) (q (w 0x14e402c418d8eba 0xe742368527044f 0xb1e433805884f3 0x266406589670f3d) (w 0x7ec37087830f86 0x764032805103ee 0x1d7414f82a503c2 0x22840a241e19312))) (q (q (w 0x26240c281e085c3 0x1f0a0c2c4f7000e 0x75c5fa80670fba 0x943b241e183c6) (w 0x32c68e879e8627 0x75c0f0802310da 0xa944c4875d0626 0x1e0c14f81bb053e)) (q (w 0x614428829f056e 0x5dc41a40238546 0x1a9c26987ce830b 0x61403386e1070e) (w 0x1e0c40081e10f86 0xa94110803b02ee 0xa7c004802308e6 0x8c60288ce830b))))) (q (q (q (q (w 0x4dc0c2800d042a 0x8e151802308e6 0x28220c2c4f7181d 0x96c5c6879f1a56) (w 0x940bc8a530eba 0x1440ec88d702c6 0x13dc48881bb0386 0xa8c105829f0046)) (q (w 0x2962011c185035a 0x7ca028c023052a 0x7dc3c18a670cea 0x309408080510f86) (w 0x19c3708023052a 0x8c02680ab001a 0x7dc1c4878280a3 0x13dc1d78a7f03c6))) (q (q (w 0xa6c15280230202 0x2bd2028c1ad00a2 0x8c026805100ce 0x13655f80588047) (w 0x4ca028c0cd00b1 0x117c3bb8a0f01c2 0x1df40c587790032 0x552066ca1b004e)) (q (w 0xce400c809d0d4a 0x15bc2b8854b05f2 0xff43c186ef04ee 0x62c06683f507f6) (w 0x1de43bb85a11436 0xc8c01841d788be 0x1d3406581830efa 0x1b4a0f0c45f0eee)))) (q (q (q (w 0x168400c81e10d4a 0x1e0c377801503c3 0x75c3bc83fb07fa 0x10a0f9c45f0eee) (w 0x27dc0ee86d303c6 0x283c07081a30d4a 0x10e3bd87750b42 0x117c3bb82fd0032)) (q (w 0x18741bd80de842b 0x1df4232846908e2 0x1f943bf845b0cce 0x540a286610dde) (w 0x32c0f982150316 0x1ddc3bc81d70e9a 0x2aec3be40df88be 0x1bbc3bf845b09ba))) (q (q (w 0x1de43bb80150cc2 0xd0c17e804308be 0x3343a680cb0032 0x117c3bc80df0eee) (w 0x15c450784b08087 0xd0c0f08a4704ee 0x5417985a10032 0xfec1fe87830dde)) (q (w 0x1ddc3bc804307ea 0x9ea021c0df08be 0x13b45f58743002a 0xafc2478597037e) (w 0x33622f81670b42 0x4aa06fc1fd1625 0x4ae0ac815b02ae 0x56e3b68a150ed5))))))) (q (q (q (q (q (q (w 0x5120ebc1fb1941 0x1620f0c38510f6 0xeac02c41f391ae 0x96e29a8058842b) (w 0x162179c53300b1 0x11c402c43138a6e 0xc9642880588647 0x162193c52d00b1)) (q (w 0x146411043398a56 0xd4e2a480588443 0x1621abc54d00b1 0xea402c4359874e) (w 0xdbe1d8805886bb 0x16210bc21700b1 0x86c02c437f8a96 0x86610c80588437))) (q (q (w 0x11ca1c3c96700b1 0x26cc02c43898a32 0xe3e4cd80588717 0x1621cbca2f00b1) (w 0x202402c43a3930e 0xea635b8058874f 0x25c21d5ca5100b1 0x2aec02c43b18a32)) (q (w 0xee63e680588767 0x2c7a1deca4d00b1 0xf9402c43cb8a32 0xf161e2805887a3) (w 0x1621eacacb00b1 0x146457c43d99732 0xfa6560805887cb 0x20ba1fccbc100b1)))) (q (q (q (w 0x2dcc02c43ff8a32 0x105e55e80588813 0x16220cc51917dd 0x130402c441b8d72) (w 0x10862108058883b 0x32c2211cbdf00b1 0x26b402c44298a32 0x11864218058889b)) (q (w 0x162231cc1900b1 0x2e4402c446b9a8e 0x15e02b805888e3 0x162239cb3300b1) (w 0x347402c44759a42 0x121e28c8b20890b 0x162247cd1f00b1 0x123402c449f9b4e))) (q (q (w 0x128e6b08058891b 0x2c92252ca2500b1 0x83402c44a78a32 0x12c64db8058841b) (w 0xbc2093c519024d 0x24ac02c42f18a32 0x12fe59a8058896b 0x12ba1c8c5190721)) (q (w 0x146434a44af8a32 0x130e28c87e28983 0x162056c0ad00b1 0x24ec02c44d18bd2) (w 0x137643e805889b3 0x162272c98900b1 0x2d1402c44eb8bee 0x13ce348805889db))))) (q (q (q (q (w 0x1c21ccc39900b1 0x1fac02c40718a32 0x141e28c8ab68a07 0x16206ec0dd00b1) (w 0x1464602437186e2 0x14ae28c884a8a4f 0x162086c10d00b1 0x146441b452d9516)) (q (w 0x14d628c885a8a67 0x16203ac07500b1 0x9d402c416f82de 0x17e02f805884eb) (w 0x162096c12d00b1 0x6402c404f809e 0xbde17b80588033 0x162050c5190141))) (q (q (w 0x265402c45379526 0x1be03780588a73 0x8e215ec2bd00b1 0xc0c02c42398a32) (w 0x10e02180588607 0x1b4a02cc0cd00b1 0x21243b640cd9c1a 0x14f645081468a33)) (q (w 0xf2a2a0c38313c5 0xd0c24343cb88be 0x25941fe89ce8a93 0x14b44c783948a97) (w 0xd6e268847506b6 0x1d221cac34309a1 0xae4079454d8646 0x11d428740f3829a)))) (q (q (q (w 0xe14066414d891e 0x3361fd83c31466 0x3343bc88b90b65 0x632066c50f0936) (w 0x3343d586e1070a 0x13bc55981e312b2 0x636191818c819b 0xf0c16c81550139)) (q (w 0x21bc19181d4813b 0x22e409d86271bfe 0xccc0c6809d0ef2 0x44066837b0fb6) (w 0x62c2cb853b029a 0x6cc0dd81bd04fa 0x78c103820503f6 0xeac11984ef1566))) (q (q (w 0x22c422b844109d2 0x23e40d98d0e813b 0x2a0204ec09d1162 0x13a404e859b0376) (w 0x2742cd81b503e6 0x2c6428b409d89d2 0x114c0dd8929095a 0x33625a835308c6)) (q (w 0x2ce204ec4e9013a 0x13f4018414d8726 0x1fa0aac09d0712 0x2cc0bf80090052) (w 0x30e442e87db03f6 0x53411981550c86 0x115c27488b1095a 0xc203fc09d05e2)))))) (q (q (q (q (q (w 0xe4203fc07f1c12 0x27403f80b38712 0x3ec45483a0829b 0x31a445180111412) (w 0x76c5bf83eb003a 0xbc4119827d0162 0xf0416482bf054a 0x132c24584890472)) (q (w 0xf4c29d8511036a 0x2acc25782f90792 0x53427884e904d6 0x27403f84290376) (w 0x51400a83a0803b 0x14ec15280cb0b46 0x6ec0a684f104d6 0xbc400e807f0852))) (q (q (w 0x761198011013a 0x912058c45f07d5 0x2c400e82330aee 0x122413582f90792) (w 0x2acc28884cb0472 0x6ec0da814d09e2 0x1fc2578429057e 0x76274809d05e2)) (q (w 0x22203fcab11559 0x89a030c20700c2 0xf4c1a880b50146 0x11b429d84228113) (w 0xbec3ab8a15102e 0xbda04ec3b909ba 0xc4c6888597014e 0x205c280853b09a6)))) (q (q (q (w 0x1d5c01988a9093a 0x1d6404e804f081e 0x114c10a896d0b0e 0x199c3ef88b1089e) (w 0x110423286690ffa 0xe0c09840338eba 0x2b40538484813b 0x2b61ec80a38342)) (q (w 0x1d6436782070105 0x166a041c383070a 0x68414a84d11402 0x85422f80ad0872) (w 0x1d7c4ed89f0816b 0x10e43838101016a 0x117c1f980b7188a 0xee43a983f5042a))) (q (q (w 0x25ec00640b5815a 0x117c4d7840d0842 0x2b40d0821b042a 0xfd4579846481f7) (w 0x40408d84090842 0x2b410a839701f6 0x25b2098c3a90882 0x11942298671101e)) (q (w 0x10841fa87530262 0x85422f811b0812 0xca098c441015a 0x1d4c22f842107ea) (w 0x8541d480fb072e 0x3402b86188067 0xe1c07d89810066 0x2b40d0821b0846))))) (q (q (q (q (w 0xcc08081308067 0xd8404189e28067 0xf1441482f90ea6 0x1084185802107ea) (w 0x46c17d84090606 0x134421c80b5067a 0x85422f80ad0066 0x263c4f8875e8067)) (q (w 0x19843f287590cce 0x1c1c1fa80b7028a 0x1d4c10a845f188a 0x1aea041c421072a) (w 0x20c1f980b585f6 0x10e408084d1067a 0x1d62041c45f042a 0x278c1bd83830d02))) (q (q (w 0xd0c25e8753081a 0xfcc17d830b061e 0xcf4019821508be 0x3ee21083f509a2) (w 0x32043ac898f030d 0x10841fa84d10686 0x5043f286670ea6 0x40407d80b70106)) (q (w 0x20e22f82150872 0xc4c19483cd0d55 0x29405583f30a72 0x10e402a8083001a) (w 0x20e10a845f09a2 0x20c421689c50909 0xfd43a984650ce2 0xe1a07dc0830882)))) (q (q (q (w 0x19c441880fb15d2 0x11041fa875308ca 0x3d43a940fb8106 0x199c2ba875f10ca) (w 0x1d2c38389d50fca 0x294006897b02de 0x2dc21080830882 0xc8c1888c610a72)) (q (w 0x85422f80fb0066 0x20e17d81748067 0xe1c19e83b9016e 0x3ec22f85390066) (w 0x3d601888b28067 0x1d6418087530d26 0x4427a84ef0eae 0x4407a813281f7))) (q (q (w 0xfa2098c3830066 0x32020a6c7d5067a 0x53446d866701ea 0x3d601981310eae) (w 0x193404a88950285 0x32431b85db16b2 0xbe44df875e812b 0xdec04a83b50886)) (q (w 0x14c44ff8469069e 0x443a787210eaa 0x2561918ad70066 0x136c1d5807f05f1) (w 0x107203fc32315ae 0x157c1cb849b05ea 0xe74258853b00fe 0x19a444c87fd07ba))))))))) (q (q (q (q (q (q (q (q (w 0x1d7445980950cce 0xcc0088323059e 0x33626d80cc812b 0x8043a686090e65) (w 0x11436781e30412 0x22cc099837b070a 0x2543ab8187019a 0x3ec3a580f50eb2)) (q (w 0x2563a980330022 0x12c412d836f0439 0x1d4c1c18a330a76 0x1d640c3849f0eba) (w 0xe9c24d832307b6 0xcc00883010eae 0x2e7a066c09505f6 0xd7423880091852))) (q (q (w 0x33456b84a905f2 0xc043ab8323074e 0x3ec008809505f6 0x1fc0c340958066) (w 0x3ec00883010eae 0x1a2455340cd8066 0x3ee0bc860a81eb 0x1b5a098ca1b004d)) (q (w 0xab43c2414d82c2 0x1f4c3e541558566 0x554159876082c3 0x36c0a5898282ab) (w 0x164a0a5c03b000e 0x1c06d814b01d2 0x306a003c1150076 0x3040f340e9881a)))) (q (q (q (w 0x52e29d8312822b 0xd3c071808d01c9 0x5fe29d8922811b 0x1a3a0c6c45f18d9) (w 0xc4a0dac7870196 0xa9414941bd9302 0xb5461581db83c6 0xb9c5eb41e784be)) (q (w 0xc43c841fb85d2 0xbb41738930840f 0x19144b484f50f16 0x87617482e706f2) (w 0xb9c00a8d1302e9 0x8742d1423985d2 0x8e611987390472 0x1ce411c821d15d9))) (q (q (w 0xbac173810e843b 0x117c636821c821f 0x191444981b4843b 0xb9c10e82e906f2) (w 0x8761a18a78836b 0x1bc43c880b70629 0x224c1fe83fb0d1e 0x1f541c1864506e6)) (q (w 0x1d3c17582e905ce 0x1d3c10b8787036a 0x81a11cc789036a 0xb9c1c1837307f6) (w 0x8e43c482eb05d2 0x29e2103c78d0f0e 0xc8c25f800d068e 0x85422f8a6f09ea))))) (q (q (q (q (w 0x1c3211cc1b50e9e 0x14dc0b7876313aa 0x117c5c9800d016e 0x6d43a78687042a) (w 0x10841fa854084d7 0x81c3c482e905ce 0x9ac10342958f1a 0x1e243ea864b1062)) (q (w 0xa54173878d05d2 0x28f2103c2070472 0x5d211cc2e905ce 0x8e4242826b816e) (w 0x81a11cc2e905ce 0x137c0cc4295947e 0x2fc0ba41998b42 0xba417380150de2))) (q (q (w 0x20f410c800c855b 0x2dc3788277062a 0x7ec1ee868f07fa 0xbac1738199068e) (w 0x6d43a78295055a 0x8e43c382070f12 0x1e1c0fd810e8333 0x1e42087c7890472)) (q (w 0x1d8a087c10f0332 0xe2408785770e92 0xab43c34199821e 0x6660cc81fb88be) (w 0x9aa103c2490019 0x1e3211cc2e905ce 0x28fc124c46f03d6 0x31b439c83790c96)))) (q (q (q (w 0xec3ba82e905ce 0x8e40cc81b50e9e 0xba417383788333 0x1aec12382d28473) (w 0x76432581e30c52 0xb9c0bc81ad0472 0x13d401d877505d2 0x43c2bb87630332)) (q (w 0x922087c1b50e9e 0x5d435e864b016e 0x43c39c81fb06f2 0x1dd417482e70332) (w 0x43e0da874f0076 0x5d60bb8137040d 0x127401f851d1465 0x169435884c10706))) (q (q (w 0x1d240c6801b0062 0x1a20ccc47d0712 0xd1c0bd82e3029e 0x12340ec81dd0386) (w 0x7dc0d187f303e6 0x5ee01d827f002a 0x2e608780b91985 0x16720dac40b0a25)) (q (w 0x50a0eec3cd08b2 0x71c3b641fb8ff2 0xb4c14c89e4840f 0x94c30f824b049e) (w 0x78c0a181fb0fca 0x72401381ad03b2 0xcb211cc4f702f2 0x13dc0d681d9037e)))))) (q (q (q (q (q (w 0x664103417582ea 0x1aea0ccc0850aee 0xcf40c6801b0602 0x49c042819910d2) (w 0x5d627b838902ea 0xefa0dfc17903ad 0x81c0c686b10d42 0x8e401881bf0aee)) (q (w 0x33c297417582ea 0x63608c83ad171a 0xdda0ecc5730a5d 0x176431d8875060e) (w 0x101c20185f50bc2 0x76447087ad0706 0x11f43db83d70692 0x76608785070ae6))) (q (q (w 0x76417c84ab0a5d 0x2d1c3af80d3092e 0xc3c585881d074a 0x117c006800f13f2) (w 0x7662b983f509ea 0xd1c2668041024d 0x49c0ec81b10236 0x237c3d6404189ea)) (q (w 0xec4067881f0a0e 0x6345c684410ebe 0x46432783ad0bca 0xfd42b981270082) (w 0x1eb42de85068083 0x49c6e383fe831b 0x33c0c641d9816e 0x5b440f81d90c9e)))) (q (q (q (w 0x49c1c487490316 0x15cc3af80410f7e 0x7661fa8a04831b 0x1eb422088c703a5) (w 0xd0c5da843b032e 0x117c1f8830b05f2 0x7641d2881f07ea 0xe243a4818b02da)) (q (w 0x1d7c02087bf024e 0x7641d6800d0ae6 0x22ac510418d831a 0x1c4371836d07e2) (w 0x65c0f181ed099e 0x17642fd81d303a2 0xe241fa845f0286 0x15cc02087bf02da))) (q (q (w 0xe9418582f880e3 0x117c03883ef07e2 0x1d240c5881f07ea 0x1c609380410712) (w 0xcf421a80b507d9 0x4041fa845f00e2 0x126c6b28c9280e3 0x148c4b484831122)) (q (w 0x2dc0a3853d0bae 0x40408c800d00e2 0x1d240c5816d031a 0xe241fa8127103e) (w 0x15cc3af80410f7e 0x2d60d683fe80e3 0xffa038c70500e1 0x2c0d8818d8236))))) (q (q (q (q (w 0x133a038c12700e2 0x6c41a3829f0386 0xbe41a184c283b3 0x3448089f9074a) (w 0x1041c4845f03b2 0xfd403885e5024e 0x2b5c25c81fa83b3 0x62c4a682f904a6)) (q (w 0x27e40ba83f1074a 0x46c00680d91202 0x17943c281d90202 0x1041c480710076) (w 0x15cc093845f07ea 0x12e418c81128083 0x187c382803b0f0a 0x50c2ec87e50bf6))) (q (q (w 0x3406c81750316 0x40408b81190236 0x20b2038c573024e 0x6c413782a3005e) (w 0x36406a800d0a0e 0x1c42b9803b0f0a 0xbe09382530e06 0xaa446c8a3f0971)) (q (w 0x58c01d878508be 0x94c017824f034e 0x368409380710ae6 0x2e32017c127034e) (w 0x35e33b83ad01ae 0x14a417c85f90501 0x49a089c03b0686 0x70c24341759bc6)))) (q (q (q (w 0x69c0ecc127053e 0x13145764239824e 0x2492123c0710472 0x54c0ce83370fd2) (w 0xfcc42685f3122e 0xbec1bd85ad07e2 0xde41ba8091020a 0x1f9446d8143028a)) (q (w 0xaa416881c10c3e 0xcf41a18247053e 0x15dc00780d90472 0x1e14093873108be) (w 0x1c7401780710076 0xbe087857302ea 0x7620bac0d70019 0xbc0ba81b1068e))) (q (q (w 0x724038812708be 0x340bb831a805f 0x6bc5b288d3068e 0xbc0c584f7035a) (w 0x17d2017c12700e2 0x28fc40f40719b26 0x10422f87ad16e2 0x24ba0bac573067a)) (q (w 0x6be2eb851f0ffa 0x5d44a2802f0319 0x1a320c6c45f024e 0x129a038c07119be) (w 0x141c0388785056e 0x27e41d282f90bf2 0xbc3af818d001a 0x49c0ba89450ae6))))))) (q (q (q (q (q (q (w 0x6bc19a418d88be 0x20b41ff8101167a 0x634207840d0a0e 0x15cc017875f0082) (w 0x117c0938175128a 0x4041df87ac805f 0x1abc1b4881f0876 0x5d424385730082)) (q (w 0x49a017c02f08be 0x472017c02f034e 0x21a020c43b16da 0x21e426880502a6) (w 0x121a08ec4e10a91 0x2ec42434153960e 0x149c2718601129a 0x69c08d802f08be))) (q (q (w 0x2dc1278d1282eb 0x6be191841a831b 0xc8c275892104b5 0x8ec11e820b02c6) (w 0xc220ecc8790ffa 0x8e622f82f9009e 0xc3c123c21507e5 0xd641f7424988be)) (q (w 0x13e22f804f0472 0x15c242833b0341 0x13d4124804f06be 0x2d94018404f8646) (w 0x60418281bb0866 0x1e620d0c0150b42 0xdac5ed40ed81da 0x136c03f89048473)))) (q (q (q (w 0xc8c53c424b8b42 0x204c36581d5067a 0x8e412587a70486 0x21d43338bdb0d62) (w 0x41c0a185d90fca 0x1d9c38886d70062 0x75622f801b0b42 0x4dc03481a300f5)) (q (w 0x1a62d08323058a 0x1ef448383fb13a1 0x199c56480c680f7 0x31e32588db1062) (w 0x31c03dcac700f5 0x1a4121845f0036 0x1b72034c1d5002a 0x9a11cc73f13a6))) (q (q (w 0xbec29988f3039e 0x8e435a81511412 0x19c43358831121a 0x1ec26081c908d2) (w 0x6c063801b0486 0x90c0ea801508be 0x136c1d9402780d2 0x1ec323833d0b4a)) (q (w 0xe1446a80c708f6 0x1dc438d86e1020e 0x9c0ea845f0036 0x3340bc802a80d3) (w 0x6fc29940c785f6 0x282403d8377018e 0x199c46d86711062 0x9c00a83fb08d2))))) (q (q (q (q (w 0x117c00d806903aa 0x1ad403f813480d3 0x302409a407b8b42 0x54034838500f6) (w 0x9e018802703aa 0x1a60a28da31881 0x295a03dc3fd08d1 0x25ca063c77904de)) (q (w 0x99410582110296 0x31c01d8753066a 0x27d4403861f073a 0x5143d581070fca) (w 0x317403d87670e22 0x6c01380bf0062 0x1ac403f40c788be 0x41c54287a517b6))) (q (q (w 0x6c05f87670e22 0x168406383850486 0x117c013803118ba 0x20c403485d2818f) (w 0x117c013801b0ce2 0x31c60986f480d3 0x117c0188c5d00d2 0x66c5534069804e)) (q (w 0xe0c00d86e10242 0x1a2401889f70702 0x110402e84450c6a 0x1ff4449866708ca) (w 0x1f94121838106fa 0x2fc1cf89f70bae 0x1b4436c86c9020e 0x1a436b814d0d8e)))) (q (q (q (w 0x43c22f801b004e 0x1a60a780de80bb 0x31e57e84330919 0x612066c1a70061) (w 0x121a05ac0b5075e 0x19940d384e3085a 0x110429887a681bf 0x146439f82ca8297)) (q (w 0xc43e1816f04de 0x6c40a9414d8efe 0x132408d834715fe 0x14dc0a64151903e) (w 0x2dc01d845f02a2 0x35606a86fb0c02 0xe8c44f821512d5 0x13c22f8217038e))) (q (q (w 0xa04127414d81aa 0x250c0168343081e 0x14e44cf83f31726 0x534018816b0cc6) (w 0x35401d845f009e 0x250c17d8a40829b 0x54e4cf83f316fe 0x117c0a881130b91)) (q (w 0x10ea089c14d0992 0x54c1d2811301be 0x117c06a881f0992 0x10441404113829a) (w 0xec45889010bf2 0x207c06a824f0226 0x132422f81510b92 0x5d44ef4113829a)))))) (q (q (q (q (q (w 0x17240898241034e 0x132422f8151103e 0x14a40434113829a 0x74c36e8197023a) (w 0xe941f885bb0ea2 0x7c4b5802d004a 0x62c22f803b0efe 0x58c40f82c1038e)) (q (w 0x44c126825304a2 0x7e06a814d0992 0x7c006811901ad 0x5342648151038e) (w 0xc3c015401f88be 0x63a012c2490052 0x1545e74029845e 0x6c427a848d0646))) (q (q (w 0xb624a89d68057 0x9341298d890ce5 0x2ac052803b0efe 0x44438b81190eda) (w 0x21e08c84c880ab 0x1e9a055c0a500a1 0x1e6a06ac0cb0242 0xc43e180d500a2)) (q (w 0x4040a185d71126 0x1d643dc8119014a 0x1324096808700aa 0x200c3d340558232) (w 0x11041fa84110f86 0x1e9c3fa8810810f 0x1f0c13284410f86 0xc4c29d80310df6)))) (q (q (q (w 0x10e424280cf014e 0x5aa06ac36f00aa 0x35e1b780550556 0x1c5c4ea88190a61) (w 0x10e422087a701ae 0x1f0c3b6836f00aa 0xc406a879b0196 0xc8c05440d58eb2)) (q (w 0x240b582c70f4e 0xdbc06a8219097e 0x89c26382a28153 0x10fc0548009064a) (w 0x2a6005805506de 0x33602a80cd0099 0x3564c084c70879 0x13420b8313019a))) (q (q (w 0x2c0048325044e 0x52026c36f00aa 0x1f0c13286fb181a 0xc9c3ac83550eb2) (w 0x1f0c3cd820b0432 0x2a422f80310a8a 0x336026816b0a76 0x62c37d89a10a35)) (q (w 0x162c49785630e2e 0x20c441186a913aa 0x48432e86591132 0x11b43e182330196) (w 0x9bc07586fa81af 0xec3bf800b04a6 0x1104569859a8223 0x44444583c3054a))))) (q (q (q (q (w 0x35c3ac803b0efe 0x33411383230f72 0x1e6c1b780550a76 0x1f0c0b5876d0f4e) (w 0x117c02680310a8a 0x156c24040cd8152 0x196430988230cde 0x32c06b81210cba)) (q (w 0x11b43dc84950eb2 0xbcc258820b0432 0x1f0c2a280cd0626 0x1e9c026876d0062) (w 0xdbc054845f0f36 0x117c5ee879a809b 0x7e41d78b6a8153 0x3362d080fb02f2))) (q (q (w 0x168a06bcb8d1725 0x2bc02a843f098a 0x78c16f877e81f7 0x1bec04d82530d1a) (w 0x1d6400a8d130152 0x82c004800b0d46 0x1540c5829f032e 0x26e02a829f01f6)) (q (w 0x2c529845f01ad 0x26a054c0af0012 0xa7402a80a916ca 0xafc40f405580aa) (w 0x1342648055009a 0x160878004809b 0x176a02ac10f0c61 0x43c31b409b821e)))) (q (q (q (w 0x2be087841e8153 0x352a06bc10f1981 0x43c6bb40fb821e 0x44e0878e2a8223) (w 0x268a08ec10f0321 0x43c00b414d821e 0x5460878604802f 0x16a029c10f00a5)) (q (w 0x43c0c9405b821e 0x31608780c482eb 0x232000c10f0001 0x45c272408d821e) (w 0x63e1a28a44821f 0x86c187802b0019 0x103c1f3818e8057 0x15c01582a2831f))) (q (q (w 0x63c10a80b1079e 0xec22f800b01b6 0xae026800c8017 0x15c151400b8016) (w 0x11720c7c02b079e 0x10e44d78ab9078e 0x1c10a83cf00ae 0x2c0c7802b0436)) (q (w 0xf3c242400788be 0x3fa003c0070017 0x53c2db84d106c6 0x103c3d389d30dba) (w 0x8421083f50606 0x8622f821507e6 0xef42cc83570cf5 0x11943e284410576)))))))) (q (q (q (q (q (w 0xfd410a845f13e2 0x199c3d380070842 0x8437d8b3d0fca 0x86003803b0eb2) (w 0xef42cc817f0f85 0x11943e284410576 0x1ff433387a713e2 0x50437d85d70fca)) (q (w 0xfd401080b701a6 0xec3ac87170842 0x8608b8101000e 0xc4c309820b0475) (w 0x21c232853b0ce2 0x1bec3d387c304ca 0x34c2208a7b01d2 0x10e44d783f5016e))) (q (q (w 0x854210843f090a 0x1d6400380090042 0x2cba003c45f0076 0x10e405b80218882) (w 0xfd410a845f090a 0x494232402b8842 0x1f942e5866701c6 0x2f46cb8b3d0bae)) (q (w 0x364128408784ba 0x114c52440e3842e 0xfcc4f082fb0f8a 0x140c069840f0a36) (w 0x1c5c04386fb0bf2 0x1dfc0158101022e 0x10841fa87a7000e 0x8544b580e30eb2)))) (q (q (q (w 0x20c058400788be 0xcf427280db081e 0x10fc4d780b700ae 0x1c1e7800b001a) (w 0x1e026821508be 0x286a005c2830035 0x117c29c402b8076 0x15e01d8130809b)) (q (w 0x5d2041c4f70d49 0x13dc0c0408788ee 0x38e1fe845a8163 0x1ba074c4f90589) (w 0x1f4367406f88be 0x40a03ec7590ea6 0x1eb4099837b0706 0x3fe141845f0036))) (q (q (w 0x6c07f81710265 0x1f4c3d6828308be 0x27340a240ff88be 0x40e1bd80bf0f96) (w 0x16841c187c50062 0x1c040f7803b0f0a 0x7bc05f8a2d0036 0x496141801b0e02)) (q (w 0x5413b883d14b5 0x4c418b87728263 0x8a42c484968263 0xbec18087c511c2) (w 0x2dbc330854f06f6 0x5438081ef0a96 0x32c3d685a10316 0x1f120bac7a10ebe))))) (q (q (q (q (w 0x7bc3c9885701ce 0x36cc32e417f8f42 0x63e06583e10303 0x94c2b8848b1355) (w 0x6460348785008e 0x29fc46881e31709 0x204c05a833d0232 0x243443a861f0322)) (q (w 0x15340d685d90fca 0x5fc2d087491412 0xe0c3d0875f02ea 0x5d407387ad0f8a) (w 0x199c64087c4816b 0x28240d687e50d5e 0x2c443d6845f0f42 0x5fc0d080b507ea))) (q (q (w 0x117c3af803102ea 0x24742a740b58f5a 0x152c330837b0f8a 0x4c438081ef017e) (w 0x1eb422f87a1016a 0x198408187c4816b 0x5438080bf0a96 0x1eb40b087a10b42)) (q (w 0x4c640d807a81cf 0x152c1c18103040d 0x1e842d08701024a 0x24a081c03b0f0a) (w 0x280c24d8c931922 0xb4416a8565045e 0x1f2c39887b7102a 0x1dca049c03b0f0a)))) (q (q (q (w 0x294c4fb88bb0512 0x2e6c2e082a5016e 0x94c41e8179134a 0x226433487fd0126) (w 0x320433886290cce 0x39c08187a10706 0x2d40b0803b0f0a 0x1efa049c45f0f5a)) (q (w 0x32043338093013a 0x117c05a81610f42 0x70c52c40938f5a 0x1f2c07f87731712) (w 0x39c3df80930f8a 0x117c05a803b0f0a 0x39c04987c5037e 0x117c05a803b0f0a))) (q (w 0x126c40382308127 0xdec0b882010a2a 0x117c3d080cb0b42 0x1f2c049875f0f5a) (w 0x9d816a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,794794986386243217567349653533),(2,1787947744971800582),(3,1080982120619196528),(5,14362001467),(8,14362787926),(10,14966702233),(11,1860211499453505570),(12,105562713768000),(13,14362820694),(14,16980516919),(15,131955825238128),(16,121502545149974),(17,1116995523670302840),(18,127008022519922),(19,1004404981955240080),(20,289711822990003856170797113378),(21,122607827943471),(22,72544035183608147294240793),(23,16913195123),(24,2039994),(25,118209714733110),(27,12618608874393092939858),(29,1581239),(30,106115422748817),(31,4169428084752198066258),(32,8191345271708220358794),(33,1004408280489803840),(34,139104395854000),(35,1441254696840339512),(38,118761685434482),(39,127008022642802),(40,1035946121862733938),(41,15054128499942016950360),(42,1787984033285242952),(43,127008559784000),(44,76473745668174919832617074),(45,5821299173575732107058574642094106),(46,122608030023824),(47,69520134538887693346193522),(48,8892267480221964443784),(49,138550948626460),(52,1121502421832638609),(53,76473745668169972097417368),(54,139103389196475),(55,118211526918258),(56,842266593169170457),(57,127004734013511),(58,6862796847897752903769),(59,65288783350142316842197135),(60,72544035498902456233623639),(61,1585320400987488281),(62,12987588791867315814454),(63,1139543212849684594),(64,130854837248175),(65,11745239182),(66,126456320385126),(67,4132543599405718667321),(68,1103506163989913714),(70,3122240456195116118808366857724225041658363910),(71,849264348114804446113095409689),(73,138553431875708),(74,837769593899892759),(75,9298194943324396904473),(77,1747451636638908488),(78,76171218970764098503581761),(79,72544035183603199492153370),(80,9335169526511745761395),(81,124259243548786),(84,1837523629186318408),(85,1035946122198278258),(86,1017931725769457778),(87,7626493056676983223126425174900808),(88,126456052449455),(89,1139547061341700211),(90,138555177033852),(92,1841990940970115082),(93,138550948593688),(97,122059884339280),(98,15975330763532491046929),(99,127005002784882),(102,1040454121751437459),(106,74962440743135703331070106),(107,1841990941238583302),(110,950343094393421938),(111,139100771541107),(112,1080969470195408960),(113,56631359103001),(116,9150666051479267565703),(117,828762948696744074),(118,1035945572240769113),(119,1071959527396614286),(120,138552827338838),(121,869297542957056145),(122,1000369195234265582234898202696),(123,534854175943384603354314457224),(124,94011465785370),(125,14942425704640249831496),(126,1022573837773095336522956595222),(132,12618090908758831423510),(134,1139547610895958130),(135,842273747042017394),(136,1751930493898776586),(137,15052993577442286829597),(138,11437526309087280939033),(142,15975330763532558262306),(143,1080966171660525626),(144,12618117938603604238358),(147,16912957555),(148,544992186270933072),(149,30239724167190),(150,127003996086386),(151,102816284008587),(152,436896997979660310),(153,463924093839401040),(154,138550948528144),(155,15168037003),(156,8191345276106266869906),(157,11806979150154056605752),(158,9150422813657874776121),(159,396364600662245398),(165,12987588813306249216087),(166,15052993577442018426905),(168,34155844189827761848049698),(169,1139532765945544854),(170,1135012671697158205),(173,886437612163849164542370693178),(174,23757471843),(175,26391433527322),(176,1135043459901522009),(178,1292580925502513193),(179,139102583791803),(181,138554572750960),(183,118208037216370),(184,1134986279256858705),(185,8855274878242556166166),(189,9150657039879751802994),(190,74962256325246109491847303),(192,23019053111),(193,463924093771759633),(194,102816082509966),(195,138550948839478),(196,999914576332726352),(197,1425454),(198,963871486468358167),(199,48384350666807),(202,6936818001473649893398),(204,8855473085561743728755),(206,163831125205002),(208,1121522766019215513),(210,14966808715),(213,864776898751496253),(215,1135043461042815090),(218,8892402629995918655633),(219,544997684231807063),(222,9150580471538992431218),(223,132506654793903),(226,16980074635),(229,614090803521047506708350033967),(230,11142342363015744405542),(235,16174669990),(236,127247965455200005283831830),(237,139104394649649),(238,9335115470120399896733),(239,2940954),(240,53332488142865),(243,11807055750379109621815),(244,64683139704580399499280409),(247,9298122867041077305433),(249,129757875617906),(250,1116992773347090489),(253,35737886392346),(257,72544035116049205081726998),(259,1080964527627829306),(262,1099002566376079474),(263,1080981568514555993),(265,11289920815357093109778),(266,14430134386),(267,102816619585650),(268,100617327632498),(270,15973761229),(271,3800466176732372844561),(272,100067571810419),(273,12618469216075332902937),(274,12618117929805699014681),(275,124258908258418),(277,13208337187767973240879),(278,106115422945456),(280,113643491624268673533354039),(282,2072733),(283,107295856132375647535620130),(289,16107307089),(290,9150449853955188408377),(291,999917328065020018),(312,1139540461721452699),(313,1040455773099319471),(314,1017931725836279922),(316,97863179329587),(322,9150404801458388541468),(328,74960485185570016083058752),(329,139104395690160),(339,4464621029226292314160),(341,1139532765609566362),(346,1540287703315832914),(350,623996741539576004203577925746),(352,139100771729565),(353,12618009843414642122777),(357,292766964886224918),(358,105565599457344),(363,7895909108658951888924),(365,1292595222442278960),(366,842270994436988975),(368,30239925518358),(375,436899746758737942),(382,53332153016342),(386,15973564593),(390,8523413698177427456135),(394,1121496924475826326),(398,3800425643785635577926),(399,74055451198996003905839258),(400,8191178623677325320289),(401,15504007282),(402,842271545871089778),(405,12987070844371909402653),(407,508942495779250218),(408,7084369427270908559424),(410,544965794837250073),(412,134705409843314),(416,181424519471114),(425,139104933027954),(427,139104664330354),(429,1139531666433908850),(430,14295916658),(434,96723363809152957745594416),(435,122608500039855),(437,16980369585),(439,14161174642),(440,896319142465953906),(447,136905641074802),(451,118211057238130),(452,15436898419),(453,1017928977057505394),(454,67102836166825372690341910),(455,1017935575871864946),(456,1139547061341667443),(460,6936818045460558168178),(461,193521630584924),(469,139104060350578),(478,1139547609486778482),(481,4464634536726975143992),(485,1139528916983570547),(487,12550627462),(488,8486344548204064129138),(490,999920074092601458),(498,6863013045421294633075),(508,9335052412577918435442),(516,1017916329385050226),(517,132505379938449),(518,136903762043084),(519,119311441690777),(524,139104865443955),(528,118761685311602),(531,139103188000955),(533,66526292623385),(536,8781501462231469383835),(550,842274297670066290),(552,105565599539264),(557,56630755123225),(560,846779546565165170),(561,1139547610761625714),(565,1098993770350174322),(568,8338874179505261527154),(569,103366643867762),(572,139101174235281),(573,9298275991627162722397),(578,118207835979890),(579,129755929460851),(584,136355616964783),(585,1540297598853333017),(586,1080990361923018823),(588,8855274904080005603375),(591,1139547610426032242),(592,138553901662310),(593,999920076105867378),(594,9335174027361587183730),(595,846779546498056307),(600,134155922456690),(601,999920077314154653),(603,139104395952285),(604,9298239982621621100591),(607,124257096065138),(608,1117010367815245913),(616,120960709116018),(618,9335174029561080512725),(619,15237537589268316872726),(620,139100771770482),(626,842273747041992818),(627,9150422813660022513722),(630,846779546565034098),(633,102816619380850),(638,16175087803),(639,86744892178375571109584952),(642,139104396001469),(643,138548666589208),(645,999920070468231223),(646,1139532765609918544),(656,93696068076206599713513494),(659,1139513522277138547),(660,75263823593769874975285383),(661,13758840947),(662,120960776331378),(664,1585333595798208599),(665,102266796138550),(666,12483534963),(667,102816619257970),(670,247725469846421526),(671,292766414593712170),(673,213864340357195),(674,1117024663345430617),(675,62128917135382),(678,127006143799410),(684,8486502173637977514081),(688,62126769528879),(700,224308694499386),(707,9335137990867450216649),(709,13208332681419566800943),(712,508963389251977303),(719,1135033562417520711),(722,136351925076083),(724,1747451634491129890),(725,282280554242613596177530372114),(728,1842027226665910306),(730,508942495980576794),(740,842273747645841542),(742,3547417),(743,37783396411920546150154262),(751,1805998429646946338),(753,219910647988282),(757,36574175471427284195876889),(760,3186987),(762,19193585689),(765,3481903),(767,4169432579003291918374),(768,118209782145162),(769,3186995),(771,1292580925569687590),(776,544983388030206007),(777,3547447),(780,995407130697097386),(782,9298023790046486437952),(784,4464621029226963206169),(788,3547457),(789,138555109621880),(796,3285347),(803,5369315354),(810,74962256289195867029110840),(813,106115422896285),(816,62128917250070),(818,16980345019),(822,122060556353741),(825,1441187618846343197),(827,8486502191233452327059),(831,4464621029225822470182),(832,9150670557827942711496),(835,126458267099283),(837,463901551636111385),(841,62128917250118),(843,86749762600709384699387960),(844,12550815898),(845,122059347435603),(847,12618099930801560543254),(848,1117010367815032890),(854,4464630027627306311705),(855,16174915754),(856,12483190880),(861,4966629402),(865,102264782872600),(870,95665095450683),(898,1974487),(911,1139547059998621724),(922,8855473083357954695207),(925,3800470679780097130543),(927,1080966175620202523),(928,1818670),(931,9150621010532305518689),(932,15168135343),(971,47834259308599),(1008,13623672858),(1010,3383583),(1011,2629919),(1014,56630687973431),(1015,1540287703248683063),(1016,1117019161626460249),(1019,2941215),(1021,130873119857255742324539417),(1022,3449209),(1023,11745239179),(1025,36574286124867380446683161),(1027,3088406),(1029,138555110105305),(1030,3383599),(1034,4464634536726706651192),(1037,2891798),(1040,12953542810),(1043,4464404832802530803734),(1048,3547423),(1052,8855473062466562695215),(1053,226506979418200),(1055,183626025934918),(1058,1441214007528063023),(1059,157783073046566),(1063,508942495779250214),(1067,508960090113105975),(1076,1139543212849643722),(1078,35738154827798),(1079,3514721),(1080,4169401058205087760431),(1082,3481935),(1084,3449143),(1089,1071959527396614283),(1094,2398346976349900914710),(1095,1544765462205054998),(1096,30790016876566),(1097,3449175),(1099,1292581477405999126),(1100,3383639),(1101,8781690634857973473415),(1108,1116998272919207993),(1112,16980353224),(1113,1117010367546597430),(1114,2892119),(1116,1116998272918749241),(1124,8194885791725961331987755015806998),(1126,4827785482278861670450123669446678),(1133,3383631),(1135,508960090381279257),(1142,252231818252861462),(1143,48384350666774),(1148,139104395796656),(1151,35737886392342),(1153,26391433494550),(1155,1035930179346415643),(1158,3481969),(1160,15973564605),(1162,122056126128203),(1170,292766964349526058),(1175,13872496542762075086873),(1176,13208332681418425950255),(1183,12322934004627232448586),(1184,139104597450972),(1185,1139532765609935048),(1191,3800277004654618165270),(1202,19193847833),(1204,3449191),(1207,1071983720075436198),(1209,13872496542762007986201),(1210,8486466144289054720050),(1211,4612231005115496538168),(1213,122059885076619),(1215,2250768520160596934678),(1221,106115422830746),(1225,508966138500882524),(1227,139103120760986),(1230,1585320401323089945),(1231,999917328870744214),(1232,106114617417881),(1235,227053110976534),(1236,16980541660),(1239,122059885224090),(1240,124259780763823),(1245,1441220604597829661),(1249,139104395853969),(1255,157786428866640),(1256,53332220182554),(1260,139104194674893),(1264,4612122915974116999197),(1267,252231819058167830),(1272,1585335794821431325),(1273,2809878),(1274,48384350765078),(1275,436897547735482390),(1276,999917878962176135),(1278,396364600662482970),(1279,193522167455817),(1281,123616834470152191827386402),(1284,19193847863),(1288,157236001693722),(1294,9150666051479267958950),(1304,75264635318068610969821394),(1306,1585335794821365789),(1311,1974494),(1317,436896997980028953),(1321,98416425255046),(1322,175934276116540),(1328,596759038729620380977033912376),(1332,1040432130444902538),(1337,238048629981240),(1338,130857051963501),(1340,15973761226),(1342,14832697501),(1345,103674724075314193145274424),(1351,118207768879242),(1360,98412129615927),(1367,1085473625686147217),(1379,183625354764368),(1380,1585333595798167632),(1382,1504264404861722711),(1398,1949911),(1415,8892402614601480544361),(1416,136903761952921),(1422,1139540462862344349),(1427,1504258906900848657),(1448,102816284008602),(1451,4464548965583463874585),(1453,1441220608355999797),(1455,122105197422654854925770786),(1457,106115422830749),(1463,48384350666777),(1464,62128917250122),(1470,8006855301971831169081),(1471,1139532765609918618),(1475,4827785482278861670450123736801302),(1477,114912589840528),(1481,8486502191235264069766),(1486,64684099083895969310842941),(1490,1040449725651321031),(1503,1035927976296177703),(1516,463919145969926218),(1517,16912957536),(1518,47832514355250),(1521,183626025934922),(1524,12323506031599903498314),(1526,8781492448984833540251),(1529,824256600088977543),(1532,1035945574924869696),(1534,124259780747418),(1541,139104194674875),(1542,16980394159),(1556,16175087791),(1557,1441218405574606903),(1559,1121502422637977753),(1568,963872585039691799),(1572,13624295558),(1579,136349643120727),(1582,136353804386393),(1588,102265051635847),(1590,1818799),(1594,15503966383),(1598,1080963972637270070),(1600,193521630584920),(1604,1135033558256771143),(1615,819740354534367366),(1621,1139543211641413819),(1623,1139540462258323611),(1634,999920077112828061),(1638,106394770402078996147478615),(1641,842274297670353043),(1643,118211594469526),(1649,1139544862049951931),(1658,122056126210131),(1659,27717673030),(1670,1139516821147631786),(1671,139104396001450),(1673,117659959230487),(1674,8486186851289478258711),(1676,463901001410535446),(1677,9150620988537844391975),(1681,62128917282838),(1695,122601989398551),(1700,1139543210836107409),(1703,123617277192009961460531234),(1716,206716307021912),(1721,1396207697397170198),(1722,16175055023),(1736,309521583406453126157295878199),(1753,29058850871),(1754,23690141751),(1756,4612077867332855586845),(1762,25841342136342),(1768,16980074650),(1777,1532061),(1784,824242854582960266),(1785,1121528814340046993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c33480fd03b1 0x274073c469102a 0x5843e587ad04be 0x24c3af80cb016a) (w 0x39a04ec45f0f42 0x39e3d0875f0196 0x144c0a781c3155d 0x1dca07ec37b02e2)) (q (w 0x39c0838253045a 0x268438e80fd13ee 0x1d7c06587ad0b42 0x1aca07ec1ff0f42) (w 0x126c2b280ff9b66 0x994073837b0a2a 0x1e140ff80fd0e02 0x1eb43d085a1013a))) (q (q (w 0x117c05a81610f96 0x76204ec0930ebe 0x175c4fa8bdd0a4a 0x5438085f504ca) (w 0x215c3e240e78196 0x1eb43d080e7013a 0x117c05a81610f96 0x48204ec0930ebe)) (q (w 0x32c04e87bf0302 0x2d43e580930ebe 0x24e22f87a10f5a 0x23204ec2150871) (w 0x9d4056408d84ca 0x1f140498a3e816b 0xec3c2821705ba 0x6ec21840e78ee6)))) (q (q (q (w 0x13dc0d6829b16a2 0x1dcc10b80e70316 0x3f604985a281cf 0x85c22683990499) (w 0x39e14180e68207 0x4963d080cb0305 0x3140c584f701f9 0x1cc43db8ac70c96)) (q (w 0xec3c287a1070a 0x158a062c1250ebe 0x50a07ec25f0a42 0x4961bc8301120e) (w 0x21bc1ef8cf508c9 0x5c630f86271132 0x30a0bac32308e1 0xfec4e7417f8706))) (q (q (w 0x1bec24a82248303 0x64e1bd89d08323 0x1dc427388030dd9 0x2dc152886c8337) (w 0x3ce08b80f28363 0x1320ddc2fb048d 0x267c17c41c3881e 0x33c02841c788be)) (q (w 0x1431f834080a3 0x33e05a80da800b 0x73e1bd886f00f5 0x121a0eac66713e1) (w 0x16342128031034e 0x7fe22f8c5d06a6 0x7fc100c6650061 0x117c62e86f503de))))) (q (q (q (q (w 0xe2453a899283ff 0x22c425684ab041e 0x15ac24d85a1084a 0x7bc0ff89a90882) (w 0xfd422f8c5d0dea 0x1640dc84608423 0x43202cc2bf0b2e 0x7fc4d48211084a)) (q (w 0x117c62e85a103de 0x6942e4410d8dea 0x4342bd8506834b 0x117c0188c5c8373) (w 0x10cc488847283df 0x85c2d081ff8d32 0x86e0f781b90423 0x1b1c6f98d23041d))) (q (q (w 0x317437a85a103c2 0xdfc22f821b1a26 0xb5c225827b0ade 0x7bc10d83f51bc6) (w 0x43422f8c5d0372 0xc8c07641e18dea 0x348c107819509fa 0x78404082b70316)) (q (w 0x16846f182d70896 0x1bac689810d0dea 0x117c0dc81ef0436 0x37e06f8dd0821b) (w 0x6960d283cf0d31 0x24a06fc0df03dd 0x37e06f81b98ae6 0x6a02cc35300b1)))) (q (q (q (w 0x117c1fe80110422 0xb2a0f0c0df021a 0x40408b82530356 0x6943bc8699089a) (w 0x6ae049803b042e 0x3b2107c25d1b71 0xadc0c580c7032a 0x83c3bc80811316)) (q (w 0x1d4c6f18711034e 0x168402c80930356 0x7843ca810d017e 0x117c62e80df03de) (w 0x8fc105827880b3 0x512040c16d0b16 0x8613780210d2e 0x6c2b984190f41))) (q (q (w 0x2843e140df88be 0x199c03d8c8106f6 0x1eac4b285a10fca 0x2862b9809300b2) (w 0x26741e184d70ccd 0x224c34f897281db 0x175c4b2410d8ffa 0x43602c826f021a)) (q (w 0x225a050c0570142 0x6ae3de89650602 0x48407684411505 0x1ac41668085027a) (w 0x24a042c57700b2 0x6ac04285730832 0x24c01d80590142 0x106462040858ae6)))))) (q (q (q (q (q (w 0x15cc2bb8093010a 0x8ea042c45f01be 0x22a443c88930212 0x1d744b281670bae) (w 0x15dc68980110ee2 0x1ab41328bdc8143 0xa443bc40ed8a66 0x2840768167021a)) (q (w 0x4468985730126 0x21622f8059010a 0x189a050c37b14c1 0x136c0f38a61039e) (w 0x6a40f940ed8b42 0xe74235410989c6 0x1acc24989730a76 0x9bc10b87fb0cba))) (q (q (w 0x1fc33087c2821b 0x38c3de413d8b42 0x117c3cf80bf027a 0x6a60428059027b) (w 0x1dc40d485750125 0x62c15288c88353 0x43c08b81ad09da 0x11941c0847b01f6)) (q (w 0x1f9430f866700f6 0x1e0c39787b512ca 0x117c3cf80bf0076 0x1640d4813d0126) (w 0xc34204407b810a 0x6c29b82170646 0x4140c9410f88be 0x8426d80b914c2)))) (q (q (q (w 0x15ec160870f0af2 0x1c9c005801b0b42 0x2d5a005c26f08be 0x45c5ce81e90afa) (w 0x2c04989e10e1e 0x43c3cc86210f36 0x21400d821700b2 0x117c01d877704de)) (q (w 0x201c2b1400b80f6 0x10ac1ce84b10a76 0x15c010c0bf04de 0x115c4a0405780b2) (w 0x102c40a805d0a76 0x136c1d58a6106f6 0xe0c09840b98b42 0x115c541410f817e))) (q (q (w 0x1254016873f07c2 0x43c016c0bf04de 0x9bc05c8057021f 0x164042807b0016) (w 0x15c11a804280af 0xf0a02bc0850076 0x9bc4bb8b570afe 0x15c0498451027b)) (q (w 0x2c03d803b00b2 0x62c08b818480af 0x43401580430032 0x1ec01d808500ae) (w 0x226c17c400b8016 0x12fc4ec8357001a 0x168419181090962 0x41c22b87108057))))) (q (q (q (q (w 0x1e541f0813f1506 0xac3d2405788be 0x10ac1ce80570602 0x2fc086876717b6) (w 0x117c3ca808500b2 0x2c3bc87ab04de 0xa34447400b8076 0x175c17d8a110586)) (q (w 0x168419181d9119a 0x8ea015c2650182 0x1aa402bc613134e 0xc8c5c3407b8d66) (w 0x1194009808c817f 0x184c33380e5047a 0x197444c810b0b9a 0x4e16189fd1496))) (q (q (w 0xb2046c5a1017d 0x4c401080b90706 0x21402c81f5030e 0x1d7422f8d130022) (w 0x19843ac402d8016 0x3062d0807f017f 0xdec1c18d490eb1 0xc0410f8a4b0d9e)) (q (w 0x394060875681cb 0x61c042802d0e9a 0x2c22f80111a26 0x270c3e1402d80b2) (w 0xe141c180930dc2 0x1dc4098857506f6 0x3b4010810e8183 0x30402c813d0126)))) (q (q (q (w 0x344c008808503ea 0x86016800b08be 0x168403f88570f85 0x1f0a060c5750126) (w 0x1b841bd83831a92 0x1ef4180821f1496 0x1dc42ba80930182 0x23c11140c18f06)) (q (w 0xae132802b011a 0x39604781210ed5 0x99424a872b0025 0x19c402b86668027) (w 0x35a400e80131902 0x99401580e500f6 0xbec5b740138af6 0x4c04b8265011a))) (q (q (w 0x4402c80210182 0x2c042845f1a26 0x13f405f4013805a 0x38c3ab40218646) (w 0x4c0428021005b 0x117c00580111a26 0x20ec3e1402180b2 0xac4b2807f0fca)) (q (w 0x6ba015c5a10af6 0x282202bc02b1542 0x23c076819109fe 0x15c0d5813d0126) (w 0x44042805903ea 0xa0c005845f1a26 0xaa02bc0210026 0x344c008808500b2))))))) (q (q (q (q (q (q (w 0xae010800b08be 0x8fc161816300e5 0x82c2eb88791126 0x21401581af12ca) (w 0x2c22f8d130022 0x2fe4161402b8042 0xa0c2bd8167011e 0x1ee22d877c80e7)) (q (w 0x199c32d832b0e29 0x38c4ba87e50416 0x99403d801112ca 0x117c00880730126) (w 0x16402b802b0356 0x117c6898011010a 0x4e01080130016 0x454112847f0f49))) (q (q (w 0x21e444981d90aca 0x512010c2650ffa 0x1d4c3d580210bae 0x21402c8d130026) (w 0x2e22f800b0022 0x4e00584190d85 0x21e444980fd07bd 0x4c28340218ffa)) (q (w 0x27cc090402b8016 0x1fc33086fa80af 0x1642d080570df2 0x1bd437f845f0de6) (w 0x35466940738016 0x341c5846b014a 0x1134081824d01ba 0x48203dc537042e)))) (q (q (q (w 0x25dc37c8465116a 0x85c03d8253035e 0x16403980930176 0x1bd422f86f30dfe) (w 0x1bea039c02b0016 0x76403f86691902 0x24a042c0570df2 0x1bac45480850b9e)) (q (w 0x1642d0802b00e6 0x1bd422f86f30dfe 0x29a2015c00b0dde 0x270c37d40738212) (w 0xdec1c283830d8e 0x86403986f90266 0x164129818d049a 0x2dc00586f50de6))) (q (q (w 0x4c22f802b1a26 0x12fc0be800c80e7 0x1684191807f0212 0x2e4140807a810b) (w 0x1bbc37a86ff00b2 0x117c0158d130016 0x1bea039c0730026 0x21437c80730b22)) (q (w 0x1bd437980590026 0x117c0158d130016 0x1ce00585068027 0x1cc129807b0175) (w 0x1ee005845f1a26 0x1b9405d811709e5 0x24c039807b13c2 0x1bd40158d130026))))) (q (q (q (q (w 0x2c377845f00b2 0x269c6b98a1c8027 0x320433886670c26 0x1b0c191807f0df6) (w 0x168468980570df2 0x1bac37986ff00b2 0x59c37686f50076 0xae005845f0026)) (q (w 0x1b941c280f30d8d 0x1f94333832b08d2 0x1c0437f80bb028a 0x1bcc02c86f51a26) (w 0xac009803b08be 0x2784387400b8016 0xc4005401384a6 0x1ce21382008057))) (q (q (w 0x1ee0dc802b0016 0x2c1a98ce30949 0x117c008801b042e 0x113408b8012810b) (w 0x21407381a50d32 0x6c10b80590f2a 0x117c3bb845f0022 0x85c0ff401380f6)) (q (w 0xae03d85a10056 0x117c1a982bf00d5 0x75438340858016 0x1644b28de30fca) (w 0x378c0388042811b 0x24c0468071834e 0xac018827b010a 0x4e03d800b0026)))) (q (q (q (w 0xc400980710ea5 0x4e005807b0056 0xc42b980730125 0x2c0b3803080e3) (w 0x4c0dc807388be 0x69c0638bfc810b 0x214047c0310646 0x59c04940858016)) (q (w 0x94c4f340978ae6 0xa6c182820b045a 0xadc0d381010866 0xc42d08821011a) (w 0xec0088d130016 0x4c039809308be 0x1e94180818e80e7 0x16404280730ea6))) (q (q (w 0x117c009803b0022 0xec0fb80b08027 0x1ec047800a80e7 0xac68988ee8017) (w 0x16400586f90602 0x2e009845f0de6 0x13042b9841902c1 0x3341f2401388be)) (q (w 0x19c44188145016e 0x106410386b11902 0x2c00a8179037e 0xae2b980930aee) (w 0x19a40f38c810ed9 0x169416680210c46 0x24c20c85770a66 0x106429940598ae6)))))) (q (q (q (q (q (w 0x15cc04980590196 0x32c010862280b3 0x22e43a98767008e 0xac02c87ab0ef2) (w 0x15dc009800b002a 0x11a009c07101be 0x49a010c1450fce 0x2c00a8749181a)) (q (w 0x1b3a009c0130712 0x55c0e9402b964e 0x11e4093404782b2 0x4c0058027029e) (w 0x2c00a80131342 0x4e22f8013012e 0x3411380a700ed 0x9f460680891016))) (q (q (w 0x4dc074842f0106 0x29e41398c29041a 0x4c22f85a10646 0xc40058027002a) (w 0x109418f855680b3 0x26c460684cb0866 0x29e40d18273041a 0x4c22f85a10646)) (q (w 0xc402c800b002a 0x1f9446d812480b3 0x704129813b0c3e 0x109410c859b01d6) (w 0x1334033800d067a 0x68c27180830ffe 0x4c2d080270086 0x117c00d800b002a)))) (q (q (q (w 0x1b82021c23500b2 0x1a8434940718306 0x2f6c0b5859f0aea 0x6c00580150922) (w 0x1de049805908be 0x32c04a40438086 0x541b580b080f7 0x226401b40838016)) (q (w 0x10c02c8082810b 0x13ca021c03100ee 0x2fcc00680598232 0x540098217025e) (w 0x4c2a640778016 0x3ba041c00b002a 0x6040a240898b42 0x8c044408d870a))) (q (q (w 0x19c03283248047 0x10a032c0130112 0xc9434c40838106 0x3bc0fc806717da) (w 0x4c2d0819f1106 0x42033c00b002a 0x23e22f807700ae 0x236c1c286671591)) (q (w 0x1d5c033802b0d9e 0x10c03b80110eba 0x1ef2015c08308be 0x23c36d406780e2) (w 0x1dc0088067011a 0xa94308406788be 0x224011829b0032 0x4c0d6806700ca))))) (q (q (q (q (w 0x32c041800b002a 0x10c03b80110056 0x34fc010401988be 0x643bc87531172) (w 0x10c03b800b002a 0x20c0d0800a8033 0x6600c804300ee 0xb92010c6071411)) (q (w 0x9c0fe814f02f6 0x2c00a80130b42 0x268400a40138032 0x4e00980190016) (w 0x4c03489a100b9 0x4e00c800b002a 0x2c00a83670031 0x1004054400b8026))) (q (q (w 0x560058c6c8027 0x35d200cc00b147d 0x111c23340238016 0x534029402786fa) (w 0x9c13385b10057 0x17600a818a8087 0x189c000886f1591 0x44440d40018706)) (q (w 0x19609181050736 0xbbc4fb84050225 0xcfc202801280cf 0x19c088864713a2) (w 0x7c450185a900ca 0x4e61582d5055e 0x13d4032c00b0b45 0x15f407d80f480cf)))) (q (q (q (w 0x19c435989ff0a62 0x1c627a807e80d3 0xe3c1ae812d02e9 0x1d9a03bc00b0646) (w 0x472041c7710a62 0x2c63a408983d6 0x24e0808484811f 0x1caa04bc4850035)) (q (w 0x2ca052c157039a 0x1c7c21d40a780ce 0x2a60058101020e 0x7ac2ff816307c9) (w 0x15640c5800901a2 0x17ac376849d0332 0x2c3b6876b0706 0x1d2c12280128013))) (q (q (w 0x14d438480010012 0x1da42d2857b0706 0x19c053876d0e46 0x1b8a000c6b10aee) (w 0x40934009818a 0x79c0194001859a 0x2c06c85588027 0x1d9c2c38172814f)) (q (w 0xe1c5bf80b7067a 0x1dcc0808215090a 0x35c2bc40b18016 0x156400787230e12) (w 0xcf418e400f8016 0x115c155843b073a 0xc0408083fb001e 0x1dcc3b580b10036)))))))) (q (q (q (q (q (q (q (w 0x43b887670016 0xfec349400f80ce 0xfec0b881e68167 0x1dc43b3800b0196) (w 0x8c205cc74b0036 0x1db424e876701fe 0x6c007874b0172 0x1dc43b9876b0162)) (q (w 0x3e080800100ce 0x1212058c457096d 0x23e41fc40b9814e 0x24940f1800b132e) (w 0x62c14782890202 0xce428240c18046 0x31e26d89410b36 0xd4380814900c1))) (q (q (w 0x110453e8b570726 0xe7419e8bd8806b 0x4d401a84390876 0x2e403a801b018a) (w 0x1efc14481010ab2 0x1eb400581070e3a 0x93a01ac0c10f96 0x192c068862914aa)) (q (w 0x1eac01f893f18ae 0x62c00d800d02ee 0x158404e83d5073a 0xcf41a384570556) (w 0x1ef4054871b0f86 0x2c14481070202 0x241c0db8716807f 0x2dc45ec87b880c3)))) (q (q (q (w 0xaac21d839d067a 0x1d400d806108ae 0x41c08085590172 0x15843d340618016) (w 0xfc03080150316 0x1f142b08740807f 0x40338035007e 0x25a01ac00b001e)) (q (w 0x223401fc0b70196 0x25e142870700c3 0x1f2c0c3825f00c1 0x1eac43a893e80c3) (w 0x32c18083e30cb2 0xcf43de87c30eba 0x30ac63e8ac88153 0x197444c86290cce))) (q (q (w 0x1d4a060c3fb006e 0x2a4060807b104e 0x10ec04e839d0036 0x18422b82ab0162) (w 0xa341448035012e 0x19c080800f020e 0xb2a007c00b0002 0x161c340403592fe)) (q (w 0x1432030c00b09b6 0x2c2c3806106f6 0x12f40ee81c6812f 0x250c15281390686) (w 0x267c0558c2b1162 0xcc0568485009a 0x1d9a054c00b042a 0x8543b88153014e))))) (q (q (q (q (w 0x2c0bf40ab8016 0x13340f180f88163 0xdec26d84ef008a 0x176419e887506ee) (w 0x8c0c581430d76 0x1dac055801b0602 0x57431c85e28183 0x50c2eb896902b6)) (q (w 0x2ac00d83010182 0x10da055c7710ed6 0x6d44588b8b018e 0xeac27788f9008a) (w 0xb4a022c00b09b6 0x112060c53f050e 0x1f9430f80c103c6 0x4011818b0286))) (q (q (w 0x19c000800f0156 0x7c00a86cc8183 0x1f0c2da8740803f 0x15141ee40c58016) (w 0x2fa419e8437073a 0x62c2b0814b092a 0x7c00d80c5002a 0x176443a85d71126)) (q (w 0x2c0a187e50cce 0x3c03380c10156 0x1f84268401f8002 0x267c1f98a7d05f6) (w 0x156405c80a718d2 0x1eb4053c00b042a 0x14c434d82b48157 0x1d6005855900ea)))) (q (q (q (w 0xc0435d833d0f5a 0x224c33380ab0036 0x1efc0a185d70fca 0x4033801f0f96) (w 0x85404b401f801e 0x22e402d871a812f 0x142c01a844108ae 0x50c04b801b0196)) (q (w 0x1cbc3da8001001e 0x1d743b880670f7a 0x1d4a02dc00b003e 0x79c03d87570242) (w 0x4c00d85d71126 0x19c00087e50c3e 0x85403780608027 0x400e809480df))) (q (q (w 0x3c02d80130282 0x22c41ad4013803e 0x2c10a899f00c2 0x18603d801a80b7) (w 0x1eaa02dc0b700b6 0x1db2055c7c30162 0x2dc01a87670162 0x187c055825f0152)) (q (w 0xcc10a81430fca 0xfd4220852c8153 0x1eaa055cc810736 0x1ef43e18301107e) (w 0x176443a801300ce 0x1ee205cc00f0282 0x3061fd81211902 0x1d9c3a988b90069)))))) (q (q (q (q (q (w 0x224c33380b90182 0x1ec0a085d70fca 0x3c03380a90036 0x4e0098001003e) (w 0x18c33886290ce5 0x1344220845508ca 0xfd420787ad0686 0x2f400d8701009a)) (q (w 0x97c01a80b70196 0x4c3b987cb0ebe 0x3e000800f003e 0xe1c34380d91891) (w 0xc840eb4013890a 0xcf403a401f8016 0x224c43a866706f2 0xd62eb85d90fca))) (q (q (w 0x161407d8b5f05a5 0x199c5ad808313fe 0x1dc439187690c3e 0xad2031c57b17b6) (w 0x236c44c8379122a 0x1db400f818b00c6 0x1dc45ed86a10166 0x4c00d859f0ed6)) (q (w 0x4e005857b0202 0xde41a580490009 0x29c3b84005958e 0x3c009857b17b6) (w 0x50a00fc0670002 0x1dac3b88bdb006a 0x4c00f801b0b3e 0x4007857b00ce)))) (q (q (q (w 0x1606480048027 0x4e00785750025 0x7e06980510019 0x2ec0cd857f16ad) (w 0x1dc42bd8767003e 0x2741a384410e96 0x3c0338485070e 0x2c08080130002)) (q (w 0x1d9c3508d90803f 0x7c024c01b0ee2 0x4c122874b001e 0xfd4210800c803f) (w 0x5bc2d585630116 0xac42bf81690ffa 0x23b44f385d702aa 0x3c2bd81410596))) (q (q (w 0x1dac3b887230ed2 0x400f82450e96 0x1c2200fc0670026 0xd0c4f084d108aa) (w 0x1bb41fa840f0ece 0x7c05b80bd009a 0x9143a5800f0002 0x1d2c12280490026)) (q (w 0x3c2ba8013001e 0xaac22b80c6801f 0x404083870b0016 0x2fe401a40138ec2) (w 0x1e0c04b81430036 0x1e1400980670efa 0x400787610aea 0x484576801a803f))))) (q (q (q (q (w 0x16c0a085d71126 0x15d43c28013003e 0x1df43c1876109de 0x3c3bc800100ce) (w 0x410a80b08027 0x4a400d800f0efe 0x1df43c1801301c2 0x6007877900ce)) (q (w 0x18fc1bb82ff00a9 0x151c2ec834110ea 0x6cc149400f828a 0x28c2009c5051a1e) (w 0x2c10a8353077a 0xd6005866c803f 0xfbc1f883a51749 0x15dc376852b081e))) (q (q (w 0x2dc06580bd0036 0x7408f40498016 0x150c020401d824e 0x1124222833d0136) (w 0x7423383750882 0x1f9443a866713fe 0x14d438481450bb2 0x1242bb87690ee2)) (q (w 0x6a00ec00b0d62 0x7405b80cb009e 0x74c145823e8083 0x25bc10e82f88093) (w 0xc8c03b804902c6 0x1260c5803b09ea 0x15601d83230159 0x1a42788b0f015d)))) (q (q (q (w 0x1b441bd811f076e 0x2b241ef8c81069e 0x6c3508083011a 0x1dc43b389ff00aa) (w 0x17ec33380490ed2 0x20c43fe88791126 0x5142eb85d90fca 0x10400e847d011e)) (q (w 0xec299801d8062 0xec00e80950083 0x61c03880be8093 0xcc3a988b30092) (w 0xc401d801d0082 0x51c1458846803b 0x115c58e40418a7a 0x1284090862a8093))) (q (q (w 0x40401f40558062 0x1a633380aa80c7 0x5144a787e50f72 0x224c33380c080e3) (w 0x253c2eb87e50f7a 0xc4038801b1412 0x15dc1478063051a 0x1c44a787a480e3)) (q (w 0x15dc146828f00c6 0x103c024870080c7 0x29f42688035097a 0x31a45c94071842a) (w 0x134038c99f00e2 0xec01f80ad042a 0x6c05b80bd003a 0x15d42bb800b0196))))))) (q (q (q (q (q (q (w 0x1040558734807f 0x5043f286670aee 0x1040608d1a80eb 0x1f9433385d71126) (w 0x62c03a801b0282 0x2efc02040758062 0xec031803f00ea 0xfe00e80150316)) (q (w 0x6c459807b0cc1 0xfc3a987590066 0xfe01d85770062 0x102031c01d00e5) (w 0x24c030407382da 0x128203ac0b70076 0x253c25e89070092 0xec01980ad070e))) (q (q (w 0x1de080818b003a 0x1ee250894f030d 0x78c483873b0e0d 0x4c022804908da) (w 0x1dc00d807b09b6 0x1d40c5801d0076 0x15dc083828d051e 0x85405e80708027)) (q (w 0x12140268033015a 0x2c05b801d0076 0xec03085770aea 0x1cc25040618aee) (w 0x1bc104804480e3 0x7401d803300e2 0xfc0c580310aee 0x154102804480df)))) (q (q (q (w 0x15dc00e806f0036 0x1840a085d71126 0x4e01f80630026 0x62c5df805b0081) (w 0x12438881070046 0xec3a98bdb09b6 0xfc0188577003a 0xe407b40138026)) (q (w 0xe9424c82f9029e 0x2c42ff840f075a 0x1d9c29a811f0a56 0xc43b8876d093a) (w 0x1dac00a818b02da 0x32c00d80b7003a 0xec3a580bd0dda 0x6ec33f40238026))) (q (q (w 0x32c00d8023023e 0xc43b88767016e 0x540c5816d0eda 0x4c3b5803b0e96) (w 0x3a011c00b003a 0x151c1dd834d0096 0x47c69186611b8a 0x1db43b387690046)) (q (w 0x1d2c00a818b02da 0x74009876b0076 0xe241c88126801f 0x1abc0e140158062) (w 0x17642fd81d3032e 0x35d40c5816d0286 0x6c37680150126 0x1dac05b80cb017a))))) (q (q (q (q (w 0x3c01d874b003a 0x84a00dc00b0026 0x180c11f819d0006 0x175c2d488790be2) (w 0x5146e2825904c6 0x18c0c5816d1122 0x1c8c3b4801b002a 0xec3a5801d0ed6)) (q (w 0x3c00980310ee2 0x7b40b681d08007 0x3e38b86c90e2a 0x27e2009c00b135d) (w 0x2c4a140158016 0x760058b928037 0x128a011c00b12f5 0x2c1c640398016))) (q (q (w 0x1060058cc4807f 0x19da022c00b0e8d 0x2c28540498016 0x15600585288097) (w 0xaf202dc00b0311 0x2c06140618016 0x1be00584b280c7 0xf42005c00b0139)) (q (w 0x72402440718392 0x17e0e4805e8093 0x2b22039c1c900f1 0x21a03ac3fb0142) (w 0xc000407787ee 0xe013802a8003 0x1efa000c0310001 0xa0c00040098012)))) (q (q (q (w 0xae5b18000804f 0x2018c1a70001 0x46400040798236 0x20e08b800080f7) (w 0x2043c29f0001 0x85c000408b8542 0x23e15d8000811b 0x2049c2b70001)) (q (w 0xa5c0004095857e 0x27601385e28137 0x2050c0270af1 0x1b4000407180e2) (w 0x29e410800080db 0x2054c6650001 0x8c00040ab8832 0x2b665580008047))) (q (q (w 0x2057cc2f0001 0x343400040b388e6 0xe601c80008173 0x205dc6190001) (w 0x104000403d807a 0x2fe27280008083 0x2060c4a70001 0x302c00040c389da)) (q (w 0x31e2798000818b 0x2013c0270b55 0xdc400040c985ba 0x3462938000819b) (w 0x202fc05f0001 0x59c00040d58a6e 0x36626c800081af 0x206ec44d0001)))))) (q (q (q (q (q (w 0xf2c00040df832a 0x1be037800081c3 0x202cc0590001 0x1c00040e581ce) (w 0x39e0818000800f 0x1c1a000c1c50001 0x3a63ae875f0656 0x2b241fd80850ccd)) (q (w 0x2143f687bc810b 0x18400640858486 0x21a030c215016a 0x1fbc3de4087812a) (w 0x4401b88b307f6 0x2600487ac806f 0x1e603d80790019 0xe61b781bd0071))) (q (q (w 0x243430f850906c9 0xcc205ac5d90fca 0x21a075c01117f2 0x32c68c40878062) (w 0x15cc3af84b90f7e 0x174043802f01e2 0x14f2043c019014e 0x5b406587970a4a)) (q (w 0xf8a053c75f1912 0x29c3df40818102 0x1742b9802f01e2 0x9c2053c0870202) (w 0x343c26d88690136 0x3b61c4809b89de 0x2b2077c14f08f1 0x2b62778869085a)))) (q (q (q (w 0xcd428f87f1125d 0x2e2077c0ef0df2 0x74c0cb80b98442 0x5425d8cae81e3) (w 0x23c06b840d0182 0x57c0cb80c0802b 0x5468d80ef1072 0x3c40b6807900ca)) (q (w 0x17643fe85fb015a 0x23c03681430bae 0x1ec080838900ba 0x19611080c8802b) (w 0x1ec02e87b90efa 0x21c053809b002a 0x65c06840158712 0x17ec00a816d03a6))) (q (q (w 0x40402e81430bb2 0x2e200ac0a7010e 0x1d62036c03100f6 0x1b43a6805d00ca) (w 0x29c00a80ed00f6 0x2943924015810e 0x19c00a406582b2 0x23fc0ed82d0802b)) (q (w 0x1104020870680db 0x2f8c1cd844b067a 0x32020c6710c96 0x103426a80550002) (w 0x19c02e804901c2 0xbc055802f002a 0x2a405d84868003 0xbe018809509c6))))) (q (q (q (q (w 0x1e8408e864b1599 0x1f143c284b90f5a 0xbc3df87310f6e 0x5401d805d0ae6) (w 0x12000c00100ce 0x6400040058602 0x10c6a782d08003 0x199c00ac00303ca)) (q (w 0x244002402f8c3e 0xec0228778800b 0x116263808a8087 0x1aa02ac3010101) (w 0x254000835304f6 0x7e000849f003e 0x7e00f800101b1 0x294c05180390089))) (q (q (w 0xe1c242802301b6 0x13a01cc001042a 0xe2022c323019e 0x5c0504039803e) (w 0x19402e81eb0002 0x1954422861f101a 0x17401c8017804a 0x1c00f88a90af6)) (q (w 0x85400e40398002 0xe40008045193e 0x15ec0008007002e 0x5e02e801f1152) (w 0x21c43ac87350041 0x7645486550396 0x7427a83230189 0x17400b801118ba)))) (q (q (q (w 0x25a00bc01f0002 0x94022401d8002 0x1df200ec001003a 0x963bc86ef01c6) (w 0x5143f2861f00d9 0x13bc000807e8073 0x11401c8024808b 0x5c00e80111a26)) (q (w 0x1df200bc01f1152 0x76377874d0d16 0x372012c1eb11fd 0xe6021865504a6) (w 0x7ec0cb8101017d 0x1740f58001065e 0x17c0d880e68087 0x1740f5804304a6))) (q (q (w 0x38c3dc40438002 0x1c3d386fb0f36 0xe600080390086 0x40a18101018d) (w 0x6403380388087 0x1d7a00bc01f002e 0x213c68a8bbf0082 0x7401288450c52)) (q (w 0x1c02e8067002e 0x20c005401f8002 0x1bbc46f84410c3a 0x400387790e9a) (w 0x1f940348bbe8017 0x402e81451206 0x1340588b7c804b 0x401280b7042a))))))))) (q (q (q (q (q (q (w 0x4003805d03d6 0x19c00b801f0016 0x199c2d880028017 0x17d413082570fca) (w 0x1d343778785003a 0xe392877b0ef2 0x1be43d780150f7d 0x23fc4488bbf02da)) (q (w 0x5143f286670c3e 0x1bac00a875e803b 0x11c00e87550ea6 0x1f942fd861f0cce) (w 0x5647f81450bb2 0x172005c0190015 0x15437c4015802a 0x224c43c805d04ba))) (q (q (w 0xb4375401d92d2 0x175c00e801f8ea6 0x446898015028a 0x5c02e80030016) (w 0x33466b400380ce 0x35410a8601001a 0x407187770092 0x1de4377877d00ba)) (q (w 0xba005c00300ce 0x20c38886e50e26 0xb4416a82a50186 0x11c3f2861f1376) (w 0x402185d90bf6 0x4038401580ba 0x94c00a401d80ba 0x19c00080e5003a)))) (q (q (q (w 0xe00b80030016 0x37a005c0b10f49 0x17400180bd0126 0x5405886f4802b) (w 0x1c03382150016 0xec01980010032 0xb0a00ac0010006 0x175c44983fd0406)) (q (w 0x1543d2401792ca 0x21e44498969002e 0x4402e89650bae 0x12a00bc0030076) (w 0x1be437a8d230882 0xec00880170df6 0x4400c801f0006 0xc01d80151a26))) (q (q (w 0x138c231400380ce 0x2a3a00ac001012a 0x105410a804d0046 0x240a00bc0010006) (w 0x1de45df87a703d6 0x7e30e8d22803b 0x1ee450487f71261 0xe0c05a4025892a)) (q (w 0x15c424d814503d6 0x7c0f588ff04a6 0x57412a8236803f 0x94016c0211206) (w 0x1dfc39587350f62 0x174000801d003e 0x404330809e803f 0xfd45888343007e))))) (q (q (q (q (w 0x174065801d003e 0x5400b80110006 0x112c0a8401f80ce 0x1c1c3a9875f0eb2) (w 0x7c39087550e9a 0x2c200fc01500ba 0xb6a017c0eb073a 0x15c424d81450706)) (q (w 0xbc0f588ff04a6 0x17400e806700ba 0x440658067002e 0x32c0164039802e) (w 0x1cac39a87b1004a 0x9602e80010efe 0x92016c45500dd 0x19c00b80110072))) (q (q (w 0xc00f802d1622 0x1d640448040803f 0x1d543a687530ebe 0x5402e801f0e42) (w 0x35402c8df0802b 0x4001808d062a 0x7c00c8014803f 0xc547804c802b)) (q (w 0x7e00082150046 0xb617d81df1261 0x3423680d319ae 0x4c00d810100c2) (w 0x7c20784130686 0x1c02880230016 0x540018001042a 0x240a00dc06700ba)))) (q (q (q (w 0x7ac47f825f1a36 0x174065801d005e 0x6c00880250022 0x4200dc01500ce) (w 0x1d5c0f58c7d054e 0x1d4c019875d0eb2 0x402e801b0e9a 0x1df200dc01500ce)) (q (w 0x158a00ec78300ae 0x184411888ff0052 0xbf43de825f07f6 0x5142eb87fd0256) (w 0x1dc1f040258196 0x5b4180822b1122 0xe74031837d004a 0x175c4498969006e))) (q (q (w 0x44065805d028a 0x4406584fb003a 0x19c00a801b0e0a 0x22e45df8890803b) (w 0x4402e80cb003a 0x19c00a801b0e0a 0x298467b8666803b 0x177c04e402580ea)) (q (w 0x136c012826d04d2 0x1c8427780010af6 0x15fc53940258eaa 0x25dc23283c30ce2) (w 0x236c00281428053 0x1633886671062 0x9a400285b100a5 0x943af802904da)))))) (q (q (q (q (w 0x22cc3ab80570602 0x1d543a687530eba 0x1c14008801d0e42 0x5600d801500ce) (w 0x1de43bf861d0735 0x6e30f866705a2 0xa9400d87e50085 0x31c04180d90166)) (q (w 0x6400680dd04a6 0x400a80d500b2 0x103c2298034802b 0xc0008215003e) (w 0x96404c80268037 0x35a00ec2e102ca 0xf200dc0150036 0x960018015029e))) (q (q (w 0x17ec3338a35001d 0x3e50485d90fca 0x60c225800500f9 0x1c8436787570e0e) (w 0x90c0088073001e 0x2bc00c80170012 0x6c00a803b0006 0x5e02e802500ce)) (q (w 0x4c66b81010059 0x34207846d01a6 0x8c005801f00c2 0xcc10a8051000e) (w 0x17400d80030002 0x5401d8067002e 0x20c1ce805a8007 0x1cc121800f010a)))) (q (q (q (w 0x5401d805d004a 0x22cc2c8400780ce 0x2400387590eae 0x4403980170036) (w 0xec02e80250006 0xaa001c067002a 0x3332003c0150062 0x7401040099b6a)) (q (w 0x2efc0658a090fda 0x1e8c39487a50f56 0x9400d80010012 0x19c382801100ba) (w 0xc003803b002e 0x1402b4001802a 0x1d4c3ae875701d2 0x4400d80010e42))) (w 0xec00b80670e0a 0xa8003000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h59 h61 h79 h86 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1218,Z2235,Z3546⟩,⟨Z401,(R (R Z1446 u84 84) u90 90),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z618,(R u39 Z1763 39),(R (R Z2880 u55 55) u64 64),Z3939⟩,⟨(R (R Z965 u81 81) u84 84),(R u39 Z2016 39),(R u61 Z3185 61),Z4076⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1285 u81 81) u90 90),(R Z2275 u112 112),Z3615⟩,⟨(R u65 Z440 65),(R Z1498 u125 125),Z2670,Z3847⟩,⟨Z680,(R u34 Z1813 34),Z2922,Z3983⟩,⟨(R u86 Z1052 86),(R Z2085 u45 45),(R u127 Z3260 127),Z4123⟩⟩,⟨⟨Z194,Z1369,Z2329,Z3670⟩,⟨Z522,Z1536,(R u117 Z2736 117),Z3874⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1877 u45 45) u53 53),Z2977,Z4028⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u34 Z2135 34),Z3359,Z4162⟩⟩,⟨⟨(R u86 Z287 86),Z1402,Z2446,Z3745⟩,⟨Z565,(R (R Z1655 u95 95) u128 128),(R u117 Z2787 117),Z3916⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64),Z4050⟩,⟨(R Z1181 u95 95),(R (R Z2195 u47 47) u59 59),Z3489,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1228,Z2242,Z3572⟩,⟨Z405,(R u61 Z1457 61),Z2623,Z3799⟩,⟨(R u15 Z630 15),Z1780,(R (R Z2884 u55 55) u64 64),Z3945⟩,⟨(R u18 Z973 18),Z2025,Z3196,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R u109 Z2307 109),Z3619⟩,⟨(R u65 Z447 65),Z1503,Z2679,Z3858⟩,⟨(R Z694 u16 16),(R u98 Z1827 98),(R Z2936 u59 59),(R Z3999 u112 112)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u109 Z2096 109),Z3321,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1388 u95 95),Z2344,Z3686⟩,⟨(R u15 Z530 15),(R u86 Z1546 86),(R (R u117 Z2747 117) u125 125),Z3896⟩,⟨Z814,Z1905,Z2992,Z4033⟩,⟨Z1129,(R u98 Z2151 98),Z3403,Z4166⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1407,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3760⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R u86 Z2794 86),Z3922⟩,⟨Z926,(R u98 Z1948 98),Z3112,Z4057⟩,⟨Z1190,Z2203,Z3498,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1248,Z2257,Z3578⟩,⟨(R u1 Z417 1),(R Z1468 u31 31),Z2633,Z3823⟩,⟨(R u109 Z651 109),(R (R Z1794 u97 97) u103 103),(R Z2907 u128 128),(R Z3952 u112 112)⟩,⟨(R u18 Z984 18),Z2053,Z3222,Z4099⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1308 18),(R u109 Z2315 109),Z3635⟩,⟨Z486,Z1513,(R (R Z2696 u84 84) u114 114),Z3863⟩,⟨Z713,(R u98 Z1837 98),Z2958,Z4015⟩,⟨(R u117 Z1069 117),(R u109 Z2109 109),Z3328,Z4145⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1393 u95 95) u123 123),(R u109 Z2362 109),Z3704⟩,⟨Z546,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R u117 Z2752 117) u125 125),Z3902⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1917 34),(R (R Z3013 u90 90) u114 114),Z4039⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u98 Z2160 98),Z3452,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1418,(R u117 Z2525 117),Z3764⟩,⟨Z605,(R u34 (R Z1729 u2 2) 34),(R u127 Z2837 127),Z3926⟩,⟨Z938,(R u39 Z1959 39),(R (R Z3122 u123 123) u128 128),Z4063⟩,⟨Z1200,(R Z2221 u123 123),Z3517,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1277,Z2269,Z3591⟩,⟨(R u1 Z426 1),Z1490,(R Z2646 u123 123),Z3830⟩,⟨(R u109 Z663 109),(R u34 Z1800 34),Z2912,Z3958⟩,⟨Z1037,(R (R Z2061 u103 103) u112 112),(R (R Z3226 u125 125) u128 128),Z4118⟩⟩,⟨⟨Z185,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2325 109) u125 125),Z3642⟩,⟨(R u15 Z513 15),Z1529,(R u117 Z2729 117),Z3870⟩,⟨Z721,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z4020⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2125 34),Z3339,Z4154⟩⟩,⟨⟨Z244,Z1398,Z2374,Z3721⟩,⟨Z558,Z1644,(R (R Z2778 u22 22) u53 53),Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z3071,Z4046⟩,⟨(R Z1177 u95 95),Z2174,Z3464,(R Z1177 u95 95)⟩⟩,⟨⟨Z386,Z1439,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z614,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2850 127),Z3934⟩,⟨Z961,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4070 u112 112)⟩,⟨(R u86 Z1211 86),Z2228,Z3539,(R u86 Z1211 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u86 Z1222 86),Z2236,Z3553⟩,⟨Z402,Z1447,(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨(R u15 Z619 15),(R u39 Z1764 39),(R (R Z2881 u55 55) u64 64),Z3941⟩,⟨(R (R Z966 u81 81) u84 84),(R u39 Z2019 39),(R u61 Z3186 61),Z4077⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1286 u81 81) u90 90),(R u109 Z2303 109),Z3616⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),Z2671,Z3848⟩,⟨Z681,(R u34 Z1814 34),(R u61 Z2930 61),Z3985⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z2089 u45 45),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),Z1370,Z2341,Z3680⟩,⟨(R u15 Z524 15),(R u86 Z1540 86),(R u117 Z2738 117),Z3875⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u117 (R u109 Z1886 109) 117),Z2978,Z4030⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u34 Z2137 34),Z3395,Z4163⟩⟩,⟨⟨(R u86 Z293 86),Z1403,(R (R Z2456 u47 47) u64 64),Z3747⟩,⟨(R Z588 u16 16),(R (R Z1656 u95 95) u128 128),(R u117 (R u86 Z2788 86) 117),Z3917⟩,⟨Z917,(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),Z4051⟩,⟨Z1182,(R (R Z2196 u47 47) u59 59),Z3493,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2247,Z3574⟩,⟨Z406,(R u61 Z1465 61),Z2624,Z3813⟩,⟨(R u15 Z632 15),Z1781,Z2898,Z3946⟩,⟨(R u18 Z974 18),Z2026,(R Z3203 u64 64),Z4091⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1302 18),(R u109 Z2309 109),Z3620⟩,⟨(R u65 Z449 65),Z1504,Z2681,Z3860⟩,⟨(R Z695 u16 16),(R u98 Z1828 98),Z2946,Z4009⟩,⟨Z1063,(R u109 Z2102 109),Z3324,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1389 u95 95) u123 123),Z2345,Z3688⟩,⟨(R u15 Z531 15),Z1606,(R (R u117 Z2748 117) u125 125),Z3898⟩,⟨Z815,(R u34 Z1906 34),Z2994,Z4034⟩,⟨(R (R Z1150 u7 7) u31 31),(R u98 Z2154 98),Z3434,Z4167⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1411,(R (R Z2461 u16 16) u64 64),Z3761⟩,⟨Z597,(R u34 (R u1 Z1668 1) 34),(R u86 Z2795 86),Z3923⟩,⟨Z934,(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),Z4059⟩,⟨Z1191,(R Z2217 u123 123),Z3500,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1260,Z2258,Z3579⟩,⟨(R u1 Z420 1),Z1478,(R Z2641 u123 123),Z3826⟩,⟨Z652,(R (R Z1795 u97 97) u103 103),(R Z2909 u128 128),Z3953⟩,⟨(R u18 Z985 18),Z2056,Z3223,Z4101⟩⟩,⟨⟨Z172,Z1341,(R u109 Z2317 109),Z3637⟩,⟨Z498,Z1516,(R (R Z2697 u84 84) u114 114),Z3864⟩,⟨Z718,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2114 u97 97),Z3333,Z4147⟩⟩,⟨⟨(R u65 Z237 65),Z1394,(R u109 Z2363 109),Z3706⟩,⟨Z547,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2753,Z3903⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1918 34),(R (R Z3015 u90 90) u114 114),(R Z4041 u112 112)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2163 98),Z3460,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1426,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨Z608,(R u98 Z1735 98),(R u127 Z2841 127),Z3929⟩,⟨Z940,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4064⟩,⟨Z1202,(R Z2222 u123 123),Z3524,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1280,(R Z2271 u112 112),Z3602⟩,⟨Z429,(R (R Z1495 u95 95) u125 125),Z2647,Z3831⟩,⟨(R u109 Z664 109),(R u34 Z1801 34),(R u61 Z2917 61),Z3959⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z2062 u103 103) u112 112),(R (R Z3227 u125 125) u128 128),Z4120⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z1364 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3644⟩,⟨(R u15 Z517 15),Z1530,(R u117 Z2730 117),Z3871⟩,⟨Z722,Z1850,Z2965,Z4023⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 Z2128 34),Z3341,Z4155⟩⟩,⟨⟨(R u86 Z276 86),Z1399,Z2375,Z3722⟩,⟨(R Z559 u79 79),Z1646,(R u117 Z2781 117),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3086,Z4047⟩,⟨Z1178,Z2179,Z3465,Z1178⟩⟩,⟨⟨Z388,(R (R Z1441 u84 84) u90 90),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z615,Z1746,Z2859,Z3936⟩,⟨Z962,Z2011,Z3177,Z4071⟩,⟨(R u86 Z1212 86),Z2229,Z3540,(R u86 Z1212 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u86 Z1223 86),Z2240,Z3559⟩,⟨Z403,(R u61 Z1454 61),(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨(R u15 Z620 15),(R u39 Z1765 39),(R Z2882 u55 55),Z3943⟩,⟨(R (R Z967 u81 81) u84 84),(R u39 Z2020 39),(R u61 Z3187 61),Z4078⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1290 18),(R u109 Z2304 109),Z3617⟩,⟨(R u65 Z443 65),Z1500,Z2673,Z3849⟩,⟨Z690,(R u34 Z1815 34),(R u61 Z2931 61),Z3987⟩,⟨(R u86 Z1057 86),(R u109 Z2091 109),Z3317,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),Z1375,Z2342,Z3683⟩,⟨(R u15 Z525 15),(R u86 Z1541 86),(R u117 Z2742 117),Z3881⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u109 Z1887 109),Z2989,Z4031⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2145 98),Z3397,Z4164⟩⟩,⟨⟨Z329,Z1404,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3756⟩,⟨(R Z590 u16 16),(R (R Z1657 u95 95) u128 128),(R u117 (R u86 Z2789 86) 117),Z3918⟩,⟨Z922,(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),Z4054⟩,⟨Z1187,Z2198,Z3495,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1236,Z2252,Z3575⟩,⟨(R u1 Z411 1),(R u61 Z1466 61),Z2626,Z3816⟩,⟨(R Z643 u45 45),Z1782,Z2904,Z3947⟩,⟨(R u18 Z981 18),Z2028,Z3220,Z4095⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),(R u109 Z2311 109),Z3632⟩,⟨(R u65 Z450 65),Z1510,Z2690,Z3861⟩,⟨Z698,(R u98 Z1829 98),Z2947,Z4011⟩,⟨(R u117 Z1064 117),(R u109 Z2103 109),Z3325,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1390 u95 95) u123 123),(R Z2354 u45 45),Z3697⟩,⟨Z541,Z1617,(R (R u117 Z2750 117) u125 125),Z3900⟩,⟨Z817,(R u34 Z1910 34),Z2997,Z4035⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3439,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1412,Z2488,Z3762⟩,⟨Z598,(R u34 (R u1 Z1669 1) 34),(R u86 Z2799 86),Z3924⟩,⟨Z935,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4061⟩,⟨Z1192,Z2218,Z3505,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1273,Z2259,Z3582⟩,⟨(R u1 Z421 1),Z1479,(R Z2642 u123 123),Z3828⟩,⟨(R u109 Z653 109),(R (R Z1798 u97 97) u103 103),(R Z2910 u128 128),Z3955⟩,⟨(R u18 Z986 18),(R (R Z2058 u103 103) u112 112),(R (R Z3224 u125 125) u128 128),(R Z4115 u112 112)⟩⟩,⟨⟨Z174,Z1344,(R u109 Z2320 109),Z3639⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1525 u22 22),(R (R Z2699 u84 84) u114 114),Z3866⟩,⟨Z719,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2117,Z3335,Z4149⟩⟩,⟨⟨(R u65 Z238 65),Z1395,(R u109 Z2364 109),Z3716⟩,⟨Z548,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2767,Z3907⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1922 34),(R (R Z3016 u90 90) u114 114),Z4042⟩,⟨Z1167,Z2166,Z3462,Z1167⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1427,(R u34 (R u18 Z2551 18) 34),Z3769⟩,⟨Z612,(R u98 Z1736 98),(R u127 (R u117 Z2843 117) 127),(R Z3931 u112 112)⟩,⟨Z941,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4065⟩,⟨(R Z1205 u22 22),Z2223,Z3536,(R Z1205 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1282 u81 81) u90 90),(R Z2272 u112 112),Z3613⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),Z2652,Z3832⟩,⟨(R Z665 u79 79),(R u34 Z1810 34),(R u61 Z2918 61),Z3960⟩,⟨(R (R Z1048 u22 22) u53 53),Z2064,(R Z3228 u125 125),Z4121⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1366 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3661⟩,⟨(R u15 Z518 15),(R u86 Z1534 86),(R u117 Z2732 117),Z3872⟩,⟨Z723,Z1852,Z2966,(R Z4025 u112 112)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u34 Z2132 34),Z3351,Z4156⟩⟩,⟨⟨(R u86 Z281 86),Z1400,(R Z2381 u112 112),Z3724⟩,⟨(R Z560 u79 79),Z1649,(R u117 Z2782 117),Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3091,Z4048⟩,⟨(R Z1179 u95 95),(R (R Z2191 u47 47) u59 59),Z3467,(R Z1179 u95 95)⟩⟩,⟨⟨Z397,(R (R Z1442 u84 84) u90 90),Z2594,Z3784⟩,⟨Z616,(R u39 Z1751 39),Z2875,Z3937⟩,⟨Z963,(R u39 Z2013 39),(R u61 Z3183 61),Z4073⟩,⟨Z1216,Z2230,Z3542,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u86 Z1224 86),Z2241,Z3561⟩,⟨Z404,(R u61 Z1456 61),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u15 Z621 15),Z1770,(R (R Z2883 u55 55) u64 64),Z3944⟩,⟨(R u18 Z972 18),(R u39 Z2021 39),Z3194,Z4081⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),(R u109 Z2306 109),Z3618⟩,⟨(R u65 Z446 65),Z1501,Z2678,Z3854⟩,⟨Z691,(R u98 Z1826 98),Z2932,Z3995⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2093,Z3318,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1381,Z2343,Z3684⟩,⟨(R u15 Z529 15),Z1542,(R u117 Z2745 117),Z3895⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u117 (R u109 Z1898 109) 117),Z2990,Z4032⟩,⟨(R u86 Z1126 86),(R u98 Z2148 98),Z3399,Z4165⟩⟩,⟨⟨Z332,Z1406,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3758⟩,⟨Z593,(R u34 (R u1 Z1663 1) 34),Z2793,Z3920⟩,⟨Z924,(R u98 Z1944 98),Z3111,(R Z4056 u112 112)⟩,⟨Z1189,Z2200,Z3496,Z1189⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2253,Z3577⟩,⟨(R u1 Z414 1),(R u61 Z1467 61),Z2627,Z3817⟩,⟨Z650,Z1792,(R Z2906 u128 128),Z3950⟩,⟨(R u18 Z983 18),Z2031,Z3221,Z4097⟩⟩,⟨⟨Z139,(R u18 Z1306 18),(R u109 Z2313 109),Z3633⟩,⟨(R u65 Z452 65),Z1512,(R (R Z2695 u84 84) u114 114),Z3862⟩,⟨Z701,(R u98 Z1836 98),Z2948,Z4013⟩,⟨(R u117 Z1065 117),Z2106,Z3327,Z4141⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1392 u95 95) u123 123),(R u109 Z2361 109),Z3703⟩,⟨Z542,(R (R Z1628 u31 31) u64 64),(R (R u117 Z2751 117) u125 125),Z3901⟩,⟨Z820,(R u34 Z1916 34),Z3003,Z4036⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u98 Z2158 98),Z3445,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1413,(R Z2513 u53 53),Z3763⟩,⟨Z603,(R u34 Z1723 34),(R u127 (R u117 Z2834 117) 127),Z3925⟩,⟨Z936,Z1955,(R (R Z3120 u123 123) u128 128),Z4062⟩,⟨Z1199,(R Z2219 u123 123),Z3506,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1274,Z2265,Z3589⟩,⟨(R u1 Z424 1),Z1481,(R Z2645 u123 123),Z3829⟩,⟨(R u109 Z654 109),Z1799,(R Z2911 u128 128),Z3957⟩,⟨Z1023,(R (R Z2059 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),Z4116⟩⟩,⟨⟨Z176,Z1349,(R (R u109 Z2323 109) u125 125),Z3641⟩,⟨Z512,(R u86 Z1528 86),(R u117 Z2727 117),Z3868⟩,⟨Z720,(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),Z4019⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2122 34),Z3337,Z4151⟩⟩,⟨⟨(R u65 Z239 65),Z1397,(R u109 Z2365 109),Z3719⟩,⟨Z554,Z1643,(R (R Z2776 u22 22) u53 53),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1923 34),(R (R Z3017 u90 90) u114 114),Z4044⟩,⟨(R Z1176 u95 95),Z2170,Z3463,(R Z1176 u95 95)⟩⟩,⟨⟨Z384,Z1430,(R u34 (R u18 Z2557 18) 34),Z3771⟩,⟨Z613,(R u98 Z1739 98),(R u127 (R u117 Z2847 117) 127),Z3932⟩,⟨Z960,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4068⟩,⟨(R u86 Z1210 86),Z2224,Z3538,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1283 u81 81) u90 90),(R Z2274 u112 112),Z3614⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),Z2654,Z3833⟩,⟨Z671,(R u34 Z1812 34),(R u61 Z2919 61),Z3981⟩,⟨(R u86 Z1051 86),Z2067,(R Z3229 u128 128),Z4122⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1367 u31 31) u59 59),(R (R u109 Z2328 109) u125 125),Z3665⟩,⟨(R u15 Z519 15),(R u86 Z1535 86),(R u117 Z2733 117),Z3873⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u39 Z1856 39),Z2969,Z4026⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u34 Z2134 34),Z3357,Z4157⟩⟩,⟨⟨(R u86 Z283 86),Z1401,(R u127 (R u109 Z2420 109) 127),Z3726⟩,⟨(R Z564 u79 79),(R (R Z1654 u95 95) u128 128),(R u117 (R u86 Z2783 86) 117),Z3915⟩,⟨(R u18 Z891 18),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4049⟩,⟨(R Z1180 u95 95),(R (R Z2193 u47 47) u59 59),Z3488,(R Z1180 u95 95)⟩⟩,⟨⟨Z400,(R (R Z1444 u84 84) u90 90),Z2604,Z3787⟩,⟨Z617,(R u39 Z1752 39),Z2878,Z3938⟩,⟨(R (R Z964 u81 81) u84 84),(R u39 Z2014 39),(R u61 Z3184 61),Z4075⟩,⟨Z1217,Z2233,Z3543,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
