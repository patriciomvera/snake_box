import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2456429 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12215238710) (lf 90119) (lf 90119)) (lf 7315365933) (lf 8855446076609772716176) (lf 1711438234930348092)) (node (node (lf 9961593089371192508422) (lf 136353804124246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1396146674501828630) (lf 1794139) (lf 3522875)) (node (lf 10268893333) (lf 12617973920) (lf 1053968771944571042) (lf 3457393)) (node (lf 15100813469) (lf 6241787981) (lf 7584194637) (lf 15369175064))) (node (node (node (lf 4764852231) (lf 113261912113206) (lf 4764852231) (lf 4764852231)) (lf 1974447) (lf 133605092909203) (lf 3293443)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 66524279136281) (lf 53332555816989) (lf 3359055)) (node (lf 102814874558611) (lf 47834057990151) (lf 1612345848116297766) (lf 3473785)) (node (lf 1384611) (lf 43435743043599) (lf 1990771) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 12483076154) (lf 1138699) (lf 1138699)) (lf 92487031319405306755432466) (lf 52232641470535) (lf 3522845)) (node (node (lf 86321931657363) (lf 133057014022256) (lf 86321931657363) (lf 86321931657363)) (lf 16711622809) (lf 121510733389981) (lf 3391835)) (node (lf 88521223397517) (lf 5436416071) (lf 66527500754985) (lf 3539327)) (node (lf 100617059360903) (lf 44535523155985) (lf 66528306159669) (lf 14630469662))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 15101255833) (lf 3162411)) (node (lf 100615582834835) (lf 4094124085) (lf 1843297) (lf 3408231)) (node (lf 1318945) (lf 58829979607051) (lf 59930565173323) (lf 131951059927056)) (node (lf 15637881001) (lf 114912858316945) (lf 16712114361) (lf 14362632278)))) (node (node (node (node (lf 1138823) (lf 14362722390) (lf 1138823) (lf 1138823)) (lf 1941677) (lf 63228026200147) (lf 25636634718)) (node (node (lf 113811198697607) (lf 126458467762266) (lf 113811198697607) (lf 113811198697607)) (lf 101717107859607) (lf 12765570287955625001034) (lf 3195205)) (node (lf 1269787) (lf 811075) (lf 827491) (lf 3359091)) (node (lf 15100813457) (lf 14832738507) (lf 132507057627309) (lf 133051108442136))) (node (node (node (lf 11208302727) (lf 12214640694) (lf 11208302727) (lf 11208302727)) (lf 1384593) (lf 1744981) (lf 3482023)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 12416639157) (lf 6241869853) (lf 3211601)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 128108608643239) (lf 3375485)) (node (lf 1482925) (lf 12322848423038629232654) (lf 1666395641519816786) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 102816485367955) (lf 1540282755446358038) (lf 3473695)) (node (lf 17044108140563) (lf 33539064422427) (lf 1008927827197264028) (lf 3539291)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 108807751456828358694338600) (lf 10939924496)) (node (lf 6715398561535624495238) (lf 53331750412305) (lf 8121131061) (lf 15435874334))) (node (node (node (lf 112710479093899) (lf 128656685744206) (lf 112710479093899) (lf 112710479093899)) (lf 16443154611) (lf 16711950549) (lf 3359031)) (node (lf 118209782145171) (lf 4094009373) (lf 106390194929471084095471648) (lf 3211625)) (node (lf 18144022437905) (lf 120410416455883) (lf 1630362445917274154) (lf 10200793112)) (node (lf 10994520700901422022666) (lf 132506252353743) (lf 1990875) (lf 15033720928)))) (node (node (node (node (lf 1335435) (lf 1876142) (lf 1335435) (lf 1335435)) (lf 11745419407) (lf 63228026183699) (lf 8658034801)) (node (node (lf 44531361882121) (lf 136354072559706) (lf 44531361882121) (lf 44531361882121)) (lf 101167352135830) (lf 14832853195) (lf 3342661)) (node (lf 50031738724379) (lf 1876169) (lf 1876195) (lf 3506547)) (node (lf 417827) (lf 14027432077) (lf 1974385) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 7852499029) (lf 3391755)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 12416639129) (lf 53332555702301) (lf 3342675)) (node (lf 1286173) (lf 127008023109831) (lf 1044962122311188646) (lf 3473789)) (node (lf 1368103) (lf 114363102478534) (lf 16443662515) (lf 286750))) (node (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (lf 8929061901273753084066) (lf 14430134471) (lf 3195173)) (node (lf 30238247673863) (lf 1414163272302936090) (lf 6510338127) (lf 3440993)) (node (lf 18144022421519) (lf 15638077641) (lf 132506789404841) (lf 113259361976336)) (node (lf 2751782921) (lf 62127843418129) (lf 1103514964915290292) (lf 16643981342))) (node (node (node (lf 918828891648401546) (lf 119861129461846) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685058197) (lf 15101141145) (lf 3522871)) (node (lf 963870386017198226) (lf 103916399665309) (lf 15101304993) (lf 3391851)) (node (lf 53328528777241) (lf 129207314800843) (lf 15772442795) (lf 100065759117336)) (node (lf 102816082649227) (lf 123709085556881) (lf 1794235) (lf 15704342563)))) (node (node (node (node (lf 1006706695) (lf 16241770610) (lf 1006706695) (lf 1006706695)) (lf 16174669997) (lf 120410953392339) (lf 3187075)) (node (node (lf 1812127763) (lf 128657893703776) (lf 1812127763) (lf 1812127763)) (lf 31339772813337) (lf 1810525) (lf 3424585)) (node (lf 50029859659787) (lf 1630279) (lf 1892455) (lf 3375481)) (node (lf 1466531) (lf 44535523139655) (lf 1657395039200706640) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 113262180548666) (lf 22541666230281) (lf 22541666230281)) (lf 32439284424723) (lf 2007253) (lf 3424537)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (lf 12416622745) (lf 123709890978005) (lf 3473751)) (node (lf 85835946946058649289785356) (lf 963883583378350214) (lf 66528037642343) (lf 3408255)) (node (lf 10847144904496058220550) (lf 114363102445710) (lf 1099011914909499570) (lf 12482723870))) (node (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 16711868629) (lf 3211559)) (node (lf 30238650327047) (lf 12550824091) (lf 6376087583) (lf 3162467)) (node (lf 10551960966121102983190) (lf 50033081294923) (lf 8855486620552901755048) (lf 9664503824)) (node (lf 12416524455) (lf 62128917192721) (lf 1693423836756607080) (lf 12215148598))) (node (node (node (lf 43431850270727) (lf 126458199326806) (lf 43431850270727) (lf 43431850270727)) (lf 31339772796967) (lf 1117015867253227672) (lf 3391803)) (node (lf 84626873552489231146975240) (lf 851282596235411612) (lf 63229100089443) (lf 3285391)) (node (lf 10805813401) (lf 1053962173398212746) (lf 62129722712141) (lf 117657945423896)) (node (lf 8633913990596238000266) (lf 132506252353681) (lf 7852499005) (lf 16241279011))))) (node (node (node (node (node (lf 286727) (lf 12483674170) (lf 286727) (lf 286727)) (lf 1417387) (lf 1728595) (lf 1711438234393477180)) (node (node (lf 113809185431687) (lf 123159932829786) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501730326) (lf 52233044189267) (lf 3350935)) (node (lf 10805780631) (lf 581699) (lf 1089997568963535010) (lf 3482023)) (node (lf 10805780625) (lf 5436448781) (lf 7584194605) (lf 126454038577176))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 16174669969) (lf 981902380739747986) (lf 3326211)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 66524279119897) (lf 6241869909) (lf 3457359)) (node (lf 120407060603027) (lf 56630151012359) (lf 1612345848116068390) (lf 3539321)) (node (lf 1482915) (lf 12322848423588720623686) (lf 64329148555347) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 102816619602099) (lf 52232641470487) (lf 3359007)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 9150418326558640242840) (lf 123709890928797) (lf 3440987)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 66528037642313) (lf 83572547584016)) (node (lf 127005875364007) (lf 53331750412361) (lf 7852679253) (lf 15033171998))) (node (node (node (lf 1155085) (lf 123159127523406) (lf 1155085) (lf 1155085)) (lf 12416622771) (lf 16711868617) (lf 3244331)) (node (lf 118207768879251) (lf 4094124077) (lf 53332555735073) (lf 3424615)) (node (lf 18144022470681) (lf 99739700883462732043010058) (lf 59930564976683) (lf 133050571571216)) (node (lf 1400875) (lf 123709085573321) (lf 16712016057) (lf 14630469667)))) (node (node (node (node (lf 1204359) (lf 14631157850) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 63228026216531) (lf 1056889)) (node (node (lf 783705509597364358) (lf 128657491050586) (lf 783705509597364358) (lf 783705509597364358)) (lf 100617327796375) (lf 12765570287955625000986) (lf 3227973)) (node (lf 17044376608779) (lf 11953940565911115726914) (lf 860261) (lf 3391859)) (node (lf 1008894837687255184) (lf 15906480331) (lf 1080994218402152620) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 15369420854) (lf 10134610055) (lf 10134610055)) (lf 1974441) (lf 6241820755) (lf 3514795)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 101717107974297) (lf 6510321749) (lf 3244369)) (node (lf 120409073868947) (lf 118211393167559) (lf 128108608413863) (lf 3391869)) (node (lf 1876141) (lf 114912858300615) (lf 1666395641519816754) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 102816619585683) (lf 1540278906820018198) (lf 3490079)) (node (lf 17044108140551) (lf 32439015923739) (lf 995415378645057692) (lf 3318163)) (node (lf 8117414157133615890572) (lf 1646791) (lf 108807751488355205353373736) (lf 11678122000)) (node (lf 8486285992611741450374) (lf 62127843434513) (lf 112434528969722038816768052) (lf 15704342558))) (node (node (node (lf 112710479126669) (lf 131955220676686) (lf 112710479126669) (lf 112710479126669)) (lf 12685090997) (lf 15101239449) (lf 3408183)) (node (lf 118209782145159) (lf 12685107381) (lf 12987084341976450596896) (lf 3309929)) (node (lf 53328528793625) (lf 129206509478091) (lf 1630361895557480490) (lf 10200834072)) (node (lf 10994736873683535806474) (lf 123709085573265) (lf 1990843) (lf 1876003)))) (node (node (node (node (lf 1335443) (lf 15436464230) (lf 1335443) (lf 1335443)) (lf 96218677297294) (lf 102157552558725185994768402) (lf 8658034785)) (node (node (lf 88520417992845) (lf 15033213024) (lf 88520417992845) (lf 88520417992845)) (lf 101167352037526) (lf 14832853147) (lf 3162439)) (node (lf 32437673615379) (lf 1745101) (lf 1908965) (lf 3539315)) (node (lf 811043) (lf 15906611405) (lf 62129722695761) (lf 11678220316))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 1745107) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622839) (lf 6510321693) (lf 3359063)) (node (lf 33537319477275) (lf 118211393151111) (lf 127558852591782) (lf 3539325)) (node (lf 56628540153895) (lf 936862535504150670) (lf 16309313747) (lf 1335326))) (node (node (node (lf 10403029131) (lf 1876035) (lf 10403029131) (lf 10403029131)) (lf 8929043885775664726162) (lf 14430036119) (lf 3227941)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 6510338079) (lf 3490145)) (node (lf 17044242358287) (lf 1908937) (lf 136904835915977) (lf 117657408552976)) (node (lf 7046766631) (lf 62128917192777) (lf 1117027413064843444) (lf 1425443))) (node (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 16711950489) (lf 3211577)) (node (lf 963870386017198214) (lf 103916399599773) (lf 15101206689) (lf 3441003)) (node (lf 53328528777233) (lf 120410416439435) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 129205167055019) (lf 132506252353737) (lf 133056612221114) (lf 15704809578)))) (node (node (node (node (lf 4764803079) (lf 16644423800) (lf 4764803079) (lf 4764803079)) (lf 1433769) (lf 133605092925651) (lf 3195139)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 53332555817045) (lf 3162443)) (node (lf 50031738740763) (lf 47834058006599) (lf 57731273482311) (lf 3408249)) (node (lf 1859747) (lf 44535523139599) (lf 1657395039200673872) (lf 113260167282716))) (node (node (node (lf 40133852274697) (lf 117660227125306) (lf 40133852274697) (lf 40133852274697)) (lf 63225878470707) (lf 1745045) (lf 3244315)) (node (node (lf 46731190542357) (lf 131957099724906) (lf 46731190542357) (lf 46731190542357)) (lf 16711622837) (lf 123709890977997) (lf 3490135)) (node (lf 85837127537679366701088780) (lf 1035941177416278150) (lf 62129454243913) (lf 3441023)) (node (lf 100617059377319) (lf 113813011087502) (lf 2007157) (lf 548894))) (node (node (node (lf 13624270987) (lf 16241279043) (lf 13624270987) (lf 13624270987)) (lf 3557187605) (lf 14430150809) (lf 3260711)) (node (lf 47830836371463) (lf 12550758555) (lf 6376054863) (lf 3309923)) (node (lf 10551960966121102983182) (lf 58829979639883) (lf 9150634525732254580904) (lf 15369109520)) (node (lf 15637749927) (lf 101553901350691461298487368) (lf 13872528070710125199416) (lf 12482723875))) (node (node (node (lf 43432789811215) (lf 128657222615126) (lf 43432789811215) (lf 43432789811215)) (lf 31339772698647) (lf 1117010369560772760) (lf 3440955)) (node (lf 10330320810210796666888) (lf 1548473) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 123705863938201) (lf 1679437) (lf 62129722712109) (lf 119856968712216)) (node (lf 1417261) (lf 8855378520966094717072) (lf 7315628093) (lf 16241680498))))) (node (node (node (node (node (lf 548871) (lf 1425475) (lf 548871) (lf 548871)) (lf 1548461) (lf 50033618231379) (lf 1711431637323710524)) (node (node (lf 113811198713999) (lf 14630559834) (lf 113811198713999) (lf 113811198713999)) (lf 1396146124410372118) (lf 51133398278171) (lf 3547567)) (node (lf 12416393365) (lf 614467) (lf 1089999767986790562) (lf 3506545)) (node (lf 123705863905425) (lf 7315628109) (lf 132507057873101) (lf 128653061865496))) (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 1417361) (lf 1089988771796639890) (lf 3350935)) (node (node (lf 14161191059) (lf 15705350250) (lf 14161191059) (lf 14161191059)) (lf 66524279021593) (lf 6241869901) (lf 3490127)) (node (lf 102814874558603) (lf 56630687883271) (lf 1612345298024710182) (lf 3187075)) (node (lf 1482921) (lf 12322848423588720623630) (lf 64329148424243) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 100617462112403) (lf 47834326425623) (lf 3408159)) (node (node (lf 117108525670547) (lf 136355683172466) (lf 117108525670547) (lf 117108525670547)) (lf 1531963) (lf 123709890863261) (lf 3473755)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 66528037642281) (lf 85771570872336)) (node (lf 127005338427527) (lf 44535523123217) (lf 7852679221) (lf 827422))) (node (node (node (lf 15944059559947) (lf 15369617486) (lf 15944059559947) (lf 15944059559947)) (lf 12685058227) (lf 14430052505) (lf 3309867)) (node (lf 118207768879239) (lf 4094124061) (lf 12987084341976450695248) (lf 3457383)) (node (lf 18144022470673) (lf 99740291179273090748661770) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 58827831877675) (lf 132505178595529) (lf 136905574121656) (lf 14631067738)))) (node (node (node (node (lf 1335431) (lf 15033811040) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 50033618214931) (lf 1056881)) (node (node (lf 927820697673220230) (lf 131956025983066) (lf 927820697673220230) (lf 927820697673220230)) (lf 828762948696850582) (lf 12765570287955624935450) (lf 3260741)) (node (lf 32437673631771) (lf 1679561) (lf 893029) (lf 3424627)) (node (lf 319523) (lf 14832771277) (lf 1067481769849749676) (lf 10469228572))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 1974417) (lf 7852433491) (lf 3547567)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 136901614297269) (lf 53332555767837) (lf 3162451)) (node (lf 120409073868939) (lf 127007486189767) (lf 127558852821190) (lf 3416479)) (node (lf 1876149) (lf 114912858267791) (lf 1666395641519685682) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (lf 133603213631667) (lf 1540282755446259734) (lf 3522847)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 6510338139) (lf 3375457)) (node (lf 18144022454295) (lf 15638012103) (lf 136905372803303) (lf 100065222246416)) (node (lf 8486322021408760414342) (lf 62128917192781) (lf 136905641320629) (lf 16107044894))) (node (node (node (lf 112711552966797) (lf 133054732320846) (lf 112711552966797) (lf 112711552966797)) (lf 12416622741) (lf 16711852185) (lf 3424567)) (node (lf 819738705199775878) (lf 12685107373) (lf 12987084341976316379168) (lf 3342697)) (node (lf 53328528793617) (lf 113813212455051) (lf 15906726115) (lf 10939990040)) (node (lf 102816082665643) (lf 132505178595473) (lf 1925339) (lf 15435874339)))) (node (node (node (node (lf 89070240874630) (lf 15704899690) (lf 89070240874630) (lf 89070240874630)) (lf 1433773) (lf 102158438002440724053245970) (lf 8657969249)) (node (node (lf 10805715087) (lf 15369764960) (lf 10805715087) (lf 10805715087)) (lf 100617260679318) (lf 14698569931) (lf 3211591)) (node (lf 50029859659795) (lf 1876173) (lf 1941733) (lf 3309941)) (node (lf 1368227) (lf 8707854109071898132620) (lf 13577380161132188991568) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 63225610018867) (lf 14832804051) (lf 3178773)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 136901614297257) (lf 6241820701) (lf 3408215)) (node (lf 51129505521691) (lf 127007486173319) (lf 127008761233574) (lf 3359103)) (node (lf 56628540137479) (lf 936862535504150670) (lf 16309313715) (lf 1425438))) (node (node (node (lf 11476770955) (lf 15435874371) (lf 11476770955) (lf 11476770955)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3309861)) (node (lf 30238650327059) (lf 12685107379) (lf 6376087639) (lf 3514795)) (node (lf 10551681742394114621454) (lf 1646729) (lf 136905372803273) (lf 119856431841296)) (node (lf 7046897705) (lf 53331750363153) (lf 2039929) (lf 1425571))) (node (node (node (lf 17043571204107) (lf 14362124374) (lf 17043571204107) (lf 17043571204107)) (lf 9002857885867424759956) (lf 16711753881) (lf 3309881)) (node (lf 963870385950048390) (lf 12685058205) (lf 123709823778976) (lf 3457387)) (node (lf 53328528744465) (lf 129206509461643) (lf 1941613) (lf 10201096216)) (node (lf 129204361715851) (lf 123709085524113) (lf 8657805373) (lf 16107044899)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 16174669993) (lf 133605361377491) (lf 3227907)) (node (node (lf 3422773267) (lf 133055940280416) (lf 3422773267) (lf 3422773267)) (lf 31339772715033) (lf 53332555817037) (lf 3244363)) (node (lf 85231410240267290920763402) (lf 56630687899719) (lf 57731273252903) (lf 3424633)) (node (lf 434221) (lf 44535523106831) (lf 16175145169) (lf 117658213859356))) (node (node (node (lf 110511187435657) (lf 119859250413626) (lf 110511187435657) (lf 110511187435657)) (lf 63225610002451) (lf 16443482325) (lf 3375389)) (node (node (lf 46732801187861) (lf 133056611369066) (lf 46732801187861) (lf 46732801187861)) (lf 12416524441) (lf 123709890977949) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 1035945575462789254) (lf 62129454243881) (lf 3473791)) (node (lf 127005338443943) (lf 1712209) (lf 8121131123) (lf 13825064990))) (node (node (node (lf 11476885643) (lf 16643981379) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 15101255881) (lf 3309863)) (node (lf 47832447049751) (lf 846779546229620890) (lf 6376054815) (lf 3342691)) (node (lf 10551960966121102950414) (lf 50033081278475) (lf 9150666052578913616040) (lf 126453501706256)) (node (lf 1515689) (lf 123709085573325) (lf 1693423836756607032) (lf 12483584058))) (node (node (node (lf 43432789794827) (lf 131955757547606) (lf 43432789794827) (lf 43432789794827)) (lf 30239992635415) (lf 1117015867253129368) (lf 3473723)) (node (lf 10330428900450345598996) (lf 1548449) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 10805813393) (lf 5436448843) (lf 7315742797) (lf 123155503644696)) (node (lf 4094009387) (lf 8855446076609906966672) (lf 1711438234930479196) (lf 16643981347))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825851470) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417357) (lf 63227757764691) (lf 1056863)) (node (node (lf 113811198697611) (lf 15369715802) (lf 113811198697611) (lf 113811198697611)) (lf 101717107957911) (lf 50033349713947) (lf 3178821)) (node (lf 6789122479188201341064) (lf 680003) (lf 1876069) (lf 3539313)) (node (lf 15100813465) (lf 14027432139) (lf 130307900154029) (lf 131951596797976))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 1974445) (lf 1089990970819895442) (lf 3449251)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 11511025036863824265240) (lf 51133398229021) (lf 3178833)) (node (lf 120407060603019) (lf 98530627489893313900199942) (lf 128108608643271) (lf 3219847)) (node (lf 1876137) (lf 12322848423588720590862) (lf 63228563054643) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 1540282755446358086) (lf 3440927)) (node (lf 1237015) (lf 33539064487963) (lf 1008927827197329564) (lf 3490139)) (node (lf 8117414157133615939732) (lf 12101532530700077023240) (lf 108807456308923179341512744) (lf 9663922192)) (node (lf 127005875298439) (lf 62128917192783) (lf 8121131093) (lf 1875998))) (node (node (node (lf 24740957921293) (lf 126457662455886) (lf 24740957921293) (lf 24740957921293)) (lf 12148170901) (lf 16711868569) (lf 3309875)) (node (lf 118209782161559) (lf 4094074909) (lf 12987084341976450695200) (lf 3539303)) (node (lf 53328528793629) (lf 99740291233316286277107722) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 58827831861259) (lf 114912858284177) (lf 1990891) (lf 15033172003)))) (node (node (node (node (lf 1204363) (lf 1425509) (lf 1204363) (lf 1204363)) (lf 11745452175) (lf 63227757748243) (lf 1056865)) (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3293509)) (node (lf 50029859676187) (lf 1745097) (lf 958565) (lf 3473779)) (node (lf 352291) (lf 15906513101) (lf 1080994217999302828) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 1080959579624636560) (lf 5704933397) (lf 3383707)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 12416639145) (lf 6510321741) (lf 3277139)) (node (lf 981870491076804746) (lf 127008023060679) (lf 127558852821158) (lf 3441021)) (node (lf 1026919682631073954) (lf 113813078204559) (lf 1666395090623021106) (lf 136349911810076))) (node (node (node (lf 80396297311661228071944203) (lf 14630469699) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 133602945163411) (lf 12617996332616565440534) (lf 3178789)) (node (lf 47830836387863) (lf 1414163272303001626) (lf 6510338135) (lf 3408225)) (node (lf 18144022454287) (lf 1712329) (lf 132506789404873) (lf 102264245534736)) (node (lf 3825541159) (lf 53331750395921) (lf 136905641074869) (lf 16241279006))) (node (node (node (lf 774704907479523466) (lf 136353267253326) (lf 774704907479523466) (lf 774704907479523466)) (lf 16443187381) (lf 16711950537) (lf 3506487)) (node (lf 963853893275631750) (lf 12685107357) (lf 15101305041) (lf 3359083)) (node (lf 18143888220177) (lf 129206375243915) (lf 15772442827) (lf 11678187544)) (node (lf 129204361732267) (lf 132506252353741) (lf 1925307) (lf 15436374118)))) (node (node (node (node (lf 1105927) (lf 16107552880) (lf 1105927) (lf 1105927)) (lf 11745468561) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 990912328639266970) (lf 3342663)) (node (lf 32437673615371) (lf 125358554317000) (lf 2007269) (lf 3252619)) (node (lf 1400995) (lf 1695823) (lf 1657395039200706664) (lf 102265050841116))) (node (node (node (lf 13745036271623) (lf 12482797626) (lf 13745036271623) (lf 13745036271623)) (lf 63225878454323) (lf 1810645) (lf 3375385)) (node (node (lf 15944596496403) (lf 133056342933606) (lf 15944596496403) (lf 15944596496403)) (lf 136901614297241) (lf 6241755165) (lf 3424599)) (node (lf 33537051025429) (lf 127008023044231) (lf 1908841) (lf 3383707)) (node (lf 10846928731713944436742) (lf 114363102478478) (lf 16309182643) (lf 12214255646))) (node (node (node (lf 13624254603) (lf 15704342595) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 15101255893) (lf 3326245)) (node (lf 47830836371475) (lf 103916399583387) (lf 6376087631) (lf 3539297)) (node (lf 86441664234464075638292494) (lf 1663051) (lf 136905372803241) (lf 123154966773776)) (node (lf 1384615) (lf 62127843385361) (lf 66528306077753) (lf 12214255651))) (node (node (node (lf 17043571204103) (lf 15369683030) (lf 17043571204103) (lf 17043571204103)) (lf 1499191) (lf 1117015867253227720) (lf 3359035)) (node (lf 1253401) (lf 12684992669) (lf 1859683) (lf 3539307)) (node (lf 88521223381137) (lf 1053962173263995018) (lf 7584194667) (lf 113259898847256)) (node (lf 8633913991695816810658) (lf 132505178546321) (lf 7852630109) (lf 16107462768)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 1433745) (lf 120410953375891) (lf 3260675)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (lf 66524279136297) (lf 6510321755) (lf 3342667)) (node (lf 85232590957988797898440714) (lf 56630687948871) (lf 1612345848116297798) (lf 3449251)) (node (lf 10773348927599370633250) (lf 52232104534087) (lf 132506990739664) (lf 119857237147676))) (node (node (node (lf 900812294115631238) (lf 123157785346106) (lf 900812294115631238) (lf 900812294115631238)) (lf 92484965266054652776169490) (lf 1761367) (lf 3391773)) (node (node (lf 10182981059645553156114) (lf 136355146301546) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16711622825) (lf 121510733455517) (lf 3359067)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 66527500755017) (lf 3506559)) (node (lf 127005875314855) (lf 53331750412365) (lf 66528306159701) (lf 14362001438))) (node (node (node (lf 13624369291) (lf 117661569302606) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 16711950551) (lf 3326247)) (node (lf 47832446984199) (lf 1548349) (lf 6375989279) (lf 3359079)) (node (lf 10551960965571011592206) (lf 58829174300683) (lf 1925227) (lf 128652524994576)) (node (lf 1908905) (lf 132505178595533) (lf 1693423836756508728) (lf 13825761358))) (node (node (node (lf 43432789794823) (lf 133055269191766) (lf 43432789794823) (lf 43432789794823)) (lf 1396146674501828646) (lf 1117015867118911640) (lf 3506491)) (node (lf 10330428900450345598984) (lf 1515681) (lf 133606435250403) (lf 3441009)) (node (lf 123705863938193) (lf 6241755211) (lf 7315742765) (lf 10201374744)) (node (lf 7315234859) (lf 8855446076609906933904) (lf 1711438234930479164) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231e18183090a3d 0x23260c681930a41 0xeda465c34f062d 0x1b7a466c3bb0692) (w 0x1cdc32148cf8e6e 0x225c29c889e91a3 0x23561f083b691a7 0x1c7c38e48d7810a)) (q (w 0x1c7438f86fe91b3 0x237608d883e91b7 0xc5a46fc4ff0a59 0x14e42ec48e188ca) (w 0x222408d884491c7 0x239e46886cc91cb 0x23a631787350c11 0x1772475c7370e31))) (q (q (w 0x1b3238ec6270e3a 0x1cdc39a48ed8e6e 0x23c630486cd11df 0x233c38c48f389d6) (w 0x14e4471851f11eb 0x19de39b867691ef 0x23e645a83d90eb9 0x23ee3e683d90e8d)) (q (w 0x67c34786cb0ca9 0x18a437248fd8616 0x1c84480c52511ff 0x23be47787189207) (w 0x241e47189058c12 0xa42475c8eb0cd1 0x76c2ae4909852e 0x232e1c388ca9217)))) (q (q (q (w 0x1cdc37d490d8772 0x1932488c735121f 0x1cfc30449138c5a 0x18243168740922b) (w 0xee2326c64d122f 0x31c14849198632 0x247608d815a9237 0x1f02486c90d0775)) (q (w 0x1f0a48fc4cd09a6 0x247e48f888309b2 0x174a490c36d0761 0x243c36f426f84de) (w 0x236c2cb46df8b2a 0x182c2bb85390bbe 0x5ac066815c921f 0x232e21988ca9247))) (q (q (w 0x1b3a492c1c30a5d 0x52493c72b0e5a 0x18bc39449298fc2 0x24b636a86d29257) (w 0x22c2497c7030d45 0x1b54352493188e6 0x189e313866c8d4b 0x13a2321c92b0c85)) (q (w 0x13543e0466d91ce 0x48c09380149267 0x1afe39b86be926b 0x191433cc72d0cf1) (w 0x1f7449a883c926f 0x1f963f28014926b 0x24d40948121024a 0x24d635f87288253))))) (q (q (q (q (w 0x5249cc7e90029 0x81417c47dd8fba 0xf8c18b493b8602 0x24fe19883b0927b) (w 0x182249ec4bb1279 0x245c338473b8e76 0x238622d88e0922f 0x217a4a0c3dd062d)) (q (w 0x1efa4a1c7bd09ba 0x250e4a184df09b6 0x19ba334c7370cd1 0x192c14189458c56) (w 0x1ade38f86b6928f 0x252e22689498c8e 0x1c64359c7370d65 0x253e3138646929b))) (q (q (w 0x8ec32589450509 0x1f663ec801492a3 0xa524a9c7030e79 0x1acc36649558386) (w 0x2566396872a92af 0x6ba315c62b0c95 0x1f8440482eb0436 0x192e102883b10ee)) (q (w 0x6ba4adc215035d 0xc2a3f0c8770fc2 0x189432b495d8d0e 0x133c3e14625833e) (w 0x86c4ad465789ba 0x6540cc829492b7 0xb3c33c866a92bf 0x249c2764961850a)))) (q (q (q (w 0x1a8639b86a0924f 0x1cb436049638d9a 0x206a4b3c6b512cb 0x183430588c30442) (w 0x25ae497864892d3 0x25b6307860b113d 0x25be3e7840b0f81 0xa3a4b8c60d0f0d)) (q (w 0x20224b9c1950332 0x22a4bac7b509ba 0x25de1dc83b100b6 0x25e63e384dd10ed) (w 0x13d41d88389062d 0x25f6132828e92f7 0x20244bfc94b02b9 0xf744bd49818f6a))) (q (q (w 0x70c4be895a9307 0x137c3da497392e6 0x24cc3df497d900e 0x137426c88709267) (w 0x70c29949339266 0x261e0e18212930b 0x25be2f885eb12dd 0x26263e884d91121)) (q (w 0x21ba4c5c5390a45 0x22024c6c7d109be 0x524c7c7d109ba 0x257c00a49918faa) (w 0x1f7e3ef801492bf 0x195c43984d30f7d 0x225c26987c89327 0x265e27c87ca932b)))))) (q (q (q (q (q (w 0x13e444c49998f9e 0x2664269889d1337 0x1f1c2698894933b 0x1fa426987b2933f) (w 0x1e8408788828fd3 0x7bc2c385729343 0x6540e541ef86d6 0x9a42d882548397)) (q (w 0x1f2408687a68b0f 0x1b5439f49a3908a 0x2696326815c8e7f 0x269e28985170bc9) (w 0xeec1a783870801 0x18a438049a98772 0x1e8425488828c53 0x14541c7858e8e03))) (q (q (w 0xc3c1898400871f 0x1bbe39b86ee8b1f 0x236c2ef49ab8e32 0xcd41dc49ad8b2a) (w 0x1c3638f870c935f 0xee41dd838706ed 0x1cde39b87089363 0x13443de80890f69)) (q (w 0x1bbc39449b389a6 0x1cb433549b58aca 0x24ac384466b8e16 0x8ec17285ab0c02) (w 0xef41dc492b8c0e 0x26e628a858c936f 0x181c2bb85391359 0x26ee3928616935b)))) (q (q (q (w 0x26f60cf80070c9e 0x1c2a4dfc5bd0fa1 0x1cdc38c49c18e5a 0x16ac33582809387) (w 0x18bc38c85dc8cd7 0x17724e2c6070e12 0x16b4221828111d6 0x1492221c607138a)) (q (w 0x1cb437049c58362 0x134c3da470b8e16 0x27261aa803e938f 0x1a4e5c3570ac9) (w 0xcf230bc6190c2e 0x1c7439743498692 0x1c764ac86fc8c33 0x16b24e6c2a10885))) (q (q (w 0x23ac2ef49cf8b7a 0xd241db49d18506 0x80c0fc43498776 0x65c10949d38426) (w 0x274e4e989d5832a 0x19aa4d6c2a11359 0xda41dd466b8476 0x18b6316868093af)) (q (w 0x1802340c5bd0c01 0x181c25989d985ca 0x277615085dc93b7 0x140e0cd85110a05) (w 0x1f0a4efc3710775 0x110a4f0c86309be 0x177a221c23b0b7a 0x134c3de49e38a72))))) (q (q (q (q (w 0xdc44f0c9e109a2 0x78c10949e5923e 0x134c3be49e78362 0x134c3db49e98ed2) (w 0x8ec2d749eb904e 0x2244d9880c93db 0x1fa63f480149367 0x1f324e3c9c71019)) (q (w 0x1c9432749ef8442 0x271a4f8c19f0d5a 0x134c3e549f3810e 0x1c0c37a49f59132) (w 0x1f524fbc67d0deb 0xb3a4eac01513aa 0x1cb437849f98476 0xb444fb85668de3))) (q (q (w 0x27ee2ba859e93ef 0x1a1c356c7250d59 0x27fe185841313fb 0x1a1c34dc7250d35) (w 0x24f2500c30b06c6 0x181c4f1493d8972 0x280e2bb860293c7 0xc5a502c2310521)) (q (w 0x281e22a832b08ae 0x115419dc34b0675 0x282e2bb85989413 0xeea371c71f0dc5) (w 0x12ec18b4a0d8662 0x284621b8316941f 0x156a509c38d069e 0xc5a50ac59f03be)))) (q (q (q (w 0x115250bc45708ba 0x11bc18b4a198666 0x18bc38485a89437 0x12e4507462f89f2) (w 0x283e0fa82128e13 0x26d630389b50c05 0x250250ec6f50ad1 0x8241c7494187c6)) (q (w 0x287e1f483b0871f 0xa5414881d90395 0x1db63b680149443 0xc2c00389bb0d0d) (w 0x2dc01d80370d0f 0x5bc07e80ff0176 0x8cc11c89bc9377 0x8e613985d28467))) (q (q (w 0x201a0d0c1a10029 0x7741614a2389ae 0xfcc18b42c38602 0xc34189847a944b) (w 0xa5c29b85e4944f 0xc02514c2830a42 0xd3c27a4a2b840a 0x202426a880a869f)) (q (w 0x14062888500945b 0x1322517c34b0671 0x13aa263c4c70626 0x1b5438244c987b2) (w 0x28c61b883b08e0b 0x562519c8e709cd 0x256a51ac4dd019e 0x9141484a378552))))))) (q (q (q (q (q (q (w 0x256e4ad8a371473 0x13d251bc72d0c89 0x177251dc18907e2 0x16f4477c60911de) (w 0x28fe47884e6947b 0x1224520c9650e71 0x183c24f8a438c12 0xd743434a45899a)) (q (w 0x24dc1684a4786b2 0x572524c10d146a 0x16324a7c281129e 0x258c272458d8726) (w 0x15924b1c3c7074a 0x255c2754a4b8aee 0x46c0ac4a4d889a 0x29460bc8300949f))) (q (q (w 0x293c51bca370d81 0x1a1a529c11b091a 0xc5a52ac40d080a 0x286a52bc47108d6) (w 0xfbc5124a1b88d2 0xd6c087848c944b 0x167c104858c94b3 0x296e08681588b1b)) (q (w 0x29763a181650ecd 0x123252fc33108a9 0x75c1094a61893e 0xee4016897694c7) (w 0x17c02c83b694cb 0x16a436a871094cf 0x1c143694a698d8e 0x14ec1e985948da7)))) (q (q (q (w 0x245e48b82808e0b 0x18224a2c9450d75 0x1a8c381873d8e7a 0x19340ac46a38752) (w 0x29ae03d89a48e07 0x29b6224894902b9 0x3744a5c94b02b1 0x29c60b587b494df)) (q (w 0x72a539c3c309d5 0x5ac3b74a7583ae 0x182439f86ba94ef 0x182253cc44d0e7f) (w 0x12cc51f4a7b8e72 0x29fe24f8a3e94fb 0x1ce2540c2ef14a1 0x1824395c72b0e5a))) (q (q (w 0xc2a541c5fd0e73 0x37453c46918d22 0x18244a986e494f3 0x1b9640b85390a3e) (w 0x139236fc6df0a3d 0x1aea39ac73511da 0x1cac30146bb8daa 0x18b43a0472b8c12)) (q (w 0x254e30482d311db 0x2a1647188db0b29 0x204c40b8a878a72 0x19c634286709513) (w 0x2a2e06982a1122d 0x1652546c2e50f25 0xb943954a8f877a 0xedc01783b09523))))) (q (q (q (q (w 0xccc01583ba9527 0xb941674a959432 0x2a661f48a92952f 0xcf254dc1870601) (w 0x72a54ec3b11526 0x2a7e14782910062 0x1822550c0dd02b1 0x14e428f49119222)) (q (w 0x2a96116874a9547 0x2ac1484aa782da 0x2aae0df852e9553 0xce2345c68b0615) (w 0x2ab6296852f006a 0xcd429a4aaf8a6e 0x14b44858534866b 0xa840c3876e9217))) (q (q (w 0xacc1494ab19002 0x29de53b87b49567 0x1f563ea801501c6 0xc5c4a0836b1539) (w 0x2ade0ed8558956b 0xf2c27a817f0e95 0x33c3b74ab9877a 0x123255dc473089a)) (q (w 0x39c23f4abd8236 0x1a3c1854abf88aa 0x14940e9854a8d1f 0x1cd4304454b8a3e) (w 0x27f64fe830a8e6b 0x1822363c6d50d8d 0x37414046d591da 0x2b06483881691db)))) (q (q (q (w 0x204a372c6e51025 0x1b541674ac19582 0x2b0e47884e88dab 0x29063048a410915) (w 0x1ed2562c43709e9 0xc7c1d14ac7954e 0x2b2e29b85d89593 0x1d2a566c54d0b3d)) (q (w 0x19140ad807b0312 0x43c24586c10e5a 0x1b060b0879309ae 0x28d2567c07b02b5) (w 0x66c2804ad182c6 0x9560cc82548a03 0x17420e4c1950391 0x66c28245d18a2e))) (q (q (w 0x94e0cc82528a0b 0x7e20fbc19703ed 0x6540e641f9832e 0x9460cc8250839b) (w 0x174a137c51704dd 0x144c2ac45d38a2e 0x1576289855c8ab3 0x156a2c5c5150b15)) (q (w 0x6642c3455b8a26 0x8e621e82388b0f 0x238a0f5c18f03d5 0x142c2a3443d8c22) (w 0xd9e18283668a8f 0xd8a1b2c30506c9 0x142c2a44363860a 0x172e28785ca8a93)))))) (q (q (q (q (q (w 0x8fa120c1910481 0x6340db423f8322 0x105e1838416836f 0x1052209c3070825) (w 0x63c0f44415860e 0x6e60c681b883d3 0xc9a194c3030651 0x64c27e43278606)) (q (w 0x13ee0c984fa89fb 0x2772471c4d31245 0x136452749238c26 0x293e2668a6093bb) (w 0x132247bc61111ed 0xbec4b944c98c2a 0x256e009895a92e7 0x29324b1c61512c5))) (q (q (w 0xc145234a4d899e 0x29862668a7e948f 0x260a52ac30714a9 0x137455d4983861a) (w 0x26064ba898094ff 0x1a55dc16913b9 0x188c00346218c42 0x186e30d80068c47)) (q (w 0x1a30ec61d000d 0x18c402740078c3e 0x187e327819e809f 0x67a318c651033d) (w 0x19540cf464f8ca6 0x1946344830a833f 0xd1a185c68d0615 0x1d0430443478d32)))) (q (q (q (w 0x18fe396863e8c13 0x18e2027c72d009d 0x1c7c1a346398e3e 0x19063428640868f) (w 0x1a4a329c7250db1 0x1c9433046558e4a 0x186e393861a8cc3 0x1942318c7270c61)) (q (w 0x1c5c30e46518e4e 0x193e38b864e8c3b 0x196a342c7170d15 0x1be4003465b8df2) (w 0xc2e37c830a800f 0x1a3a310c6cb0c41 0x1a0c32f46898d96 0x188e34186228cbf))) (q (q (w 0x520cac1950029 0x66c00a41a38346 0x65e0cb80148337 0x520ccc1990029) (w 0x1fbc00a46838f66 0x1a363fd80148d17 0x52347c7f70029 0x1ffc00a46938f22)) (q (w 0x1b2e3f980148d33 0x6ba00ac7490029 0x440d7400d801a 0x4e00981ae8023) (w 0x13ea0d7c30909f9 0x14240d744fb8612 0x13ee28484fa835f 0x8e227ec5110a09))))) (q (q (q (q (w 0x137455042398a2e 0x1b6626889628a0b 0x292237cc4d914a5 0x183c530471782c6) (w 0x1c9626e8a788e3f 0xec2393c3151305 0x54c1d4472d8632 0x1adc497848f089e)) (q (w 0x29ec39d873d12ca 0x1d061ad8ac882a7 0x205429c85770b29 0xb9436a47498bce) (w 0x8c426187930222 0x1ed40888a348f23 0x5843b781810f26 0x1d241de84f508d6))) (q (q (w 0x1d063a088068f67 0x26e23f7c3bd07d2 0x1fde50a87f38412 0x18ac3d988170fde) (w 0x1cf448a892f0c52 0x204418b881b0f22 0x200c2f388151016 0x1e464098809145a)) (q (w 0x1e423d9c111152d 0x1e46408831708d2 0x1c1e38389131575 0x204418b84570f21) (w 0x179c28085eb0b72 0x182c234881a8f23 0x204418b87910fdf 0x1fee26c87b48f23)))) (q (q (q (w 0x204418b84390f21 0x1ffe0c087928f23 0x204418b84330f21 0x340cc47918bd2) (w 0x46c51a49638022 0x5840bd876f0f6a 0xfbc3a488169307 0x131427a8749877a)) (q (w 0x18a433c87b30f26 0x8c43fd873d14f6 0x19e43d987fe9373 0x26e43fd87ff94f6) (w 0x16e42f582311006 0x179c40587910a02 0x126427a49b99026 0xd6c1d988069493))) (q (q (w 0x56c247807306ae 0x4443c943b38236 0x294e24c84c50916 0xc641d9c3b30f69) (w 0x29860b08809088e 0x58453084510765 0x1b1c3a48a5309ea 0x2454314862b0d76)) (q (w 0x206c2f388150e7a 0x17ac40187fb0806 0x1e44409881b1372 0xf743a043b39016) (w 0x260c27a8741877a 0x19e43d98793098a 0x245453d892f0c56 0x117c4048a2d0e7a)))))))) (q (q (q (q (q (q (q (w 0x16e42f582311006 0x202c3c885011026 0x1d261d985e7102a 0x290a4dcc96514f5) (w 0x28844004a4386b6 0x245435d844901a6 0x1dbc00580ab0162 0x11cc4048a2d0846)) (q (w 0xecc3a4840308be 0xbe21d9c7910626 0x178c113830104ca 0xfbc27884c50b1a) (w 0x1ecc49b8a348e93 0x6043c987b50222 0x1dbc3a484f502c2 0xfbc22f84731012))) (q (q (w 0x183430588171036 0x16e42f582311006 0x244c56847499022 0x1e4c36487b50222) (w 0x201a530c4c514a6 0x12a406786f906b6 0x6043c987b512ee 0x298451d84f502c2)) (q (w 0x200c306881707de 0x1dbc005833d0bd6 0x117c23988090846 0x1d24201860b1036) (w 0xc4c28083b30c0e 0x179c40a880b0f22 0xf745118ac08767 0x1fec560474987de)))) (q (q (q (w 0x150447e49779016 0xb8c2518a238a7e 0x1c642ff85fd0bb2 0x1fec53d88e912b2) (w 0x1d244bb8a150aea 0x17ac2e9880304ae 0x201440788111036 0xdec18988130fa6)) (q (w 0xecc2dd880b0f22 0x25de54686008ba7 0x2762530c499098a 0x13d44c187930952) (w 0x24bc3158a610e82 0x23a439e89150e52 0x200c22f8809145a 0x1e4440985d30bd6))) (q (q (w 0x16ec2f388151016 0x24442cc45d38766 0x260e16485688e83 0x18124ecc60b1035) (w 0x2564168848d0ac6 0x24ea302c67912ca 0x178626285e109e2 0x12a417286050c89)) (q (w 0x1dbc3c9811b146a 0x5840c381810f6a 0x178422f84f51012 0x205c1f785eb1006) (w 0x20544ec85cd0c1a 0x181c2dd87910bce 0x1e4651b815a8bc3 0x174a530c6210ccd))))) (q (q (q (q (w 0x17a440583b30bc2 0x17744a684488767 0x17861b48a9c8ba7 0x25361f7860d102d) (w 0x56a53cc10f0a09 0x2a5e1d48a8d92d6 0xdda550c15b0f69 0xee41d88ac980b6)) (q (w 0x2b4e3f9859e95a3 0x205c52586f50e79 0x35c3114ad5902a 0x26e42464ad781b6) (w 0x130c3c9811115b3 0x2b6e1ad88030932 0x44430189350919 0x242a56ec2e50952))) (q (q (w 0x1a9427b83a30632 0x2b7e408891515aa 0x2b743c98ab91436 0xd6c40188170aee) (w 0x17a4405880715b6 0xecc40883170bd6 0x1be2570c5e7102a 0x1ed43b784a9019e)) (q (w 0x5840c081870f26 0x1a1a572c80915c7 0x1ed2573c3210636 0xe943a58ae980f6) (w 0x2b8c27a83bd07f2 0x115c40489150d4a 0x201c1ad8adb15c2 0x204418b85e7102a)))) (q (q (q (w 0x17a440585eb1006 0x205c2bb872a87f3 0x28d432186028e57 0x1dbc17284a90222) (w 0x6040c387930f6a 0xef42cc464382c2 0x1bec32184f515b7 0x205440b857711d2)) (q (w 0x202c2f588030bce 0xa3c5584ae18bd2 0x16e42ef8529052e 0x1ffc47482310e32) (w 0x17a440585eb1006 0xfa427a8ad30a6e 0x10e4404881b15c2 0x115c21b84331436))) (q (q (w 0xc5c1d985e707f2 0x115c51643f99022 0x204418b85e907f2 0x14a6488859487f3) (w 0x2aba3ffc4a914b1 0x2ac211491189ee 0x296627b8a4a945b 0x13141f8817f09e9)) (q (w 0x2ac637a8a58955f 0x201a570c71d0bfd 0x2bae1ab835b127e 0x2bb6009800d1321) (w 0xae41138aef8022 0x2bc64088301057a 0x2bce29b81b10a65 0xd6c3528ae90749)))))) (q (q (q (q (q (w 0xf743a58807122a 0x2ba640a83bd07e2 0x23ba546ca8d0749 0xf2c5464af58542) (w 0x43c51a4a8d80f6 0x6043b7879315ef 0x205257cc161030e 0x28b4083472b8e56)) (q (w 0xbe413282710b72 0x8b411c82fb007e 0x2bc42a88527044e 0xec4549872b0b1a) (w 0xd6c5758807144e 0x120418983b31022 0xe2424c85e7102a 0x13143c982e5071a))) (q (q (w 0x2b642f5880307f2 0x13143c981110932 0x8e61fc85eb1006 0x202432185630e2d) (w 0x1dbc3da82e515d6 0x2b3c40342fb830e 0x2024364893f1226 0x1d2c17d8ae3091a)) (q (w 0x8e40b081890f6a 0x13141c687930222 0xfe41d984990712 0x17ac40185e7102a) (w 0x201c1ad8ade8473 0xecc1de83ef07ba 0xbee2f3881507f2 0x2bac293c18708f5)))) (q (q (q (w 0xc4c1d985e7102a 0x8e417d84f507f2 0xb3c17f8a048aa3 0x31c066862d1002) (w 0xb9424686f90d92 0x1ed43c9811b0952 0x1ed2321c1610302 0x190c3b74a2d8236)) (q (w 0x13d42a88ae508c2 0x17ac401823905f6 0x179c57483f88473 0x15462a6858c85f7) (w 0x13143c982e50e56 0x190e40884f50932 0x5843da80cf1301 0x11cc3b780731012))) (q (q (w 0x201c1db83b10632 0x20541ab835b15d6 0x117c5724adf8c86 0x8e417d864315be) (w 0xecc2f385eb1006 0x17a4405423987f2 0x1d0211cc23905f7 0x3ac4c843f98aee)) (q (w 0x1341b1464381d2 0x2b8e3268a3495bf 0x202a572c42108a9 0xcdc22a47fb8ff6) (w 0x8e42f487fa95d3 0x20443f783168473 0x154440d4afb8472 0x204430688170c16))))) (q (q (q (q (w 0x2bec4a683b30bce 0x16ec3024afd8472 0x12a417285e50c8a 0x1e4c17f8af90236) (w 0x117c0c088090f6a 0x182c40b881b0a9a 0x13d4401880b0c1a 0x253457e85eb0bd2)) (q (w 0xecc11c860715f6 0x122a11cc5e7102a 0x259c2244605926a 0x253620580cf0916) (w 0xc022e9c0d30ba5 0xafc5774967852e 0x122a57dc8110576 0x1dbc0878a35146e))) (q (q (w 0x2bf60b081870f6a 0xb9408886050c01 0x20542f788028c0b 0x18042fe82e50aee) (w 0x16a42b085fc95ff 0x1afc39b89590912 0x15862de87190e36 0x122a580c1111481)) (q (w 0x1ece30087b30b4a 0x2532581c8111421 0x25240ab4b05821e 0x2be43da4b078892) (w 0x2c26556881295f3 0x2a22585c6fb0b31 0x2c22544c5bd0aee 0x8c448d4b0d8a6e)))) (q (q (q (w 0xa5c40085ad0892 0x28f457a89c10d76 0x246e2de8a7b122a 0x33c48a86bb0891) (w 0xa842e94af58f6a 0x2c3e06787b48ba7 0x2c46190831b148d 0x2c4e067816914d9)) (q (w 0x24462d489110bb1 0x1e4c3da84a91609 0x2c160c3876f0302 0x33c03d810f160d) (w 0x6243c987b50e96 0x1ae2583c1610302 0x13e422385650dea 0x2c56205835b063e))) (q (q (w 0x292a544ca89102d 0x16f427c843d1356 0x113403989189357 0x2c5e03d8b129233) (w 0x2c6606781630e05 0x28d258dc3bd09e9 0x115c4ba4b1d82d2 0x61c583876e963f)) (q (w 0x4345674b078816 0x6043a587930f6a 0x244c590c1610312 0x12a43024b238c12) (w 0x8ac17a8aec8c0b 0x2bb64088301044e 0x2c962c1858111f9 0x1c642ef85d70b35))))))) (q (q (q (q (q (q (w 0x175e38c85d90df6 0x246e40c891b1035 0x246a593c2df0601 0x202411c88190816) (w 0xc5c235876f08ae 0x15fc47e491b9022 0x204c2ff853f0afa 0x14dc1808aad05be)) (q (w 0xa5c15182a50bb2 0x23a447787190e52 0x16f43e98805101e 0x2ca640d82391032) (w 0x1ed406781690e05 0x242c1d584970212 0xfac1f4874b1512 0x17b440a84fd1652))) (q (q (w 0x13d41de891b1016 0x206440d8b030852 0x115c40484330472 0x204418b846b0ede) (w 0x1ed40868b189237 0x17c440181810f26 0x1dbc48d8b051016 0xc5c22b846b1012)) (q (w 0x2c7c11c88191022 0x1eca48dc811062e 0x246a3d9c4a90222 0x2a26408831708d2) (w 0x2c0e08784a90915 0x5ec3a58b170edd 0x12a43604b1782fe 0x29a424446c18f26)))) (q (q (q (w 0x176427c8b0c94d3 0x13f41ad856114d2 0x181440185ef102a 0x16f440388090816) (w 0xbc22a45619032 0x176429b859e94d3 0xa5c5938600961b 0x16f453d8a3d12b2)) (q (w 0x202420589109633 0x1cec46c870d0e92 0x1d2611c88191512 0x126426285610f25) (w 0x16f4544874909ea 0x2c622b0c2391032 0x160c47e47498932 0xb7c30085ff0946))) (q (q (w 0xa9415185430602 0x28f42eb8959052e 0xfbc40b8a7b11d2 0x1dbc3a484f5077a) (w 0x203c2de856108c2 0x2a241bd87d3100a 0x202c11c88191036 0x1d264088aee8ac3)) (q (w 0x139220ac9fd0829 0x24b422384890732 0x29ec48a86b712ca 0x6c429749118e76) (w 0xf1c39a49fd8a6e 0x151e0ea854695df 0x244258cc8ef0bb2 0x53c3da4b1f8816))))) (q (q (q (q (w 0x24b424683a509d2 0x29ec48a89650d4a 0x2ca62f3881506b6 0x166a595c3bd1429) (w 0x15dc2fe4b2d8a8a 0x2cc624f8aee965f 0xcbe197854f0a59 0x17642fe853713f5)) (q (w 0x1cec46c85bd1667 0x13941de8a7b12b2 0x205c40d8915125a 0x14b2598c49f1662) (w 0x2ca440c4b3589fa 0x2062594c3c71662 0x10b42fe4b378bce 0xf0c1df84150aea))) (q (q (w 0x24b424684e5013e 0x29ec48a896512b2 0x2cdc40a835b1486 0x2ce621f8805101e) (w 0x2c3259dcb31166d 0xf0c1df8415085a 0x1234272809f077a 0x245446c8965125a)) (q (w 0xd6c521873b14f6 0x10fc59c8b3b102a 0x2cc440d8805101e 0xea220acb29102e) (w 0x2c36190844d003a 0xea42b5831f035d 0x2c3430b80430092 0xefc344895d0db6)))) (q (q (q (w 0x24b424684e50786 0x1adc4b286f10d4a 0xd6c39d8a7b122a 0x10342028b37102a) (w 0x1054488c8091222 0x2cc43e98805101e 0x9ec0db4415893e 0x148c2ef81d10032)) (q (w 0xf0c29f8347074e 0x2014407865b0616 0x1dba00cc8d90dc6 0xa5c16f8a51161e) (w 0x105c2de8a3d0bfe 0x12bc3c980190d5e 0x29ec4ac85750966 0x26c21589150d4a))) (q (q (w 0x1cec35b8447089a 0xdfc1d141d1863e 0x1e4311427b8702 0xe9c1d1874b008e) (w 0x20142cf83bd07ee 0x204459540798fa6 0x7431143478a32 0xdfe1d383a3008e)) (q (w 0x26c1bf8079068d 0x202418f844d088e 0x14fc34888050fa6 0x105c2de85d90a6e) (w 0x74413d80190d5e 0x111c226842b0136 0x245435b88d90d4a 0x2014407831f0e76)))))) (q (q (q (q (q (w 0x6640484151036 0x206203cc1510f69 0x236458c415185f6 0x17a440c41d18e76) (w 0x194437481d084f7 0x113403c83a683a3 0x7441e1831b09d6 0x203c0a884af0b7a)) (q (w 0x202420a881b100a 0x1cec35b80190b22 0x12ac48a892d0d4a 0x17642a385dc8033) (w 0x54632886e900f3 0x16621a3c5ed1029 0x16ac12c819f0b06 0x150c34486db09f6))) (q (q (w 0x16f451e8b2d0bb2 0x18a439d88d90e1a 0x17dc2ec437f8e7a 0xdfc59b43f78b2a) (w 0x1f4c402880f0abe 0x105c5058814882f 0x14e440b873d0c52 0x236425784ab07ee)) (q (w 0xf1c39e86290e76 0x6640d8019102e 0x16ac2d480a10825 0x105e093899087ef) (w 0x8ac11382f50021 0x13ac0b08aed0602 0x16f414b81d10786 0x20144078811147a)))) (q (q (q (w 0x14642c88915125a 0x1054405881b04f6 0x12cc3c984ab095e 0x151e1e48aa484f7) (w 0xe9c1d1804706cd 0x151c1fb851b09f2 0x1a144ae869d0d5a 0x203c2de85d90a7e)) (q (w 0x1cec46c870d100a 0x12ac25789150d4a 0xf1c0e8881706cf 0x12bc402880f0786) (w 0x204a0e8c5bd0956 0x10fc40d827b06ce 0x202c00c85e91032 0x282c1bf427b882a))) (q (q (w 0x74413d8817087a 0x12ac2f488190b7a 0x1f4c402880f095e 0x10fc20a880b1036) (w 0x18a439d88d90032 0x39453b40198e7a 0x3ac57440e58faa 0x24b42a384e483a3)) (q (w 0x645778817122a 0x9ee2f6880a8033 0x14ba1b3c5bd165d 0x1a1a1bfc535069a) (w 0x19b40ac441580fa 0x151e58b87b48a37 0x180232dca2509e9 0x25642d6848b058e))))) (q (q (q (q (w 0x1cec53d870d12ca 0xc4c591865a858f 0x19b600c880d1022 0x1ba624c84bd12ed) (w 0xfcc3eac35315a5 0x64406866d1236 0x2ae42cc43f38bda 0x15dc2ff82e50f26)) (q (w 0x6440683f3102e 0x256440d88190b7a 0x205439e862914f6 0x29ec4ac86e90bda) (w 0x20642de8019101a 0x126416343f39036 0x1e4c2a38561069e 0xfcc405840b0c0a))) (q (q (w 0x206c1cb88190b7a 0x200c4048019101a 0x64590880c858f 0x19b62f482c687e7) (w 0x1f52374c5e7058d 0xc3c4088a25061a 0x6440682c70472 0x260c246491b8dd2)) (q (w 0x2054395835b0aee 0x19b440588030dd2 0x205c53d86f112ca 0x12641a7466d9236) (w 0x182448983f30cda 0x203440182c70472 0x149c32d42c78032 0x19b654483131022)))) (q (q (q (w 0x12ec405840b1485 0x17bc40a866d0932 0x202400c880d1512 0x17bc163466d9032) (w 0x246e2f882c68dd3 0x290c24c8b070cb5 0x205448d880b0816 0x2044336830f0dd2)) (q (w 0xb1c4048019101a 0x151c360466d9032 0x20242058019101a 0x1b0618f84468a8f) (w 0x19b4374c5eb058d 0x151e2a387b48cdb 0xe5c2f8880b0ac2 0x20641638019101a))) (q (q (w 0xd9c2f788149237 0x202c2a3834f0932 0x64406891b0be2 0x205c53d8959058e) (w 0x1ba440d88190cda 0x151e22b865a858f 0x2b4a336c45d0ac1 0x200a2a7c30d0a9e)) (q (w 0x18ac59086e98be2 0x20441638547122a 0x2cca48dc019101a 0x191c4bbc95911b2) (w 0x12a40878acf0c8a 0x1e4c3da891b1016 0x28ec0b081810e96 0x20642de88110a8e))))))))) (q (q (q (q (q (q (q (q (w 0xb1c54483ef1036 0x19b21f7c019101a 0x2a241f784bb09e2 0x6440682c7072e) (w 0x6440682c708ba 0x17fc2bb834687df 0x28f414b830105be 0x29ec4ac88170b7a)) (q (w 0xd1c1f986e8868f 0x206440d89150c56 0x12a457f434787de 0x202c2b081810f26) (w 0x25642de8397068e 0x206c1f7881714f6 0xd1e00c880d1032 0xd1a1f7c4fb0b51))) (q (q (w 0x6440682c708ba 0xd1c22e8238868f 0x6600c880d058e 0x57a163c24d051d) (w 0x12fc18b434780fa 0x17dc2b243f38982 0x19b622884968ac3 0x167c5698aad0716)) (q (w 0x13f42a6852d0a9e 0x14b401a81c88dd3 0x98c12a491b8a5e 0x205a4c1c2950526) (w 0x20441de83c70aa2 0x103c06b844e8aa3 0xf0c1df84149573 0x111c1d183a9080e)))) (q (q (q (w 0xea618f8b0d1572 0x10562318459062d 0x2ab22a9c5530a59 0xc5a574c52d0696) (w 0x174223ac47508da 0xadc2f2829104d2 0x33c06e876f1002 0x16142cf4aed818e)) (q (w 0x1ba4091841695ff 0x12cc2758793077a 0xe5c4748a3f0d9a 0x13f42a6852d066e) (w 0x119c3b7816b0032 0x641cb854d15d2 0xf1c1fc441789fa 0x205420b86e9902e))) (q (q (w 0x1ba63748814882f 0xc7c1cc856107ed 0x257437586ad0a96 0xf0c1df84ab0d12) (w 0x1b3427c84eb147e 0x1cec38686e311d2 0x16445538a7b0de2 0x203c20b88130dd2)) (q (w 0x206400c85d5100a 0x20543da880d1016 0x1a941d4441784f6 0x188432e43a98d76) (w 0xd7c0e98023036e 0x149455c8725089a 0x203c18f83a90a3e 0x1aec27c87d3100a))))) (q (q (q (q (w 0x642a88734836f 0x119c40443a98932 0x1b8c0b581b70ede 0x204c48a873b147e) (w 0x205440c80190752 0x203413d84170932 0x188c34f41b78f6a 0x187c33081e88753)) (q (w 0x1cec38685a8882f 0x185c08b83468a97 0xc6c203840f12ba 0x33c53f84490642) (w 0x203c2f888030f6a 0x1dbc1bd87d3100a 0x245435d862b08e6 0x202440588111436))) (q (q (w 0x20640db801908be 0x3a41258294836f 0x154613985d0868f 0x2a222b0c1090e05) (w 0x2a92330c30f0626 0x119c3b7871f02ea 0x2bbc58f88171012 0x6dc24f88190032)) (q (w 0x102c36046ad901a 0x1ba65128afe8d83 0x102c2398af50edd 0x64356845f1012) (w 0x1b020dbc1b71032 0x3340ac46ad8e7e 0x29fe538871e8e7f 0x203400c84670ede)))) (q (q (q (w 0x2014407849f1222 0x20340db85a10fa6 0x27ea17dc1b705f6 0x1ca427285fd077a) (w 0x2a7a488c49f0d9a 0x11bc11c49fb849a 0x6600c81b705f6 0x1cb20dbc46714ed)) (q (w 0x291422382fb86ae 0x6dc4044a458816 0x13941de8a45036f 0x23a448a86cd0d76) (w 0x6440388190e3e 0x1ece17287b2948b 0x9ea552c91d0f69 0x29fc405427b948a))) (q (q (w 0x1ed2522c4670ede 0x1b1c224848b029a 0x29fe38f89150d76 0x2ae64048aa78816) (w 0x29164058819148a 0x119c3b78a71147d 0x29de53b880c95d3 0x17842a68b270e55)) (q (w 0x204453b846d062e 0xd4c2f18019100e 0x13941de8a3f02c2 0x2ba440688e90d9a) (w 0x9ee406827b148a 0xc02522c3310a59 0x11b416085e50aa2 0x28fc0b08a710ede)))))) (q (q (q (q (q (w 0x15460268a0088db 0x9ee406827b08d9 0x11b61d8834b1539 0x2a92500c0731541) (w 0x293a53bc3b700e6 0x201a516c357145a 0xd9253bc01914ee 0x1ed21b2c95d0d36)) (q (w 0x4245004a9d82ba 0x2a8636985989403 0x100c22a80c71539 0x1b3448986bf0912) (w 0x1dbc53884e70dae 0xd5c1b5807311c2 0x2044198893f0772 0xca254ec019100e))) (q (q (w 0x2a962248447004a 0x20644068a9d1571 0x1cd61de8734953b 0x2a76405880d153a) (w 0xb7c14b81610601 0x28b430085db14ee 0x18ac2f788030b7a 0x1cec46c89150d8e)) (q (w 0x28b640c8a7b12b2 0x18a451683bd0b35 0x2a7440985390e7a 0x9ec40d880d102e) (w 0x2b2c4884a2d9016 0x244639d88e911b2 0x25de36789770da1 0x206c40c85bd1221)))) (q (q (q (w 0x9ec4068a2d1016 0x24242ef49118bda 0x2c424486c311b2 0xc4c3218abf0806) (w 0xb41bb89910392 0xee4575835300b6 0x205413d881b127e 0xcc429a81db0a6e)) (q (w 0x201c48884fd148a 0x1762321c80b0032 0x139436888d90b7a 0x206440d880d0d87) (w 0x190c13d83bd0a6e 0x201c48884fd148a 0x3a452f46438032 0xc5c4c881c90832))) (q (q (w 0xd4c1b48373005a 0xcc4408893f0772 0xef436146d183b6 0x14d429b86430da2) (w 0x206c4068331148a 0x244427e881904f6 0x202a321c019100e 0x1ca41b346c3954e)) (q (w 0x242640a881711d2 0xd14569837b02a1 0x111c2ec84070a6e 0x1ca439786b311b2) (w 0x1dbc57882df0c02 0x139c272816114e2 0x201440785bd12ee 0xc6448485910a32))))) (q (q (q (q (w 0x202400c88070762 0xb7c57849919032 0x29c44ac876f0c02 0x1764273871b02c2) (w 0x2b4c2de853712ee 0x26441b4890912ef 0x20243618019100e 0x203432187351032)) (q (w 0x190e488827b1036 0x19440138695064d 0xf4c1e685bf0a42 0x205c3728ac10a72) (w 0x204c00c8805101e 0x1152361c73b0dc6 0x16c24480e50806 0x3961d883b906ae))) (q (q (w 0x28fc2728ac70d85 0x204c47486cd09f2 0x1b0e40c843f1036 0x73c0cf857b0b2d) (w 0x17042ef85210d12 0x14e41e983cd0b7e 0x201440788171582 0x1c6437d84f90fa6)) (q (w 0x204c39d86e311d2 0xec41b489768dcb 0x1a1a39ac4e5077a 0x15942b3837d009a) (w 0x14dc29f859f0aea 0x147c203840f0046 0xc642928447089a 0x202c1de86e50e6a)))) (q (q (q (w 0x1b0c4048aa709ca 0x201c3e98805101e 0x23a436684f90032 0x1cec37189150d76) (w 0x206c4098a7b0de2 0x1a52361c819102a 0x190c36146e58ca2 0x9ee13d880d1222)) (q (w 0x190e2a081b30a41 0x57213cc2790bb5 0x179c13d46c381ba 0x24261ab83b68e6b) (w 0x1794488c5370b2d 0x2646159830092ef 0x17f434487150b95 0x29fc1708729080a))) (q (q (w 0x2014407872b11d2 0x205c40a85770b42 0x17a440585eb1006 0xf341e9881b036e) (w 0x1cd447884e709ca 0x6de40b827b101a 0x28422e5c0210651 0x2ac448547158712)) (q (w 0x2bac07284650d8a 0x139453883bd0ede 0x204419888f109ce 0x175440b8019100e) (w 0x177c2a2862481cb 0xf341e982970d22 0x1b3438c84e50602 0xb7c17082e302c2))))))) (q (q (q (q (q (q (w 0x1cac38f88e9080a 0x2014407880914fe 0x165a1e6c8170fa6 0x204c29c88e90df6) (w 0x20542bb83cd01ca 0x17a42f388031016 0x9ec0db88170bd6 0x14dc29940e5901a)) (q (w 0x9ee57985de836f 0xeda1e6c11b15b1 0xdac46a46c580e6 0x1cd61c5859e8e57) (w 0xec246ac4510761 0x155456948f186d6 0x28fa516c31707ca 0x396072880d158e))) (q (q (w 0xcc449f8ac90771 0x9ee13d828294e3 0x11de186831308ed 0x2b4253bc0dd13b9) (w 0x1fca53fc30d0656 0x1cd456947f38716 0x1fce3f98a148e6b 0x13aa482c9050bbd)) (q (w 0x1b441de85950da6 0xcc452285350a6e 0x159c38285508da3 0x1cf456a86f10c52) (w 0x201440784f914f6 0x205440b85770032 0x201c368880c8aa3 0x172c4d246d18032)))) (q (q (q (w 0x172e39d86b7089a 0x45c2b4804702b5 0x2b5c2e54a9d83ce 0xf4c348895d0caa) (w 0x2a743a084af0956 0x29ec30486f11226 0x154440986d11012 0x201440788170aee)) (q (w 0x12bc25580190fa6 0x17b440a85f11006 0x2034072849f1016 0x172e2a68a448aa3) (w 0x147c368c53715a5 0xee41db831906d2 0x11541d78496954f 0x17dc16585669563))) (q (q (w 0x2ac420185a90b5e 0x26940ad80c70212 0x204c27c8aa700e6 0x1b3427583bd0b96) (w 0x1bc44e086e31226 0x29ec39d860911d2 0x20542f888030932 0x202c2f684fd0aa2)) (q (w 0x206440680e5093e 0x15922e5c019100e 0x1a6c27c8a9d06c6 0x167c4ae81510aea) (w 0x13ac29b8345077a 0x236448986cd0bb2 0x1cec30488e90de2 0x206c2de859114f6))))) (q (q (q (q (w 0x201440785cb02a3 0x17c440184af0956 0x17b427e8551102a 0x2034072849f1016) (w 0x172e40480191032 0xc4c18c8aed0899 0x13f42a68ad30a5a 0x2ae61a2851e953b)) (q (w 0x45c31186910682 0x26940ad80db01ae 0x204c27c8aa700e6 0x1b3427583bd153a) (w 0x23a435b86e31226 0x2014407873b0c12 0x205400c88070fa6 0xc644db47d39032))) (q (q (w 0x203c3e98150953b 0x6425784ab100a 0x154440a85f11006 0x127c40585ed09fa) (w 0x20642e5880d01ca 0x127c40585e90f6a 0x109a0a8c0e5101a 0x29c52f45518866)) (q (w 0xd4c48545cb815e 0x1c642ec47d38a5a 0x154e1968552954f 0x166a55fc1d70391) (w 0x138c3a04ac98da6 0x205440b857702a2 0x39424f880b0bda 0x2b1c0a840e5901a)))) (q (q (q (w 0x1122072c0e5101a 0x102c22341518816 0x102c2f5881889c7 0x200c32289650912) (w 0x1ed406786f902ba 0x16f456044899012 0x15bc3e988190e83 0x25041d8881b0bce)) (q (w 0x6440380e50cc2 0xd2c568822d1022 0x13d45448a1b097a 0x201c3308941155e) (w 0x3940bf88110032 0x33c2058a6c82ff 0x33c18c898094db 0x117c1b488090762))) (q (q (w 0x2b1e3da88111436 0x19844a0818109e9 0x204400c880701ca 0x202c24c84889597) (w 0x12f450b8a570ede 0xec41ab83b900e6 0x2b2c2628a890696 0x201c07286611282)) (q (w 0x1ed256ac8110032 0x295c3b78ad502d2 0x13140bf874b1022 0x13f20bfc0e51596) (w 0xc3448583b106d6 0x206c50a87409597 0x19844a0845f0662 0x204400c880701ca)))))) (q (q (q (q (q (w 0x259458187b48e83 0x202420584e30d6a 0x1c9c1c983190e82 0x250427a84cb061a) (w 0x6440380e50cc2 0x5fc3c9880b1022 0x2b041988aca95ab 0x201c07286611282)) (q (w 0x2b2e40d88110032 0x13f429a809514c9 0xee41d8836b0fe6 0x1d042ba8a8295af) (w 0x206c2de8acb15ae 0x250422f845d142e 0x6440380e50cc2 0x202c25485a11022))) (q (q (w 0x1d0656a817f0f26 0x1d04404840b15f9 0x1e4c40584a901ca 0x28023a0cad502fe) (w 0x58422884970c9a 0xda427a83b1076e 0x19844a08a170976 0x204400c880701ca)) (q (w 0x124624883b09403 0x250425d8a890696 0x6440380e50cc2 0x2b1a565c7411022) (w 0xda43b783b700e6 0x19844a08a1b08e6 0x204400c880701ca 0xc342934ad582c2)))) (q (q (q (w 0x2cd2293c0e50cc2 0xd4c1a583b106e2 0x16f456085271512 0x2b2c27a8ad51036) (w 0x201c07286611282 0x28042d088110032 0x28c456945278e82 0x250454483530696)) (q (w 0x1dba560c8110cc2 0x13d40b08473158e 0xda41db80730976 0x299c2128496958f) (w 0x11ec0c2808b001e 0x13d454983b7158e 0x2b0418684bb06d2 0x19844a08a010a4e))) (q (q (w 0x204400c880701ca 0x1242293c7410b42 0xd5c2444491865a 0x1dbc1dc83b100e6) (w 0x1174238834b02c2 0x202c26584a909ea 0x6440386611282 0xc340bf87931022)) (q (w 0x39429388190472 0x6629388190bd2 0x2032072c34b15a1 0xbac401417f8c1e) (w 0x2be427a830114a6 0x1af435a891312ca 0x117c404840b0d82 0x206440988111436))))) (q (q (q (q (w 0x2bec2aa854d0766 0x182c40d85570e92 0x89c00c860d102e 0x205c0bf88071016) (w 0x2c221d9c0190c1a 0x206440a84fd162a 0x11a42e686e91012 0x17942378a1b08be)) (q (w 0x89c1158afb0e92 0x20441d9859f0aea 0x205c0bf88071016 0x64305881b0c1a) (w 0x28943f780188767 0x204430688170766 0x253a1d9c01902fe 0x1e443ff4489819a))) (q (q (w 0x155631682d08a4f 0x167a330c6710505 0x6235ac3170726 0x2c1440446c18c1e) (w 0x11bc11c881908be 0x1ba600c860b1036 0xe241c98acd08d9 0x286c22f86e909ea)) (q (w 0x182c40d880b1022 0x64306881707d2 0xece360880d0766 0x14b2374c23b12c1) (w 0xc6418f88130a9a 0x1ed403d80cf1302 0x196c27e874b02c2 0x28ec40485ed0ede)))) (q (q (q (w 0x11cc23482390976 0x206c2378a1b08be 0x2044306860b102e 0x6440386c1101a) (w 0x2b1c50d46c18766 0x64408860f101a 0x286a1d9c6c10766 0xecc0bf874187ba)) (q (w 0x276436080191022 0x14403740198032 0xece21c85d082ff 0x2a8426444398bca) (w 0x9cc2f244c987b2 0x17242e38b248ba3 0x1d26088848a8d83 0x24323a5c2e50c05))) (q (q (w 0x1dbe50c83330866 0x1e462a185451649 0x188a3c9c087076d 0xc5a3dac113022e) (w 0x235a3f7c4c50986 0x443ec480386d6 0x16a2403c82b0026 0x84455f480b8b7a)) (q (w 0x34403480d805a 0x20462f484fc900f 0x108a4a7c0870775 0x5b43db49818866) (w 0x298c0e6821293b3 0x294e01a82129403 0x25fa550c80d0a5d 0xc3c23e497f819e)))))))) (q (q (q (q (q (q (q (w 0x20ac403447988f2 0x201e1f584f488fb 0xc0255fc1670f6d 0x2002560c2f50572) (w 0xbd41804ac7843e 0xbdc17a847c9597 0x177c47a8522959b 0x23d60ed81cc8a47)) (q (w 0x5140a3820b00e1 0x186614b86188417 0x2b5615c82bd08f9 0x2b5e08784d902b5) (w 0x19fc31586c502a9 0x1fa2362c9e1059e 0xcc41dd80591366 0x26ce4f089930b96))) (q (q (w 0x265256cc1730f19 0x10543e8890b1356 0x1f344f083570756 0x1f3c4fa8993133e) (w 0x247c2f685e909fa 0x26cc543899495d3 0x105424b87d1137e 0x264c4cf86071426)) (q (w 0x15dc57483bd123e 0x17b42f489f50f9e 0xfb418b87cd0832 0x264c4cf83e107ce) (w 0x1fa21f0c91f13c2 0x23da1f3c497014e 0xfb63e884f9137e 0xedc543c085138d)))) (q (q (q (w 0x1fca574c3e113c2 0xcac575c31708b2 0xda44cf83b90662 0x278457483e113ca) (w 0x27845438993123e 0x3a407587e887c3 0x11641f64a879326 0x265418b85e90f9e)) (q (w 0x267c18c83310656 0x278448f83691326 0x27944fa83e10f9a 0x17a43e74aed95d2) (w 0x267c20a87d11356 0x247c1b483571326 0x2ba44f289f513c2 0x1f4a578c3e10f9a))) (q (q (w 0x264c4cf84151022 0x2bc44ca4af3923e 0xda41f08aed15e6 0x247c4f08ae913ca) (w 0x2ba63ea87f287c3 0x27844c98a9507cd 0x26fc33543e7923e 0x17c43e7899d0f72)) (q (w 0x2a1c4f582a10bd2 0x1f4422a80c7123e 0x264c47089e9082a 0x16424b466b933e) (w 0xdcc1d883bb1426 0x27844cf866b152b 0x284c1f3466b923e 0xda41d88a9507cf))))) (q (q (q (q (w 0x264c4cf84550cd6 0x280a335c91f13c2 0x13b43e686cf12b2 0x280a576c3bd07be) (w 0xe52493c3d9124e 0x4fc30180630aea 0x1b5c367864112b2 0x81c03740638c0e)) (q (w 0x193a36bc395040f 0x147c34280bd03a6 0x233c34e813d0a4a 0x1ccc39483630c82) (w 0x27dc30181e703ca 0xf5436b8575136a 0xdec576806309da 0x1f143dd87b1072e))) (q (q (w 0x1e3417281730966 0x2712031c6070e8e 0x27ac3948295119e 0x10544df892b13b6) (w 0x26743c684b300c6 0x2b409187b90f9e 0x125c2f885e90212 0x1f0c48f8481133e)) (q (w 0x1fa418c89f507c2 0x19ac22989e10666 0x249c4f740639326 0x5cc2f887b905ca) (w 0xfcc1db878d0116 0x181c03184991426 0x1d1c3e1891f133e 0xccc19589f507c2)))) (q (q (q (w 0x18e4f089930cd6 0x18c50989f3076d 0x276a05ec99f13c2 0x1b3c20a8959137e) (w 0x5cc25984ed15da 0x1f3c3c683bd05ca 0x17a40938a670f72 0x18c05e84970be2)) (q (w 0x27844c9899f0c0e 0xf843a387c3123e 0x8ec2d5406393ea 0x14645758992817b) (w 0x267c48f89e106d2 0x1f3420a83ec87c3 0xeac2f487cf07c2 0xc64195806306d2))) (q (q (w 0x27844c9899f0cd6 0x23f2031c9f5123e 0x1fa21f0c5c50b86 0x271c1f6c0870112) (w 0x27844cf8451121a 0x264c48f8419083e 0x18e48f85ed00c6 0x1f4a276c26904a5)) (q (w 0x13f420a8317065e 0xcc44cf89e506d2 0x10744f080630f92 0xcbe48f89930832) (w 0x27ac39182a10cc1 0x27a40638a870bb2 0x238452f87d1137e 0x14dc0d8832f082a)))))) (q (q (q (q (q (w 0x1f3c27e852d0a6a 0x1f24198899f0c0e 0xda44f2899300c6 0x17a44f0891f06e6) (w 0x107c24b432f923e 0x267c0168a130fd2 0xcc41dd893f123e 0xcbc4d989e11326)) (q (w 0x13f22e1c0630f92 0x170c2e2c5350bda 0x1f242f489e10662 0x27cc4c9891f00c6) (w 0x264c198832f0776 0x18e4f080630f92 0x14d429b81b113a1 0x227c15088110a5a))) (q (q (w 0x181c22d845913d2 0x2a1c4f580c70bda 0x18c2698331152a 0x264c52f899f123e) (w 0x17a448f432f93c2 0xda41f3893e88b7 0x13f42968353062e 0x17b454a832f08b6)) (q (w 0x264c4cf833114be 0xec2197c91f13c2 0x264c54a845507ce 0xf9e4cf89e1123e) (w 0xa0411d85f1107d 0x105444f82a1018e 0x115454a8a8713d6 0xf9c1b488e113d2)))) (q (q (q (w 0x134c4cf891f13c2 0x17722e1c99300c6 0x19a438c86418b7a 0x227c15085c30c0e) (w 0x2a5454389eb082a 0xda447089e908aa 0x18c269889d07ce 0x267c4c989e1123e)) (q (w 0x28021f3c91f0bd2 0xeb410c81f912b6 0x23dc44d89c70fee 0x267c20a889f0b7a) (w 0xc4c44e832b0632 0xcbc4ca845b133a 0x27841f383330fd2 0x134c48f85f11326))) (q (q (w 0x1c2c2d5421980c6 0xf9c22982188b87 0xb943d042199326 0x198624c84bf0c02) (w 0x43424b84bf0f41 0x18a450546698212 0x181c2bb85ff0e62 0x11644c9466b85ca)) (q (w 0x8dc2a089f08d9f 0xb3c28f83f703ca 0x18b4467873705a2 0x1e84399872905ca) (w 0x195c30384bf0cc2 0x1f9c449891f0902 0x16f4214806309a6 0x226c11089c687ef))))) (q (q (q (q (w 0x299c3d083bd0cd6 0x16f41fb8497024e 0x20fc33486cf113e 0x267410c83730be2) (w 0xcbc4ca891f13ea 0x22744f083e70632 0x17b403184d308b6 0xacc44f4219923e)) (q (w 0x1494467871913c6 0xa5414881b1052e 0x280a1fbc06309a6 0x125c33b84990e52) (w 0x181c11880ad059e 0x119c469851e8853 0x33433e877d11fe 0x27ac11d86c5059e))) (q (q (w 0x21c3f4842907ee 0x22741998319076e 0x116c2f6899d13ea 0x20fc172832f132a) (w 0x235c3ab81650be2 0xcac10c831706d2 0x247c4cf899307ce 0xfde03184d313c2)) (q (w 0x19ac29e853b07c1 0x7941fb83bd0dbe 0x214430382e513ee 0x227418c87e71126) (w 0x20fc4ca899d06f6 0x17b44fa85770be2 0xf9c1958219062e 0x18c269899f1326)))) (q (q (q (w 0x278448f832f08b6 0x49c09187e887c3 0xda419983f3092e 0xf9c1958219062e) (w 0x247c4f0899f1326 0x271c22983e087ef 0xfdc3d0810d1136 0x264c1f385f1107e)) (q (w 0xf8603184d3123e 0x2a1c4f5823b0d89 0x227a214c063018e 0x1c3423385ab0b7a) (w 0xb3c066867b0efa 0x134c4c9823b0d8a 0x2b424b44bf80c6 0x14dc0d8858d052a))) (q (q (w 0xa522a0c51f0a4a 0xb3c11886578422 0x27ac2a086e70c5a 0x1fa40b28429097e) (w 0x271c46b80870eae 0xb941f083df076e 0x20fc1fb87a1021a 0xda42f6899d0be2)) (q (w 0x116c44e8219062e 0xf9c18c83330656 0x247c4f08993133e 0xcbc4ca806309a6) (w 0x10f44e185a880c7 0x267c1f6890c8433 0x247c20c841f13c2 0x271c031899308a2))))))) (q (q (q (q (q (w 0xcbe054819880c7 0x17fa1efc8cb0771 0x107c50443e18afe 0xfb60e1829287cf) (w 0xfde0cb81950425 0x14b429a81db0391 0x76e2198a188393 0x14d2214c3530a65)) (q (w 0xcc40e4445b8662 0x76412a82908393 0x7664c181cb034a 0x16a225fc55108a9) (w 0x8ec2d6454189f2 0x19a64d388b08cc3 0x19ae18186e5064d 0x16b21c6c38d0801))) (q (q (w 0x8ec13f44019382 0x144c52288a28d8b 0xf7c52f46cf8a22 0x24321efc331141a) (w 0xd8a36bc43308a2 0xbc19d43a98752 0xb44c1433b88aa 0xbc29a41d983b2)) (q (w 0xf64460402f805a 0x2b4c1a683b88dbf 0xcb4214434d87ca 0x194435483da865b) (w 0x10a62bb85fe87cb 0x26f2372c34b0679 0x16aa033c06500ce 0x25f400c470b89f2)))) (q (q (q (w 0x18c22f89428e67 0x20461e5859a8fd3 0x1eaa465c0dd0891 0x247e42487cd021a) (w 0x1dcc41f84731099 0x7a43108664924f 0x256e10f87629257 0x22b4008800d0d19)) (q (w 0x86c10a800c8d1b 0x86c10a89629327 0x26763e38012932b 0x210c008800d0fb9) (w 0x440068682933f 0x267a4cec99d0f8e 0x17ac129499f8026 0x7c40cb49b385ba))) (q (q (w 0x102c2de8604936b 0xce61bf83388c0b 0x14d227fc4ff0a69 0xf6443549c38632) (w 0x70410949c58792 0x27461ad8adc938f 0xe8a068c0d11375 0xdc4de43a386b6)) (q (w 0x13d41c8814a9377 0x70414a49bd898a 0x127c259879e93b7 0x278e2de886c93c3) (w 0x1d8a4f2c5bd1179 0x16f444749e98b7a 0x12fe2f584be93d7 0xc024f8c4f91059))))) (q (q (w 0xd6452a49f385d6 0x92416e435986ba 0x85410d801305d6 0x144c55649f5841e) (w 0x13d2504c5110622 0xc3c2654a878722 0x278438044cb861a 0x132e265834e8e03)) (q (w 0x1f2a4f0c5f11049 0x13f42974a958aee 0xc5a556c5ef0bd6 0x140a1f8c3f107ea) (w 0x2ada1fac5730bce 0xecc575c5e506a6 0x767 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1425502),(23,127008760782983),(39,126033247002113479417102347),(49,1835103),(51,16616688715103144019930474951534026758),(60,931039717589282765553613455432),(94,13651113095330338922551),(104,3122240453370060352856836095339397995703648263),(114,8634058125577939419337),(148,707150362641645626),(168,12618090912057635037206),(169,2596381189501071964797173506818079),(191,774704907479539853),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,99515601338502),(215,194621209362531),(219,127006881923177),(220,1324114368224616454),(228,69823804979453883109982342),(229,1035923583082487942),(230,1035927981128999046),(232,1040449725516931207),(236,599232499111764944048062873743),(237,968391031765778567),(244,1342104577746755594),(245,1342130966025822218),(247,8670987641972487217325),(251,1053944579064430763),(252,1053944578930204810),(259,85771571798154),(261,544755278406032920444406988938),(268,36574286205943719618429010),(281,16616688732438838669006218255830958086),(284,133605763907758),(287,11289668611578937106450),(288,11289920815357093109778),(296,1089973376620331187),(297,1089971177462849682),(298,1089973376486105234),(311,136355885252793),(316,930969599633468175430514532391),(317,7626953603620156585099904277733398),(353,9150431837357522288792),(355,1094477526137757862),(381,114363101438023),(389,14794739153262386675778),(403,12027664488512367419398),(404,12027736546106405347334),(406,127007486189734),(407,98416425255046),(410,1040455772629418119),(412,69823804974949734867583110),(413,8486470663288824971407),(419,968376736504135827),(420,8486466158039661658246),(422,8892384599653953904782),(423,123709823721632),(428,2028466291749516073564784185065478),(433,12175256455500821782538),(434,2150183031385254387290908018622474),(435,114852675774871425656905820),(447,127008761258150),(454,8855446083207178027152),(455,16108069073),(465,100949253964441708053258310),(468,1825610005947136739023415943446534),(473,616567288431679170616388649127),(486,38689094629935189449990175),(495,8523422700980246069390),(496,14020102020550418202669),(498,2271877492634163252127011237855298),(499,69521315270132641979064454),(502,1040432681274695830),(503,111838699131638170830815314),(504,1026944424327389329),(505,1026942225773822109),(506,1062978720112394410),(507,788210208669253766),(508,576522881891811408),(512,1878064824006098994),(521,12470404365078758055954),(522,136904500240588),(523,247605539200120032794440384522),(532,14020102020550821240892),(540,1121529363692978356),(542,1693419988130340967),(545,36574249222369283047620663),(557,1040455773166624934),(566,1035945575999725770),(570,136904500150425),(571,136354475983053),(572,136354475983000),(574,819754099772031030),(580,232749654376493142173167067150),(584,8523391177981945307337),(607,8043748798921450897554),(611,123160135155868),(612,38689795678270884327718929),(613,1013429776415981724),(625,12618090912057635037254),(630,1103514961828012178),(637,194620672491619),(638,16242262243),(639,1094503917571063974),(640,15705358563),(641,16242229475),(642,10551929453568162258970),(653,2596388618048186500197491214073878),(657,38690090808164962095530022),(659,2170450587824091512782729209135118),(660,4722875449008146071632),(672,13651113095330943262802),(675,8892357587952868188320),(676,13282196222757367775272),(677,4722888963654916227154),(679,1085496168560591049),(680,133055538421906),(681,1121523315976560841),(682,1950091627960025114),(684,1080992019110232232),(685,1117020816129196200),(686,1117024664621220008),(688,5719067175281458667542),(707,134702658117778),(709,131957302050988),(710,8892384613399460028624),(711,1080987070167130256),(737,1616856045618741298),(738,1089998118115131558),(741,1040449725315375251),(744,1121523863249158325),(745,316949224343168704206558650393),(747,15200693644017011589200),(752,69521315265630145689002184),(770,316949224306275218258498379805),(772,28992077918),(779,14351864145614343323654),(780,1715973171444654196),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(786,15089887040847405711394),(787,3449143),(788,3481969),(789,3514655),(790,3547451),(791,15237533085669964701778),(792,14499591230488700059682),(796,3449113),(799,3416349),(800,1693423836756598840),(801,13208413748962376736809),(805,117660428451898),(806,19261292638),(807,14647165183078376472610),(808,14499591248083033849922),(809,3187043),(810,3187015),(811,824256600088952975),(813,8892357587952868163744),(815,3350823),(816,13651113095329265180727),(820,15369437304),(821,247614002861602096447494873094),(822,8117553798961654456474),(824,3547447),(827,3383611),(828,3416379),(832,14020102023299734405180),(833,80273610948638),(834,14647165200672710262850),(835,2028448957264014187361744988487686),(836,14942313105852063088706),(837,1035908187906162790),(838,8929034874177625145458),(839,1080944184179867760),(840,15052993570294320398402),(841,702641815480746012),(844,1116972981198831736),(845,3187019),(848,3383631),(849,4722789864670293966862),(850,3514703),(854,38689869442727531560755279),(857,3383639),(858,72846340947973834312122568),(859,3449175),(861,3514711),(863,3383643),(864,2454461274167221145002836253540386),(865,86441664482175249685929998),(866,11437499272096421175334),(867,3514715),(869,1053922586415644778),(871,125908511481958),(872,1085496167017054313),(873,3023201),(874,4722789854223926706202),(875,1026938926702125198),(876,4169401060405050687502),(879,8929305058264664907793),(881,3449191),(882,126458200121478),(884,34758831188952051053969430),(887,3383659),(888,3416427),(890,3481963),(892,27808651491856696322809878),(896,123159933321309),(897,4722789838828884672534),(898,111225898279994892151955529),(899,111526764432600378628030481),(900,1026944424931451080),(901,13651113095330943262770),(902,3449203),(906,125359158288584),(907,26296350451642499535708185),(910,3121521),(911,6510305312),(914,576508585757302815),(915,8301989710103513186464),(917,1058459725644046478),(918,114363102478407),(921,1687726),(922,1085496168627699915),(923,3383667),(924,25569525854),(925,28186771550),(926,28455207006),(927,86441664338047417159204889),(928,1121521666642026703),(932,104575551798932480008347677),(933,14020102016151365050397),(950,684627416971264024),(951,8412683685340961161351),(968,2454451369437833468400015279292450),(969,936862535503962251),(985,7708172398800219968447085843800093),(986,123615100291544634567647238),(1001,9150666051479402201286),(1002,1085496167017054409),(1004,819735405792378934),(1006,837749804301860922),(1007,927821796849270862),(1008,963869287847886934),(1010,981864992377716826),(1012,16711794783),(1015,1026944424931295389),(1017,614091105900292577526392905928),(1019,614091105900292577526392914120),(1021,14631157855),(1023,104576031423285595509874717),(1025,1058459725644292241),(1027,1013430876330262673),(1029,1666398390298886226),(1030,12215181455),(1032,13577380161131920351249),(1123,196819561537603),(1124,196819561537571),(1125,12617996332616565317663),(1126,113813011112078),(1127,3383655),(1128,3383583),(1129,9150621011627119288416),(1130,968389932321726666),(1131,932357836364963985),(1132,3449209),(1133,3088753),(1134,8264979067335235330075),(1135,1094503917638443206),(1136,125358755643545),(1137,10551974489564368805902),(1138,8486484160886587252763),(1139,2892063),(1140,27717009502),(1141,3088695),(1142,11437373169657520209951),(1143,576527280542302264),(1144,1058460275534569670),(1145,576514084926259232),(1146,1049465169229701254),(1147,4464634545523806453830),(1148,8855473062466563088465),(1149,1080943081916342302),(1150,2028448957264014187371642338213922),(1151,3481959),(1152,1914086473058533414),(1153,1697913690944749606),(1154,576527279736995896),(1155,4722911482203815600222),(1156,114363101986891),(1157,74962256293719262832951494),(1158,1026937277166174350),(1159,544997684500291640),(1160,1657452764567838828),(1161,3547423),(1162,28723642462),(1163,4722789852024635015190),(1164,103370832354882263361699855),(1165,8560329705972183711912),(1166,86441664500191847218667534),(1167,1080966175620202523),(1168,936862535705477259),(1169,13872496542762679066649),(1170,1044962122311065775),(1171,837735507831504920),(1172,963850593868234838),(1173,163425616233561760373040824326),(1174,3514721),(1175,3481935),(1176,125909182128248),(1177,14631485535),(1178,3121499),(1179,2580767),(1180,1008886590141939808),(1181,837770697841574044),(1182,8412728729038447321295),(1183,1040449725382910154),(1184,1026944424327389391),(1185,14362984543),(1186,2810167),(1187,1292563883072208918),(1188,2810143),(1189,28412966809682179250143254),(1190,284754622187009191971888775193),(1191,932356186829086859),(1192,10588949044705714552854),(1193,4722789853673566847002),(1194,1040432131183337622),(1195,2892119),(1196,3416445),(1197,133052651946000),(1198,14315123807345938333762),(1199,824241204979908742),(1200,18136064257745605194104854),(1201,8412526043962317013138),(1202,3416411),(1203,12617777209),(1204,2031745),(1205,2744607),(1206,16644833409),(1207,102810176348190),(1208,131951596937240),(1209,1040456870933225647),(1210,14362722399),(1211,111230362982074064168689772),(1212,15369683039),(1213,564568667813843078033297686688),(1214,13825851487),(1215,28412966809682179250135054),(1216,119861130453138),(1217,8929061901822569136274),(1218,1044962120432017583),(1219,1040432130981970062),(1220,136354072559711),(1221,13208413754460270542886),(1222,136353267253343),(1223,136353804124255),(1224,136901815623840),(1225,125356406595719),(1226,1026919683100893330),(1227,1053905541636317214),(1228,1089999759597133854),(1229,8634085096041432768608),(1230,98967590600734),(1231,8412553066109837049914),(1232,8265123215508995563547),(1233,1035930179346415643),(1234,4722789838828884639758),(1235,16711983288),(1236,8855446075509857976462),(1237,4464630041924447559754),(1238,299615645609533294567408197657),(1239,1040445877024571527),(1240,8634058125027579117706),(1241,56826413423925238221193362),(1242,842269349062525062),(1243,113812742193233),(1244,23287824478),(1245,136123913954134861145157962233594213646345),(1246,8301958174457740894356),(1247,136347294523422),(1248,3416435),(1249,127008760971335),(1250,1080977166776803345),(1251,824254950485901447),(1252,92368641532038),(1253,1630414672786972770),(1254,299616552599009877521898815513),(1255,1666398390298755122),(1256,316945295002213565533790887965),(1257,8633913992245169733770),(1258,80273879416966),(1259,986402131606552718),(1260,819708462119526417),(1261,824256600088952967),(1262,10551947470165694996502),(1263,1058466322848465038),(1264,102816551747638),(1265,1089984367642452046),(1266,1089999760805240938),(1267,96216797241383),(1268,1089950282781990928),(1269,1089990964712218714),(1270,13651108582383788974135),(1271,11744968734),(1272,8486321992267675230262),(1273,102816686710944),(1274,8412557566959477219471),(1275,32644945174212514352021530),(1276,11585073225236054728730),(1277,73450729886136926427529384),(1278,127008760471591),(1279,2028463815567242959403672777801746),(1280,8486322025257252274310),(1281,14020102018901151023164),(1282,101167351906355),(1283,68917073721256414755258518),(1284,127008962691278),(1285,1657395039200698448),(1286,1040449725315760270),(1287,1058442130840731787),(1288,125359158296776),(1289,15302631633),(1290,74962293209726508034818248),(1291,125359426822348),(1292,968389382498336903),(1293,136904500322508),(1294,1914089222441615402),(1295,1085491219147604166),(1296,8486326530506415587462),(1297,20106703344301110340738612848971055138),(1298,1085492869623087313),(1299,136353804820632),(1300,7261870236196289693586831184281622),(1301,12349448352),(1302,75264524655621865488376012),(1303,117661570228358),(1304,1058466322915647686),(1305,10589007612394208985120),(1306,10551929440923711389721),(1307,2842911),(1308,828762948898046099),(1309,123709823754385),(1310,576527280475193400),(1311,576514084926357536),(1312,4722789871818260496410),(1313,38689574254288856049926223),(1314,1044962122311327951),(1315,2028466290842674116885172300431366),(1316,123709018079325),(1317,1630365194696540234),(1318,38689205287875585987837974),(1319,1558298803491651610),(1320,103366442328217),(1321,896312544523829383),(1322,2028466291749516060052333485178886),(1323,125359426732185),(1324,1630427867262050378),(1325,86441664356061815668711446),(1326,5756068777307792465944),(1327,1040449725517127830),(1328,11326598117525976858630),(1329,96218677321870),(1330,7674777888649368625296),(1331,114363102093451),(1332,968389378673074311),(1333,38689094571355955815170065),(1334,284754622150097659189390417934),(1335,28412966809694823701012506),(1336,70730683825120790760251596),(1337,106390194929471083222999072),(1338,126455515504774),(1339,86441553801713007995387935),(1340,86441553801710807428620317),(1341,27918336094),(1342,576514084925866013),(1343,8634058129426297249993),(1344,102816686514329),(1345,576524531226361948),(1346,316949224343254284145827569744),(1347,1013430876196044941),(1348,1013422079767593088),(1349,38690090763120168722120729),(1350,279802861550175733525608874001),(1351,13577744960948678787176),(1352,4722852923312622231581),(1353,114363102478471),(1354,128650444644382),(1355,232756606401022273084432007182),(1356,1085491219147604103),(1357,123707676098713),(1358,113808983597127),(1359,8486331036855090659496),(1360,1044962122311057551),(1361,13208413754460270772294),(1362,846849518089057877544720253000),(1363,1855553423341944936),(1364,950360688727310483),(1365,1044962122311065769),(1366,127558852501670),(1367,123708816728209),(1368,544759813907237043329574289551),(1369,136901479940246),(1370,581901340111485295569820836040),(1371,8855486620552901755047),(1372,13208332681419164295238),(1373,86441553675596823252877329),(1374,104575551798932479471476767),(1375,819708462119526429),(1376,99516541018265),(1377,4722803383716721328160),(1378,123709354016928),(1379,12215001142),(1380,1589841044790116432),(1381,101167217770653),(1382,851280396406726710),(1383,86441664446133808216096785),(1384,8634058125577939419334),(1385,1085496168627699916),(1386,833265998165647414),(1387,10551947455322220896270),(1388,702614870398582801),(1389,1657439570428305516),(1390,38689611147776452572176413),(1391,12175256455500821782571),(1392,1661898639029403708),(1393,38689094607384752834166809),(1394,1094492920239800467),(1395,16617114724944771795730637837180223498),(1396,614091105900292577526392914123),(1397,75264635363109006095089831),(1399,4722875442960161013839),(1403,86441553801698162977775641),(1408,38689094629935189986861085),(1409,12765570287405264789533),(1413,1855553422805008464),(1416,2028466291749552967052931537059858),(1417,28412966863724824620048398),(1421,123709823385681),(1422,10551929440373620023313),(1426,2292182186367447838471540521107490),(1427,12349341757),(1431,14020102020550821240924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456429,get4 s2456429 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456429 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffa576c60d0b2d 0xa3a1fec3fd061a 0xf1c27443ff841a 0x2bce29c859695e3) (w 0x153a57ac4551285 0xe922a7c30f144a 0x135c1ad89150d4a 0x2bee1ad87c095f3)) (q (w 0x14a257ec35b0919 0x1572294c60d0aee 0x178c0f08aff86a6 0x2c1e24f87c0960b) (w 0x237e1a9834b11bd 0x2c261f58085076d 0x1cf2586c2b3051d 0x1572480c4f91202))) (q (q (w 0x704077435186a2 0xa3c0548254961f 0xbd44ce4b158526 0xc3452b4b1785ee) (w 0x8ac113899c9633 0xafc15d899c963f 0x2c8e2f387ce9643 0x23321a6c30d0699)) (q (w 0x1cfa594c30d06ee 0xb0454d473f82c6 0x293618f8a4c9657 0x2cb616082ef0601) (w 0x11f6115822708f9 0x13d4598c4571281 0x8c42dd82749667 0x4f41678601016a)))) (q (q (q (w 0xb9431f867912b2 0x2cde22e8708966b 0x2b5255bc513156d 0x5e45604ad58562) (w 0x2cb60bc8b2c9583 0x282a55ec4d91579 0x4c4b14a0b8c1a 0x1a06305868092c7)) (q (w 0x232a501c60d1405 0x13540a848cb89ba 0x276e07589da82a3 0x2b3a581c4d91605) (w 0x135c3ff4acf89be 0x247626c891c8fff 0x6257bc16315ed 0x13743614b3980c6))) (q (q (w 0x2bc630a8af08d87 0x2532393c3130e4d 0xc141b2494d89aa 0x1ab626b86ac86cb) (w 0x2baa495c18f1255 0x18444834aeb934e 0x28f63058a3c920f 0x2bba2f0c30d0bc1)) (q (w 0x137c5464aef8c2a 0x2c4e26e8b12951b 0x1322592c50d1649 0x142c3c844c98c2a) (w 0x143628686c08f23 0x288a360c4d914d9 0x13744bf4a238a16 0x54e26f815292ff))))) (q (q (q (q (w 0x3ca2ebc6110bad 0x1c12078c0f10016 0x135427140f38c2a 0x12fe2f884be89c7) (w 0xd9a382c4d115e1 0x134457743678c22 0x290e26b8a4294db 0x2bbe30e86330101)) (q (w 0x29a24cfc843133d 0x7044c14a698056 0x2cee27c852095e3 0x23d22bcc57911f9) (w 0x1e6a47ac0350a56 0x72a47ec7450792 0xa4a0e5c2550016 0x70c57542558056))) (q (q (w 0x2cfe594833c967b 0xa4a5a0c0610691 0x15c427e4b43967a 0x14bc1bf855c968b) (w 0x14dc18c898486ff 0x1f0c0c487468abb 0x2d1e1e383cb130b 0x18c63188673054d)) (q (w 0x1f02339c4991635 0x2141dc4b1b8bda 0x1d5c1e588629693 0x22404386829697) (w 0x17941348290969b 0x2d462f68890969f 0x2d4e45b85391189 0x264c008801307ed)))) (q (q (q (w 0x2d5610a821b07ef 0x264c00880130d15 0xaa45abc21b042a 0x4c34c4b599146) (w 0x2d6e458800d0022 0x77410a82a90566 0xce619c853496bb 0x2274441815110e5)) (q (w 0x2d862de887e96bf 0x4ba5b1c35b0ad5 0x17bc27e4b65814e 0x2da6073829096cf) (w 0x285a5b5c40b0b51 0x12a44a64b6d898a 0x2c961eb8b24929b 0xb1a5b7c2e9033d))) (q (q (w 0x22b24fdc9fb03ae 0x1a325b8c8b10b7a 0x4400986990b7a 0x66a5b9cb71001a) (w 0x144400680110026 0x2dde0e1837e96eb 0x6525bcc24312c5 0x2df60088b7b8026)) (q (w 0x2dfe3b183cb10d9 0x22425c0c5bd1181 0x223a5c1c7af0952 0x105a5c2c7ad0952) (w 0x16f441a4b8783fa 0x2b6e56d83b69713 0x176a5c5c4f308d9 0x2e40334b8d8a72)))))) (q (q (q (q (q (w 0x19e09f813d016e 0x2e6501871d1415 0x1c76178824305b9 0x1ee2369c6d31415) (w 0x114c0774b8f8bde 0x2e4e2f587b89723 0x2e5622a834b1421 0x3ba12ac02d04a9)) (q (w 0x1c725cbc45f08e6 0x170c290471d824a 0xb7405382908b87 0x77c1bf4b998496) (w 0x2e760e189251737 0xa3a5cfc0e90521 0x6fc5bc4ba18386 0x1a025d1c2910526))) (q (q (w 0x14825d2c60b0e72 0x1f2a5d3c9990a72 0xa025d4c7cf0bce 0x13743b44bab8476) (w 0x12ec3c08a170ef2 0x13643b44bad80c6 0x2eb65d68baf8ef6 0x2ec63bb84df0ed1)) (q (w 0x1e0400880130ed9 0x1b2a3b6c781001a 0x22940098011001a 0x1ec326891c9767) (w 0x4c0068196976b 0x4400687de832f 0x1e7a5dbc8650026 0x56c48e8bb9821a)))) (q (q (q (w 0x246e2a6891a9777 0x2ef6431835b1105 0x1be25dcc11b1771 0x3343bc46f986b6) (w 0x184c5614bbf81ba 0x4c00689389783 0x5c43a14bc38022 0x14c038417382e6)) (q (w 0x23ca029c14b028e 0x46c3c640718c26 0x13643de4bc58222 0x43c3cb4bc789ae) (w 0x1ee4067883a9793 0x33c4114bcb8ee6 0x1d5a5e6cbbf0ee2 0x525e7c16902d6))) (q (q (w 0x22545e14bd18022 0x4c006868a9787 0x1a325e9c8a30022 0x137c54b468d8026) (w 0x2f56306873c952f 0x1cfa5ebc0dd0505 0x9840cf4bd9821a 0x2c0a130c50f039e)) (q (w 0x1aec5af4bdb946e 0x1986205866096bf 0xe9a5eec4c514ad 0xf2c1fc4bdf863e) (w 0x12ac3444be18c1a 0x2f9610f880897c7 0x2f9e25784ab0d21 0xcd25f1c4af17c5))))) (q (q (q (q (w 0x8c0dc4335838a 0x2fa65cd852e8047 0x2fae14f829b0c49 0x120e241842b13fd) (w 0x13a2041c083135d 0x159a4d7c5990bf6 0x127c27449ff8dea 0x15762ae83a697db)) (q (w 0xeda5f7c08913a5 0x45c30b4bf186e6 0x15dc4ff8bd497e7 0x15562aa860897eb) (w 0x2fde4a183711265 0x1b525fccaaf14ad 0x1efc43889330236 0x2ff60d8828497f7))) (q (q (w 0x158e30185630919 0x2474560807316a9 0xbdc3f04bff979a 0x21dc5ff89dc9803) (w 0x289c136805297ff 0xf742f04c039596 0x1d4c1ec80b8980b 0x127c110821f10fa)) (q (w 0x280c0c38a488173 0xfe44ac8bcd077a 0x21f43068a7b0e06 0x2e4439811b0442) (w 0x179c2f4887110f6 0x21f430686088173 0x1e745ff89130442 0x21c449980b905ca)))) (q (q (q (w 0x2e63df883b0bd2 0x1834524c22110f9 0x1f825fdcbfb17ff 0x2b0410d8c07842a) (w 0x2f345ff87029813 0x2fec172879d1812 0x1efc43889330236 0x23ca5fdc8230476)) (q (w 0x18c4398bff87b2 0x24b44d74c0b8c1a 0x2f5448a83d90c52 0x26be306806310e6) (w 0xc02600c2f51801 0x303e14b8c0d8302 0x1ca450586731405 0xb3c33e86770c52))) (q (q (w 0x61c560879d021a 0xc0413681468ce7 0x1e746008181097a 0x2202600c109021a) (w 0xa5c15085bb0bca 0x165c5d585ff0a6e 0x19dc31486270e52 0x3004167867d0cf6)) (q (w 0x302c3398779179a 0x1d4c3f0860d0aee 0x86c10f821510fa 0x21fc411823b0442) (w 0x14a339c87b1076 0x13d44a1826d07ba 0x60425e87030602 0x1f8430689af1802))))))) (q (q (q (q (q (q (w 0x87c10a887d0ea6 0xb7c3df82210436 0x30245e682e50f3a 0x17b433982e50f3a) (w 0x20ec05c887f17f6 0x2b043ce40b98f7e 0x1f840b481650ef2 0x86c10f82150ea6)) (q (w 0x2f5205cc7bf0172 0xf645f646738c52 0x36430b46778c1a 0x26be1ee8a568cf7) (w 0xb3c33f892d09cd 0x134c172810d0966 0x127c28d467f8c1e 0x24ca28dc4d30236))) (q (q (w 0xa44e44bed8bd2 0xa61358271020e 0x196a138c4a10e91 0x11ac1f8474988d2) (w 0xe341db4bfb89ea 0xae454d438d919a 0x30063088b8c9537 0x2b0a326c64d159d)) (q (w 0x44c5f94c0b8942 0x19ee06a867a97e7 0x1f84608c2bb0601 0x30562628a1a9827) (w 0x2e44044c1789ea 0x13ec2e085aa8173 0x1efa36dc6db033e 0x6244034c19979a)))) (q (q (q (w 0x2bac13483b2900f 0x7860f08aaa9837 0x2aae132826b051d 0x2fea60ec1bb1629) (w 0xa41464185830a 0x1eb2014c265034a 0x2984120428d8b7a 0x16b620585ac8483)) (q (w 0x47e30e863b023d 0x9060c8809d0481 0x84a530c08714c5 0x23f42754bfb8112) (w 0x20c247ec4e70966 0x1d8260fc82d0a9a 0x27164e28751078e 0x226a610c40b1605))) (q (q (w 0xf244304c238c1a 0x309627384eb093e 0x1da2613c7e3023d 0x30a621f8bcd01a6) (w 0x4ba0cbc011032d 0x1a32615c0130022 0x654147468d915a 0xf1c5648704985b)) (q (w 0x30c624f8754985f 0x30ce3d5810f1119 0x12b625884ad0d21 0x1c0a258c91315ad) (w 0x6fc58a4c358236 0x143c28585d8837f 0x21c406e8824986f 0x30ee08a86869873))))) (q (q (q (q (w 0x123261ec62b15ad 0x29ec561896506fa 0x2c0974c3f893a 0x4c5e8412f8012) (w 0x46c40e4bd1801a 0x49c09187de9883 0x30b60cc8c2c9887 0xaae155824716d1)) (q (w 0x472622c23b0da9 0x149208ec61d0c76 0x15dc435463b863e 0x4c3494c4790d2) (w 0x1a3a349c011001a 0x3126008800d0026 0x1a1a625c5cd0bc9 0x5342454c4d880e))) (q (q (w 0x123a0a6c40b02a2 0x65a1b0c11906c2 0x59c3cb42038406 0x12c625886c8989f) (w 0x1b261ad810f1519 0x31460b3816d0e89 0x8ba629c4b10ffd 0x1d1a117c1a50352)) (q (w 0x2b3a56ccc5115b2 0x59c52d4c55821a 0x2f061e48bc098af 0x139262cc1650f41) (w 0x1f34583874707b2 0x4400687e498b7 0x59c3b34c5d8026 0x5c43c64c5f82d6)))) (q (q (q (w 0x312262fcc5f0ed2 0x46c4264c499152 0x221c62e4c619122 0x318e3ad8bd098bb) (w 0x5cc3b381750e89 0x319625987ae82e7 0x10e2633c4b30f55 0x6940eb81df058e)) (q (w 0x5d43b442c7855e 0x5ac3a14c6982da 0x1a32634cc690e8e 0x2aac58a4c6b947a) (w 0x127c51989dc98db 0x31be33489629467 0x1cec4d286b71231 0x2462638c0cf1233))) (q (q (w 0x218248cc8f3077a 0x23ca519c8391466 0x30946184c73878e 0xc4c23f4c2589ce) (w 0x3a4075819a88ff 0x31ae6358b5a98eb 0x1eba63bc127092d 0x230263cc84d0cfe)) (q (w 0x1b3c3e94c7b947a 0x12cc1464c7d8662 0x10f43d34c7f91de 0x31fc6324c81851a) (w 0x146463e4c7f89ce 0x6fe0d281be98fb 0x10f2641c5130a59 0x1d9447c876113d2)))))) (q (q (q (q (q (w 0x2dcc48388a2990b 0x90c6248b5b16f2 0x258c0068a20990f 0x440068b7a9913) (w 0x322e29c890496f7 0x323614781d7153d 0x116a647c3311219 0xbdc6244a6594ca)) (q (w 0x114c5174c919582 0x2b045e84a2f8066 0x2f460b68c510eb6 0x31463cb810f1079) (w 0x2c5251cc0e11471 0x31e2649c9a70766 0x2c5263cc7af02ce 0x50a0e5ca9f0396))) (q (q (w 0x2bca64ac05500ba 0x1d7c3b08c978aee 0x22ec5c0870a9933 0x15dc4f24c9b9182) (w 0x22cc2de842893cb 0x1a4a64ec8b5116e 0x27743cf4c9f8452 0x15dc5414ca194b6)) (q (w 0x32960ef852e9947 0x23f647486cd11f9 0x319a349c7a50d25 0x28fc4798c8507b2) (w 0x319e2ea88e90e32 0xc0417582ed193d 0x30b264fca810f4a 0x5cc47e4ca786ea)))) (q (q (q (w 0x1d141ec87aa91fb 0x32ae501888c9953 0x28fc47984b31951 0x32be2de8906995b) (w 0x1a2c34c8c8b0d1d 0x23143d988909963 0x982659c84d0f5e 0x9dc6144261831a)) (q (w 0x153e188854e9853 0x2f7a5abc8a316ad 0x135c1d144db89b6 0x9c626682708747) (w 0xd82269c4d318ad 0xab45a7436189b2 0x13462688a72855b 0x19da539c61115e5))) (q (q (w 0x63c20b44cd899a 0x19de0c78b86882f 0x120a014c26b0051 0x13745374483860e) (w 0x2bce4278c2694df 0x327a364c1650d91 0x59c33f41838306 0x8ce0c882328cff)) (q (w 0x10e2267c4cf09cd 0x269c1d94b4f8566 0x1a8e26b86a28767 0x19325c3c9a71835) (w 0x13540a6464d89be 0x19e0b78066829b 0x1342188c3111631 0x135c57e44d18c26))))) (q (q (q (q (w 0x184e30a8c2e89ab 0x2ed21fcc60d07f1 0x278c21e44d789ae 0x22d24f1c86b10ce) (w 0x321257ec8c31936 0x15dc3af4b1987b2 0x2ed62cd859707b2 0x2262534c55114d1)) (q (w 0x1e442ff4bdf8aee 0x23644ac84b50bb2 0x1cec53d8ba50546 0x306e2de82e5147a) (w 0x17242e382a51649 0x17642ef85970b36 0x2c962bd819e854b 0x1e0a613c7b30f81))) (q (q (w 0x268c44487a7129a 0x30be0678a5a929b 0x11ea62bc7b31105 0x289c1fd8c85958a) (w 0x327e3d9888c9937 0x1e5a65ac62914e5 0x2c0265bc83d0952 0x22445c1884d0816)) (q (w 0x2dcc4778b5a9603 0x2c0658087ae9973 0x1f043aa81690ef5 0x1f3c57b87ac9977) (w 0x1d1257bc78910fe 0x59456b4cbd82d2 0x297652e876895af 0x32fe3e681630f55)))) (q (q (q (w 0x330617682eb16b5 0x330e17682eb0d19 0x296a662c2f51785 0xbd45ad4cc782c6) (w 0x29740b18cbc9993 0x332e235865a997b 0x4400981951619 0xbac1638c6f001a)) (q (w 0x81415989a70baa 0x6940ef8b4e858f 0x54418f888883bf 0x3946424b4f889a) (w 0x33362bb8a7281cb 0x39226dc3cb09b5 0x12dc3a540e5944e 0x67c25b8688999f))) (q (q (w 0x440098cb099a3 0x86c00c4cb1801a 0x236e46d843c99a7 0x316c3e14cd594e6) (w 0x316e47489a50d9a 0x1d9426783d90da5 0x227c44088c3117e 0xa3c5878290899f)) (q (w 0x33521ffc3ff1732 0x225c587c5770b7a 0x335e44e889b1132 0x8621ffcc8707fd) (w 0x31c43c3421989f2 0x271458c887d0f9a 0x23a44798719077a 0x31c610f816119ae)))))))) (q (q (q (q (q (q (q (w 0x226444b86fb1999 0x294463388e91136 0x2ce410f816118e2 0x1d942bb84c898e3) (w 0x31c444f88c3117e 0x132659c8161043e 0x23cc63d87191631 0x31c614b816111d2)) (q (w 0x5f447486cd18fd 0x31c614b816118e2 0xa5c6388a3d1139 0x31940be8b1898e3) (w 0x23a451f88f30e32 0x1324638889f1186 0x334c27e8b7702c2 0x2c6444644c99672))) (q (q (w 0x28fc4798719093e 0x225a638c16111d2 0x31ee44e889b195e 0x18143d04c7198e2) (w 0x21cc44e8883107e 0x2714479460598ce 0x17b46384c7f82c2 0x230c5ff876498e3)) (q (w 0x87c6388bff913e 0x31c659c84c902c2 0xfb4063816118b5 0x261c039809505fe) (w 0x70c1bf85ed0ae2 0x334c59c84c918e2 0x205458788128993 0x316e40c88171036)))) (q (q (q (w 0xffa638cccd16ad 0x2d4a1ffc21505fe 0x223a643c905147a 0xffa57bc5bd15ee) (w 0x13240c38c5b19a6 0x2124587884487ff 0x3272587c8471096 0x27944834c5b85ca)) (q (w 0x27966408c5b14e6 0x1e1c48f8a350f99 0x1ca431589e510fa 0x23a448a86fb0e32) (w 0x43438149e5961e 0x1ebc657c0cf161f 0x1e2c4268cd98fa2 0xffc4f28cdb9102))) (q (q (w 0x13240c3818102c2 0x5442f6883c87ff 0x16f421e87190d66 0x212c42488451796) (w 0x2bda359c84d1076 0x241c48a862b0bda 0x21e42f6894c95ef 0x253657b88b70f92)) (q (w 0x25944ac85ed193d 0x1eac58e86450cf2 0x1d843c3891f0f9a 0x1acc4a688c110fa) (w 0x220466c878a929b 0x1ace2f786b3129a 0x61c0c0816107fe 0x621ffc4c90312))))) (q (q (q (q (w 0x3ba4a6c4fd16ee 0xfb414782550152 0x2ddc2b8898705fe 0xffc4a680190386) (w 0xffe66984c9030e 0xbac1768c671785 0x1e8460d883e8993 0x1f9c44e889b0efa)) (q (w 0x13262648c6710a2 0x2c02302c5ed0c09 0x253644088c50bda 0x1cbc46c843d17a5) (w 0x2dcc62485770bfe 0xb7c17582ed1766 0x21324f2c9e51603 0x1f440678cc1161e))) (q (q (w 0x279444087af0f16 0x2f2e2f6888c93cb 0xffa359c6b313c9 0x88400c43ff85fa) (w 0x17fc254828c9837 0xa362ff89eb0c06 0x31aa1ffcc1b07fd 0x86c18082970552)) (q (w 0x2c046604603842a 0x86c30189eb8bde 0x2e6c55646039672 0x2ab62f781c309fa) (w 0x17bc624890f1765 0x7745ae821516b2 0x2c0618082970552 0x2ce41ff8aad0c05)))) (q (q (q (w 0xa5c1548cb88c07 0x335a5cdc2150436 0x133a264c4c902e6 0x31943d7878b02e2) (w 0x1812264c4c9113e 0x13244a68c7b02e6 0x87c10d8b9b0602 0x25cc154830082e7)) (q (w 0x86c5bb851116ea 0x18ac52d44c9842a 0x24543e187a1107e 0x31643e14c6798ce) (w 0x133a62ccad90eae 0x3164633889f18ca 0x253462c8604899f 0xbe401480c7099e))) (q (q (w 0x13240b982b10602 0x2d5a0b9c21f042a 0x2d6c267cb73120e 0xc04302c2f51892) (w 0x85410d81731736 0xffc59c86030992 0x86c4f58b0082e7 0x132a301c3ff0032)) (q (w 0x180c5568a890be2 0x132e0b983ff144e 0x2ecc2bb8ae114e5 0x312416f8b570bde) (w 0x2ab410282eb0436 0x6410d8cc116e6 0xac4180820505d6 0x2c02265c3ff0996)))))) (q (q (q (q (q (w 0x132c1778019155a 0x5bc3c644cb87fe 0x32644f28a5d02d2 0x23a437d8729193a) (w 0x58c3e4460385be 0x297465f8af70f4e 0x86c10f86030d66 0x642648b9b0602)) (q (w 0x5bc359460387fe 0x180c3d7878b0eca 0x2e6c180821f0436 0x18141ff80190992) (w 0x85410d8b9b0602 0x180e1ff80190992 0x11b4302c4710e29 0x20441de89e309ea))) (q (q (w 0x27a437d87190bae 0x1ace29c890711d2 0x247c4a6c1650e05 0x1acc3d587610f9a) (w 0x1f244d1894c8d67 0x31c35987a70eba 0x87c17c81ad0052 0x1ace1588301042a)) (q (w 0x1acc17a84cf1921 0x132410a821b02e6 0xac418084cb0032 0x2c3a267c3ff0c06) (w 0x1ebc06387d102ca 0x2d6c3b282f50052 0xac418084cf124e 0x87c10a860301ee)))) (q (q (q (w 0x5cc27083ff0436 0xa660d84cb0032 0x87c10d8cad1785 0xa920b9c019042a) (w 0x1df437d871911a6 0x21443f3889b0eae 0x17a43808a3f11d2 0xffe0148019043e)) (q (w 0x33c265c91918fd 0x2f0c3f0876d133a 0x58410f82150436 0x180e55d87cc899f) (w 0x32644248787111a 0x132c3e446b38a72 0x17643598879112e 0x16ec37d87190c56))) (q (q (w 0x30c13a88e9122a 0x31c07785e90bce 0x91c14782910382 0xbfc0b083ff099e) (w 0xa42f58019043e 0x6410f816117fe 0x1a4c657899c87ff 0x132e4cf87e10eda)) (q (w 0x1c6431586b30bb1 0x23a448a85bb0df6 0x179c05585010b72 0x70406380ef0bd2) (w 0x132c123828f0522 0x268c57187c88997 0x132e26588790f06 0x5841ff818119b6))))) (q (q (q (q (w 0x85410f821b05fe 0xffe01485eb0032 0x5cc12381030521 0x5e401482ff02c2) (w 0xa3a0b9c3ff030e 0x5cc5bb81c30b6a 0xa400c82ff0436 0x5f43d3417385fa)) (q (w 0x225c4798a7d11f2 0x87c3a743ff82c2 0x1ace2f48890899f 0xa5c469cc8b16b1) (w 0x87c10a84ca91f3 0xa42f580190436 0x1d2c0fd8cd08997 0x21143d3850d1962))) (q (q (w 0x171c3f688551146 0x322c2a285430b92 0xaa415785df0bba 0x1c6461b84cb052e) (w 0xa42f588e90e52 0x1d2c2f48b828a1b 0x22fc3d7857710ab 0x179c2868919909a)) (q (w 0xa42f588e90e52 0xbd46388bb28a1b 0x249e180821b042a 0x23a437d801911f2) (w 0x86c10a8cc891f3 0x23e45ae894d8602 0x642f3850d11f3 0x333a286c1730052)))) (q (q (q (w 0x171c0fd8a230afa 0x177465885df0b92 0x132c14b82a9055e 0x23a439487190f56) (w 0x22d445488590fea 0x17ac2f388bb1092 0x132e28688c30052 0x86c10a82f51891)) (q (w 0x85465845c78602 0x171c14b82a9055e 0x143445484cb0b93 0x2602265c1730032) (w 0xa442dc85e90156 0x85417c8273048e 0x179c28081730602 0x143601485eb0032))) (q (q (w 0x1ca42f388d31231 0xa42f5801911d2 0x1e1a286c50d052e 0x132c28688d3997e) (w 0x179c0b988f90997 0x1722286c0290032 0x64265850d1152 0x17a44c044cb82e6)) (q (w 0x9cc1238a390b72 0x249a286c2b10602 0x2d6c17c8bd50c52 0x86c10a850d1892) (w 0x140426582b10602 0x642f381730992 0xa660d80290bd6 0x73c026825f0ced))))))) (q (q (q (q (q (q (w 0x15942b385ff0bb6 0x1bbc4ac88d90a42 0x1bec37e86ff119e 0x15dc27c85bd0b2e) (w 0x204c40c88150a72 0x5ce40b880f1036 0x9c33544cb858a 0x58c3d0450d8a42)) (q (w 0x17ac2f784ca8b93 0x19ae65a87308997 0x2d5c5d98ccd1891 0x2e9c3e446fd8436) (w 0x58438147318f9a 0xbac16e83010212 0x31c0d8820d0e62 0x1bf41218291051e))) (q (q (w 0x1cec37188e90df6 0x31c2b0480f842a 0x1d9414882dd02d2 0x86c10f8b791982) (w 0x15dc2b381e31162 0x1e2c45f87d109f2 0x203c46288c31172 0x29ec37884cb042a)) (q (w 0x1bf610a86fc8ac3 0x2dcc2ed853917a5 0x1bec37e480f9892 0x132c47485610552) (w 0x17ac265856116ba 0x9340b944cb8bde 0x132c1588b69058a 0x13e42e141738052)))) (q (q (q (w 0x2dcc5bc88a30a72 0x2d6c5d9868d1892 0x8c40b982150376 0x39c14981b10486) (w 0x132c1588b69049a 0x72a0b9c5ef0052 0x1bf20e5cb1503ae 0x85410d8c490ce6)) (q (w 0x29cc5da8bde8563 0x23a437d83ff0a72 0x211462d87a68997 0x1ea452d87ca8ac3) (w 0x15845398577108e 0x182448984cb0302 0x58447487290df6 0x270457e80c70b87))) (q (q (w 0xef45f8467394f6 0x29cc408859b188e 0x6042b08c990a72 0x23a439486fb0996) (w 0x70410881990be6 0x91457e86731306 0x2704158821f0462 0xc9a122c17314f6)) (q (w 0x1ed429083430d2e 0x13e44808a6b00ee 0x22ec45a87611092 0x1cec37188c110b2) (w 0x170c265c703134a 0x19cc0d887310322 0x914148828f018e 0x6410f843f02c2))))) (q (q (q (q (w 0x5cc014873b0dc6 0xef45f886ca848b 0x20442cd8577188e 0x132a2e1c53914e6) (w 0x1cc42e187f511a6 0x84464c85f3018e 0x276c1488b9f0362 0x99417a8aab193a)) (q (w 0x1b8c122830105be 0x23a439d86fb0e52 0x6410f843f0562 0xd8a122c02902e6) (w 0x193c2f9869d0902 0xf440f281e70a7a 0x1bec37a85970aca 0xfe45f0825717ea))) (q (q (w 0x13e44748bd50aee 0x213445f8b5b0eca 0x1ff445788c31172 0x87c10a8245118a) (w 0x9160b980190436 0x158457e85c31931 0x29ec37d87291382 0xac451c8ac111d2)) (q (w 0x7045b48231043e 0x39c14985f30422 0x5cc0148019048a 0x31e454d889e81cf) (w 0x2d6c3e88ac104ca 0x9145b4823101ce 0xa400c821b042a 0xac400c40e782e6)))) (q (q (q (w 0x132e07382458552 0x39c2658b5d1035 0x132e17a8c0c81cf 0xb3a2e1c3d91861) (w 0x1f2a327c0c7140a 0x222c3c280c71576 0x17a41558c990522 0x211c158821f048e)) (q (w 0x244c37d8019199a 0x5cc014860911d2 0x2aec3e4467381ce 0xa444448783018e) (w 0x91c2f482ab0eba 0x244c00c8b57043e 0xa433988450c12 0x331a339c0e702e6))) (q (q (w 0x1e0c3e489a30c9e 0x193e3d38845030e 0x22343c380c70c05 0x17a415587610522) (w 0x2124158821f048e 0x19cc30489130032 0x91407381730052 0xaae0c083fe848b)) (q (w 0x3124158c2150031 0x180e42a87ae87ff 0x227c3b284cd0d65 0x230c0b0818102fa) (w 0x62339c8e90d9a 0x2d6a339c673129a 0x1ace15482af0562 0x23a439486030ce6)))))) (q (q (q (q (q (w 0x230c45f8577109a 0x39e0b980e7048a 0x1d3c1ec8ac90999 0x642f6883d043e) (w 0x83c1db42458a72 0xdac50b460387ea 0xef441c86030ce7 0x236c421859b1022)) (q (w 0x211429c85bd0aea 0x19ac2fe46039092 0x16f442288490c06 0x642f68603996e) (w 0x91441f81890e9e 0x212c073802902c2 0x19ae0b988451092 0x9142f68603107d))) (q (q (w 0x1dcc10f81630e9e 0xbe41328b69153e 0x1ee4636820503ae 0x21143cb866b0602) (w 0x39c014884b1092 0x315c3d0424582e6 0x1c042738603913a 0x18b40b080e70bda)) (q (w 0x23a439486cd0c12 0x19ae1228a7b12ca 0x1d5237ec22f0395 0x1a32398c7630f66) (w 0x1ecc2548111166a 0xa943bd481392ca 0x2f5431487311026 0xbf410a821b12ca)))) (q (q (q (w 0x1bf42f68c8102c2 0x23fc29c88c71192 0x1c64304862d17aa 0xa9653d88e90e52) (w 0xa943d382e50c9d 0x18b433581870312 0x5cc07386091226 0x285c30142a5848a)) (q (w 0x329c0d188fd06de 0x259414685750ae6 0x23a453d862d0e52 0x8342f681ad0c12) (w 0x2e7c54f89db043e 0x75c17c826516d2 0xc0416f8c6d040a 0x5cc28180e70052))) (q (q (w 0x2b3c3b0428d848a 0x2f2a17cc7cd123e 0xb943d58ba50952 0xa3415288c10f56) (w 0x39c2f380e7048a 0x1c64158880e848b 0xa5c15782a911d2 0x62417c4245848a)) (q (w 0x179c122428d82c2 0x69460e424581ce 0x14e458c859a854b 0x18a463d88e90e32) (w 0x6040be8bd50556 0x2dcc4838bd28557 0xbdc17a81cb0436 0x5cc12282ab0602))))) (q (q (q (q (w 0xaac14b8c868557 0xac638f888c8557 0x5840c0889b0bda 0xbd40e542f981ce) (w 0xbe418085c70397 0xabc1ff42f982e6 0x91415582f90552 0x32ca122c0e70bce)) (q (w 0x182431680e70bda 0x29ec4b288e90e52 0x2d42155c24502e6 0x5f444f8765099a) (w 0xc0217cc1610302 0xbe4359894d0396 0x39c47486cd0556 0x179c12281731186))) (q (q (w 0x2e7400c40e781ce 0x5ce07385ef09fa 0x72e3dc8c270f19 0x1f3a122c2af037d) (w 0x18b439489650396 0x18244748a7b134a 0x1cc17f83ed018e 0x13f42b885ed130e)) (q (w 0x9140b0801916ee 0xb3a0b9c0e702e6 0xdfa0e5c2e5021a 0x70c14785b50436) (w 0x5cc00c82ff0557 0x132400c417381ce 0x1ef20b9c0e702e6 0xb3e3e187471782)))) (q (q (q (w 0x1b3430986a10ab9 0xdbe61289c51466 0x1d5c44184d710c5 0x146a1b7c36f107e) (w 0x226c44683ff938a 0x1264167836f1092 0x21c02c80510292 0x2c540638c7504ce)) (q (w 0x5840c083ed051e 0x132417f82fd043e 0x17bc2f6898700e6 0x2ddc0b984fd0ae2) (w 0x39c01481c30436 0xbfc26440298032 0x6401481738556 0xaae40d802981ce))) (q (q (w 0x256436682f91965 0x1914468867912ca 0x13240b087d1123a 0x261c426889100e6) (w 0x13f45a285ef0bda 0x86c0e1837f1186 0x5cc07382ab0052 0x2b2a014c0e70556)) (q (w 0xfa453240e78552 0x153c18b41738662 0xaae2f684b90976 0xa2152c2af0549) (w 0x5bc3a340299836 0xb3e65e8a5d0f1a 0x1f0217cc1b113a5 0xa321b7cbc51772))))))))) (q (q (q (q (q (q (q (q (w 0x7b40cb428d8302 0x146e1278b9e8993 0x21c1fa838f076d 0x21820fac1f506ea) (w 0x41a1bac839186a 0x64c2d7438f9392 0xe2c50a454f8322 0x2b441d8830d062a)) (q (w 0x15ce0588aa88abb 0x171e02f80590691 0x180e3e584d50f79 0x2d8a327c369092d) (w 0x103c626466b89f2 0x260c01589d28d43 0x242f485f10bda 0x1ace4ba81c10016))) (q (q (w 0x1bf63e584dd10f5 0x2182398c3691435 0x203e5e387c109be 0x7661b481d90769) (w 0x204e03186071511 0x2c40983dd03b1 0xccc031845d0bd2 0x2fba0ecc6b301d6)) (q (w 0x76600481d90382 0x204e3e384df10c9 0x20563e484df10cd 0x2c0ec8af112f9) (w 0x17c42f486b301d6 0x1f3426f886a83b3 0x84c0ee84c89037 0x107427e85348993)))) (q (q (q (w 0x7640e381d1066e 0x24cc0e3c5ed0d66 0x76650b806283a3 0x107644484d90f91) (w 0x18c0ec830d0471 0x22436b423983a2 0x7440758a190472 0x76c0058a19084e)) (q (w 0x74407581c7101e 0x1f1c26c888683a3 0x71e0e381d103b7 0x1f7a0e8c00b14d1) (w 0x1f9211cc68309be 0x1f32213c68309b2 0xec2359c88d09b2 0x18c22b84531282))) (q (q (w 0x114c4908a1690ab 0x232604387fa918f 0x109c0ed88c700c5 0x2cc440781c701d2) (w 0x24cc031880f03b6 0x23241db48c78bd2 0x106c50348c986da 0x9ba46dc3dd1282)) (q (w 0x146c2dc845f08ae 0x93e031824f0842 0xc5c510836d0f25 0x281a137c41b0b6e) (w 0x93c213826f1192 0x76c46d85e70a02 0x18c463845d038e 0x17a440785e91266))))) (q (q (q (q (w 0x1f3c4d587cc849f 0x1374341426f8f92 0x13743e4436d9252 0x13743e6441b90f2) (w 0x1104317450190fa 0x26fc21e88f70e32 0x263c26e87cf1332 0x23642ec44418dfa)) (q (w 0x146e29c86070e5e 0x26ac13784d9111d 0x1f2a137c6b3083a 0xd9a2dbc88b09b2) (w 0x2dc4458862f8a36 0x228c45488ad114a 0x1e4e26f886c8e5f 0x21e63e584df10d1))) (q (q (w 0x8623c9c7930f9d 0x18c22f898d0b7a 0x18be2de862e8433 0x231e44784d90f9d) (w 0x1c842368629151d 0x181c4d5843d06ae 0x2d8443f85390aee 0x140437e898f0882)) (q (w 0x17b412789430836 0xa5c0d885228837 0x257c0568291052a 0xc64228849700b2) (w 0xda41db88550762 0x71c0318607142e 0xbee17d88f68883 0x22945b884f91356)))) (q (q (q (w 0x17b42208523915a 0x15dc54244418a72 0x14e430388a516e2 0x11041de89411193) (w 0x110603184570bda 0x55452580cb0751 0x1b9c37089130de2 0x6c44fb852503ce)) (q (w 0x2b43d7829505ca 0x16434c80970246 0xc6422884970212 0xedc42a83b100e6) (w 0x13d41bd836902c2 0x15dc4a08a1709f2 0x2174462878b109a 0x22c445f87d10ffa))) (q (q (w 0x17c424081c70882 0x115c23083970bda 0x148c458415580c6 0x17b40aa84ef0e12) (w 0x17720aac06308ba 0xa5414b81b11206 0x1644af80ad0522 0x215418c84511562)) (q (w 0x285c1b483b70762 0x25040e380630c0e 0x2e0446084f90e12 0x55445488c31176) (w 0x18c22e84570bda 0x158430c829082ab 0x1644af8123015a 0xec442a84511562)))))) (q (q (q (q (q (w 0x181c50b8369076e 0x17b42f881c700c6 0x93c45b85bd1146 0x22e445187091282) (w 0x18c22b845d02aa 0x1e6a0aac41b049e 0x125c41c8c4305ca 0x26ac201839f06ae)) (q (w 0x16f427c821911ee 0x15dc28d84990bfe 0x1e4c4c685bd0c5e 0x55440a881b10f2) (w 0x93c0e386070836 0x286a0aac5ed0be2 0x5540318979180a 0x1fa40aa806308be))) (q (q (w 0x3a4213415582aa 0x24cc0e3892108aa 0x23c42db4219901e 0x24cc20184510a82) (w 0xabc009439f901e 0x3c0e3808b03de 0xea458487fa8753 0xdac1318983076e)) (q (w 0x16dc14982950bde 0x23dc4c584f90362 0xe7c10c831908a6 0x176438c88cf0e6e) (w 0x115c50b89410b7a 0x24cc28180630c0e 0x14e446381db101e 0x554359824f083a)))) (q (q (q (w 0x86422f89888433 0x55603181551266 0x286c5c58bf715d1 0x18c1f485e112f2) (w 0x2fdc3ea42199266 0x25e427a846d0e12 0x24cc03183e90bc2 0xe7e0aa8219049f)) (q (w 0xea63f985130e69 0x106e56985130fed 0x15741958a150726 0x2b432b8a208657) (w 0x1144558805912be 0x12ec50f83b710aa 0x117420d83a9062a 0x18c1f481c708be))) (q (q (w 0x106e2f6839f02aa 0x109e123822b1911 0x109c2f9822b16f1 0x16142c482211442) (w 0x117450a838b10aa 0x18c50b845f07d2 0x71c20d81db02aa 0x14542cf439f873e)) (q (w 0x3a41f3441b8a26 0x109e110897c87cf 0x1d2a0aac39f02aa 0x21843cd88390952) (w 0x9145bb8974873f 0x299c24b444182aa 0x13f4220451586e6 0x24cc2f885ed0bd2))))) (q (q (q (q (w 0xa540e189748883 0x109405580b1052b 0x146e0aa89330bd2 0xdb405380ad0529) (w 0x146c28a8497052b 0x286c1b48469038e 0x554499806312f2 0xc5a1b6c4411286)) (q (w 0xdb425d84b90922 0x250c4bc893300c6 0x8844ba436d82aa 0x320c3e9436d86da) (w 0x66c63a8ae48883 0x2540b9446989fa 0x242c2a3845b0386 0x285c38a88f108d2))) (q (q (w 0xee402d845f08ba 0x18c367893f0662 0xdb40aa8519038e 0x9145bb8732812b) (w 0x5542f484fd0be2 0x137c3dc4173812a 0x17b40b942459072 0x5ce1b6806308be)) (q (w 0x203a1cfcc47073d 0x25f20b9c09502e6 0x3c4c184698386 0x55404a880f0be2) (w 0x125c05682908923 0x146e20f873505fe 0x146c29582ff0525 0x124411c841f15ea)))) (q (q (q (w 0xdb420d81c70a8e 0x25440780630bda 0x14d211cc17302aa 0x13f411c845308d2) (w 0xdb440781550bda 0x25440785e9012a 0x5cc20d880f0556 0x2560aa8063012a)) (q (w 0x18c1f4846902a9 0x16742974173812a 0x5542f684fd02e6 0x25403183e9101e) (w 0x18c1f4880f0bd2 0x2c141f64173812a 0x11042298733124a 0x18c2f684fd08be))) (q (q (w 0x203c4a1817302aa 0x285a11cc80f0bd2 0xf740aa85190d9e 0xaae03180950472) (w 0x55402e898712e9 0xeb41d58497052a 0x71c3a084410866 0x25040b9893302aa)) (q (w 0x25e411c8063012a 0x20ec26e87b882ab 0x17b427e815482e7 0x18a0aac2ab1266) (w 0x2560aa809509de 0x25604a82ab17d9 0x20820aac1e1037d 0x6fe04a87b709be))))))) (q (q (q (q (q (q (w 0x109c17284291035 0x25645d580cd0f1a 0x604391871b0ce2 0x16f45d882a10bba) (w 0x117c27a898d08c2 0x21e44a180630c0e 0x18a0e3c245037e 0x250c031854709e6)) (q (w 0x27f42ca41e19026 0x1c3c338862904fe 0x181c15089cf0e26 0x14242a184828473) (w 0x16ac1b385950136 0x1cdc4ac86291756 0x1c6438d87210ce2 0xa8411c85dd0e46))) (q (q (w 0x26345d8837b0b7a 0x181c22f8461142e 0x250c21f881300c6 0x15dc1de81bf0476) (w 0x13f40e381e11036 0x21e43c985f1048a 0x26b45d842398bda 0x205422f8461131a)) (q (w 0xef40f0881b0472 0x17c42f68879038e 0x6fc3c9894300c6 0x71e1b48a16837f) (w 0x18c0c482210115 0x18c54c84f50a2a 0xec422881bf076e 0x18c0df841b038e)))) (q (q (q (w 0x786104858a8117 0xe540a08093040d 0x71c1db8497142e 0x24e28a806309ea) (w 0x24c45185231151 0x6fc0458c7d03c2 0x18c22f85ed09fa 0x22c40f080928283)) (q (w 0x17b40df808b0282 0x2352045c06308be 0x22e0df808b092a 0x110c15081870ed1) (w 0x25426e87b700c6 0x8642a68aa08127 0x24442974141812a 0x19f40d88629038f))) (q (q (w 0x1e3417289f912c2 0x125c34181090246 0x1edc11d86070a2a 0x15dc549809509ba) (w 0xa140d881c683c3 0x1af435c86710c52 0x15dc0f084030896 0x11b41d885010632)) (q (w 0x11cc1db8c290282 0x8ec049898f0e62 0x1bf426e87b70f9e 0x22c05c897902e6) (w 0x254031860709ea 0x17b427e85f1037e 0x24e4a080628117 0x228c45488c91161))))) (q (q (q (q (w 0x117c22b8c7d0126 0x18c1f483bd09fa 0x1da411d89cc8127 0x1edc3e789bf0fa2) (w 0x5cc26e874114ae 0xf7404980b912f2 0x6fc04a80630116 0x208a045c5ed0be2)) (q (w 0x24e04a87b709ba 0x2d842de84dd0f9d 0x116c4068c8e8283 0x1edc26c882482e7) (w 0x142c33b41bf812a 0x147c2ff8565009a 0x190c2b3823b046a 0x13e438583190aea))) (q (q (w 0x5cc20e855d142a 0x233c377873712b2 0xa842ee87190e36 0x118422b845d175e) (w 0x24cc04a80630c0e 0x16f40df81db101e 0x22c2db88c71312 0xbec137417389fa)) (q (w 0x13e435985bd101e 0x5cc63e88c7083a 0x16dc4c4880f1266 0x1c2a0b9c4fd0116) (w 0x1cdc46c852104f2 0x165437d86ff119e 0x15dc20e853909f2 0xef41f486b318fa)))) (q (q (q (w 0x181c2db84fd02e6 0x6fc407893300c6 0x22c46389890b7a 0x28542c28a1682e7) (w 0x71e22e8673127e 0x7860318673127d 0x1bc1ca857519a9 0x18c27a80630302)) (q (w 0xedc04381ef1006 0x18c3398a170ff6 0x1be40781db1266 0x7be41e84d90f71) (w 0x78420e850300dd 0x24cc03181c70d66 0x26242de81db101e 0x1be0458173118e))) (q (q (w 0x5ce0ed81d91265 0x18c1508187175d 0xf740b941d9837e 0x22c407806300de) (w 0x22c499806308be 0x3062045c5e900df 0x8843fd41739852 0x236413d42078116)) (q (w 0x1bdc37980c70ce2 0x13dc2d98a4b14be 0x24fc198844106ae 0x243c20e42098c0e) (w 0x81c35982090433 0xa842db806f101e 0x117c4c48461175e 0x22c0df893300c6)))))) (q (q (q (q (q (w 0x76c40780631662 0x1bc2f3808b1266 0x22e110873280df 0x18c25d8813142d) (w 0x106c59b420780de 0x117445883168413 0xdc427e423588be 0x285a11ccc7d127e)) (q (w 0x1bc25d84990e5e 0x8e42f6806308be 0x81c031845f0412 0x1ba103c5e900de) (w 0x81e103806309de 0x15dc196824f0a01 0x256414185fd0362 0x1774391871b0ce2))) (q (q (w 0x5cc51882a10dfa 0x13c452b834b175a 0x24c24c80950c0e 0x25e418b8943127a) (w 0x18c03784b90976 0x24e1038141040e 0x12ec0498a1b131d 0x81c031806f12f2)) (q (w 0xe2453840938bd2 0xfa41958095927e 0x203c499806f00c6 0x10720a0c09303b6) (w 0x5043598c7d0c5e 0x262424c85b709fa 0x1bc499880f118e 0x24fc50a42078126)))) (q (q (q (w 0x7ba104c3890726 0x8e63388bab0bde 0x24cc1f48209142d 0x203c031806f03b6) (w 0x2f143e042098126 0x18b414082d3019a 0x2eb439182a10ce2 0x1bc0318461087a)) (q (w 0x8ec04981bf1266 0x17bc1fa81ef03c6 0x6fc1c48393098a 0x1074031806f0b7a) (w 0x1c8a0f7c0930d66 0x2b140ec85db0472 0x24c0df80630c0e 0xc5c21a8b95018e))) (q (q (w 0x78420e853903de 0x262403781db0b7a 0x117410382090d66 0x231c0318933101e) (w 0x23ac5d541d98126 0x18c27781d883c3 0xa8410c41d980de 0x118438a8bad127e)) (q (w 0x24cc4c481bf101e 0x76c0a086b30b6e 0x29fc049806300de 0x13bc049880f1266) (w 0x762037c06f00c6 0x24cc22f806f0bce 0x342031c0630126 0x6841bf40018002))))) (q (q (q (q (w 0x106c516406f832a 0x15340eb852e8127 0x7c450040d19236 0x68645483168283) (w 0x26e20dfccab1115 0x1e5c42487ff0c1a 0x1ee441e8839108e 0x18344e841d980c6)) (q (w 0x1f2c3c687cd0aee 0x76e03187c10f7a 0x7be305860d1185 0x306a103c0630052) (w 0x87c00c420980c6 0x21aa11cc0630433 0x93e1cf82458c1a 0x1ddc3bd857713a1))) (q (q (w 0x76c0b188d30f0a 0x1ce4127426f80c6 0x2292127c06303de 0x9e644388650df2) (w 0x30d44d2807b0ea9 0x3343c0427b80c6 0x9ec1ba42959056 0x46c245427b80c6)) (q (w 0x2f3c3e142ab80c6 0x2f0a17dcc690efa 0xbec5608b1f17a2 0x8643ab432b8456) (w 0x2ef43e1811b151a 0x18c44d88831132 0xdb62bb8b0a865b 0x1afc1b682191695)))) (q (q (q (w 0x2ef43e1860d157a 0x18c44d88831132 0x18c1e687cc8433 0xdc603189b886db) (w 0x7bc1b8437589aa 0x1e7c2bb8a90873f 0xeae03181ef111a 0x15a426a82c91405)) (q (w 0x23a437a86c70e52 0x15dc3068bd5122a 0x13541d543ad80c6 0x76e0ed8bb9073e) (w 0x81c41780cd1869 0x1f2c445878503de 0xe7e031824f03b6 0x1f1c13c82070529))) (q (q (w 0x118422e839f0fde 0x218a13cc49908be 0x179c0458279065a 0x8b416742798bd6) (w 0x118422e841b0fde 0x89c195432d89de 0xcae19684c7045a 0x7bc0ed826f0f51)) (q (w 0xd6c1d641db849e 0x221c43288a5049f 0x76c26287ef0342 0x126422f846108ba) (w 0x9e41958219086e 0x6862f585e70932 0x76e031860f147d 0x8a45db42198932)))))))) (q (q (q (q (q (q (q (w 0x1d443bb82251582 0x1ef410c816d02d6 0xdb210cc4e1098e 0x1392137c88d06b6) (w 0x18c13783c70da6 0x9bc53688ba84df 0x22c30782190932 0x7620d0c5e70342)) (q (w 0x766421845d0fde 0x1b6403d84cf0031 0x22c42481d9107e 0x20e4423835b0f72) (w 0x179c24c81a1107a 0x1352045c0630bd6 0x24d426a41a1946e 0x18c47441d99406))) (q (q (w 0x9be54a87cc8433 0x2b0a13cc181182d 0x2f7c44d432b80c6 0x21841e3888c865b) (w 0x85410d8b7486db 0xd6c525439f9582 0x18c4a381588757 0x1ef41e387cc875b)) (q (w 0xfd649b82d2879b 0xeaa20ec21f05f5 0x12c4581442789ee 0x1e6c58187bc8853) (w 0x1f346198526886b 0x6221ec0631176 0x6840ad401980c6 0x71429a41a180c6)))) (q (q (q (w 0xeac3e64337866e 0x4843ef44438f96 0x183c611444b824a 0x120e0318a4088d3) (w 0x562248cafb0f95 0x18c0ae415980c6 0x111e031844682bb 0x139a258c06309d5)) (q (w 0x18c0ad44b980c6 0x55e031815682b7 0x12320afc06302bd 0x18c245448d80c6) (w 0x131e03184e88917 0x113226cc06309c9 0x18c227444d80c6 0x11260318448889f))) (q (q (w 0xe92247c063091d 0x18c1d343a580c6 0x137603189a4874f 0x28f226fc063147d) (w 0x18c52d44e580c6 0x13a6031891689cf 0x23ba275c0631515 0x18c304450180c6)) (q (w 0x1456031873a8a07 0x245228dc06314f5 0x18c39e452380c6 0x157603185d28a4f) (w 0x1c0a2b0c06312a5 0x18c3d9458980c6 0x16ce0318adc8b2b 0x23ca2dbc0631549))))) (q (q (q (q (w 0x18c29445d380c6 0x178603189008a53 0x241a2a5c0630a95 0x18c39f45fd80c6) (w 0x18260318a828c0f 0x2e9230cc0631775 0x18c36a462f80c6 0x195e0318bd88c87)) (q (w 0x1c2339c06317c1 0x18c5ea407180c6 0x1ace0318bf48cfb 0xfe22b1c0630ac5) (w 0x18c60543f980c6 0x1afe0318c3e8d73 0x29aa2aac0630aa9 0x18c24446d380c6))) (q (q (w 0x1b560318c448913 0x328a36cc0631915 0x18c5a746e180c6 0x1bbe0318ca08dcf) (w 0x30ba379c063198d 0x18c61246f780c6 0x1bf603189048df3 0xa237fc06314f9)) (q (w 0x18c639402980c6 0x1c2e031894a8e07 0x271a031c0631869 0x30f4291470f8056) (w 0xdc61b887fe8e27 0x1c2a38dc2211031 0x17c4447470b819e 0x1132397c10f0e43)))) (q (q (q (w 0x5cc3db47338d76 0x91c6374173979a 0x218420584348e6f 0x27745e4443590be) (w 0x1834624473982b2 0x1cf615f82bb0e77 0x1f3443e840b0851 0x10a6306888d0f56)) (q (w 0x21f42058bdb14f1 0x22343d587cd1062 0x1ec0ae473f8c1a 0x183439f88c08ea3) (w 0x17ac0c081610be2 0xe407c473f8412 0xda449f4039853a 0x1e4e47384c681f3))) (q (q (w 0x131a3d9c95b1031 0xe9a1dfc3bf093a 0xd4c2ac47d392d6 0x1f7e086815a8fab) (w 0xe945f3804b0c45 0x3c07747e9898e 0x27c34347f38012 0x107c52f409f8856)) (q (w 0x1fde10f88188d0f 0x1fee15e82b90d19 0x57c401c9130a05 0x204e10d8818901f) (w 0x1fdc3b181690f9d 0x85440c47f78f12 0x1eb40b287b2902b 0x814409868d05ea)))))) (q (q (q (q (q (w 0x1ece3e781610602 0x1fdc3d988150ff5 0x1fde4ac851a8f67 0x26c2409c0870331) (w 0xd44d848158632 0x208e20584829037 0x181a10ec21d0031 0x102c2474855946e)) (q (w 0x123c0f38a5490bf 0x129c33c896505a2 0x68432283210636 0x43c03d8acf152e) (w 0x1f4c3a841a186b6 0x21c5a044a780f6 0x7de0fb81f90012 0x623e9c1c30031))) (q (q (w 0x21c00c48798426 0x231e4a484489147 0xe5226ac6c709a9 0x249202ac05500c2) (w 0x22d441883ed0bc6 0x11241ac83a48bc7 0xc8418d86b7125e 0x57425386470c92)) (q (w 0x28942cf435980f6 0xe944b58ace894f 0x2326205848a8b3f 0x113a467ca010031) (w 0x1ce441e48d58816 0xc7428f46ef8dde 0x236e06e85888e73 0x113a473c46f0ab1)))) (q (q (q (w 0x1fdc2ff48e98d76 0x1006200851a8fef 0x128c24783611875 0xc8418d8965094a) (w 0xd6c0a9851b1486 0x143c284854a86c3 0x63c0c9856a91d7 0x23ac181836091df)) (q (w 0x1bc4477840b02a6 0x39a0a9c35b0a36 0xe8422740e78302 0x181a1b0c48f02be) (w 0x2cf400c43a1821e 0x23ae0b2864c8c0f 0x2022479ca1d0a4d 0x5943df48f79812))) (q (q (w 0x2f943a988f70f3a 0x1de40b487be91ef 0x1de65f2875311ee 0x23de18887ef1995) (w 0x174247cc49f0971 0xaec62545d184d6 0x240637a852691fb 0x1fde2bb860d0fed)) (q (w 0x131a0dec1bd1949 0x17bc05c490387b2 0x241e18c85e0920b 0x2fea487c4a10919) (w 0x300c1614911838a 0x302410f8181042a 0x127c25488730f3a 0x202444083670932))))) (q (q (q (q (w 0x17c4438887f10f6 0x183448282190e52 0x304a161c0b90bd6 0x21cc3ce8181042a) (w 0x1e7610d849f0952 0x16ec4bb82bb180d 0xb0c10d879d0dc2 0x86443886fb0aee)) (q (w 0x2e440485f10c1a 0xb14325890510f6 0x23da05cca490172 0x1a9429142c382f6) (w 0x2e605c88088c97 0x1e76298880d0771 0x123a404c35b11e5 0x20bc406c40b06b6))) (q (q (w 0x1f3a479c8251042 0x1ef43e087cb101a 0x1d3462a8794901b 0x5840c481810f6e) (w 0x24161c483b091ef 0x6248ac37d06c5 0x1ec2cf491797f6 0xc040ee82028b3f)) (q (w 0x12c44ab81508407 0x183c259832a9233 0x243e088890e9237 0xc7c399c7330a45) (w 0x24962de86089243 0xf3e1e783d512b9 0xee41a5c34b0e29 0x87c40b4927876e)))) (q (q (q (w 0x24a603d88178ec2 0xedc1dc834b09e9 0x1cc454892910d6 0x24a62f88c328697) (w 0x24d63e68933923e 0x21f44a1c45f03dd 0xc6449a870b128f 0x1e1c03d886b0772)) (q (w 0x6240c081870ec2 0xef43e6834b02c2 0x305c0f7434b80e6 0x11bc0f749499152) (w 0x25fa4a5c8a90e12 0x1e1c46987270632 0x7bc45484731436 0x25264a4894310fa))) (q (q (w 0x10a421e85e71181 0x252c239888d11a6 0x252443587ab09ea 0x7bc21f83bd0696) (w 0xef445481ef182e 0x226c4a1887d0f9a 0x2ec215813a8853 0x25262f88848887b)) (q (w 0x4fc4a5c88d05ca 0x1eac0b0813f891a 0x79c4a4494d8302 0x12a444685ed1176) (w 0x1943e6810b129a 0x6243b081810f56 0x191431f8965009e 0xd2c085806502b6))))))) (q (q (q (q (q (w 0x6243b087cd02c2 0x226c21481810f56 0x25361a0897e809f 0x4f24a9c0cf01f5) (w 0x12d405d848d1296 0x61c3c381810f56 0x56c32289650c7e 0x4f63e6834b02c2)) (q (w 0x226a4a5c45f10f9 0x17d409c4947928e 0x2dc4a980910276 0x2a5c4a383210c2e) (w 0x19444ae86a907b6 0x1d8445387f510b2 0x1e1c0c087ab0312 0x191431f804f030e))) (q (q (w 0x5840ad86470c72 0x10a409e87cd0696 0x25344a5404f9136 0xe041c1813e816f) (w 0x18fc4b280b7009e 0x5841a5815b0c8a 0x1e1c0c087ab0f9a 0x7bc44d8429030e)) (q (w 0xdc05d8952809f 0x1a9c35586170d0a 0x1f34499804e806f 0x13e44d84290302) (w 0x226c21481811269 0x117c385887c8273 0x7bc0c387870732 0x1f340b08139009e)))) (q (q (q (w 0x2c0a09ec89b0852 0x25341ed8037081a 0x216409e89151296 0x6243b088a70fea) (w 0x61c3c381810f56 0x2594027837d03de 0x56c32386390c8a 0x1f341a581610272)) (q (w 0x252a01bc89b0852 0x12d409d809112a6 0x21641e286850176 0x191431f87ab114e) (w 0xd2c0ad86470c72 0x24405b83da8123 0x1d8434e869b0d4e 0x61c3c381810312))) (q (q (w 0x4e4027837d03de 0x10a43e6834b02c2 0x250c44d40919136 0xf9421e8448816f) (w 0x2dc43e80cf129a 0x61c3c388a710b2 0x191431f804f06fa 0x4e40ad86470d6e)) (q (w 0x1943e6834b02c2 0x6043d58091006e 0x226c21481890ec2 0x22342f688ba80cb) (w 0x13c032835d06be 0xa4201bc091006e 0x8545bc8c490552 0x1a3a027c1bb1152))))) (q (q (q (w 0x2e62032c121024a 0x8146244091841a 0x81a05bc26b03ba 0x3122027c04f1566) (w 0x2d9205dc2a9055e 0x1c3c16e806500b2 0x22a42f884c9016e 0x6a402782870512)) (q (w 0x1a3a05bc0bb03da 0x312205dc0e901d6 0x6ec59e809104e6 0x13c197868f051e) (w 0x24605b8207042a 0xc414782431329 0x13c45480910016 0x22a44ca4091816e))) (q (q (w 0xa3c1218091001e 0xc644a740e9816e 0x1b8c3ff852510d6 0x3ae322864712ca) (w 0x21ac2e38453129d 0x13e4075815700f6 0x17c0b0888d0ec2 0x1eac10f88bb0212)) (q (w 0xb744c888c10be2 0xbac2e6871d0bde 0x22d410a8b3d1892 0x6c414581c30376) (w 0x240f887cd01d2 0x31c05b82070122 0x4f809e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,381132867843024945417094249919360106897415),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,174),(17,1324114368224616471),(20,16644497536),(23,127008760782983),(27,1080934836585889873),(28,693263046242609798072292769809),(39,1080966727188471920),(41,544755279439118145865691332752),(42,8707854109071897878667),(49,4722776342873476685846),(50,8855279414832968810608),(51,3166841946425577600608726120151796729356886022),(55,74962256293718157952106630),(56,66526963695648),(60,931039717589282765553613455432),(65,1040445877024596103),(69,1094496220117393614),(73,75264524655613069126918348),(74,70730683838633239379574991),(79,16617236416925606785221221818539524102),(92,14362787926),(93,8855405529915917942896),(94,13651113095330338922551),(104,9187564043226314096814),(114,5030617005654120920731282910216344),(115,123707340529821),(120,117659959230615),(121,13577312604388663763017),(124,8523382168583667310797),(142,1338782645162543749576811622776838),(143,1825580289944514897476308764278790),(148,707150362641645626),(151,119857237680263),(160,69520134529876093897367686),(166,856757874586225719177164103711),(168,1540294300586926102),(169,38689869460740280534294559),(170,8929264587446643253417),(172,1288047087694594070),(173,1288047087694594062),(174,1288047087694561294),(175,1288046537603203086),(185,117659959230487),(191,774704907479539853),(193,842274295656882204),(194,1026944424863801489),(202,91819019944070),(203,1026919682631098536),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,1193225996189889930759144298290592320411901969),(209,99515601338502),(215,194621209362531),(219,127006881923177),(220,1324114368224616454),(222,127008761045161),(223,114856808354507317928738876),(227,614091105937177056825759629519),(228,69823804979453883109982342),(229,1414162721943052317),(230,1035927981128999046),(232,1089990971020664967),(236,34156102421726246828736538),(237,6510313504),(239,136905439502505),(240,13909362977973501091862),(244,1342104577746755594),(245,1342130966025822218),(247,16644964481),(250,8855495627750747005067),(251,70730646913613845308473515),(252,1053944578930204810),(257,1026924081214480544),(259,16644964535),(260,241),(261,544755278406032920444406988938),(268,3383424),(270,1974441),(279,131953543463056),(281,2028404386284037923462673126735878),(282,1013428127887097976),(284,145),(287,11289668611578937106450),(288,282270278373146871828672757766),(290,131955220815950),(295,4169446096402129739835),(296,1089973376620331187),(297,1089971177462849682),(298,101167351849095),(304,1819518574713471015),(311,131957099700254),(312,12765583798204147130397),(316,1121521666642018461),(317,4422075381112613579960434238414870),(326,86447051553013548121456719),(330,1031424380426772503),(338,1089973376687399081),(341,12765561280206010277919),(342,1121523862846480534),(344,1080983764853334048),(353,1085492869622636697),(355,136901882765495),(359,85772108693537),(380,8633913992243559088167),(381,123155504037921),(389,14794739153262386675778),(392,15101141145),(403,12027664488512367419398),(404,12027736546106405347334),(405,576514084792041504),(406,1080992568462647392),(407,98416425255046),(410,1040455772629491847),(411,1040455773166362759),(412,8523413693231168536710),(413,8486470663288824971407),(419,968376736504135827),(420,8486466158039661658246),(422,1085496166949920910),(423,123709823721632),(424,1117024664621293736),(428,16617195862011128980093331497019424785),(432,57496048109911269118111202800784588822),(433,12175256455500821782538),(434,262473514573395310948597170186),(435,14020070494803673833564),(438,8855419053355559501905),(439,119857236893723),(440,4722848418062854774813),(442,4722848418613416288282),(447,9150666051479267508390),(454,72543814313632103021019278),(455,455612715245090992391564951686),(463,124806315090073),(464,10551947467966604615705),(465,12322906976431257542726),(466,1504246261309063182),(467,1504246261309030414),(468,74962293200719307437859016),(469,13355951674954057736271),(470,16926990787607296603275286),(473,75264561576132708304060583),(479,106390194929469433955590176),(486,1080977166776803358),(487,117269494288329120636485649),(495,8523422700980246069390),(496,14020102020550418202669),(499,69521315270132644193656966),(502,1040432681274695830),(503,111838699131638170830815314),(504,1026944424327389329),(505,1026942225773822109),(506,1292565532004139034),(507,8412526041763293757582),(508,7584178256),(510,1080987069898670224),(511,39881018406491248950716942550198116374),(512,576524531696025650),(521,12470404365078758055954),(522,136904500240588),(523,30225285546889652440727562),(525,16175112400),(526,123157047607329),(531,13356465088610716835919),(538,104580127140965141401460814),(540,1121529363692978356),(544,1117024664487215302),(545,109416642166175515877695518),(547,188022327492678),(548,188022327492630),(549,7600900817820719300686),(550,188022327394326),(551,1540278906820018198),(557,1040455773166624934),(564,16107962497),(566,1035945575999725770),(570,136904500150425),(571,136354475983053),(572,136354475983000),(574,132503366434870),(575,1117015866649149592),(577,576511335945879578),(580,16926990841650492131713038),(581,1558296054712647706),(582,1558296054712582170),(583,1558295504352788506),(584,1053962164874338334),(595,8892393620598714802388),(598,123314123386407213708361757),(600,1585337444088807456),(604,1585337444088905760),(607,968382784086392978),(611,12987084341976316379168),(613,123707407638685),(614,12987016787981838319633),(615,102266325909520),(616,12987052816778052313120),(617,10551974491763392094230),(618,15827788350986566361114),(619,38688983890906357032017937),(620,1585337444088905808),(621,100949475365900790123339790),(622,576478346570022926),(623,70375254491168),(625,1540294300586926150),(626,8121114680),(627,10551803340134145040406),(628,576491542320398358),(629,4722911466257004249113),(630,1103514961828012178),(637,194620672491619),(638,16242262243),(639,1094503917571063974),(640,70376865300536),(641,3539072),(642,10551929453568162258970),(646,487301631484064890391735115939970007236679),(650,3440768),(653,3408000),(657,3506304),(659,3473536),(660,62129588469840),(672,13651113095330943262802),(675,8892357587952868188320),(676,13282196222757367775272),(677,576524531696156754),(679,203417369329699),(680,133055538421906),(681,1121523315976560841),(682,576493741612023834),(684,1080992019110232232),(685,1117020816129196200),(686,38690090862199362336251929),(688,576493191252230170),(689,7708172342584394489531290641326106),(697,116010826260627),(700,153825742750172195952898288667683769876514),(707,134702658117778),(708,576478346570055702),(709,131957302050988),(710,8892384613399460028624),(711,1080987070167130256),(714,940939013525417476616874319901),(719,24181431311140196295327761),(726,13651113095329869389874),(729,4722852921662146830365),(731,103375185313601849316196424),(737,8043428996612623147089),(738,1089998118115131558),(740,8264843959342521901081),(741,1040449725315375251),(744,136904768463029),(745,70375254392864),(747,1855549574514278480),(752,4722884455657577693222),(753,616566683452012788372642512950),(766,66528239034471),(769,104580717400684026562592794),(770,1026944424931319961),(771,9187577558970179969191),(772,70376529690716),(777,4169432588352093806624),(779,14351864145614343323654),(780,86446239585456102966550542),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(786,15089887040847405711394),(787,3449143),(788,3481969),(789,3514655),(790,3547451),(791,66528171753532),(792,247605237042488134778759692312),(796,3449113),(797,13208332681419566997542),(800,1693423836756598840),(801,576493741612089370),(805,2744448),(806,4722722284834474115089),(807,8117553796213210980506),(809,3187043),(810,3187015),(811,10551803352778528759833),(813,8892357587952868163744),(815,3350823),(816,111829918476942290041921591),(820,15369437304),(821,109412029908202684592807978),(822,8117553798961654456474),(824,3547447),(825,62129588264977),(827,30225396254380090508771338),(828,3416379),(829,117570471175457090184601610),(830,3473521),(831,436881602803654685),(832,1711434386572542012),(833,80273610948638),(834,14647165200672710262850),(835,8523382168583599734931),(836,14942313105852063088706),(837,1035908187906162790),(838,1089970077414260850),(839,1080944184179867760),(840,15052993570294320398402),(841,810742502202245148),(844,1116972981198831736),(845,3187019),(848,19109680895795185690677187267669344262),(849,4722776353871411855374),(850,3514703),(854,4722884453457749270607),(857,62129588420650),(858,72846340947973834312122568),(859,3449175),(860,4722803382066648186909),(861,3514711),(863,4722803382066446860314),(864,34759975013172765759053838),(865,10551929453568162258958),(866,11437499272096421175334),(867,3514715),(868,34156102417216046910119953),(869,1053922586415644778),(871,125908511481958),(872,1085496167017054313),(873,4722722284834474082321),(874,4722884429816101527578),(875,1026938926702125198),(876,576527280341049400),(877,549957784193497929607120731413282958934050),(879,8929305058264664907793),(880,576524531562012764),(881,3449191),(882,126458200121478),(883,103371644061172647355605014),(884,34758831188952051053969430),(887,86446239720617418101612566),(888,3416427),(889,10551803339584254976022),(890,3481963),(891,86441406101644783734988825),(892,106393515834324201404899360),(894,70376865202232),(895,70375253999645),(896,123159933321309),(897,576522881220599840),(898,12987016787981905813536),(899,111526764432600378628030481),(900,1026944424931451080),(902,3449203),(903,824254950485975175),(905,4722776328030002585614),(906,125359158288584),(907,26296350451642499535708185),(909,16242319474),(910,6899906541816393212043),(911,6510305312),(912,133053457252442),(914,576508585757302815),(915,1013423729370775712),(917,1058459725644046478),(918,114363102478407),(919,8929066367479984660507),(920,9187505493132153839819),(921,70374583222294),(922,1085496168627699915),(923,73449032767664997121982584),(924,13208337187768711700553),(925,1080962878159519873),(926,1121528261027135617),(927,8301998706306107842689),(928,1121521666642026703),(932,9187564041576979857568),(933,14020102016151365050397),(936,10551893412126692392977),(950,810742502202212376),(951,8412683685340961161351),(956,14362001441),(968,299615645683329272013247643682),(969,10589007612394074669088),(974,70126220951338424833982646),(985,16241279009),(986,123615100291544634567647238),(1001,15503646887),(1002,131957033582760),(1004,819735405792378934),(1006,837749804301860922),(1007,10551803340134145040398),(1008,963869287847886934),(1010,981864992377716826),(1012,2158003661704296463564790914520678909493696955043098509318),(1015,1026944424931295389),(1017,117657945956491),(1019,63779258589244),(1021,1089972826193207410),(1023,12765628834200219279389),(1025,2351232),(1027,123709823770769),(1028,4722852930459380867114),(1029,1666398390298886226),(1030,856727655831627959765636988954),(1031,576477796478664718),(1032,13577380161131920351249),(1033,7637758287066120183942),(1034,8634058125023820988487),(1035,16107044880),(1037,70730204160208885702017159),(1041,4722884447410435317786),(1066,12802288102178310799385),(1071,12765664862997775466522),(1084,11409866894),(1105,13892706443),(1123,157785757728790),(1124,12765664863547799822362),(1125,1540278906819895327),(1126,113813011112078),(1127,1035927981263011974),(1128,3383583),(1129,1080949682677350433),(1130,12618090910408099020822),(1131,932357836364963985),(1132,3449209),(1133,4722758326275943948314),(1134,8264979067335235330075),(1135,133606435250377),(1136,125358755643545),(1137,10551974489564368805902),(1138,8486484160886587252763),(1139,9187559540726467141800),(1140,1932092074401251350),(1141,4722722284284584083473),(1142,11437373169657520209951),(1143,199018785882147),(1144,1058460275534569670),(1145,7018293144695921571928420030791706),(1146,128106460790951),(1147,86446497957022803459268662),(1148,1585337444088897568),(1149,1080943081916342302),(1150,136905507012789),(1151,3481959),(1152,2973824),(1153,106390195001530327400448017),(1154,995409880751382726),(1155,7342380665317805056038),(1156,114363101986891),(1157,74962256293719262832951494),(1158,1026937277166174350),(1159,12765583798203610259485),(1160,1040445325121503367),(1161,3547423),(1162,12175256457150223441930),(1163,113810863341703),(1164,316947410253449496662817112086),(1165,53331682918429),(1166,10551947470165694996494),(1167,1080966175620202523),(1168,576517382991372310),(1169,13872496542762679066649),(1170,576527280475308124),(1171,1026942225035681934),(1172,8855279414280326471707),(1173,19949416044135956002979846),(1174,3514721),(1175,3481935),(1176,125909182128248),(1179,2580767),(1180,1008886590141939808),(1181,837770697841574044),(1182,8412728729038447321295),(1183,1040449725382910154),(1184,1026944424327389391),(1186,2810167),(1188,131956093091898),(1191,932356186829086859),(1192,10588949044705714552854),(1194,1040432131183337622),(1196,3416445),(1197,133052651946000),(1198,14315123807345938333762),(1201,1026919683100868776),(1202,3416411),(1203,12617777209),(1204,2031745),(1206,16644833409),(1207,102810176348190),(1208,131951596937240),(1209,1040456870933225647),(1211,111230362982074064168689772),(1213,564568667813843078033297686688),(1215,3210048738393644539918),(1218,88517128732688),(1224,136901815623840),(1225,125356406595719),(1226,1026919683100893330),(1227,1053905541636317214),(1229,8634085096041432768608),(1230,98967590600734),(1231,837768498281513018),(1232,8265123215508995563547),(1233,1035930179346415643),(1235,16711983288),(1236,8855446075509857976462),(1239,1026944424126046361),(1240,8634058125027579117706),(1241,56826413423925238221193362),(1242,842269349062525062),(1243,113812742193233),(1245,136123913954134861145157962233594213646345),(1246,8301958174457740894356),(1247,136347294523422),(1248,3416435),(1249,127008760971335),(1250,1080977169931051089),(1253,1630414672786972770),(1257,8633913992245169733770),(1258,80273879416966),(1259,986402131606552718),(1260,819708462119526417),(1262,10551947470165694996502),(1263,1058466322848465038),(1264,102816551747638),(1267,96216797241383),(1268,1089950282781990928),(1270,13651108582383788974135),(1271,11744968734),(1272,8486321992267675230262),(1273,102816686710944),(1274,8412557566959477219471),(1276,11585073225236054728730),(1277,8966153550553824026798),(1279,1914089222441812010),(1280,8486322025257252274310),(1281,1711429987989159996),(1284,127008962691278),(1285,202317723689040),(1286,1040449725315760270),(1287,1058442130840731787),(1288,125359158296776),(1289,15302631633),(1290,74962293209726508034818248),(1291,125359426822348),(1293,136904500322508),(1297,2454431560583041301546289728946210),(1298,1085492869623087313),(1299,136353804820632),(1300,7261870236196289693586831184281622),(1301,12349448352),(1303,13826056343),(1306,10551929440923711389721),(1309,123709823754385),(1313,4722848418613416312911),(1314,1044962122311327951),(1315,2028466290842674116885172300431366),(1317,1630365194696540234),(1318,316943783475972634528425705494),(1319,1558298803491651610),(1320,103366442328217),(1321,896312544523829383),(1323,125359426732185),(1324,1630427867262050378),(1327,1040449725517127830),(1328,932341341543014539),(1329,96218677321870),(1335,3210048751038095417370),(1337,1657391190910009447),(1338,126455515504774),(1339,86441553801713007995387935),(1344,102816686514329),(1347,1013430876196044941),(1355,23879015370781403396653070),(1357,123707676074137),(1358,113808983597127),(1361,13208413754460270772294),(1363,1855553423341944936),(1365,103916131229862),(1367,123708816728209),(1368,544759813907237043329574289551),(1370,581901340111485295569820836040),(1371,1080992019110232231),(1372,13208332681419164295238),(1373,86441553675596823252877329),(1374,12765561280205473407007),(1375,819708462119526429),(1376,12147990681),(1378,123709354016928),(1379,12215001142),(1382,851280396406726710),(1383,10551893412126692425745),(1384,8634058125577939419334),(1385,1085496168627699916),(1386,101716369547318),(1387,10551947454772330766350),(1388,85771571437601),(1389,111228813266397598472609900),(1391,12175256455500821782571),(1395,16617114724944771795730637837180223498),(1397,9187577558973266985127),(1398,202317723697256),(1399,193138594659002634868287946758),(1401,539769060099315557196938428422),(1404,4722848418062922276878),(1406,916150591401302634678472015922),(1407,136355549880488),(1411,119853277749278),(1412,1013423729169260689),(1414,136901480038566),(1416,2028466291749552967052931537059858),(1417,3210102781039014453262),(1419,103915124400158),(1421,15771320350),(1422,10551929440373620023313),(1424,136901614207006),(1425,15771516958),(1426,1000289707918863523600560095266),(1427,12349341757),(1428,8634058125027780444298),(1429,136904298692761),(1430,136901748301977),(1431,14020102020550821240924),(1433,8412728728488423055520),(1434,69289822828910869462288994706491940890),(1436,1835182),(1437,13208386729564038815782),(1438,75264635363083714307678375),(1439,4746653365566915461945481910894726),(1441,75264635363083714307678358),(1442,16242204843),(1443,725141667850084382),(1444,936862535235526801),(1445,8265069165717538734161),(1446,932341339932188702),(1449,9150675058121249792105),(1450,125356406595726),(1451,126455918223462),(1453,1116991675178483832),(1455,129666223386726832070721558),(1457,13355924648408021327914),(1459,16242204859),(1461,13651113095330339184727),(1462,1026944424931418269),(1463,122105197404640455812202525),(1464,136355684065397),(1465,9150675030637351862389),(1467,74962256293718160435437736),(1468,8412557571359201657000),(1469,1026919682631073959),(1470,8412526040113757872262),(1471,8929151952371149840465),(1474,1089990967061004381),(1475,75264561576132708304052391),(1476,1116992770998689846),(1478,113643749955257346237980728),(1479,15771058206),(1480,896299898865074310),(1481,16307929118),(1483,1121520012408012934),(1484,6936818046012461760659),(1487,968375087236792467),(1488,1040432681274720431),(1489,69823878640316744065187990),(1492,7651278878),(1493,11437499272096421175318),(1497,1053941280395296874),(1499,927840490828922958),(1500,981870484633411611),(1502,8265123242997524987979),(1503,963853886832238615),(1505,1008905284121591904),(1506,85768014356507),(1510,963870386016215063),(1513,1035926881885814886),(1515,11437373169657520111647),(1518,1026944424930943129),(1521,14942313113000029519938),(1523,15052993577442286829634),(1524,1117024664487215270),(1525,123617129618052973334986786),(1529,117570471193471488694116358),(1532,1026944420635943057),(1533,932341341542989959),(1534,1396207697397170198),(1536,13872496542763753201720),(1538,8486515704233438339277),(1542,123707676098717),(1543,123707675877433),(1544,136901815607456),(1546,1121521666642124957),(1547,9187505493131415257245),(1551,9187527987483609186358),(1552,12765664862997775114269),(1556,83568722632727),(1557,68916815309192502525001883),(1558,828762946549137542),(1561,8855419025868774957083),(1563,206716776947813),(1564,8043744286519219970071),(1568,6863008500583537827867),(1571,1080992567254687822),(1572,1080962878159519856),(1575,6862891410292029530143),(1576,8043618171433854951451),(1577,32342123337914710390710286),(1580,123155772473377),(1582,981883686357368922),(1583,85772108308513),(1584,9150566947541339070491),(1585,810742502202146832),(1590,8929075414271926919334),(1591,6789212565475876470904),(1595,8117553796212875042955),(1598,9150666051479267893455),(1602,74961702814824861019668632),(1606,1035929081647349934),(1607,8523422700980582080654),(1609,616567288431679147526644490420),(1610,6936745975222539288715),(1611,13577380165530571071591),(1613,5030631860934444735308793803636880),(1620,8855139796093801996316),(1629,981868291314892833),(1632,1116996623987441784),(1633,1089975026223218802),(1634,8264992619920727711840),(1637,8892357587952867737753),(1638,1657391190910001255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456429 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2461548aeb040d 0x11a454d845f0fe5 0x9cc14880c70b12 0x81c1548091170e) (w 0xc64486886a8123 0x22a42f086d3016f 0x149418f80b681d3 0x191c05d86e310fa)) (q (w 0x1eac48f86f30122 0x11a454d81810f0e 0x87c0b0876101d2 0x9cc06389910422) (w 0x2cf42e78b870522 0x22a410382b31926 0x230427c804f1092 0x24645d81b1116a))) (q (q (w 0x15aa05bc4a90f51 0x30e43e040e99202 0x20ca075c4e3089a 0x1e5a09cc7cf14de) (w 0x4ee3c6879f157a 0x20cc3e787b30d85 0x223408d8848827b 0x55e0238616827f)) (q (w 0x1d92135c23b0ac1 0x2642144c7430542 0x24dc0e542af858e 0xc8611d8657058f) (w 0x23021a5c60d0a45 0xd7e306835d8412 0x1e221bec66503d5 0x18a1c1c89d030e)))) (q (q (q (w 0xd545084399819a 0x200c2734355820e 0x9343ea8438878b 0xf1c1fc43db8486) (w 0x10a64cd889687cb 0x2ce221ec92110e5 0x265400c44c9932a 0x92c1218287134e)) (q (w 0xa1e5578a1a8497 0x3ba292c31f11a9 0x26a2077c41508ea 0x1f0a2e3c3b909e6) (w 0x2d2c44d45f5960e 0x16243e1463f938a 0xad42ab84388ca3 0xa4c5d18b868873))) (q (q (w 0x9344b182b50872 0x1372121c24b0486 0x236428a424d818e 0x27143c9815c856b) (w 0x10e6507808700e6 0x16b22abc91d0ed1 0x200c48e45ad8b7a 0x1a761e583a68ccb)) (q (w 0x171a353c0d30899 0x87c354c1031722 0x1b92355c0310422 0x8544cf470b88a6) (w 0x8540dd8b788fe7 0x2e1a439c2930522 0xa445a183ed0b62 0x235601482b30526))))) (q (q (q (q (w 0x21a443189c507f1 0x9ec3cd85ed0302 0x584435883909ce 0x87c3de85230c56) (w 0x2cf45db82731322 0x31c01482b30376 0x218a480c21511aa 0x21845cb87bd07fe)) (q (w 0x13f45a285ed0e1e 0x5841a985590a6a 0x9a44c88a2f0bca 0x86c4ca87371556) (w 0xacc4d385d5043e 0xa458680a9018e 0x235441c82151202 0x269c372890c87ff))) (q (q (w 0x1aa2480c0290566 0x173c4c88901173e 0x2cf41088c9304e6 0xacc018828b0386) (w 0x1aa2480c21f0052 0x204a354c5c70066 0x2a44c886a90056 0xacc4808b0d18da)) (q (w 0x2d52015c21f0052 0x2c3459e82110b9a 0x86c10a802b0e6e 0x269c2ea88d507fe) (w 0xee2015c0290566 0x2df21ffc3bb070e 0x139a354c229040a 0x81463742c7858e)))) (q (q (q (w 0xfac562897a9027 0x99440948d58312 0xacc2ea89910452 0xae01580189027) (w 0x11bc2e8852b11a9 0x6244c886a9191a 0xa4401889a7043e 0x9142348b0d0566)) (q (w 0x62423446a98056 0xac0f786a91026 0x204e10d80188d53 0x6246ac1ef0055) (w 0x2ec3724901842a 0x25040fa82110772 0x17342e782910122 0x2cf40e181c104d2))) (q (q (w 0xb1a05dc2b3134e 0x2c341498231018e 0x2ec11741f58566 0x1eac0b787cd03ea) (w 0x11cc3c3876101ce 0x212423489011892 0x204c354802b10d6 0xd4c55b40bb91aa)) (q (w 0x8be12388fd161a 0xae015860d0175 0x2ee1548aab0601 0xaa123c96d0051) (w 0x77c1ed402b8412 0x77e1598c8d13f6 0x21842bb849f0c11 0x42432886ab10d2)))))) (q (q (q (q (q (w 0x8342f88b9905ba 0x7042dd8b7d05d6 0x31c14781bb167a 0x17bc10a88730486) (w 0xabc0b08019009e 0x91c23482b3134e 0x2e645cb42438056 0x7045be82eb041a)) (q (w 0x21cc125828f0376 0x91e15989a7042a 0xae121802b040e 0x81e586824b0525) (w 0xac00c42438566 0x92e1f4841a8057 0x1f2a015c2090055 0x62154c7cd1416))) (q (q (w 0xccc4eb43db83e2 0x22400c45cf8112 0x8d622b82348ca3 0xf9a354c1630ded) (w 0x185448143e78016 0x1bde30788f88d57 0x1632320c60b0c81 0x106c50a458d8836)) (q (w 0x71e1f481c68837 0x1bfa370c60d0dc1 0xc1c04f46ff8c1e 0x3ae21f80ea813f) (w 0x2350c3070d41 0x5940d040018006 0x68630787e88007 0x7ba385c0330e15)))) (q (q (q (w 0x184436c41ef8e7a 0x1cf630589248db3 0x230ac6150e05 0x29344594001800a) (w 0xbc647400590d2 0xb8c1f041c98392 0x1c0e4b4802887c3 0x26723f4c60b0ec9)) (q (w 0x1e7a46acc6300f6 0x136c44448f982ca 0x21c64388755111a 0x19a46378b7b051d) (w 0xa3e38182b30baa 0x181e05d82730c0d 0x62481c9911276 0x24a40ad404f809e))) (q (q (w 0x1d8403d8161051a 0x24963e6802b0312 0x15cc1ac84971119 0x13c45cb887d014e) (w 0x1c0c159802b08be 0x1f340b087f5114e 0xc406381890ec2 0x7d40e582310522)) (q (w 0xe941ab804f1092 0x19143248679125e 0x1f343b0807b124a 0x11a43078189006e) (w 0x1c0c159802b02c2 0x240a027c60d0262 0xacc098804f055e 0x18343d5404f8e06))))) (q (q (q (q (w 0x204c515828e86b3 0x11a41ac818101ce 0x13e38182b3009e 0xacc1028607051d) (w 0x39e40987031322 0xac3a986d30f7d 0x268c47587c88ae7 0x15cc49087a70eba)) (q (w 0x6040c48161009e 0x39c381845f0056 0x2e1c2d88aea8ae7 0x15cc06382910526) (w 0x7d22b9c7030566 0x21243e681f58fa6 0x6040b087030f56 0x2c6a2d8c57301ce))) (q (q (w 0x1ca433c89650b2a 0x179c3e782190a36 0x181e0c0878d009e 0x39c30383f90f95) (w 0x16c601585b10796 0xacc126c24d07d9 0x16c403d80190e06 0x15cc0738161009e)) (q (w 0x93400c45b18056 0xacc2d887b900f6 0x39c0b0804f0e06 0x274a126c02b0ae6) (w 0x15c638785350ae2 0x1d143a781f51309 0x1c0c2708573049a 0x39c0c0818902c2)))) (q (q (q (w 0x39c3e9820681cf 0x77a0fac7030566 0x7d40738703048e 0x15c20efcb3901cf) (w 0x90c19782550066 0xacc0e18ba107da 0x1f542f240338e06 0xacc64982a504d2)) (q (w 0x90c58681df0066 0x19a44c941f58e06 0x7d411782b30baa 0x30b438181df0066) (w 0xacc58682930152 0x85414740a98e06 0x2a40dd8703045e 0x21ea0fac1df0066))) (q (q (w 0x2443e64005800a 0x2a40ef803303ea 0x27141fc80048123 0x10f444b4005872e) (w 0x6545cf8091000a 0x26440638161043e 0xecc5c382730522 0x2bac015804f03ea)) (q (w 0x1c0c07380330566 0x160ef80a90382 0x20fc44184d70f85 0xcaa048c1610eae) (w 0x20f20fac27b160e 0x7d4425883b1232 0x27140b080c7173e 0x2e1c14889910122))))))) (q (q (q (q (q (q (w 0x9cc10f804f0bda 0x142f385ef1926 0x39c01980a915d6 0xe5c0ef87030566) (w 0x9ec34140918056 0xe5c02780910fba 0x31c2f681c10056 0x26440b08b870522)) (q (w 0x17bc6498273043e 0x2a457580050bce 0x77c38182b30066 0xce32584da800b) (w 0x137406387d50559 0x1c0c1598c93034a 0x46c2cf4091809e 0x17a41cb8883177a))) (q (q (w 0x1ec04885e71132 0x1d5c41f8b4b0f86 0xac1cb80e71136 0xe5c4e285d28123) (w 0x246015804f0122 0xa3c38e81030315 0x7c443982150376 0x142ea866903be)) (q (w 0x24410380e7055e 0x77a048c7030566 0x2d52048c091043e 0x2bac53a821104e6) (w 0x2a600485d50cd2 0x2a458680bb0991 0x19a404881611322 0x39c38182b30baa)))) (q (q (q (w 0x2042048c005001e 0x1df43e188830e0e 0x2a644d883f0eae 0x2a430984390f99) (w 0x3bc02883950932 0x15b42b785ed141e 0x28bc29b853509fa 0xff42f281610206)) (q (w 0x87c2c387371322 0x77c10d821512e6 0x2c341218293018e 0x1754334802b072e) (w 0x39c02787030566 0x244002800f0012 0x140e18b38800b 0x1610480e70122))) (q (q (w 0xae62f85c90ef9 0x13e3bd80cd1049 0x20e2028c2a10a01 0x2463de88610236) (w 0x56a054c2a11121 0xde205dc61918a2 0x17d419540e780b6 0x2264196880881df)) (q (w 0x62e234888310c6 0x6ee3e48b8d0fa1 0x1dda0e0cbc50aa9 0x218441088390732) (w 0x3bc3e141c38f7a 0x77e07180b281df 0x166c2cb83c7188d 0xbec5608c5883eb))))) (q (q (q (q (w 0x8be12f8b6e840f 0x113a121c45d0835 0x1ad2123c285128a 0x2e2126c4371426) (w 0xf1c4244255800a 0x12c41e18be684d3 0x5cc49042738972 0x18140c2428f8f7e)) (q (w 0x2abc50b42939612 0x1ca44b28562854b 0x2f1410c851b0382 0x1ca43a58b928383) (w 0x1f34137860d0432 0x1e3424c85e70412 0x2e2156c7c70fde 0x3f2157c40b08be))) (q (q (w 0x4cc09b845f02e6 0x1da414b82af0916 0x2594501847312ee 0x26fc31b86fb0e52) (w 0x1b8410c851b0b76 0x1f0424c87cb04de 0x1f3c3f7878d0e12 0x1f343068005055a)) (q (w 0x16545c741378f8e 0x1ca43e7851b12ca 0x18b438487c10432 0xab43e6860d0a06) (w 0x4dc3e387ef0f1a 0x1b2441741378412 0xab641887950e9a 0x1ff442e8579117d)))) (q (q (q (w 0x142c29c853d0a76 0xe92157c59b0b32 0x2f143cb42b386b6 0x2ee46284379821e) (w 0x1d7c0b287a88767 0xff64a886f287db 0x2092185c37b0615 0x1bd42b244379882)) (q (w 0xca432a86348873 0x10bc12d803b017e 0x28431c80fd01fe 0xee0ae8b130c8e) (w 0x191c00d863901fd 0x334244815d0076 0x8241ac401b8542 0x286286851e8077))) (q (q (w 0x1d9c15080050f29 0x3f61b88746817f 0x27ca07fc7570c1e 0x8ac631825b8576) (w 0x1fa43068761044e 0x21543ff40fd81fa 0x61c3a38743021e 0x143a680ff01fa)) (q (w 0x64110876081fb 0x1d3c172811103b2 0x148207ec4a901fa 0x211207fc1d5039e) (w 0x20ba0ecc84709f2 0x11c4384422793e2 0xf240ba85d286e3 0x10be08d848e82eb)))))) (q (q (q (q (q (w 0x226c44c84291495 0x10f61a9855a8853 0x22144558b6b10e9 0x1d92244c50f0a12) (w 0x6ea245c7550b5a 0x333445e41bb937e 0x2d7a264c8b7118a 0x2d9a26bc5230ba6)) (q (w 0x2fcc51a44db8bd6 0x142635d84488a03 0x50600480870281 0x62285c0850031) (w 0x7145f4450d8282 0x148634486da8a1f 0x1b3426c85930e79 0xb8c3cb455b8432))) (q (q (w 0x17fc12f86250306 0x1e3c3d18ca90b26 0x60e0ea82970b22 0x1e442b6c2590db5) (w 0x60c2cc85770b06 0x7542a18be717c6 0x1e3c3d185fd0bb2 0x2fc25585bd0f32)) (q (w 0x86439487190df6 0x60e30885150e1a 0x1ebc0c184e50f5d 0x156c55341838f42) (w 0x18443d081830432 0x1e7a0c1c7af0b7a 0x152c204856f8bda 0x1e4431286dd09f6)))) (q (q (q (w 0x18bc39e825f0b06 0x18443cc878f0f46 0x7542de86e10f52 0x17f430885dd0bb2) (w 0x1ebc30882b50b7a 0x1ea4251856e856b 0x1e643c785770f22 0x13942ec829b0b32)) (q (w 0x1bec24c84f5077a 0x61c30882190e32 0x60c00287950b7a 0x13920c1c7af056a) (w 0x2fe3d78183017e 0x1f320c1c9af09e9 0xffc18b42b58a52 0x25446f87148adf))) (q (q (w 0x25604583310762 0x39e073817f0729 0x5fe19886cf0add 0x3f63aa80fd0e89) (w 0xe5617a82f70025 0xdd644c837510c5 0x5740ac807717e5 0xace03d82b28adf)) (q (w 0x15c627a83bd07f1 0x80a2b9ca3b1435 0x6c09c42039822 0x4e616f89668037) (w 0xc4618887091995 0x15e63a484bb1435 0x174c24d83c30d21 0x148c49683bf09be))))) (q (q (q (q (w 0x162404d848e877f 0x26e29186c7022a 0xcbc26fccc305b9 0x1cc10981d70062) (w 0x20642c484dd0212 0x1c7c4474587818e 0x16222c9c5f10f66 0x1ecc08487cf06be)) (q (w 0x1d443e7459f818e 0xa2c14288328b5b 0x137c0d880c70462 0x1374039821303ae) (w 0x31c28186710f9e 0x167c1af881903e2 0x161c3e741d78f66 0xa2e0eb87b306be))) (q (q (w 0x1c2c229854d08f5 0xc4c1c4865b0206 0xfa41db83770e6a 0xd5c56d43139652) (w 0xc4c46085770ad2 0x75c45e88ad1362 0x1bec2f8828b03c6 0xd7c29386f50432)) (q (w 0x75e2f78593113a 0x230411185ad0ec5 0x75c43688090aee 0x22f406387b31032) (w 0x17c4447828b03c6 0x17bc1af85230c56 0x1cc26e87ce83af 0x1ecc1af81d70517)))) (q (q (q (w 0xa8414141d7818e 0x90408c87208627 0x1f7a1bbc2c510b6 0xe0a229c1cb126e) (w 0x20cc59a86570966 0x145aa82ff05fa 0x22b4281851b1226 0xd7c0b0810d1032)) (q (w 0xe0e42587ad0f9e 0xe0c03988030fbd 0x1eb41af81610f9e 0xd7c2aa43839096) (w 0x137e0c3818288f7 0x1f3a2c3c1810705 0x1f3a2c9c86d0c9a 0x1cc43f86d90036))) (q (q (w 0x1fbc1f18927142e 0x164c1cb89bd00a6 0x1e2415d826d118a 0xa5c3fd88c10d1a) (w 0x854110821b12b6 0xb94180821f0f5a 0x20cc2c3847b05be 0xb1440c88ad000a)) (q (w 0x17ec2cc401b86be 0x155410c832b0df6 0x8844ad88c107b2 0x6c44e835f1032) (w 0x11ee1cc87ce8037 0xa422aacb530b35 0x35c1b04291856e 0x88436f42b7881a)))))))) (q (q (q (q (q (q (q (w 0x26c21b0c81912b6 0x4f2030c3bb00c2 0x183c2e9413d80e6 0xd861b087b30b27) (w 0x167e1ef821108b5 0x1b342268a9d0961 0x16b632388d10d6e 0x285a2d8c3dd11e1)) (q (w 0xbd4180826d137a 0x8540c0821b0d1a 0xd8444e8819115a 0x403345c990fe) (w 0x175c31c863d0a8a 0x1fe45bf85150432 0x20cc15088ab10b6 0xcc43934001800a))) (q (q (w 0x117c3c488c50002 0x256c50b837b08c2 0xd8444e88ad043e 0x1c6c460887f1032) (w 0xe0c5c2811105ca 0x17b444785c90f5a 0x2dfa000c84b06be 0x165c29b821f148a)) (q (w 0x8641fc85770df6 0x206400084fd117a 0xd7c38d88c110fe 0x19cc2cf886c8003) (w 0x17bc4ad84fd117a 0x75c4608819115a 0x643f871b0002 0x1f3a033c5ef0b0d)))) (q (q (q (w 0x20cc291862b14ee 0x1ecc4628611000a 0x42f6888f1096 0x223c3d9847a83af) (w 0x14419438386be 0x11cc3c4838308f7 0x22742f6884b03ae 0x75e2f788c106c2)) (q (w 0xe0e0d88bd70f9d 0x16220ebc71b03ad 0x6043d6873f0e5e 0x2a6c18087cf02e6) (w 0x421f87b31986 0x1a340028361113a 0xa5c40c821b042a 0x1eb41af83c48b2f))) (q (q (w 0xc021e2c7b305ea 0x406e83c50b0e 0x144198361113a 0x206410d82150d1a) (w 0x1f3c2cb884b052e 0x1cc1af84dc8b0f 0x20cc00080dd0f66 0x279c1d64597800a)) (q (w 0x20643d9810d0036 0x20cc00080dd0b0e 0x22740c087ad000a 0x227200dc59706c2) (w 0xdda1d6c3610e7e 0x162427484dd00ee 0x6c42583ad06ef 0x95c4ad843f0f66))))) (q (q (q (q (w 0x206410d82150d1a 0x20cc00080dd0b0e 0xd7c1bb401b800a 0x95c00288330f66) (w 0x19c41c1853086ef 0x184439985030632 0xc0415d88c515fe 0x6c1bb884b078a)) (q (w 0x256c27e800101ba 0x85434680051066 0x206411088c10436 0x63e7858703ae) (w 0x206411083f91181 0x1e2200dc3bd117a 0x1f3c066887f08c2 0x22743d9828b027a))) (q (q (w 0x140c489827706c2 0x87c5058b7f076e 0x1c541af82190df6 0x6c45e8819115a) (w 0xeda09ec71b1182 0x1cc264888f0e62 0x137437d886d021e 0xd7c10c86d30b12)) (q (w 0xd8444e87b3115a 0x1c6c460801b0002 0x1e243b187ad019a 0x61c0c481810f9e) (w 0x227400d813d09ea 0x1bec264401b86c2 0x411088c10432 0x6c1868a1b1032)))) (q (q (q (w 0xd7c4568361113a 0xd84033889c8037 0x4f615086d880cf 0x286c4628a570f12) (w 0x22b4186871b1182 0x445b8361113a 0x436c88b68313 0x2ad45bf41d786ba)) (q (w 0x18a4230846b0aaa 0x88446086110cfa 0x22b41508789043e 0x41b0889d1032) (w 0x75c2ea81890036 0xaec2e8830083af 0x85403385590d1a 0x440c82210436))) (q (q (w 0x75c46281890036 0x5a43a8400188f6 0x1402889e08037 0x4d4099868080cf) (w 0x4d62de85fc8267 0x179c00041898f16 0x6263c1818903af 0x1e0450b836b127e)) (q (w 0x325a145c77708be 0x1e1430582190df6 0x1e1a1aec45f0f16 0x117c1c5835d0836) (w 0x1ddc4a08a1708ba 0xd763c184570f02 0x1dec0b085570ee5 0xe4c2f485470bd6)))))) (q (q (q (q (q (w 0x11741db841b00e6 0x1e043bb8941142e 0x182c281891308ae 0xd761ae845f0f16) (w 0x1bec1ae8c970f0d 0x1e0c3c2860b0432 0x2a8a1aec45f0f16 0x184429388ff0e5a)) (q (w 0x115c3c087771282 0x288a1afc45f0f16 0x17fc2b3825f03fa 0x1c6439486f50bb2) (w 0x152c10c85270856 0x16f430584e50e7a 0x1dd43b5841b0aea 0x1e0c27c878b06f6))) (q (q (w 0x7fc1a082ae86c3 0x2840748aa30aca 0xd5c37d88ff0dea 0x86429385c10b7e) (w 0x184429c85fd06be 0x427c83610f0e 0x10fc3bf878306ba 0xdec22f878b08ba)) (q (w 0x1e043bb8941142e 0x1102157c78508ae 0x1bd4104878714b2 0xcc43c2845f0a4e) (w 0x2504157893f06ae 0xabe3c0877708ae 0x117c157860b0f15 0x71c1458786855f)))) (q (q (q (w 0x117c3bb8941055e 0x6220e3c4570f02 0x1614121418988be 0x117c0c48787144a) (w 0x62622b8781142e 0x187c204865307dd 0x8062de82010f22 0x1cf42548c0d0ecd)) (q (w 0x1dac16f825f0402 0x1c3414b877f0eea 0x8060ea86110a2a 0x160c3c886890ad9) (w 0x80430085ff0946 0x16f43bf87750ed6 0x145438682190e52 0x8062a181d50c22))) (q (q (w 0x176410085ed0ef5 0x16f427282190e32 0x1e0450b837b0002 0x18440c485190abe) (w 0x8243c3845f0f16 0x1ec3b441898bce 0x1a8c00c821f0e86 0x176429b852d0632)) (q (w 0x182c1ad82190e32 0x427e877b0b7a 0x117c3c585eb0be2 0x8060e381890f0a) (w 0x14dc3c38575094d 0x1e042ec87f70bfe 0xabe2f480008517 0x1e2c22b828b0b7a))))) (q (q (q (q (w 0x864394871908be 0x1e1a145c1890f0a 0x6043a1865b0ce6 0xa2c1728767054a) (w 0x6243c281c708ae 0x1e0438482010ee6 0x117c3c5860b08ba 0xc6449783a28517)) (q (w 0x18441e5890b0a4e 0x1ec629435d8b22 0x6043a187670ed2 0xd7e2a381611476) (w 0x71c145877b142e 0xd863c081890f0a 0x41bbc2e50c5d 0x12643f780950ece))) (q (q (w 0x11743c08a2506c2 0x1dcc22f878b08ae 0x109a04ac28b0402 0x182c293835d0dea) (w 0x16cc3b382a50e86 0x182c04a87870aee 0x1dcc145877b06b6 0x1e2c22e87810402)) (q (w 0x71c0c4878508be 0x8062de87f6812b 0x1d0c2f4808b1475 0x1e0450b85290796) (w 0x6240e38785072e 0x1e0c22f878b0a72 0x1e1a145c787012a 0x422f878b026a)))) (q (q (q (w 0x4d604a87830516 0xa2e2bd81e50acd 0x16ac11d82370c61 0x1b8c38683e101fe) (w 0x16f410c85150e52 0x427c860b09ca 0x1e2c3c1877f0ed6 0x1dec045835e86bb)) (q (w 0x1dcc1ae83970bd2 0x1e140e38095026a 0x117c3c08a170312 0x13e41ad84388117) (w 0x43bd85270aea 0x1e0c2f585f10836 0x11743c5860b0f0a 0x4d45128095038e))) (q (q (w 0x624045878108ae 0x17ac000408b88be 0x62632583a2826b 0x1cf20e3c4f90755) (w 0x1ec229435d8952 0x1834172864286bf 0x121420043618476 0x16f411d862f0daa)) (q (w 0x126c24e895c8707 0x1d3403d88208717 0x1d9403d886e8727 0x9d615d82748757) (w 0xeb63c380d31061 0x305a1e2c0090671 0x1d821f7c4c3144a 0x1834418441b8c1a))))))) (q (q (q (q (q (q (w 0x18344534427800a 0x10e630687cc8857 0x22a220c1870115 0xfa41db4453819a) (w 0x1f045e2860288d7 0x121630688ba88f7 0xeb224ec60d1119 0xfd21d6c0050c1a)) (q (w 0x6ac39d43f5821a 0x2122253c1ad034e 0xf2c01b44c38c1a 0x114e2298bbe806f) (w 0x132622f81510171 0xda294c2210871 0x88410f841b0c1e 0x14a400c40378032))) (q (q (w 0xec1fe84c28a53 0x114c01dc1810e7e 0xc0422f800112e2 0x142e888fd1656) (w 0x109c234852912d2 0x82410a873b03de 0x109a1fec0190436 0x14a422f8bcd0076)) (q (w 0x11a42398971000a 0x1ba201dc20912d2 0xbac1ac84c3021a 0xec18082df05ea) (w 0x85439d81ef084e 0x117c5e680190436 0x25a4104846908e6 0xaca01dc0050a52)))) (q (q (q (w 0x1924122892f006e 0x130c2428abb07fe 0x17a42f585e7093a 0x2f344b8803b0002) (w 0x14a422f8a1b08e6 0x87c20d84a708d2 0x23d400c82110412 0x25a40d883fd000a)) (q (w 0xc0422f873e806f 0x7bc234800505d6 0x86c10482150e76 0x130a01dc9690032) (w 0x109c000803b0642 0x846294820912e2 0x1cec0f784cb08d1 0x6410d8209042a))) (q (q (w 0xb7c59582108567 0x1f7c322867913f2 0x59401b821300e6 0x434213821f0836) (w 0xec26182b306b2 0x82423480010a52 0x26ea01dc01912d2 0xe407d81ff03ce)) (q (w 0x2d447785650ad6 0x16d41d8827506ae 0xc0427884f301ce 0x286c12b81ef0856) (w 0x18e432286f1094e 0x14d427b840d0606 0xc6427f858b090a 0x130c0b2897112fe))))) (q (q (q (q (w 0x191c35b84490bd6 0x106c2f4849d15ae 0x1cc1598359043e 0x11cc22980370426) (w 0x2e421385290b9a 0x25a4002846908be 0x6410d82150e76 0x91201cc2090076)) (q (w 0x1c5c393818f0006 0x130c01c82df05fa 0xc6427f84850bd6 0x286c4b880b912fe) (w 0x17a424e847308be 0xdc10980730076 0x10ac2348969000a 0xacc1ac8165094e))) (q (q (w 0x82400c821f0836 0x239c47e40038a52 0x85439d846912d2 0xc00c821b0412) (w 0xfd437940038076 0xde00181e30476 0xd6426187170871 0x78c16f82f505d6)) (q (w 0x25c400280b90006 0xe64b4846908e6 0x179c0fc858b00a9 0x80c27884f30e7e) (w 0x129c0cb8a1b0072 0x88410d821508d2 0xc4b48019000a 0x117c11084688077)))) (q (q (q (w 0xee4b480190076 0x6041ac80370871 0x25c4213803b0002 0x117c05c8473075a) (w 0x884002896908d2 0xe418040378032 0x86c0cb84c3006e 0x129c10a81ef0006)) (q (w 0x8844b4846908be 0x1cfc10140378032 0x65c22f803705d6 0x86c10a8469094e) (w 0x644b480030442 0x17bc45f4003800a 0xe60018802806f 0xcc434c805f129d))) (q (q (w 0x7c434c403b8b96 0xda02ac3470426 0x2bc22a83190bc2 0x241c45f40378006) (w 0x1a6402f85ef129e 0x402a81b1006e 0xc01d88b90bd6 0xee0398a00806f)) (q (w 0x26c459480370679 0x18ac0ad80731402 0x2c08485ef0a46 0x1f4409580a7001e) (w 0x1d9201bc0030a32 0x5943c5889f0526 0x1ebc458816302ce 0x4843e8803700ab)))))) (q (q (q (q (q (w 0x220446d8834806f 0xdc45c85cb12aa 0x2b409087d100aa 0xde0018109014e) (w 0x156044881b17f5 0x1a64458803713e9 0x29e5318a610112 0x8545ad40ad9982)) (q (w 0x29c05682dd0492 0x87c3b24037806e 0x15602a8698815b 0xa600180290281) (w 0x14b41dc859d06a1 0x148c35d8446815f 0xc6419888810816 0x1540438029015e))) (q (q (w 0x17bc448800109fa 0x29c01b85f10bd6 0x2be444840298006 0x152a01bc003117e) (w 0x1bd42b28a430bee 0x156001835b0a4e 0xc8c3428ab90311 0x3a40f4892b0cc6)) (q (w 0xc28a86e306b6 0x227c1de8242814f 0x1240228a4f006e 0x102c2048881014e) (w 0x15f42bf80550822 0x71c2b288c30aea 0x149c07486c70dea 0x13e4448835b0a46)))) (q (q (q (w 0x42f788bf0be2 0x22bc42e88b90bd6 0xc014886f058a 0x20e41f28848806f) (w 0xc29140af908e 0x22ec0a9888c816b 0x152a073c0030f9a 0x3ee001840b0b7a)) (q (w 0xc25285810c11 0x62608a82b68283 0x1d420f4cb110749 0x7be00183c90f26) (w 0x7c61b983f318ed 0x13f2101c5b90001 0x168412942118b42 0x94e00184b0848b))) (q (q (w 0x177a13ac0030971 0xc2ec42938006 0xade00185da8567 0x2181c5a10849) (w 0xc2cc43238842 0xd1e00185fe867b 0x13621a8c003098d 0x16842f943598006)) (q (w 0x9462d08250874b 0x13721d6c0030b35 0xc27443f58006 0x103600184ea87fb) (w 0x86220dc0030e49 0xc03c42198006 0x1086001850280f3 0x146a212c0030a29))))) (q (q (q (q (w 0xc29344278006 0x10e6001855c8857 0x1622223c0030ac1 0xc2ca44698006) (w 0x127600185b2890b 0x2be2252c0030d59 0xc2f044a78006 0x12e6001854a8963)) (q (w 0xcaa261c5a113d1 0x16845b8432b8006 0x132e2d08b72898f 0x158a26cc0030c85) (w 0x16845c344dd8006 0x13ae00186b889d3 0x30da278c0030c99 0xc35f44fd8006))) (q (q (w 0x140e00186d289ff 0x1be228ac0030da9 0x168457e451b8006 0x149e00186fc8a47) (w 0x18a294c0030e95 0x16840e840638006 0x5562d0815483a3 0x9ea241c0030905)) (q (w 0xc411427b8006 0x13b62d084ec8a63 0xe62135c00304d5 0xc49043998006) (w 0x54e00181528a97 0x22aac0030e25 0xc074400191fa 0x155e001880881d3)))) (q (q (q (w 0x25da2aec5a11019 0xc40745618006 0x15ae00187328ac7 0x10022a8c5a10aa1) (w 0xc01944018006 0xf8600183e08067 0x702147c003051d 0xc59741c18006)) (q (w 0x14600180508adb 0x9ca2bec0030cc9 0xc0e142738006 0x3be00180ee8387) (w 0xdd20fac00303e9 0xc2ad43758006 0x12262d084888ab7 0x6ea1dfc003077d))) (q (q (w 0xc0ba41bb8006 0xc2d084d682eb 0x26e001809a89af 0x19a2c0c0030b59) (w 0xc1c140678006 0xe0e2d085c48007 0x1ca20c2c3710309 0x135405a43718432)) (q (w 0x137416844d58952 0x44608884a905ca 0x137621584f913fd 0x30e22c2c86710d2) (w 0x21122c3c0c712aa 0xcf22c4c8470962 0xcf63e687c311f6 0x114a2c5c2190df5))))))))) (q (q (q (q (q (q (q (q (w 0xc2c3574591830e 0xc2e12a8413082a 0x20e22cac073136d 0x165e424883f0c2a) (w 0x57a2ccc23b07f9 0x5c40ed459b80fe 0x12641bb88348b3b 0x209a2cfc81d0f2a)) (q (w 0x119c22f87710b3a 0x16763ca84990b3e 0x8ba0b8c1710dfd 0x150c25b84b50d12) (w 0x12de0ea856d0402 0x20bc25b82211061 0x17bc40f87d71052 0x86438c87290566))) (q (q (w 0x20d43ca8b8909ca 0x76c25089e0896f 0x1edc233802b0f2a 0x12de25b845f104e) (w 0x5be0b78a3b0e99 0x5ba25bc4b70031 0x285c25b87950b3a 0x5be230808b1056)) (q (w 0x1e422b6c4b70b39 0xd1c15984b50546 0xb945c4837709ca 0x20d43ca881f0fae) (w 0x207410c87290e32 0x22c22b865b1062 0x15b425b845f08c2 0x78c07442a39056)))) (q (q (q (w 0xdac500882f044e 0xffc1db833306ae 0x31c039880107be 0x1edc41086f30fbe) (w 0x5bc15184f311ee 0x118404580b50c56 0x20743ca882b142e 0xc3423f416f896e)) (q (w 0x5bc0b888268547 0x12cc1bb41718f2a 0x1dc42338835061b 0x20740b7882702e2) (w 0x5ca0b7c795096e 0x11cc0b94171830e 0x207437987b686d7 0x1e5423987710be2))) (q (q (w 0x1aec0a888250c56 0xdde0b780b9016a 0x209c23fcabf0dfd 0xdde3ca8377096b) (w 0xddc1b584b50f29 0x804418436b82de 0x20942f68311105e 0xdde41586810952)) (q (w 0xddc17382e90c61 0x1edc0b980cf030e 0x1ca43ca87d71052 0x86438c82b303aa) (w 0x13940b780b91712 0x1e52173c36b106a 0x19c40e42e988fe 0x18ac3ca87710d52))))) (q (q (q (q (w 0x5441b588351712 0x1aec174882705ce 0x1edc0b780b9016a 0x8bc0c3837680cf) (w 0x19c52b837b0d12 0x15ac2248343080e 0x754174882705ce 0x20d45c484e50566)) (q (w 0x1c6439486bb06d6 0x5bc05c8219016a 0x207c3eb88290f2a 0x86c40040679056) (w 0x6040b7c301159a 0x8be03384e5052e 0x6c084864f1041 0x100c143874d163a))) (q (q (w 0x1aec0a88449104a 0x13143b880b50c56 0x286c23980b9179a 0x20ac117883508be) (w 0x1092117c7b700ce 0xba60a882e78d6e 0x217a1b5cb2d00cd 0x185c08c815b008e)) (q (w 0x1c40ed83410716 0x18ac17480d701b6 0x532038c0b50d8e 0xdac41a8071093e) (w 0x2d435d86c701d6 0x207c3eb88290172 0x20943db822f104e 0x8bc24f882680e3)))) (q (q (q (w 0x2e242ad82b2829b 0x1d341168831029a 0x20d4117882702da 0x119c10c87190e3e) (w 0x1edc117882700e2 0x5ac38f4071904a 0x17c441280710ee2 0x1c63db822f104e)) (q (w 0x75417182e10c61 0x2e24272862f0566 0x5ac41a87d71052 0x1c64117882703b6) (w 0x8dc290414d8432 0x17f410085430b06 0xd1c23e88310f22 0x20a418082df05ea))) (q (q (w 0xa5c0ea881f0fae 0x139425784ab0566 0x209c033814d1712 0x1ca438c8835045e) (w 0x1edc212870d0432 0x209a0a6c071103a 0x2b1c3a6423793b2 0x1e543db816506d7)) (q (w 0x1ae0358a5686ef 0x11f61bb816102dd 0x1edc0b68a57104d 0x2b5417b814b00da) (w 0xddc0b0882b08fa 0x8da0a5cac70e9a 0xddc415814b17ba 0x5ba0a5cac70e9a)))))) (q (q (q (q (q (w 0xddc0a58161020a 0x1edc0b4836a820b 0x18a082c1050ee2 0x52e08287b702e6) (w 0x4d20b7c07307e9 0x5cc0a5881d05d2 0x8bc157414b8172 0x52c1b5c825046f)) (q (w 0x2db40c08b328297 0x52e415814b06ef 0x9e223ec5ed086d 0x2f740c142798e82) (w 0x52e415814b02f6 0x41448e82390725 0xdac0a5881d0f6e 0xdae11781350072))) (q (q (w 0x11fe5eb86c50f71 0x9fa257c0dd08d1 0x52011c2810046 0x267200ac93902da) (w 0x9b400844b58436 0x1f0a25bc30103ba 0x231c0ae44f398be 0x2e2436882b28a43)) (q (w 0x23644158415106a 0xef42c94543884a 0x8bc41381050ab7 0x28d416487f68adb) (w 0x292c2b487b70b46 0x1f64091849706ae 0x15dc28c80830b6e 0x2d435d862b0ada)))) (q (q (q (w 0x109c37885ed105e 0x257432a83d90e9a 0x164c1c084ab07a6 0x105405c881f1052) (w 0x20740f884750ee2 0x20ac18b84330be2 0x209c0ed849900ce 0x20e1cb8105045e)) (q (w 0x13742b281e706c5 0x2074041882d044e 0x20bc2bb84810be2 0x1a6c21386f10bda) (w 0xe0425583d312ba 0xe5c082859303b6 0x207c414822f104e 0x137456f85648107))) (q (q (w 0x15dc417882d044e 0x24c4ae88310d36 0x20a4187833f0aa6 0x8444178821103e) (w 0x1edc280895c8127 0x89c28f831d064a 0x2b4c29b854d183e 0x20c41885f1103a)) (q (w 0x20a441085ed0126 0xe042b6881f0fae 0x1bc421286e30b26 0x2e405a862b084e) (w 0x20ac23a8771082a 0x1c7c41281db0956 0x20e082822f104e 0x1d341e3822d1061))))) (q (q (q (q (w 0x4142c980830792 0x12e2041c22f104e 0x1ce2049c4070862 0xf8411f41f1868a) (w 0xacc12c840f1446 0x139433384b90b56 0x24c0f886891712 0x1f5c414882d044e)) (q (w 0x164c0ed8381103e 0x23641178827020a 0x2564212870d0dc6 0x24e4178835084e) (w 0x1e4100825f054d 0x75434486750dd6 0x2e2427282b3068a 0x209c40f88290956))) (q (q (w 0x1e641a8381045e 0x11e20eac40b0b6d 0x844522807901ee 0xacc2f68537105e) (w 0x146438f8b89104a 0x4142c981db1042 0x109446c822f104e 0x209a03cc083106a)) (q (w 0x414412822f0e3e 0x20c42f6854283e3 0x5340be874d07b2 0x20c2b681f100ce) (w 0x41411788270b26 0x8fe041814c845b 0xf2403c85ed0125 0x11e411f81770e9a)))) (q (q (q (w 0x7c4033822d0172 0x8bc41381050b26 0x5dc0a640798106 0x1e411782a300ce) (w 0x20c4111874c8107 0x49c3ec40938792 0x185404941f18246 0x1ed2049c1050b26)) (q (w 0x11340ad869101b6 0xc6403984ab07aa 0x235c1d883b70e9a 0x20a4049882106d2) (w 0x20041bd881f0fae 0x1e4038881d0f6e 0x18ac21286b703b6 0x2e42c983bd016a))) (q (q (w 0x36e1178827020a 0x35c4ae815710bd 0x126c08d8341004a 0x209407582e90afa) (w 0x164c35b896501b6 0x2e40ed8425084e 0x41440f87d71052 0x1e41bd822f104e)) (q (w 0x96038881d0f6e 0x1cac2d380e9105d 0x1d3441082d3091e 0x1d403e8045008e) (w 0x109c4b286790236 0x1d6082857d00e6 0x185c1df83cf15dd 0x32c06480750c46))))))) (q (q (q (q (q (q (w 0x164c2be80630936 0x207c3eb882903b6 0x1e41178827020a 0x1dc4038881d0f6e) (w 0x9ca065c02508ce 0x324410807d0c46 0x56c0ac80170b9e 0x1f5c414810903e2)) (q (w 0x200403c8067103e 0x9423387710f6e 0x209c08280cb104a 0x18ac10c86cd045e) (w 0xda446b4017816a 0x88c41886151042 0x19b41d840c9820a 0x1d341e4882106d2))) (q (q (w 0x164c1de80170192 0x9406588250982 0x8bc4138067020a 0x2ac200bc80100f2) (w 0xec41db81f108a2 0x208408183690b9e 0x20040338093029a 0x126403c82a308ee)) (q (w 0x5c2c983bd03b6 0x961178827020a 0xef404183b70725 0x1edc2be80730b26) (w 0x944128071103a 0x41400b822f104e 0xf3c04d861680cf 0x20c033874d06ae)))) (q (q (q (w 0x18c03a849b003a 0x164c01288250afa 0x1c440e801703b6 0x207c3eb88290f6e) (w 0x1e41178827020a 0x961328250802f 0x2d2033c5bd0871 0x12a4464407191d2)) (q (w 0x14c42fc840080eb 0x1e611d840b0a2a 0x22a2041c3711405 0x15dc26e40938412) (w 0x32610c85d68137 0x318a065c3150469 0x1b341ac83d90472 0xabc443849f0432))) (q (q (w 0x24c0d681ab034e 0x12ac3c883ac81af 0x1d6c317834707b2 0x1e94528821f05be) (w 0xa8414d830d0f02 0x1fac14b86690b7a 0x1ca437d882b10a6 0x1406b88430432)) (q (w 0xb0414a87c681b7 0x20ac06d8bab134e 0x1406b84210ce2 0x131c60041039086) (w 0x14bc5e981031162 0x144406d86c50362 0x86438c882b0a26 0x108433880d71086))))) (q (q (q (q (w 0x69c0d680050356 0x1f1a049c0930032 0xb043c0871f02d6 0x22a437084cb134e) (w 0x221c452849f0412 0x24c2f881350bde 0x24e0d681ab034e 0x1e9425e81810ae1)) (q (w 0x8ec210862d0396 0x22942f882af1086 0x22a4002882b0bda 0x35e04988950496) (w 0x19ec36781b30c3d 0xb8c17081e710ee 0x111c13f88ed07fa 0x214c3f5850709b2))) (q (q (w 0x1421086711056 0x36e06b88870236 0x100c15584990ae1 0x145c28882310406) (w 0x221c08887a50302 0x1ca4213896501ae 0x22a4210862d0432 0x40e04988950496)) (q (w 0x40c26c813901b5 0x4441d287a50302 0x35c44382c50236 0x18b410c87290abe) (w 0x225421389650842 0x2a043d240db8126 0xa8439e87810952 0x1441582970cd2)))) (q (q (q (w 0x5360b984c88207 0x139445880cb1262 0x36c42181350206 0x221c00284250d6e) (w 0x6ac0d3899d01ae 0x92c4548577035a 0xada06dc093112a 0x132c3d282df181e)) (q (w 0x6b40eb84850a2a 0x210c41581ab034e 0x1ca438c88b10bde 0x1404988950432) (w 0x117c36780cb0a72 0x1e4316896510ee 0x144158421084e 0x17bc421824b1152))) (q (q (w 0x46c049889503ae 0x36c45285ef1086 0x69c4ce80d7110e 0x318a03cc1ad0356) (w 0xc64497869d043e 0x884296842b1152 0x6ac0d38511035a 0x6403c88650a26)) (q (w 0x1d6c1e580c88197 0x24c44a845f1162 0x14e410f807910ca 0x225422f88b10032) (w 0x6ac0658bd30126 0x82445481ad034e 0x6b410f88d48127 0x219400c81ab034e)))))) (q (q (q (q (q (w 0x2822049c09300f2 0x1f1a064c09300f2 0x2f4c18f882b0836 0x6b40d587e10192) (w 0x24c0028865034e 0x295c167407980f2 0x2d3400c409380f2 0x15c02f81448193)) (q (w 0x17e0b6875480af 0x1dca00ac0150d05 0xaba065c7b902d6 0x6206bc4230606) (w 0x1e402c8ac116aa 0xbdc409801080b3 0x1a40bc814305ea 0x40402c807911c2))) (q (q (w 0x1400480ed01ea 0x36e03c82a480b3 0x285a07ac0791281 0x1e4485410180f2) (w 0x50e03c890c8207 0x295a0abc0791435 0x1e400941a780f2 0x4603c80108027)) (q (w 0x1052006c0790019 0x1e42a341ab80f2 0x72e03c83f2835b 0x1dba0f8c0790e81) (w 0x1e41ef420380f2 0x8d603c8962845b 0x1b5a11fc0791325 0x1e41f8424b80f2)))) (q (q (q (w 0x99603c893c84bf 0x27d214ac0790e29 0x1e45aa429b80f2 0xa9603c8c148547) (w 0x30aa153c07917f1 0x1e40cb42ab80f2 0xb0603c8708832f 0x1fba169c07916d9)) (q (w 0x1e41fb430380f2 0xb0e03c82c2861f 0x2dea18ac07906a9 0x1e40e4431780f2) (w 0x93603c824c8393 0x249a143c079050d 0x1e41ca431d80f2 0x60e03c8182863f))) (q (q (w 0x26ba192c07909bd 0x1e4188434780f2 0xd5603c85788623 0x1d221b1c0790ae5) (w 0x1e40c2437180f2 0xdee03c83ee830b 0x1aa185c0790615 0x1e41bb406b80f2)) (q (w 0x9e603c827886ef 0xc4a03cc079096d 0x444441431381a6 0xc0410d8cc4872b) (w 0x8545e143a5842a 0xafe15d82bf0763 0x441f810d0a29 0x2bb45e1853705d6))))) (q (q (q (q (w 0x86c10a82df0f42 0x162c15f8301074a 0x1f0c0028827065a 0xbec1fa42bf9136) (w 0xefe109821f00e6 0x226c5398be9112d 0x78c2b384f7113e 0xa0c0d8832d077e)) (q (w 0x109c31386fb0de2 0x1df406684250432 0x22643e188270572 0xec414b82bf000a) (w 0x1c040e041dd83ba 0xc041d2888305be 0x22640ee883f055e 0x2c9c10041c1826a))) (q (q (w 0xafc44f81dd0382 0x70611088991136 0x7020eec2af0729 0x16ec2b0420185fe) (w 0x26c02686770fee 0x227c29e81350852 0x224c1968a7315da 0x1bec12b8897058a)) (q (w 0x226c21386f10432 0x85410d8bc31132 0x1e72100c2210402 0x1dc35080710632) (w 0x37428286c30086 0x4d41088a450172 0x14dc1de834507a2 0x2bb41fc87570c7e)))) (q (q (q (w 0x86431586fb043e 0x209c44987e7016a 0x7040b087c3000a 0xcb410088991136) (w 0x13e414542018442 0xa7414c81b90c3e 0xabc11d8bab050a 0x15bc03b861b0cb2)) (q (w 0x5e40be877d0eae 0x45c08988830f42 0x11a403183f509ce 0x209c44988510fce) (w 0x18ac41f8161000a 0x1bc42128627016a 0xa2e44c889b084e 0x4340ee8361107d))) (q (q (w 0x3343be81790f42 0x1b1c31687290516 0x209c05a84210432 0x20fc44c889b000a) (w 0x70411082010f86 0x7760f483a68383 0x147429b85330f91 0x1a9c29381b10632)) (q (w 0x19c43b482a10626 0x1efc05a86bb0842 0x85456084b483d3 0xa2e22886e48403) (w 0x51a14cc2211009 0x27b20a3c1cb0246 0x20da15cc3070612 0xc1421742bf8bde)))))))) (q (q (q (q (q (q (w 0x17b442787bb060e 0x75c15c87110d8e 0x22410142b9857e 0x10ac37a8a4a8113) (w 0x16c4080420390ae 0xc1415c8202857f 0x80e14c88590612 0x50a14cc49906b1)) (q (w 0x207a0a1c33108ae 0x56a101c203000a 0x275215cc07d0232 0xa843e8430580e6) (w 0x27e04f8448860f 0xc64198841b0171 0x36407f82808613 0x15940ff892b082e))) (q (q (w 0x13e42d2848701d2 0x1b8c31384270de2 0x80c08a8119084a 0x3640da8a288503) (w 0xd6606e82e8865b 0x14fc159436190fa 0xe5629c82928567 0x6340c9863b0fd9)) (q (w 0xae433d838a874f 0x164c0ed862b0786 0x2b9a1d8c203016a 0x119c63e43bf8406) (w 0xf3e0028830878f 0x21243d583210f99 0x8ec17284d88643 0x1eac09588490212)))) (q (q (q (w 0xabc00288310246 0x226c0c287608247 0x1f34469816702ca 0x12f444d41678f56) (w 0xf463e6816702d6 0xe762b5839d0b25 0x21243d5835f0f99 0x5e40b0876110d6)) (q (w 0x1eaa0bcc00b071e 0x5de0b08177058e 0xd7e3d58167058d 0x5dc083803d028e) (w 0x3c19780a30462 0x1f3406e87cd0016 0xcbc051823102f2 0x20c4424800b001e))) (q (q (w 0x94413181a5004a 0xf643e8005055e 0x87c44d81750ec1 0x2d43158301051a) (w 0x98c00c886b0f0e 0xf4157802504a2 0x178c5bb403d800a 0x17b410881550032)) (q (w 0xabc13b83e70a32 0x51e005800f065e 0x87c44d863f04a5 0x18ac1808161051a) (w 0x21ac10c80b50d9a 0x9412882630032 0xf6157803d028e 0xda41a28299092d))))) (q (q (q (q (w 0xc640d5889b0a3e 0x1154291845f0616 0x10fc24088a7012e 0x10ac47f82190d9a) (w 0x13e42d585af085a 0x8c445d8687116a 0xf42f684271382 0x3c19780b10246)) (q (w 0x51e10182af0016 0xa1413081b50c41 0x55610180dd11da 0xca20bac35f0f99) (w 0x1a5c35382530682 0x19bc3da86bb125a 0x28d4361828500ee 0x84c2c085190362))) (q (q (w 0x37400283971402 0x1e1c44d816f0406 0x3740ba8a510302 0x2c10f87cd0ec2) (w 0x14418887d0fea 0x7e400c830102c2 0x9412881a904c6 0xf42f68147000a)) (q (w 0x3c11882af1092 0x130418a8786804b 0x247c0b083d1052e 0x1f342b183f507fa) (w 0x5b4192889a807b 0x1e1c0b48520828f 0x6c4123417790fa 0xeec2f8831913a6)))) (q (q (q (w 0x20c411d817981ba 0xd242f889551092 0x2c03985ed092a 0x2c420182af001e) (w 0x2ac3e6841f10fa 0x25540bc8830834b 0x3c00584950692 0x107c43e80b10806)) (q (w 0x2c62f680ab0f9a 0x2c4157823b1291 0x51c0bb40b1879e 0x212411d803d07ea) (w 0x6940528403055e 0x37405880850ec2 0x2ac3e680051062 0x642f8841f10fa))) (q (q (w 0x85410d8c48807b 0xf409180b30186 0x6aa052c019004a 0x118c0e5849706d2) (w 0x1e1c07882a11186 0x29413b8123007a 0x294410d831e807b 0x6414b803d0157)) (q (w 0xabc05280c70b32 0xec3ef403d9092 0x2d4223862b03c6 0x21f406e82c68077) (w 0x17b4108803b078e 0x1eac424823b04ee 0x59c48f83210f0e 0xabc00587cd007a)))))) (q (q (q (q (w 0xee2f883cf0032 0x82a012c5f10049 0x12f40a2806b150e 0x5d400780c102f6) (w 0xf62f888490246 0x230c00d82870ec1 0x37405a840d0c56 0xc84418823b10d6)) (q (w 0x8ec06e803d0f0e 0x212401d80051062 0x21f43e682af0be2 0xe41ce88e2807b) (w 0x33c0b580051062 0x21f43e6886b0f0e 0x2ac00c40399136 0x18ac14b84d30f56))) (q (q (w 0xe444d80b507fa 0x212411d803b007a 0x21f406e82af0be2 0xa44381406b8f9a) (w 0xe4035883101c2 0xe6012803b007a 0x1e1c066801b102d 0x20c405a862b0f9a)) (q (w 0x247c5678816807b 0xf40ef80c102ce 0x48c05a862b000a 0x1f342f8803b10d6) (w 0x9601c841f004a 0x77201cc4710605 0x2d8a01dc0b50d4a 0x25740f38653035e)))) (q (w 0xec45d83c1077e 0x152c18d840503ae 0x1fd40a8844d0892 0x2d435d886b114e) (w 0x80c446842b0dea 0x77 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136904768397426),(1,4464630029826665177143),(2,183),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,8264798949741574537249),(11,12214755382),(12,174),(13,10551893411576533925905),(17,93702598165047054264844328),(18,131956093378672),(20,9150517408498885935224),(21,1008892088638775327),(23,127008760782983),(25,4169428079254035374094),(27,9150620991290315456632),(28,123709890470041),(29,39881261948906221569791708483834486798),(39,8043600154838469697559),(40,66528238559257),(41,544755279439118145865691332752),(42,4243233075995502854223),(43,8117481711128026448011),(44,86321797415051),(47,8043428987816059871263),(48,8634058125027579355278),(49,409860003831472150),(50,8855279414832968810608),(51,4464630027629118283801),(55,74962256293718157952106630),(56,47834259308566),(58,12765664862997775097882),(60,846771298684280971),(65,62129588371516),(68,968387731083411591),(69,123709487775768),(72,981897980947316763),(73,1013422076814557217),(74,1040455223410360344),(77,517976086736068650),(79,465522895184270647144995823111639943692294),(80,59485062437019639940397353020015870024),(83,9774940824157369249809953751065190916739494461450),(84,9150566894760553275417),(86,136351186878480),(87,8855491110955570176058),(90,428),(91,1053928081825964123),(92,14362787926),(93,86446239720617418101612558),(94,13651113095330338922551),(95,1116978477213294620),(100,113809252540446),(101,837753100084658209),(104,9187564043226314096814),(107,117661972979858),(109,123709487816849),(114,5030617005654120920731282910216344),(115,72544183234952194754797647),(116,58830449360938),(117,12618554831199376433222),(119,1008926168667389982),(121,13577312604388663763017),(122,123709286916303),(124,8523382168583667310797),(125,544998783407841367),(126,8043483056851252797456),(127,1612345298024603689),(128,15101255884),(129,9150666051479267770566),(130,12214255649),(136,114860719424477891580616733),(142,1338782645162543749576811622776838),(143,1825580289944514897476308764278790),(148,707150362641645626),(151,119857237680263),(153,14020070494798304485403),(154,1532018),(155,123709890822174),(156,10737918009),(157,104580127014836859749089308),(158,544997684231462937),(159,8855419042361449373723),(160,63779258458189),(161,1040455223410811022),(165,1013423727826935862),(166,846826250805469822252441559131),(168,1540294300586926102),(169,4243233072146943696927),(170,421969577030705656456758333513648002187274),(171,16711950540),(172,1288047087694594070),(173,1288047087694594062),(174,1288047087694561294),(175,1288046537603203086),(183,78617229123606),(184,1013427576117665815),(185,117659959230487),(191,69823399137573463825432678),(193,1013430876330262681),(194,123709756219537),(196,856757880895007686586643243027),(197,72544183262030423676157994),(202,91819019944070),(203,98967590625448),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,263428181048173232907537324904113444965298153034203142),(209,99515601338502),(211,15101165721),(213,16711868620),(214,1085491220020125856),(219,127006881923177),(220,1324114368224616454),(221,113648177664726846157553694),(222,127008761045161),(223,114856808354507317928738876),(224,128657894269024),(225,65894058065325254806978592),(227,109412029935226482185691215),(228,69823804979456633566838958),(230,1035927981128999046),(232,981902925864427635),(234,846849518568709254457546358856),(235,1925234),(236,8634112156672665083962),(237,6510313504),(240,13909362977973501091862),(244,963853891261620254),(245,1342130966025822218),(247,29319845682366284872990737),(248,136904298864847),(250,111230030895656834744254561),(251,70730646913613845308473515),(256,96217804775454),(257,67),(259,123157450194977),(260,241),(261,544755278406032920444406988938),(264,15705333875),(268,413),(270,1974441),(275,8634112154473641828406),(278,1040449725315334286),(279,123707272880182),(281,2028404386284037923462673126735878),(282,98968060395688),(283,123709756457014),(284,145),(287,12081029255),(288,282270278373146871828672757766),(289,74962293209726507833549008),(290,819754100241612915),(293,118211661652110),(294,132506722214088),(295,4169446096402129739835),(297,193520556703776),(298,1753174),(301,136901748498592),(303,123709286916241),(304,1819518574713471015),(306,1013431426891784399),(308,8855274878243026100282),(309,517946396431958042),(311,131957099700254),(312,12765583798204147130397),(313,123323420558933361697505312),(314,193520556802080),(316,136904298848413),(317,539804123670973299462550839318),(320,1304750141783338864900972575304476807391338523),(323,136904298438801),(324,9150269686871960772624),(325,126457998794886),(327,7896026202249666093086),(329,206716307046456),(330,14832722120),(333,842269347921682575),(337,12081029262),(338,136904298963101),(339,123705595469969),(340,1657456619971805214),(341,8043591158639566749851),(342,4868357715826667284900997350473759),(343,1794162),(344,1080983764853334048),(345,1693419988130259017),(346,1080922741420982302),(347,1693419988130267192),(348,10551947481160811274251),(351,1058469621920293062),(352,123709890977992),(353,132506251927705),(355,2176940998273362272278),(359,85772108693537),(361,123709890945181),(371,343),(372,63228026216470),(380,8633913992243559088167),(381,123155504037921),(386,80273610948623),(387,1116924047360507929),(388,8523328116590299766815),(390,544998783340470301),(391,810744151738220686),(392,1085491219952566425),(393,11437526309087280939033),(395,98967590600871),(398,121509995208846),(401,118211661160562),(402,123709823770777),(403,12027664488512367419398),(405,53332488618016),(406,7261870236196289693586831184224263),(410,1040455772629491847),(411,1040455773166362759),(412,8523413693231168536710),(413,8486470663288824971407),(414,13577884625315765780510),(419,123709085573273),(421,3506289),(422,1085496166949920910),(423,123709823721632),(424,1585320401323032608),(426,1121528813467689120),(428,517963990765592607),(430,544998784078929949),(432,72543444901316834076581919),(433,136904298954897),(434,262473514573395310948597170186),(435,14020070494803673833564),(437,123707273224246),(438,8855419053355559501905),(439,119857236893723),(440,1121528813467697312),(442,70730425516595134570651674),(443,123709488226461),(444,837755298705039387),(445,9187564039927443488925),(446,1819512526527094794),(447,9150666051479267508390),(449,1040451923734741107),(453,117269494288334069109948482),(454,72543814313632103021019278),(455,455612715245090992391564951686),(457,7600878292668978028559),(458,1693419987928932408),(460,3357573164031870754841),(462,3579060206900091207695),(463,124806315090073),(464,10551947467966604615705),(465,12322906976431257542726),(466,8264970103571321430112),(467,1612415116274950179),(468,74962293200719307437859016),(469,9150512881256066441231),(470,202317723664464),(472,2028481148238765635681188743208983),(473,981886983817388059),(482,8523413693231168536715),(483,8855477611153751400601),(486,1080977166776803358),(487,16107044918),(493,12550758539),(496,1711431637256331309),(498,62129588412495),(502,8633778867209890963487),(506,17594266599438),(510,30790016974870),(511,113813212414094),(518,544983387359035417),(521,12470404365078758055954),(525,47833453879327),(526,123157047607329),(528,432),(530,420),(531,416),(533,424),(538,104580127140965141401460814),(539,8043618185727237677083),(542,136355080093864),(544,123709487849496),(545,109416642166175515877695518),(549,7600900817820719300686),(550,188022327394326),(551,1540278906820018198),(553,1013393482733314071),(557,1040455773166624934),(564,17594266632214),(565,1085491219147604110),(566,1035945575999725770),(573,856725237389638849465598566430),(574,8670807484233362432027),(575,93698613726890970654892070),(577,50583642456090),(578,114860719424482289627127837),(580,1666451723256750181),(581,916150590515426508145647042576),(582,1558296054712582170),(583,1558295504352788506),(584,1053962164874338334),(590,486438792501616669),(594,517970588104056911),(595,481935193277063182),(598,123314123386407213708361757),(599,391843406298734618),(600,517972787932479526),(607,968382784086392978),(609,648584874647511056),(614,12987016787981838319633),(615,102266325909520),(616,12987052816778052313120),(618,481935193209544730),(619,67707889642668918692904982),(620,32989308665882),(621,1859771),(622,517973337956999210),(625,1540294300586926150),(626,8121114680),(628,75264487744095128089059443),(629,436899197002973213),(630,1103481976277581939),(632,355801964828901393),(633,1008892088638775326),(637,194620672491619),(638,25233924197),(639,436899196801646618),(641,355801964828868625),(642,10551929453568162258970),(644,235851083300886),(645,13892722831),(646,1035941726299537547),(647,9150666051479267565703),(650,517946946456313882),(653,12987489725869653237792),(657,916150591327488634579128811570),(658,103367400792108542871592982),(659,8121024568),(660,1711427238203187229),(664,517964540790104090),(672,13651113095330943262802),(676,13282196222757367775272),(677,56630687948822),(679,203417369329699),(680,119860928594035),(681,1121523315976560841),(682,409845160357371918),(683,486447589735653418),(684,1080992019110232232),(685,14026547232),(686,856725237389638826925274415130),(688,13577925168710212788332),(689,17044175241230),(693,5839044630),(702,409860003831472142),(706,70730646877534465519370282),(707,571994192503022884788084400151),(708,70730646787462470421659686),(710,1085496168627806416),(711,1080987070167130256),(712,1013398430535639063),(713,6510215200),(714,113812741693455),(715,8855446074959296151584),(716,517946396499173398),(717,10551893411576601034759),(737,8043428996612623147089),(739,8855369509365907325070),(741,1040449725315375251),(769,104580717400684026562592794),(778,62128917176352),(779,14351864145614343323654),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(787,3449143),(789,3514655),(790,3547451),(799,1080987069696835665),(800,206716307136568),(808,13892706439),(810,3187015),(815,3350823),(816,111829918476942290041921591),(821,109412029908202684592807978),(824,3547447),(825,62129588264977),(828,3416379),(831,436881602803654685),(833,80273610948638),(835,8523382168583599734931),(837,1035908187906162790),(839,1080944184179867760),(841,810742502202245148),(850,3514703),(851,1540278906014588953),(853,12987016787981905428497),(857,62129588420650),(861,3514711),(864,34759975013172765759053838),(865,10551929453568162258958),(866,11437499272096421175334),(867,3514715),(869,1053922586415644778),(880,63779258589276),(881,3449191),(883,103371644061172647355605014),(887,86446239720617418101612566),(888,3416427),(890,3481963),(891,193520556793888),(896,123159933321309),(898,12987016787981905813536),(902,3449203),(911,6510305312),(915,1013423729370775712),(936,10551893412126692392977),(950,810742502202212376),(956,14362001441),(986,123615100291544634567647238),(1004,819735405792378934),(1007,10551803340134145040398),(1010,981864992377716826),(1017,837768498482839610),(1019,63779258589244),(1023,12765628834200219279389),(1027,123709823770769),(1029,1666398390298886226),(1033,169),(1034,8634058125023820988487),(1035,16107044880),(1037,70730204160208885702017159),(1071,12765664862997775466522),(1080,6774919088359793276237139554197518),(1084,11409866894),(1105,13892706443),(1125,1540278906819895327),(1126,113813011112078),(1127,1035927981263011974),(1128,3383583),(1130,6641602578039987363855),(1134,8264979067335235330075),(1137,10551974489564368805902),(1138,8486484160886587252763),(1145,7018293144695921571928420030791706),(1148,8043483027159472398353),(1149,1080943081916342302),(1151,3481959),(1152,173),(1154,995409880751382726),(1156,114363101986891),(1159,12765583798203610259485),(1160,1040445325121503367),(1161,3547423),(1162,12175256457150223441930),(1163,113810863341703),(1165,53331682918429),(1166,10551947470165694996494),(1169,13872496542762679066649),(1173,19949416044135956002979846),(1174,3514721),(1183,1040449725382910154),(1191,932356186829086859),(1196,3416445),(1198,14315123807345938333762),(1202,3416411),(1207,102810176348190),(1218,88517128732688),(1227,1053905541636317214),(1230,98967590600734),(1231,837768498281513018),(1232,8265123215508995563547),(1233,1035930179346415643),(1240,8634058125027579117706),(1241,56826413423925238221193362),(1242,842269349062525062),(1246,8301958174457740894356),(1247,136347294523422),(1248,3416435),(1249,127008760971335),(1253,1630414672786972770),(1257,8633913992245169733770),(1258,80273879416966),(1262,10551947470165694996502),(1263,1058466322848465038),(1271,11744968734),(1280,8486322025257252274310),(1281,1711429987989159996),(1285,202317723689040),(1286,1040449725315760270),(1299,136353804820632),(1309,123709823754385),(1315,2028466290842674116885172300431366),(1317,1630365194696540234),(1321,896312544523829383),(1327,1040449725517127830),(1329,96218677321870),(1355,23879015370781403396653070),(1357,123707676074137),(1374,12765561280205473407007),(1376,12147990681),(1384,8634058125577939419334),(1388,85771571437601),(1398,202317723697256),(1399,193138594659002634868287946758),(1401,539769060099315557196938428422),(1419,103915124400158),(1422,10551929440373620023313),(1424,136901614207006),(1425,15771516958),(1426,1000289707918863523600560095266),(1429,136904298692761),(1437,13208386729564038815782),(1439,4746653365566915461945481910894726),(1443,725141667850084382),(1444,936862535235526801),(1451,126455918223462),(1476,1116992770998689846),(1492,7651278878),(1493,11437499272096421175318),(1497,1053941280395296874),(1499,927840490828922958),(1505,1008905284121591904),(1506,85768014356507),(1515,11437373169657520111647),(1523,15052993577442286829634),(1524,1117024664487215270),(1525,123617129618052973334986786),(1534,1396207697397170198),(1538,8486515704233438339277),(1552,12765664862997775114269),(1556,83568722632727),(1561,8855419025868774957083),(1564,8043744286519219970071),(1571,1080992567254687822),(1572,1080962878159519856),(1575,6862891410292029530143),(1580,123155772473377),(1582,981883686357368922),(1584,9150566947541339070491),(1585,810742502202146832),(1598,9150666051479267893455),(1602,74961702814824861019668632),(1610,6936745975222539288715),(1613,5030631860934444735308793803636880),(1629,981868291314892833),(1638,1657391190910001255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456429 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6428e85331169 0xa4c35381b10a6e 0x21f446182a10626 0x1aec3b080db050e) (w 0x2d40b487190ce2 0x21241cc82190842 0x1f34012888d026a 0x1ae230887c807b)) (q (w 0x51401d80651091 0x13d4435839100f6 0x1d840d384c50306 0x30401280970016) (w 0xf43c3806b01ba 0xf43c382a70f9a 0xe601c81828077 0xee0c0803b079d))) (q (q (w 0xd8201cc17b0071 0x1f34012888d08c2 0xf601d80051062 0x13d41ee850310d5) (w 0x114c0b4810105a6 0x1e1c3b080051062 0x230a032c7cd007a 0x144188067054a)) (q (w 0x21f4205803d0f0e 0x94446803b00ca 0x424062820a80cf 0x13d458e83dd01ea) (w 0x1ec35e886b1226 0x21f403386c102a2 0x3c3b0816900ca 0x1e1c01d8025111a)))) (q (q (q (w 0x20c43e6803d08a6 0x114c1744065800a 0xf400288310f9a 0xee012888d0076) (w 0x19401d80db10f9 0x30cc234403b8302 0x963e680250076 0x1eac0128165102d)) (q (w 0x1aa012c7cd0076 0x1f34012845301ba 0xc643934025879e 0x234436686f68077) (w 0x196101861c807b 0x1882003c203000d 0x80c31140678406 0x296101895c80d7))) (q (q (w 0x186a055c2030c2d 0x80c3da40b18406 0x30e101892a8167 0x8ca062c20317cd) (w 0x80c25640cf8406 0x3c6101811e81c3 0x47208fc2030481 0x80c0d0411d8406)) (q (w 0x5161018aee8247 0x29a0a3c20304e5 0x80c1c540a78406 0x5ae4da801882cf) (w 0x13ca02cc00f00b1 0x5b40f7402b8056 0x5c6002817082eb 0x9ea0bbc37b06e1))))) (q (q (q (q (w 0x154452f4179858a 0x2402e8a0082f7 0x140438373141a 0xdcc10f838c80bb) (w 0xa2c24b41a1810e 0x253c00482210342 0x21c1b9805d141a 0x3d420c84968343)) (q (w 0x21c1db88cd0582 0x17602e81a106e6 0x86423486fb0551 0xc942c981c08343) (w 0xb3a0d0c1a102e6 0x6840b082070306 0x124c110821f0546 0x1408481270bda))) (q (q (w 0xdcc04383b7077a 0x35c24b412780ba 0xedc007858f071a 0x49c02e8373010e) (w 0x100c038400f843e 0xb04192849702e6 0x253c18c88cd001e 0x2e40438373024e)) (q (w 0x3e110800500ba 0x17625e84bb0125 0x292007c00f0031 0x7cc00c40878156) (w 0x2d42d28508814b 0xa84069805107fa 0x35e1ce83f481a7 0x49e43782a10eed)))) (q (q (q (w 0x2b0410a821b18c5 0x138417d816d0343 0xbec00c82010032 0xbd463141a589c2) (w 0x69456c41a985ee 0x6be15084e4834b 0x620dacc4f0f71 0xff20e5c4e1083a)) (q (w 0x4e611d85150272 0x2132045c08b0ef9 0x98c11a41dd835e 0x8ac49f843c83bf) (w 0x117422f824d052a 0x6a20d6c3e9035a 0xb4c02941a98436 0x9b44de810083df))) (q (q (w 0x6a4180821b18c6 0x22c0b0821502d2 0x7ce10f82cf0396 0x267413689bd03dd) (w 0x7be10a83010436 0x7bc0fcc21b162d 0x58410f82cf03e6 0x80e0eb81c083e7)) (q (w 0x80c2cc82970749 0x70406685ef107e 0x5840f9802b0f86 0x72c0458005020a) (w 0x40409b8a3a8057 0xac00c410188ba 0x2fe05f87aa8057 0x620e5c4610055)))))) (q (q (q (q (q (w 0x2b0401541f38382 0x80e0e5823918b2 0x8ae0b0821b071d 0xac07180590029) (w 0x1660e5823918b2 0x16411c822b0055 0x119401f82bd0032 0x2f0a01fc2390056)) (q (w 0xfc08382bd1202 0x80c015816100b2 0xfe11c81a50396 0x80c02cc23f0031) (w 0x4400a403f807e 0x80c4808015801a 0xac62c803f0182 0xae40981cb0472))) (q (q (w 0x145201fc1bb0f99 0x92c22a40c186de 0x1d7c0b687ca81c7 0x19c1be41078472) (w 0x6ee14f82b6834b 0xa120e5c07f0165 0xfd4338807305f2 0x6bc15742038842)) (q (w 0xf6410f875e835f 0x88445d81070b26 0x45423441078032 0x7c01084b0822b) (w 0x12402580e88457 0x8ce06e82848097 0x6211ac23b0509 0x143c00c41ed83da)))) (q (q (q (w 0x91e39186408483 0x840218381013d 0xfd40ed86bb0682 0x220c05a856b08d2) (w 0xba43f1888509ae 0x75432a8166813f 0x164c35d84e30682 0x21820eac0b503b6)) (q (w 0x2262125c2e90dce 0x19c32e4107820e 0x94600f824d8372 0x9ce10181b10789) (w 0x158a13bc8dd1105 0x1964058807d022e 0x2eac142829f0372 0x6e621086710476))) (q (q (w 0x8d213dc7510e9d 0x102c02a423581ba 0x1efc4cb87c10f96 0x20bc0a9882480ab) (w 0x209461087948517 0xdac3ca428d86d6 0xd640ea88268523 0x2e421389c10912)) (q (w 0xa4e18b833883ab 0x23ca00ac0130029 0x13f445742958a0a 0xcac1cd848c8533) (w 0x21041d8881c854b 0x56c24f82a48553 0x20fa152c0b50c56 0x1bdc13b42a98552))))) (q (q (q (q (w 0x1d3c06d8254857b 0xbde0ca845a85a7 0xa9217cc90515a1 0xa9608d80b50d8e) (w 0x164a15fc331057d 0x74c01142fb8792 0x197c5f582b70d8a 0x8ec2de83e1028e)) (q (w 0x74e06c815c8047 0x72e1fa81cb08d1 0x72c06c80d500d5 0xc0e1ba8882856f) (w 0x62185c07d02b5 0x15fc2b343159692 0x114c5d5431b83ca 0xc862308254863f))) (q (q (w 0x11aa044c0890031 0xca61f4834d0752 0x11141dc807302bd 0x88c00c415f8632) (w 0x9a613488388447 0x125a0e9c07f03a5 0x73c128432f8932 0x1acc3f84251831a)) (q (w 0x2a20c9c18f0326 0x118404a831f0732 0x2521a0c4250c4e 0x776230834103ba) (w 0x20f21a0c21f02f1 0x641a0834585d2 0x8bc0ee825501ba 0x36c0bc41dd800a)))) (q (q (q (w 0x6c3778019099e 0x118404a81c308a6 0x70e00280b50c56 0x6410f81790e9d) (w 0x11a431580910ea2 0x70c12a80dd016a 0x20bc26a87948387 0x2094410843706d6)) (q (w 0x7741a0c1d70386 0x63412641dd800a 0x87c14441cf839e 0x114c18f801b0032) (w 0x2d43158461012a 0xc7a00dc4250c4e 0x189c00d8461024e 0x1ec267401b884a))) (q (q (w 0x20e404ac3f50032 0x6e00d846108a6 0x10c08982510469 0x10941fa84690c4e) (w 0x93606e823b07fa 0x1d3c0c280d30ee5 0x213406e83f500f6 0x6c12a824d1072)) (q (w 0x1411781dd0a32 0x8ba00dc1dd055e 0x1e6a0e1c1c3000a 0xd020eec8690222) (w 0xabc0e1c0050386 0x6e22f801a849b 0x189c11d82730469 0x84412a80dd084a))))))) (q (q (q (q (q (q (w 0x9ce3a884ce84a3 0x642f682511072 0x18ac00d825501ba 0x8bc12681c3016a) (w 0xdb200dc005049a 0x1d520e1c2530dee 0x1d3a126c9dd043e 0x20e40ba82518472)) (q (w 0x6c41f883d093e 0x334233877282eb 0x93400c417582ea 0x2d43158179011e) (w 0x13c38f877c811f 0x23c066825388ce 0x23e00d800502ea 0x11a413b80d70121))) (q (q (w 0x6c047825501ba 0x72c3668146811f 0x18c44287e30432 0x6c031888310c2) (w 0x11a436682bc81af 0x6c06b883d0432 0xadc059830a81af 0xa943f18885028e)) (q (w 0x2d431582190d9a 0x3640eb81f302eb 0xa2638f88628397 0x35c00d81cb10c2) (w 0x20f415488388397 0x1406b81cb0fb6 0xa9440e40d78036 0x72e41388251042)))) (q (q (q (w 0x35e00d800501ae 0x942129c00504a5 0x7c0dc42a58ea2 0x318404881130fc6) (w 0xfd42348063050a 0xade11d84250c4e 0x7ac0ba855f0381 0x198c28a81fd0032)) (q (w 0x3642be804500ca 0x46c135818f01aa 0x5d443042898512 0xadc06c82891106) (w 0x23c06b801b0a32 0x2ac0b381da81af 0x74c15c82a9022a 0x20fc41e883909a2))) (q (q (w 0x35c42087db109a 0x2d4366862b011e 0x23e00d80050432 0x6c04780050395) (w 0x6c2f681f2811f 0x1d6401140d7811e 0x198c10f81eb0756 0x63c0fe804500ca)) (q (w 0x354135851502b6 0x1ca438c86cd01b2 0x189c05a862b0432 0x1fd2011c019084a) (w 0x2cc06241678442 0x76c14c83c302ce 0x6401186150b26 0x1c6417d80d90a32))))) (q (q (q (q (w 0x88413440238432 0x1ac03e815b0246 0x13443ed8841028e 0x1b3431586a50032) (w 0x36406a8219016a 0x8e06b8023109a 0xa140c681b90159 0x1ec03f81130032)) (q (w 0x10941fa84690c4e 0x8c04a85190476 0x164c10f863e8047 0x6c00c88630442) (w 0xabc04740238046 0x119c3be40238046 0x2560d0874280ff 0x19fc3b340ad843e))) (q (q (w 0x8ec00c80ad08ce 0xbec128825505f6 0x374066825500fe 0xa1200dc0230036) (w 0x8ec5d58113039e 0x1f400c84cf015b 0x6c1fa84690ea2 0x2d4315851903a6)) (q (w 0x1dda00dc4250c4e 0x374066825508ce 0x35e00f80ac80fb 0xfd423482850086) (w 0x6c41c823b00fa 0x8c28c84250c4e 0x5a00dc08f055e 0x23c157801b000a)))) (q (q (q (w 0x13dc11083c68037 0x8ec2be85af009e 0x1cc52f8403000a 0x109438680c7045a) (w 0x126c1ea80868047 0x8c41e874f0232 0x153c06c80d5010a 0x297c20184250e1a)) (q (w 0x9dc2c981db0702 0x18ac0ad80bb06ee 0x31c1168073016a 0x8e00d80dd04aa) (w 0x8c0e484f71015 0x1c3414c815b18c2 0x2d421287190c56 0x10cc20180050432))) (q (q (w 0x954116807314be 0x8e00d80c701ba 0xe0a03ec19b05ed 0x3c343807d005a) (w 0x954198822d0046 0x8e00d80c701ba 0x50c1dc855b04ed 0x2b43b9402d8662)) (q (w 0xe4226802101a6 0x109431380b50d76 0x1f663083b30086 0x95403e809f04a9) (w 0xfd42348073005a 0x1f6011801b0a32 0x50c1dc855b0381 0xcc41fa807313be)))))) (q (q (q (q (q (w 0xfd42ca8592810f 0x6c0438018811f 0x60c132831c810f 0x21341898773030e) (w 0x80c4e9823b0362 0x189c03985ed0382 0x954007842507ea 0x23e184808e8233)) (q (w 0x21c00d80050232 0x8e00c802300fa 0x1cc027891d0ee5 0x33412a822d08ce) (w 0x8d203ec0c701ba 0x9e40ea883d01ae 0x1cc021802d04aa 0x1f41fa84690dde))) (q (q (w 0x6c1cb8519000a 0x109431380b50c56 0x156c07c407d8046 0x95422f81ab00fe) (w 0x8c00d80dd019a 0x11640bf407f80fa 0xf5c2a440878a32 0x1ac3768a0b15da)) (q (w 0x11fc2bb829d00ee 0x212442387730e9e 0x64411d823d0362 0x6410189d30442) (w 0x14641608807064a 0x189c10c86fb0baa 0x954021800f084a 0x17b41088553010e)))) (q (q (q (w 0xfd4039807d08d2 0x8e00d802300fe 0x17b4011808f03e5 0x1400d807f00fa) (w 0xb02011c005002e 0x1c7c412407d88e2 0x444417407f800a 0x209c0a581d70f2a)) (q (w 0x18b4157882500fe 0x2d421087290d8e 0x2074011801b0432 0x8c1574087800a) (w 0x1fe03f882681af 0x37400d8005011d 0x149a08cc08701f3 0xa8418481b1036e))) (q (q (w 0xecc01c877b0626 0x220c21284690c4e 0x6c03188910232 0x95406e800501ae) (w 0x3e412a4119810e 0x7c08f40f9810e 0x1034028831304ba 0x10c1bc80390ee6)) (q (w 0x10941fa84690c4e 0x213441e80f9107e 0x6c12a80dd0232 0x10e06b80870046) (w 0x16c2be80890fc9 0x297c49f80730646 0x164c06383bd045a 0x21c0118005011e))))) (q (q (q (q (w 0x6c021805b81ae 0x11842be88828113 0x334116808b00e6 0x1cc016408b818e) (w 0x22404583f508d2 0x6c06b8043010e 0x35c38f883c805b 0x1cc05d4089805a)) (q (w 0x22441f814306ee 0x10c01680b50c56 0x9da016c01b01ae 0x11a41d98279011e) (w 0x6c002825501ba 0x10e06b802d010e 0x117c0f9801b00b6 0x8c016804303ae))) (q (q (w 0x1dcc01e88e28047 0x1cc011883d107e 0x6ac22f846707fe 0xb406b80430662) (w 0xc4200dc01b010e 0x7844914023830e 0x22443bd85bd0542 0x604072402d809e)) (q (w 0x91a01ec3e90586 0x1dec1508bab0ce2 0x8ec163879f0072 0x10e448888301ba) (w 0x77202dc46108a5 0x21e4ac89650cf2 0x14108822101a1 0xb040f884f48113)))) (q (q (q (w 0x85410380148117 0x6c00ac21b043e 0xfac18e408f8032 0x2fa042c085100e) (w 0x32ec3aa803902ca 0x34613c83b28177 0x35e1b1846f0581 0x8d405680270ad5)) (q (w 0x109409c8627022e 0xac3bc80dd02c2 0xfea013c005020a 0x9a072c4f5069e) (w 0x1fca013c01b0a32 0x1dcc3cb821b1582 0x133c07cc16902ca 0x6c00c80270233))) (q (q (w 0x48e00a8018804f 0x17e08d805f04ed 0x8945608229133d 0x6d4065816d0e9e) (w 0x1cc1a3831c8197 0xe41d98563064a 0xac3bc810501ba 0x23c01382af000a)) (q (w 0x1e402b41438036 0x26c41dd82f509de 0x232c18482a302be 0x8542b180730836) (w 0x50c65d82cf0236 0x37405a862b0d76 0x140158779020a 0x23c0428027055e)))))))) (q (q (q (q (q (q (q (w 0x15e00d81610032 0xbd40d481690ed9 0x8fc1494079842a 0x86c10a8ac1073e) (w 0xa6401080ce8287 0x6c4141829f0836 0x78c0f381e50426 0xeac16f82d109b2)) (q (w 0x87c2398a9b07da 0x158c0398215061e 0x37410d81430766 0x86438c8027055e) (w 0x108431684250c4e 0x6c082802b0ef2 0x3252010c08f000a 0xc3c4e9821304da))) (q (q (w 0x158c5eb80730362 0x32ec180811b052e 0x85410d821f00f2 0x9c15780dd02c2) (w 0xac3bc84250c4e 0x23e002801b020a 0x84047821f059d 0x75c00d801900ae)) (q (w 0x46400c4021804e 0xcba00dc0210036 0xd5c2d78a030806 0x26c52582cb0592) (w 0xabc084882d044e 0x8643948831020e 0x109c37884250e1a 0x2802010c0050036)))) (q (q (q (w 0xe4a013c3bb14a6 0xd5c0138057843e 0x89c04d8a4b03c6 0x20c44168019020e) (w 0x6c21386f1000a 0x840ad82af00e6 0x1403f80b50c56 0x23e5608b568043)) (q (w 0x33e00d89a30f06 0x16bc2d5842d0825 0x1ac406784f90233 0x37406c80cd0166) (w 0x44c08d84250e1a 0x1372067c1930476 0x16ac130857b03ca 0x7c03380ad09f2))) (q (q (w 0x33c1fa8bab050a 0x109438686270326 0x2b611d8113022e 0x104c357832d000d) (w 0x16ac0aa85bb085a 0x148c27c831b0b5e 0x8ec05688b50fea 0x109438686e30c4e)) (q (w 0x46c00d84270de2 0x41c1578113022e 0x15a2056c0210032 0xcac38282c9122a) (w 0x1b3434f80c5037e 0x109c37882190e52 0x932067c577110a 0x2cc06c83f500ee))))) (q (q (q (q (w 0x1f8c2bb80f3019e 0x45c05688e5027e 0x640e081070236 0x2d431582190df6) (w 0x22e2056c01b0042 0x15140dd40b388ce 0xb8430f80b30b7a 0x22d412a88a10f06)) (q (w 0x1c357811909f2 0x7f40c781e70156 0xabc28a823b04d6 0x1c3410c87190902) (w 0x1c7c44440ab884a 0x1c1435580808167 0x1940358633018a 0x11c022856880cb))) (q (q (w 0x1c7c079888500ca 0x86437d86cd0aee 0x18ac0ad84270de2 0x41c0c98047816a) (w 0x11a406c80d50382 0x33405580b30562 0x141423480d501b2 0x640e08107015a)) (q (w 0x6c01080b50c56 0x20606e81388043 0x5600c80150041 0x5400d85ed11c9) (w 0x2ae2f680148043 0xeb2056c0cd04a5 0x7c1ec80650a76 0x2b41fa8285049a)))) (q (q (q (w 0x18ac10c86fb0d9a 0x8ec2128627016a 0x2b0410d8c5c803f 0x1f8c002801f005a) (w 0x44c08b8215110a 0x2ac1d9813f0042 0x30e404f401f8236 0x46c055801f04aa)) (q (w 0x54002847d000a 0x9da00fc01503ae 0x7e00a801f0bda 0x63c02281fd0349) (w 0x7428a826b01aa 0x2d4315815b00fe 0x54002855f08d2 0x540eb80ab003e))) (q (q (w 0x87c02f401d8032 0x1de40b080190102 0x7401580ab020a 0x88400a81d7000a) (w 0xd0c19340158032 0x211c42285891676 0x67406180e8803b 0x16bc08c8281090e)) (q (w 0xe5c00e827d0b56 0x2c435786950b2e 0x37406c80d5000e 0x207442287db1082) (w 0x12c212870d0dc6 0x20fa003c84703b2 0x38200ec015015e 0x162459d86ab0686)))))) (q (q (q (q (q (w 0x6c40a2806b01e2 0x3c10189d3047a 0x1b343ed88410902 0x12c21286e30432) (w 0xfd4115807303b2 0x7e1cb8845108e 0x20f408a84cd0289 0x8ac00e8397003e)) (q (w 0x764025800707ea 0x20fc40e88450fb6 0x1410c86cd108e 0x1e00a88490036) (w 0x5441e871f107d 0x133a003c007055e 0x54003883909e2 0x162418c80e2803b))) (q (q (w 0x13740338b24803f 0xa8c0f1804104ae 0x6c40d9821313a6 0x1f6c420801d003e) (w 0x31c4248847108a 0x95423480d501b2 0x56c039881d0a0a 0x5405a862b000e)) (q (w 0x11a00ec01b000a 0x36406a801d055e 0x21143ed800708d2 0x14423883f103a) (w 0x6400a88490036 0x82400a883f0196 0x20fc26684ce800f 0x1c2f6883d0d9a)))) (q (q (q (w 0x6400a88490432 0x88400a883f0196 0xc8422940078032 0x76003801581ba) (w 0x1dca00fc005103a 0xe4010c84d027a 0x7c2f686ef04f2 0x18ac40e8845000e)) (q (w 0xb600d8005016a 0xb441c801f0549 0xb642480b50c56 0x14003801d045d) (w 0x1c1bb83b28083 0x11e2f6804108d2 0x1c27080630085 0x10c06884688087))) (q (q (w 0xb4003804704aa 0x11a2021c0410bda 0x17b40208043086e 0x4f43bd4043800a) (w 0x18c09f88e518c2 0x10c0eb404788d2 0x10602081d68087 0x6043cd87510e89)) (q (w 0x78c16682df0602 0x87c14b81b10426 0x18ac11d8bab050a 0x18b42128627016a) (w 0x1cc234810d0842 0x64117804b87ea 0x17e1578007000a 0x24406d854b04a9))))) (q (q (q (q (w 0x11a40bc83b311ca 0x10402f80070036 0xe52016c02d0086 0x21ac433886f024e) (w 0xb6104802c8083 0x10e01583450ef1 0x34400c80850175 0x1de406e80430236)) (q (w 0xb400281050056 0x17b40218139000e 0xac3bc80dd02c2 0x10e002802d020a) (w 0x374422854b1071 0x1401581050ef2 0x149441c405f8036 0x242031c845107a))) (q (q (w 0x87c0a7811b10e2 0x17b403180190102 0x10c05a86a50d76 0x1de406e801b02c2) (w 0x1401681050056 0x21400c402d8412 0x1d5401c88f88087 0x86c03c40639976)) (q (w 0xb601681d680cb 0x291a035c0f90e9d 0x2af403d84050eb2 0x12642b1859b0906) (w 0x46c0c483a7067e 0x32ec0208c9b01ca 0x1de406e8161144e 0x1b1c35d862b0056)))) (q (q (q (w 0x1b8c10c8719016a 0x4241054041884a 0x741ee843b08d2 0x13d407a800f010a) (w 0x1e60038181097a 0x743a8854b05a5 0x2d431580791072 0x207400d8845000e)) (q (w 0x15ec4e5407f800a 0x3fc18c819f0776 0x19c08f81d90b12 0x96410f874f00ee) (w 0x1cc4e981b10506 0x11a41fa809d0216 0x19c4007801d0406 0x1bc421286e30842))) (q (q (w 0x21143ed8841084e 0x211c002881d0036 0x741394067805a 0x1fc3cb80671072) (w 0x2d4315881d1092 0x12c1574067800a 0xdac03c804b803a 0x1de0338005000e)) (q (w 0x74101823b055d 0x1411b800f005a 0x1a007c067000e 0x12e00780670096) (w 0x12c3ca80570fbd 0x18ac0338077001e 0x14a007c005016a 0x3d410a843b00ca))))))) (q (q (q (q (q (q (w 0x1740d384f5059e 0xac0b08085180a 0xabc08480808097 0x87c0728387092e) (w 0x1aec27a88cb0806 0x87c0494053816a 0x17c02984bb097a 0xac3bc81050096)) (q (w 0x14003800f02c2 0x1632007c0190036 0xd5427a8c8506a6 0x12e1f48023035a) (w 0x2122007c209001d 0xc52010c8450042 0x24500405387d6 0x6400289b100c2))) (q (q (w 0x18c08d856300e6 0xc64010804700a6 0xddc22982550836 0x141b582790072) (w 0xb400d800f000e 0x7600e84688013 0x20bc41281110f29 0x18b4394801f003a)) (q (w 0x108410c84690d8e 0xecc002802d016a 0x1dea00fc009001e 0x123409d81a702c6) (w 0xc641da83570712 0xfac40384990836 0x3c1d9856300e6 0x1b1c3bc810501ba)))) (q (q (q (w 0x1c002802b016a 0xd5c0fb802680a7 0x126400c848d042a 0x14c03182cf064a) (w 0x158c05a80730d8e 0xac3bc810501ba 0x1400483b3003e 0xb400d800f000e)) (q (w 0x5cc02380208013 0x3c06d82a7050e 0x6c003800506d6 0x1400a836a803f) (w 0x9ec0484015800e 0x7c00a815902f2 0x2d43158009001e 0x7e0358018802b))) (q (q (w 0x31245db88d50065 0x86c04a808f1582 0x2010c0f7042a 0x11bc10d82a30ab2) (w 0x46c2b1808100e6 0x640108cbb0082 0x1de406e8239003e 0xdac0c080150056)) (q (w 0x6c0078007000a 0xecc00e40018012 0x2082003c00f0002 0x8e40038825055a) (w 0x24007802d000a 0x21c43040078002 0x5403d80fc802b 0x158c11c83ed003e))))) (q (q (q (q (w 0x1de408280dd084e 0x41d980070056 0x3c002802d0012 0x5dc1bb803c8003) (w 0x82400040078302 0xc741d7846c8003 0xfa40d684f505f2 0xcac11088fa8013)) (q (w 0x125a007c0010032 0x3c24c85f71396 0x13e42d585af0806 0x1bc4212870d0f92) (w 0x1da2007c001084e 0xc34491878d0402 0xcf200ac7d1137e 0x3c00a808904de))) (q (q (w 0x86438c86fb0032 0x1ee411d81070f86 0x17b415781090002 0x2c8400a400f8472) (w 0x6416f8301042a 0xabc10c87190a2a 0x43dc87c3001e 0x6426689ee801f)) (q (w 0x1d1c3e080b5125a 0x400787c30002 0x13343e6400f8472 0x1eda00ac7c10e8e) (w 0x3e0008005001e 0x1f0c00dc3cd01dd 0x1b745f584e4803b 0xc2d582e309f6)))) (q (q (q (w 0x1c3411d85190b7a 0xf940834003884a 0x1342048364803f 0x9c413584ff07a6) (w 0x1e345e284eb121e 0x8605a86c70f8a 0x24b4010817d0029 0x157c1cb800f016a)) (q (w 0x1f043e687c30f72 0x14a2010c5ed0002 0x5f419e402d8966 0x1ca4137802d0f1a) (w 0x1ee43e182190df6 0x86010800f0002 0x6a016c5770059 0x8400087c30bda))) (q (q (w 0x1f0c3de87cd003e 0x75c00dc0210002 0x5f41578014803f 0x1ee43e6802d0f1a) (w 0x86449687290002 0x41c00d800f016a 0x82400f81f3003e 0x9542308768801f)) (q (w 0x26fc01f86610542 0x86438c87d10f72 0x75c00084250e1a 0x6e00085ed0f82) (w 0x26fc05e401f801e 0x43dc87c9132e 0x8615784250e1a 0x1da2016c07d0649)))))) (q (q (q (q (q (w 0x4443c68039027a 0x1f243e887cb0f82 0x1b1c00087b90f9a 0x1ca4210862d016a) (w 0xa3a010c0210432 0x1d1c09b810108e2 0xef45a383cb09ea 0x1f2c3de8539056a)) (q (w 0x143e687c90fa2 0x8600080210067 0x75a00fc00f003e 0xb942f6803d8182) (w 0x7e4180403f8f1a 0x1e3400c82151642 0x17b43e084850083 0xd2c36387b903ae))) (q (q (w 0x86439484210c5a 0xf2023c0010f9a 0xfa01ec78d05ca 0x43dc80470302) (w 0x12641a7808a807f 0x1e3408885290f82 0x19cc3a3404784f2 0x15e3de87cd00a7)) (q (w 0xd8c06b849908f5 0x1f2c0238057050e 0x100c24b404784de 0x292c2d7810906ae) (w 0x1c344cb823b0a2a 0x1f2c21386f1084a 0x14a43e08499055e 0x6043c6811105ca)))) (q (q (q (w 0x1f243e5826f008e 0x1b1c00087b90f9a 0x1ca4210862d016a 0x22a01fc03f0432) (w 0xfc00f404788de 0x2200fc209001e 0xc3e040098096 0x1ee43d887c50bda)) (q (w 0x4591855f0fa2 0x1da2025c01f0007 0xb6000802d035e 0x9543b480d3055d) (w 0x19cc3a38101030a 0x1f443e6802d0f7a 0x7a2016c0010f96 0x4443c6803906ee))) (q (q (w 0x97c58b81ee80af 0x13d410d81e908ae 0x643c684990402 0x15c3de8111049e) (w 0x1f343dc802d0f82 0x2d436387cb0fa2 0x86439484210c5a 0x6c45f4402d8002)) (q (w 0x1ee415782110d8a 0x1da415084210ce2 0x43e8802d030e 0x17408887c080bb) (w 0x1ca401681810f1a 0x108410c86c70c5a 0x1ee402587cb016a 0x12e000801f001e))))) (q (q (q (q (w 0x6202fc19b00dd 0x83c00c4063838a 0x19e106801880cb 0x62035ca630031) (w 0x85c00c406f8536 0x1e619b801880ef 0x6203dc30f0031 0x6f400c407d9222)) (q (w 0xde01b801880ff 0x62014c0290031 0xcd400c40818b0e 0x660138018810b) (w 0x1982013c02b0ef1 0x48c0074087937e 0x3e00080050f6e 0x1bec5d582970ac1))) (q (q (w 0xabc21086710432 0x30a417287f70b76 0x11c05c878d030e 0x1f34137845f04f2) (w 0x1ee4007800500ba 0x11e2f680010f96 0x2244df80510fa1 0x11c0118769055e)) (q (w 0x8e00785ed0002 0x9e401e4047803e 0x1f0415f80b9010e 0x1c3400080050f72) (w 0x7c00781d7084a 0x1ca4294401f808e 0x9e43c682190952 0x11c3e0804b04de)))) (q (q (q (w 0x4007801f0f72 0x1b1c3168110807b 0x2d4210878d0e52 0x1f0401e80070432) (w 0x11c00087b90f96 0x1e32003c00f003e 0x1f04242808704f2 0x18b438685ed1752)) (q (w 0x108421287290d8e 0x43dc8219016a 0x157c0038027001e 0x2401f8020803f) (w 0x9e43e84009801e 0x1f0408880570f1a 0x1ee43e580090046 0x86439481610002))) (q (q (w 0x108431680b50d8e 0x1e003800f003e 0xc00782090035 0x1f0422f814c8007) (w 0x1aec00284730bda 0x3c0008b23016a 0x58401640038006 0x824001800f0096)) (q (w 0x6e06b80528013 0x1f04248849d0081 0x9bc3e687cb0036 0x261433987cc8037) (w 0x1ee43e587bd0036 0xc00384e10002 0xe1048009001e 0x1eda003c4a90105))))))))) (q (q (q (q (q (q (q (w 0x600280010006 0xe19883ff0355 0xee2004cb3f1361 0x1d7a007c10307c6) (w 0x92a00dc7cb0ea2 0x200fc0b50d76 0x17bc0004021858a 0xb611c8ad88047)) (q (w 0x201ec5f10001 0xbac000403f8492 0x11e17880008083 0x2025c0a50001) (w 0x4b4000405185b2 0x15e095800080a7 0x202ec1250001 0xbbc000408385b6))) (q (q (w 0x2260908000810f 0x2045c2dd0001 0x7b4000408f826a 0x24e1ed80008123) (w 0x204ac2ed0001 0xbcc000409d85aa 0x29616b8000813f 0x2055c0210251)) (q (w 0x8406140ad92de 0x2c625f8000815f 0x2037c06f0001 0x8457940b389b6) (w 0x2f6010811c8177 0x2060c44b0001 0x96c00040c38a1a 0xde01b8000818b)))) (q (q (q (w 0x2010c021014d 0x5ac00040298052 0x64d98000814f 0x16a2035c06b00f5) (w 0x1f2a03dc2271712 0x26c41640cb8a82 0x33e0be851a819b 0x3460f1804b0315)) (q (w 0x22d4446866b10d5 0x35601181f281a7 0x3641ec891b0175 0x56c1fa87550132) (w 0xd5c00c80730a16 0x26c52581e3009a 0x2234444888b09f2 0x1bd42108913104a))) (q (q (w 0x6638f80230856 0xef42b2850b1211 0x1f2c1378015132e 0x86436687c901de) (w 0x64011842b0dea 0x161200ac08f007a 0x1b340e14019988e 0x48c01e80150432)) (q (w 0x56002820901aa 0x13602e80890345 0xa0a04cc4a10a61 0x2a62c883a10152) (w 0x18ac0ae8555009d 0x26c3e5404f816a 0x26c44540bb8f92 0x16c11740d59112))))) (q (q (q (q (w 0xddc05f810f08d2 0x1cc361807a81af 0x18ac05c80090816 0x26212870d016a) (w 0x5401280d701a9 0x2ec06a800903c6 0x24c0f180a7004a 0x2601e80150046)) (q (w 0x24e05c81730899 0x16406bc0411535 0xc64199809300b3 0x1aec004865100c2) (w 0x5401e8023016a 0x2403283288013 0x1d72004c0150046 0x16c00d8751038e))) (q (q (w 0x10ac37a80b50c56 0x3661b582ac80c3 0x2400c823900c2 0x29c01280d50176) (w 0xf400a802303c6 0x386229879481b7 0x102c03d80dd02a1 0x2d435d80db0172)) (q (w 0x35405d84250e1a 0x8c0f180a7004a 0x96104803d002a 0x34a03dc0d51119) (w 0x364229801b00c2 0x2d4315823900b2 0x1ec00c842b0dea 0x186011803303c6)))) (q (q (q (w 0x2e40a984a51165 0x6403d803300c2 0x38200cc02303c6 0x2d4315815d009e) (w 0x1ef433587c0809f 0x62030c7c90f96 0xf400480250412 0x33343474009802a)) (q (w 0x233c037868b0d96 0x6606182190df6 0x1944012c81b122d 0x5ca00cc0c30032) (w 0x23419d801101ae 0x240440982390aa2 0x1cc0ae80c700de 0x4605a862b119e))) (q (q (w 0x2c405c81730495 0x21e4018803500b2 0x1640b940318016 0xc403981d102ba) (w 0xdc00c80330022 0x2d435d862b0012 0x82401e80150046 0x1f0413785568013)) (q (w 0xa4200cc7cb0f7a 0x56c3618c39021e 0x2d431580b907ea 0x1e543ff88208063) (w 0xd6412836b105e 0x20c2004c009011d 0x1f3201bc82f019a 0x20c00440a78176)))))) (q (q (q (q (q (w 0x30c01288ce8163 0x3ec25180a0804b 0x14e41b381410566 0x26fc3e687c1132e) (w 0x56c3e287c90f96 0x1c64394862b11fe 0xe5c10c80b50856 0x82401280730052)) (q (w 0x2c400481090046 0x16c05c40a1807a 0x5414a803508d2 0x1b1c31580090212) (w 0xf40508023016a 0x28401180150066 0x734161812e8177 0x21e41c9821d08a6))) (q (q (w 0x11a40ad80730446 0x2d43158109002a 0x90c1de84a6818f 0x7fc010804500aa) (w 0xe1420484110aea 0x180c4cb848f0aca 0x1ef43e0849100c2 0x31c3e287c90f96)) (q (w 0x10ac36386f50176 0xf40508023016a 0x2408480150162 0x141401a4009811e) (w 0x2e405a86c70c56 0x19440a844e8043 0x29c03d80dd0816 0x82405a86bb03c6)))) (q (q (q (w 0xe41748cba808b 0x3742b18133017e 0x8643948043004e 0x26fc05680ca8073) (w 0x9403980390f92 0x109438680450052 0x30c08280270412 0x540048023007a)) (q (w 0xf400f4039811e 0x54104803301ba 0xe40048105004e 0xb3a004c08f0046) (w 0x204c0cb403380b2 0x1ea201cc091018a 0x30cc08787a70136 0x29c01b859108d2))) (q (q (w 0xe40c0820900f6 0xe6004801503c6 0x194403780310d05 0xc6061802500e6) (w 0x2c00680950001 0x1f2402a87bc8017 0x204c018800b0022 0x322005c45f018a)) (q (w 0x94039804f00de 0x360058181030e 0xbf417f84e90115 0x61c027807310f2) (w 0x265c22140118302 0xc63e487bd0f82 0x1bd4005800d0022 0xf401c82090856))))) (q (q (q (q (w 0x23c00a80090046 0xdc22984688017 0x2945958209014e 0x2400a81e30096) (w 0x2e2006c00b0212 0x117c3e0878d00ea 0x9e4012807302b6 0x1b1c3158109002a)) (q (w 0x2c0068023016a 0x114a006c03d0012 0xd4234802108ce 0x3401880b50d8e) (w 0x42400a842b0dea 0x24005803d0046 0x15aa005c08f0412 0x55c0b9801f0076))) (q (q (w 0x54004803d08e6 0x2c015802702c2 0xd6c05b4009811e 0x1d4a005c53110be) (w 0x14004400d8916 0x8440338be88013 0x4604780090046 0xc5a00ac2390c7d)) (q (w 0x1fc1bf8041012a 0x24008808b0166 0x1c7c2e1888c8023 0x24a00fc59303b6) (w 0x2a6c007831905ce 0x228c11c801f03e6 0x27401e805f048a 0x84463e82410022)))) (q (q (q (w 0x4a007c0090046 0x8601f801f9202 0x3e0088813001e 0x18fc1a880cf0e01) (w 0x2a4183402583e6 0xc6220801704fe 0x5c407386730035 0xc405c8435001a)) (q (w 0xc040128181017e 0x8c412282630472 0x2d449686c70c56 0x109438684210ce2) (w 0x27401e800f0042 0x8441bf81b10022 0x3600488130046 0x584180890103bd))) (q (q (w 0x44409809d001a 0x2082006c209011e 0x43c26a400f8516 0x20bc41088250f2a) (w 0x12a429840118f6e 0x20c006401b8f82 0x1e5404c88268043 0x2e423480dd0102)) (q (w 0x1a0c25780b8804b 0x84403e8c7d0fb2 0xc6084808900ba 0x20bc412857706b9) (w 0x2fc00d84af1062 0xa463e80b90062 0x8400681090012 0xc601e80230422))))))) (q (q (q (q (q (q (w 0xe4c02d851b03e5 0xd605a892d0472 0x24044805d00bd 0x56c01a80b8806f) (w 0x340848469052a 0x2d4363862b007a 0x1e3201ac0230062 0x2e426a8079006e)) (q (w 0x1f2c3e087bd0aba 0xc405a86c7006a 0x240118211007a 0x2752018c00d0212) (w 0x8240184035811a 0x1d8425486e08063 0x10c3aa84c307da 0xb400d81f302ca))) (q (q (w 0x9c0848037017e 0x1f40148023007a 0x3401880210012 0x2412080368043) (w 0x14c11c80348053 0x8e43aa403580ae 0x157421a81650016 0x1b1c013802b0212)) (q (w 0x8e4019400b816a 0xb40f9800b006a 0x841088029017e 0x82400680230062) (w 0x3aa005c005011e 0xf405c80b50d76 0x84403385350632 0x19400580030096)))) (q (q (q (w 0x541d140038012 0x7d445d886b111a 0x86406886a50df6 0xf422f804b016a) (w 0x14dc18c80030672 0x844033852f0a6a 0xe004800b0096 0x222c446857715d9)) (q (w 0x3c06e80710816 0xc6410c80190df6 0x14d401e80b90a6e 0x18c04280790a5e) (w 0x12c10881e30012 0x9400d40038006 0xf1c076400d8172 0x1c349401582f6))) (q (q (w 0x8146248bb318ba 0x8c00082df010e 0xf400180b300fe 0x14ac2e340078012) (w 0x8e404584ed0bca 0x21e406280410576 0x2c00381a31146 0x7a003c0030012)) (q (w 0x24011821100fe 0x104045401f800e 0xc003801f007e 0x60438000800f) (w 0x52424c81db03e5 0x6ac22f806d003f 0x3a010c09f0016 0x37c05e400f8466))))) (q (q (q (q (w 0x642ae82850092 0x19c400787b10f6e 0x6c405a84210d8e 0x28c01080b90672) (w 0x4c04f808b0462 0x84403f8001012e 0xc00481310046 0xc0a000c007007a)) (q (w 0x7413a80139342 0x2d449680010e02 0x117c01e80070046 0x25404540218016) (w 0x1c0108339062e 0x24011821100fe 0x12405740278006 0x25c06f80190aba))) (q (q (w 0x8c41228285001e 0x6c418b81fb004e 0x1b1c33880b90672 0x4405a84210042) (w 0x4011821100fe 0x6003803d0012 0x6ac22f8069003d 0x2c04581990046)) (q (w 0x5cc239801c8033 0xce40d88285001e 0x108433880190172 0x8c401f8267002e) (w 0x2400580470116 0x401180b3007a 0x4a007c0070006 0x4e380801d03b6)))) (q (q (q (w 0x11cc19c817317f9 0x22c118801308be 0x4421086710082 0x400780230166) (w 0x24005803d000e 0x3740b740018006 0x1f644ea86830172 0x24044805d002a)) (q (w 0x401e80230422 0x3e2e58014800f 0x3600680250f19 0x1e32009c5050519) (w 0x1b1c00680130036 0x2e402880b50c56 0x84401e8007001e 0x408480090046))) (q (q (w 0xd6c4e18a96800f 0x65434186cb060a 0x22402e80ab0182 0x180a006c1090012) (w 0x3e3e0878d0952 0x1fc00689010555 0x1c00480230422 0xdb2006c001007a)) (q (w 0x1c04181832b0e3e 0x141405c810908be 0x2d431586c7001e 0x13401181090022) (w 0x4003803d001a 0x2cc01740018016 0x1aa003c06310f2 0xb3a006c0770a16)))))) (q (q (w 0x34091827908e6 0x240418b400d8016 0x84403f800d0672 0x1c000802b0046) (w 0x58406280090006 0x2c00180070002 0x14104808f0012 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h23 h31 h55 h59 h61 h62 h79 h88 h95 h96 h97 h108 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456429 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4017 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),Z2063,(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R Z323 u23 23),Z4122,(R Z323 u23 23),(R Z323 u23 23)⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3596⟩,⟨(R u108 Z595 108),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z2537 u97 97),Z3829⟩,⟨(R u96 Z819 96),(R u34 Z1916 34),(R u62 Z2767 62),Z3933⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 (R u88 Z1217 88) 96),Z2106,Z3325⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1404,Z2333,Z3680⟩,⟨Z650,Z1764,(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨(R u82 Z901 82),Z1971,Z2912,Z3952⟩⟩,⟨⟨⟨Z194,Z4057,Z194,Z194⟩,Z1260,Z2181,Z3458⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,(R u96 Z1439 96),Z2364,Z3735⟩,⟨Z699,(R u34 Z1800 34),Z2656,Z3886⟩,⟨Z960,Z2015,Z2969,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),(R u108 Z2256 108),Z3517⟩,⟨Z541,(R u62 Z1507 62),Z2435,Z3786⟩,⟨Z777,Z1872,Z2706,Z3914⟩,⟨(R u82 Z1011 82),Z2041,(R u108 Z3113 108),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4023 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2070,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z345,Z4127,Z345,Z345⟩,Z1375,(R Z2297 u61 61),Z3633⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨(R u96 Z823 96),(R u98 Z1936 98),Z2795,Z3937⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 (R u88 Z1225 88) 96),Z2117,Z3335⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1421 96),(R u62 Z2339 62),Z3690⟩,⟨Z654,Z1769,Z2624,Z3873⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1267,(R (R Z2193 u44 44) u59 59),Z3464⟩,⟨Z513,Z1455,(R Z2379 u126 126),Z3741⟩,⟨Z722,(R u98 Z1826 98),Z2671,Z3899⟩,⟨Z964,Z2020,(R u62 Z2978 62),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z282,Z4109,Z282,Z282⟩,(R u82 Z1323 82),(R u108 Z2261 108),Z3572⟩,⟨Z554,(R u62 Z1520 62),Z2459,Z3794⟩,⟨Z782,Z1880,(R (R Z2724 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R Z1044 u23 23),Z2045,(R u127 (R u125 Z3162 125) 127),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4027 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 Z1161 88),Z2083,(R u63 Z3269 63)⟩,⟨⟨Z366,Z4131,Z366,Z366⟩,(R (R Z1390 u95 95) u123 123),(R u125 Z2310 125),Z3641⟩,⟨Z628,(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3840⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),Z2859,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u34 Z2134 34),Z3363⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1426 96),Z2344,Z3706⟩,⟨Z671,Z1789,(R Z2643 u119 119),Z3877⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),(R u125 Z2945 125),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4085,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1283,(R u108 Z2198 108),Z3489⟩,⟨Z520,(R (R Z1471 u31 31) u61 61),(R u63 Z2390 63),Z3760⟩,⟨Z729,(R u98 Z1837 98),Z2680,Z3906⟩,⟨(R u18 Z973 18),Z2027,(R Z3016 u126 126),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4114,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1331 82),(R u108 Z2267 108),Z3579⟩,⟨(R Z561 u79 79),Z1532,(R u108 Z2474 108),Z3803⟩,⟨Z790,Z1892,(R u125 Z2744 125),Z3923⟩,⟨Z1063,Z2052,(R u127 (R u125 Z3166 125) 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4031 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u88 Z1212 88),Z2091,Z3318⟩,⟨⟨(R u1 Z417 1),Z4136,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1397,Z2329,Z3654⟩,⟨Z633,Z1746,Z2594,Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),Z1959,(R (R Z2883 u24 24) u55 55),Z3947⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,Z1247,(R u108 (R u98 Z2157 98) 108),Z3434⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,(R u96 Z1432 96),Z2356,Z3721⟩,⟨Z692,(R Z1794 u97 97),Z2652,Z3882⟩,⟨(R Z940 u23 23),(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4095,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),(R u108 Z2252 108),Z3500⟩,⟨Z529,(R u125 Z1492 125),(R u63 Z2398 63),Z3765⟩,⟨(R Z747 u31 31),Z1854,Z2696,Z3910⟩,⟨(R u82 Z998 82),Z2031,(R (R Z3092 u44 44) u59 59),Z3984⟩⟩,⟨⟨⟨Z307,Z4118,Z307,Z307⟩,Z1343,(R u108 Z2272 108),Z3591⟩,⟨Z586,(R Z1551 u126 126),Z2499,Z3823⟩,⟨(R u96 Z815 96),(R Z1904 u97 97),Z2756,Z3929⟩,⟨Z1074,Z2057,(R u62 Z3196 62),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4018 u23 23),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u88 (R u82 Z1103 82) 88),Z2064,(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,(R (R Z1366 u31 31) u59 59),Z2277,Z3613⟩,⟨(R u108 Z598 108),(R u34 (R u1 Z1663 1) 34),(R Z2538 u97 97),Z3830⟩,⟨(R u96 Z820 96),(R u34 Z1918 34),(R u62 Z2768 62),Z3934⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 Z1218 88),(R Z2112 u97 97),Z3327⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1410,(R u62 Z2335 62),Z3684⟩,⟨Z651,Z1765,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R u82 Z903 82),(R Z1979 u55 55),Z2920,Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1262,Z2183,Z3460⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,Z1444,Z2368,Z3737⟩,⟨Z718,(R u34 Z1802 34),Z2664,Z3895⟩,⟨Z961,Z2016,(R u62 Z2971 62),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z247,Z4105,Z247,Z247⟩,(R u82 Z1316 82),(R u108 Z2257 108),Z3521⟩,⟨Z542,(R u62 Z1509 62),Z2450,Z3787⟩,⟨Z778,Z1874,Z2710,Z3915⟩,⟨Z1023,Z2042,(R u108 Z3117 108),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),Z2076,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R Z347 u79 79),Z4128,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1381,(R Z2299 u61 61),Z3635⟩,⟨Z620,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R Z825 u79 79),(R u98 Z1937 98),(R Z2801 u126 126),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 (R u88 Z1226 88) 96),(R u34 Z2122 34),Z3337⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1423,(R u62 Z2341 62),Z3691⟩,⟨Z663,Z1777,Z2630,Z3874⟩,⟨(R u82 Z912 82),Z1985,(R (R Z2934 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1273,(R (R Z2194 u44 44) u59 59),Z3465⟩,⟨Z517,Z1464,(R Z2380 u126 126),Z3756⟩,⟨Z723,(R u108 (R u98 Z1827 98) 108),Z2673,(R Z3900 u23 23)⟩,⟨Z966,Z2021,Z2989,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,(R u82 Z1325 82),(R u108 Z2262 108),Z3574⟩,⟨Z558,(R u96 Z1527 96),(R Z2460 u44 44),Z3799⟩,⟨Z784,Z1881,(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨(R Z1046 u23 23),Z2046,(R u127 (R u125 Z3163 125) 127),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1181 u95 95) u119 119),Z2086,(R u63 Z3270 63)⟩,⟨⟨Z381,Z4133,Z381,Z381⟩,(R (R Z1392 u95 95) u123 123),(R u125 Z2312 125),Z3642⟩,⟨Z630,(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3841⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z2871,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,(R u108 (R u98 Z2145 98) 108),Z3385⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R u96 Z1427 96),(R u62 Z2345 62),Z3716⟩,⟨Z674,Z1790,(R (R Z2645 u119 119) u123 123),Z3879⟩,⟨Z926,(R Z2006 u111 111),(R u125 Z2955 125),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4088,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1285,(R u108 Z2205 108),Z3491⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),(R u63 Z2392 63),Z3762⟩,⟨Z735,(R u108 (R u98 Z1839 98) 108),Z2681,Z3907⟩,⟨(R u18 Z974 18),Z2028,(R Z3017 u126 126),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z300,Z4115,Z300,Z300⟩,(R u82 Z1332 82),(R u108 Z2268 108),Z3582⟩,⟨(R Z563 u79 79),Z1534,(R u108 Z2479 108),Z3805⟩,⟨Z792,Z1893,(R Z2749 u119 119),Z3924⟩,⟨Z1064,Z2054,(R (R u125 Z3175 125) u126 126),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4032 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 (R u88 Z1213 88) 96),Z2093,Z3319⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,Z2330,Z3661⟩,⟨Z634,Z1751,Z2597,Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),Z1962,(R (R Z2884 u24 24) u55 55),Z3949⟩⟩,⟨⟨⟨Z159,Z4054,Z159,Z159⟩,Z1248,(R u108 (R u98 Z2158 98) 108),Z3445⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,(R u96 Z1433 96),Z2357,Z3722⟩,⟨Z693,(R Z1795 u97 97),Z2653,Z3883⟩,⟨Z948,(R (R Z2010 u111 111) u119 119),Z2965,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4097,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1296 18),(R u108 Z2253 108),Z3503⟩,⟨Z530,(R u125 Z1493 125),(R u63 Z2399 63),Z3773⟩,⟨(R Z748 u31 31),Z1866,Z2697,Z3911⟩,⟨(R u82 Z1000 82),Z2032,(R Z3093 u59 59),Z3985⟩⟩,⟨⟨⟨Z309,Z4119,Z309,Z309⟩,Z1349,(R u108 Z2273 108),Z3593⟩,⟨(R Z587 u44 44),(R u96 (R u88 Z1643 88) 96),Z2511,Z3826⟩,⟨Z816,Z1905,Z2757,Z3930⟩,⟨Z1076,Z2060,(R u62 Z3197 62),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4020 u23 23),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u88 (R u82 Z1113 82) 88),Z2065,(R u62 (R Z3202 u61 61) 62)⟩,⟨⟨Z336,Z4125,Z336,Z336⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3620⟩,⟨(R u108 Z607 108),(R u34 (R u1 Z1666 1) 34),(R Z2539 u97 97),Z3831⟩,⟨Z821,(R u34 Z1922 34),Z2782,Z3935⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 (R u88 Z1222 88) 96),(R Z2114 u97 97),Z3328⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1414,(R u62 Z2337 62),Z3686⟩,⟨Z652,Z1766,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),Z2922,Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1264,Z2185,Z3462⟩,⟨⟨Z492,Z4165,Z492,Z492⟩,Z1447,Z2370,Z3738⟩,⟨Z719,(R u34 Z1811 34),Z2665,Z3896⟩,⟨Z962,Z2018,(R u62 Z2972 62),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z249,Z4107,Z249,Z249⟩,(R u82 Z1319 82),(R u108 Z2258 108),Z3524⟩,⟨Z547,(R u62 Z1510 62),(R Z2456 u44 44),Z3789⟩,⟨Z779,Z1875,(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z1032,Z2043,(R (R Z3119 u123 123) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4025 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1156 88),Z2077,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R Z348 u79 79),Z4129,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1388 u95 95),(R Z2300 u61 61),Z3637⟩,⟨Z621,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R Z2804 u126 126),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 (R u88 Z1228 88) 96),(R u34 Z2125 34),Z3339⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1424,Z2342,Z3697⟩,⟨Z664,Z1778,(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨(R u82 Z914 82),Z1991,(R (R Z2935 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4063,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1274,(R (R Z2195 u44 44) u59 59),Z3467⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3758⟩,⟨Z725,(R u98 Z1828 98),Z2678,Z3901⟩,⟨Z967,Z2025,Z2995,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z293,Z4111,Z293,Z293⟩,(R u82 Z1328 82),(R u108 Z2265 108),Z3575⟩,⟨(R Z559 u79 79),(R u96 Z1528 96),(R Z2461 u44 44),Z3800⟩,⟨Z786,Z1882,(R u125 Z2731 125),Z3921⟩,⟨Z1051,Z2047,(R u127 (R u125 Z3164 125) 127),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4029 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 (R u88 Z1210 88) 96),Z2088,(R u63 Z3272 63)⟩,⟨⟨(R u88 Z387 88),Z4134,(R u88 Z387 88),(R u88 Z387 88)⟩,(R (R Z1393 u95 95) u123 123),(R u125 Z2319 125),Z3644⟩,⟨Z631,(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,(R Z2880 u55 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1239,(R u98 Z2148 98),Z3412⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,Z1429,(R u62 Z2348 62),Z3718⟩,⟨Z675,Z1791,(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨Z937,(R Z2007 u119 119),(R u125 Z2956 125),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4091,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z524,(R u125 Z1480 125),(R u63 Z2394 63),Z3763⟩,⟨(R Z745 u31 31),(R u108 (R u98 Z1840 98) 108),Z2690,Z3908⟩,⟨(R u18 Z985 18),Z2029,Z3071,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z302,Z4116,Z302,Z302⟩,Z1337,(R u108 Z2269 108),Z3586⟩,⟨(R Z564 u79 79),(R u96 Z1538 96),(R (R Z2485 u111 111) u128 128),Z3806⟩,⟨Z795,Z1894,Z2753,Z3926⟩,⟨Z1065,Z2055,(R u62 Z3193 62),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 Z1215 88),Z2102,Z3321⟩,⟨⟨(R u1 Z423 1),Z4138,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1402,Z2331,Z3665⟩,⟨Z639,Z1754,Z2604,Z3860⟩,⟨(R u18 Z894 18),Z1965,(R u88 Z2904 88),Z3950⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,Z1251,(R u98 Z2160 98),Z3451⟩,⟨⟨Z478,Z4159,Z478,Z478⟩,(R u96 Z1437 96),Z2359,Z3724⟩,⟨Z694,(R Z1796 u97 97),Z2654,Z3884⟩,⟨Z950,Z2011,(R u62 Z2966 62),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4099,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),(R u108 Z2254 108),Z3505⟩,⟨Z531,(R Z1494 u95 95),(R u63 Z2401 63),Z3774⟩,⟨(R Z749 u31 31),Z1867,Z2699,Z3912⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2039,(R (R Z3094 u44 44) u59 59),Z3986⟩⟩,⟨⟨⟨Z315,Z4120,Z315,Z315⟩,Z1355,(R u108 Z2274 108),Z3594⟩,⟨(R Z588 u44 44),(R u96 (R u88 Z1646 88) 96),Z2512,Z3827⟩,⟨(R u96 Z817 96),(R u34 Z1906 34),(R u62 Z2761 62),Z3931⟩,⟨(R u18 Z1081 18),Z2061,(R u62 (R Z3198 u61 61) 62),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4022 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 (R u82 Z1114 82) 88),Z2067,(R u63 Z3235 63)⟩,⟨⟨Z342,Z4126,Z342,Z342⟩,Z1370,Z2294,Z3632⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z2541,Z3832⟩,⟨(R u96 Z822 96),(R u98 Z1932 98),Z2789,Z3936⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 (R u88 Z1223 88) 96),(R Z2115 u97 97),Z3333⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1415 u32 32),Z2338,Z3689⟩,⟨Z653,Z1768,Z2623,Z3868⟩,⟨(R u82 Z909 82),(R Z1983 u55 55),Z2932,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,(R (R Z2191 u44 44) u59 59),Z3463⟩,⟨Z512,Z1453,(R Z2378 u126 126),Z3739⟩,⟨Z720,(R Z1824 u44 44),Z2670,(R Z3897 u79 79)⟩,⟨Z963,Z2019,(R u62 Z2977 62),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z261,Z4108,Z261,Z261⟩,(R u82 Z1322 82),(R u108 Z2259 108),Z3560⟩,⟨Z548,(R u62 Z1519 62),(R Z2458 u44 44),Z3792⟩,⟨Z781,Z1877,(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z1043,Z2044,(R u127 (R u125 Z3161 125) 127),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4026 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1158 88),Z2080,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3639⟩,⟨Z622,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3839⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R Z2805 u126 126),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 Z1231 88),(R u34 Z2126 34),Z3341⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1425 96),(R u62 Z2343 62),Z3703⟩,⟨(R Z666 u79 79),Z1780,(R (R Z2642 u119 119) u123 123),Z3876⟩,⟨(R u82 (R Z916 u66 66) 82),Z1997,(R (R Z2938 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨Z218,Z4083,Z218,Z218⟩,Z1277,(R Z2196 u59 59),Z3488⟩,⟨Z519,(R (R Z1470 u31 31) u61 61),(R u63 Z2388 63),Z3759⟩,⟨Z726,(R u108 (R u98 Z1836 98) 108),Z2679,Z3902⟩,⟨(R u18 Z972 18),Z2026,Z3007,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4112,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1329 82),(R u108 Z2266 108),Z3578⟩,⟨(R Z560 u79 79),(R u96 Z1529 96),(R u108 Z2472 108),Z3801⟩,⟨Z788,Z1888,(R u125 Z2743 125),(R Z3922 u23 23)⟩,⟨Z1053,Z2051,(R u127 (R u125 Z3165 125) 127),Z4006⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4030 u23 23),Z88,Z88⟩,(R u88 Z1211 88),Z2089,Z3317⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,Z1394,(R Z2324 u111 111),Z3651⟩,⟨Z632,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R (R Z2881 u24 24) u55 55),Z3945⟩⟩,⟨⟨⟨Z146,Z4051,Z146,Z146⟩,Z1242,(R u108 (R u98 Z2154 98) 108),Z3432⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,Z1430,(R u62 Z2349 62),Z3719⟩,⟨Z677,Z1792,Z2647,Z3881⟩,⟨(R Z938 u23 23),(R (R Z2008 u111 111) u119 119),(R u125 Z2957 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4093,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1288,(R u108 Z2250 108),Z3496⟩,⟨Z525,Z1481,(R u63 Z2396 63),Z3764⟩,⟨Z746,Z1852,Z2691,Z3909⟩,⟨(R u88 (R u82 Z997 82) 88),Z2030,Z3086,Z3983⟩⟩,⟨⟨⟨Z305,Z4117,Z305,Z305⟩,Z1341,(R u108 Z2270 108),Z3589⟩,⟨Z565,(R u96 Z1540 96),Z2488,Z3809⟩,⟨Z814,(R Z1903 u97 97),(R u62 Z2755 62),Z3928⟩,⟨Z1071,Z2056,(R u62 Z3194 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 (R u88 Z1216 88) 96),Z2103,Z3323⟩,⟨⟨(R u1 Z424 1),Z4139,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1403,(R u62 Z2332 62),Z3670⟩,⟨Z643,Z1763,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),Z1969,(R (R Z2906 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4056,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1256,Z2170,Z3452⟩,⟨⟨(R Z484 u2 2),Z4160,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u96 Z1438 96),Z2362,Z3733⟩,⟨Z695,Z1799,Z2655,Z3885⟩,⟨Z952,Z2013,Z2968,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4103,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),(R u108 Z2255 108),Z3506⟩,⟨Z532,Z1500,(R u63 Z2402 63),Z3784⟩,⟨(R Z750 u31 31),Z1868,Z2700,Z3913⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2040,(R (R Z3096 u44 44) u59 59),Z3994⟩⟩,⟨⟨⟨Z318,Z4121,Z318,Z318⟩,(R (R Z1363 u31 31) u59 59),(R u108 Z2275 108),Z3595⟩,⟨(R Z590 u44 44),(R u96 (R u88 Z1649 88) 96),Z2525,Z3828⟩,⟨Z818,(R u34 Z1910 34),(R u62 Z2762 62),Z3932⟩,⟨(R u18 Z1083 18),Z2062,(R u62 (R Z3199 u61 61) 62),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
