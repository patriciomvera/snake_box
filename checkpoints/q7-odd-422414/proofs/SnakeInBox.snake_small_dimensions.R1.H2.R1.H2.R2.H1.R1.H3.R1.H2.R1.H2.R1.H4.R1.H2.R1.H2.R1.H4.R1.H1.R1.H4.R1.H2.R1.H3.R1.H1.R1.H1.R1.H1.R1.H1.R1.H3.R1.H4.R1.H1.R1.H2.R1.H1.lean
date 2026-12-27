import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2457737 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10200834072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 114363102478534) (lf 132506722107568)) (node (node (lf 13892968591) (lf 16912769148) (lf 13892968591) (lf 13892968591)) (lf 31339772796951) (lf 12617996333166656897046) (lf 68727329366109)) (node (node (lf 50029725442059) (lf 16912449603) (lf 50029725442059) (lf 50029725442059)) (lf 68723570860085) (lf 139103053766869) (lf 3211577)) (node (lf 1368103) (lf 12027736542807803314182) (lf 108807751456828358694338600) (lf 3342697))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 941365585509941392) (lf 16309313715)) (node (node (lf 12013707411) (lf 12482723894) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 5973401625) (lf 1139544861982818492)) (node (node (lf 14698373275) (lf 131955757547606) (lf 14698373275) (lf 14698373275)) (lf 139101174472891) (lf 193520355475544) (lf 3547567)) (node (lf 7046832169) (lf 7047094345) (lf 1630361895557480490) (lf 3359091))) (node (node (node (lf 1138699) (lf 131951865233436) (lf 1138699) (lf 1138699)) (lf 63225610018867) (lf 120410819158163) (lf 139104664576181)) (node (node (lf 117108525703317) (lf 13825949754) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184553) (lf 1117012018962432152) (lf 3383707)) (node (node (lf 1237135) (lf 16107044965) (lf 1237135) (lf 1237135)) (lf 4362592311) (lf 958565) (lf 3293523)) (node (lf 10994520700901422022666) (lf 58829979607051) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 918820095555379338) (lf 14362632278) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094107701) (lf 7852499029) (lf 2039929)) (node (node (lf 14429642887) (lf 15369502784) (lf 14429642887) (lf 14429642887)) (lf 11584834533905444192282) (lf 120960977617050) (lf 3326245)) (node (node (lf 811043) (lf 138554169589866) (lf 811043) (lf 811043)) (lf 811075) (lf 15638257831) (lf 3408225)) (node (lf 4094009387) (lf 5167996941) (lf 1974385) (lf 10939924496)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 96768768655502) (lf 1712209) (lf 64329148424243)) (node (node (lf 10035389090457605734408) (lf 1425475) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 30239992635415) (lf 14564384967) (lf 1711436585663037532)) (node (node (lf 10404368996933625331722) (lf 1876174) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 35738221977629) (lf 139103053766813) (lf 3473723)) (node (lf 96218610196615) (lf 118210990497927) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 13356032135) (lf 11678220316) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 50033618231379) (lf 68727597867123)) (node (node (lf 14161207443) (lf 14362001462) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 5973385241) (lf 3187075)) (node (node (lf 1286173) (lf 14630559834) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 1859683) (lf 3260741)) (node (lf 12416524455) (lf 15638012103) (lf 129207851638955) (lf 3539315))) (node (node (node (lf 5033385995) (lf 1425443) (lf 5033385995) (lf 5033385995)) (lf 92484965266054652776169490) (lf 133605361344659) (lf 139104664330421)) (node (node (lf 1237015) (lf 15369453626) (lf 1237015) (lf 1237015)) (lf 1116998273120764072) (lf 50033349713947) (lf 3490065)) (node (node (lf 1581213) (lf 16643981413) (lf 1581213) (lf 1581213)) (lf 1441187619047702584) (lf 2007269) (lf 3473751)) (node (lf 129204361732267) (lf 129206509478091) (lf 110016824868412175078228012) (lf 3416479))) (node (node (node (lf 113809185431691) (lf 1876131) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 14295916693) (lf 66527500640313)) (node (node (lf 10330573028832560988180) (lf 133053792796736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 102816351084699) (lf 6241869909) (lf 3162411)) (node (node (lf 1859747) (lf 136355683172466) (lf 1859747) (lf 1859747)) (lf 1679561) (lf 127008828350631) (lf 3514795)) (node (lf 7315267629) (lf 100344827939109294114947084) (lf 62129454063665) (lf 105562780467216)))) (node (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 5436416017) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 1425509) (lf 1204243) (lf 1204243)) (lf 11437233557518980268054) (lf 14430134423) (lf 139104664527069)) (node (node (lf 14698127515) (lf 16242032754) (lf 14698127515) (lf 14698127515)) (lf 68723839311901) (lf 1135028616360984732) (lf 3326269)) (node (lf 1035923583082487970) (lf 963883583378350214) (lf 9150666052579048063144) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 63228026216531) (lf 68727329415221)) (node (node (lf 7748434236364146507923) (lf 15435874358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023593) (lf 103972048106303450790821912) (lf 3293443)) (node (node (lf 10478164998020038606860) (lf 131956025983066) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139101174472877) (lf 106994141370980030466244642) (lf 3211591)) (node (lf 11879653513) (lf 14027399305) (lf 129207784521898) (lf 3342709))) (node (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (lf 133603213598867) (lf 1089990970819895442) (lf 9298276040562678857908)) (node (node (lf 47832446984199) (lf 133053390143546) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 12765570287955624935450) (lf 3375389)) (node (node (lf 10537345169) (lf 128658296356966) (lf 10537345169) (lf 10537345169)) (lf 106115557171377) (lf 57731273252903) (lf 3359067)) (node (lf 129204361715851) (lf 129206509461643) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 13892722831) (lf 15704809578) (lf 13892722831) (lf 13892722831)) (lf 12685090997) (lf 16443416725) (lf 1693419987324829752)) (node (node (lf 10268876937) (lf 14362001475) (lf 10268876937) (lf 10268876937)) (lf 103366643761306) (lf 51133398294557) (lf 3162419)) (node (lf 1482915) (lf 1876173) (lf 66528037642343) (lf 3342691)) (node (lf 15906218155) (lf 13758980237) (lf 1657386792259289136) (lf 15369109520)))) (node (node (node (node (lf 9597689991) (lf 126454038577176) (lf 9597689991) (lf 9597689991)) (lf 62125695639569) (lf 114912858316945) (lf 134706483716307)) (node (node (lf 5570256915) (lf 16107552880) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 5973401685) (lf 139104597410012)) (node (node (lf 12550627475) (lf 14362124374) (lf 12550627475) (lf 12550627475)) (lf 95509714816837451367415836) (lf 6376104025) (lf 3440961)) (node (lf 3288670247) (lf 5436416071) (lf 59930564976683) (lf 3441009))) (node (node (node (lf 110512261243017) (lf 10469810204) (lf 110512261243017) (lf 110512261243017)) (lf 8855234388183685070992) (lf 102158438020455122562727954) (lf 112434676543674628493180980)) (node (node (lf 46731190542357) (lf 16643981366) (lf 46731190542357) (lf 46731190542357)) (lf 106115288703129) (lf 136903761928345) (lf 3449251)) (node (node (lf 14832607389) (lf 15435874405) (lf 14832607389) (lf 14832607389)) (lf 7084401006900703232156) (lf 1876069) (lf 3342667)) (node (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 62129722712109) (lf 3424633))) (node (node (node (lf 13624369291) (lf 1335363) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 6241820755) (lf 1990887)) (node (node (lf 10268893319) (lf 13825998912) (lf 10268893319) (lf 10268893319)) (lf 11584834534455804051498) (lf 121510733373595) (lf 3195173)) (node (node (lf 105563586494608) (lf 138553901154406) (lf 105563586494608) (lf 105563586494608)) (lf 106115490054320) (lf 1612345298024710182) (lf 3490139)) (node (lf 8633859947400709554314) (lf 1053962173263995018) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 113811198697611) (lf 16241680498) (lf 113811198697611) (lf 113811198697611)) (lf 16443154581) (lf 48934106587159) (lf 16712016057)) (node (node (lf 7969822186296669536392) (lf 15704342595) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026797) (lf 6241820701) (lf 3424567)) (node (lf 1482925) (lf 56630687899719) (lf 66527500754985) (lf 3457383)) (node (lf 8707709976289488486540) (lf 114912858300615) (lf 132506789224625) (lf 133050571571216))))) (node (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 114363102478478) (lf 1990771)) (node (node (lf 7600842263877932630150) (lf 1425462) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 34638441930791) (lf 12617996333166656798742) (lf 68727329366077)) (node (node (lf 50031738724379) (lf 14362984534) (lf 50031738724379) (lf 50031738724379)) (lf 33539064438813) (lf 121510733455517) (lf 3359035)) (node (lf 56628540153895) (lf 118211393167559) (lf 108807751488355205353373736) (lf 3359083))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 1080978823360118928) (lf 16309182643)) (node (node (lf 14161191059) (lf 12885426230) (lf 14161191059) (lf 14161191059)) (lf 66524816023607) (lf 66526426882121) (lf 778303)) (node (node (lf 120409073868947) (lf 133055269191766) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665309) (lf 193520355475536) (lf 3178821)) (node (lf 7046897705) (lf 7047159881) (lf 130307900334283) (lf 3391859))) (node (node (node (lf 2885787659) (lf 133051376877596) (lf 2885787659) (lf 2885787659)) (lf 32439284424723) (lf 133604958691475) (lf 134706483601589)) (node (node (lf 954848893111279762) (lf 117660227125306) (lf 954848893111279762) (lf 954848893111279762)) (lf 136902151184537) (lf 1117012018828214424) (lf 3326217)) (node (node (lf 10335993998) (lf 16108003440) (lf 10335993998) (lf 10335993998)) (lf 4228341815) (lf 1876195) (lf 3359063)) (node (lf 10994736873683535806474) (lf 12175256454401242972170) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 14630469667) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852204085) (lf 14564368595) (lf 66528306077785)) (node (node (lf 963853893275631750) (lf 126456722931776) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916399648939) (lf 120960977551514) (lf 3162407)) (node (node (lf 1368227) (lf 133057014022256) (lf 1368227) (lf 1368227)) (lf 630857) (lf 128108608413863) (lf 3440993)) (node (lf 3020251149) (lf 6241787981) (lf 62129722695761) (lf 11678122000)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 96218677297294) (lf 7583965261) (lf 1666395641519816786)) (node (node (lf 14026940559) (lf 1687726) (lf 14026940559) (lf 14026940559)) (lf 34638307581975) (lf 119311441649815) (lf 1711436585663037500)) (node (node (lf 10537361555) (lf 15436726374) (lf 10537361555) (lf 10537361555)) (lf 68723839311925) (lf 139103053717661) (lf 3506491)) (node (lf 127005338443943) (lf 127008023109831) (lf 136905372803273) (lf 3506539))) (node (node (node (lf 7305658333200028598407) (lf 10469425180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 63227757764691) (lf 66528306159701)) (node (node (lf 12013756563) (lf 14630469686) (lf 12013756563) (lf 12013756563)) (lf 35737953542169) (lf 8120901705) (lf 3195139)) (node (node (lf 33537051025429) (lf 15369715802) (lf 33537051025429) (lf 33537051025429)) (lf 139100906021021) (lf 63229100089443) (lf 3293509)) (node (lf 11342766217) (lf 13490512009) (lf 129758144512202) (lf 3178869))) (node (node (node (lf 5033517067) (lf 1425571) (lf 5033517067) (lf 5033517067)) (lf 92487031319405306755432466) (lf 1089990970954121427) (lf 9298276040563618513076)) (node (node (lf 30238247673863) (lf 126456320278586) (lf 30238247673863) (lf 30238247673863)) (lf 1116998273120764056) (lf 12765570287955625001034) (lf 3211543)) (node (node (lf 1253521) (lf 16644874360) (lf 1253521) (lf 1253521)) (lf 1441187619047702576) (lf 1892455) (lf 3490135)) (node (lf 129205167038635) (lf 129207314784459) (lf 110016824881924623227781164) (lf 3441021))) (node (node (node (lf 9731956871) (lf 15435874339) (lf 9731956871) (lf 9731956871)) (lf 12685058227) (lf 14832836821) (lf 1693419988130267224)) (node (node (lf 10330573028832560988168) (lf 136352327729216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 846779546229620890) (lf 6241869901) (lf 3244331)) (node (node (lf 10773348927599370633250) (lf 138554706460786) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1745097) (lf 15503777959) (lf 3539297)) (node (lf 7315365933) (lf 14027432139) (lf 1657386792527921232) (lf 13825605648)))) (node (node (node (node (lf 2617434119) (lf 119856968712216) (lf 2617434119) (lf 2617434119)) (lf 62125695672337) (lf 7583965201) (lf 16443662563)) (node (node (lf 3422724115) (lf 1876142) (lf 3422724115) (lf 3422724115)) (lf 11437260579666835849238) (lf 14430036119) (lf 139104664527037)) (node (node (lf 120407060603027) (lf 16644685944) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810909) (lf 778331) (lf 3350935)) (node (lf 1035920284480454790) (lf 1035941177416278150) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 13825703964) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751733905) (lf 50033618214931) (lf 68727597867093)) (node (node (lf 1220629) (lf 15704342582) (lf 1220629) (lf 1220629)) (lf 66524816023577) (lf 119311441764505) (lf 3326211)) (node (node (lf 12684861595) (lf 133055537627226) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 1053968771944571042) (lf 3260743)) (node (lf 15637815465) (lf 15638143177) (lf 1941613) (lf 3252619))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (lf 837768498751226002) (lf 1089990970954113170) (lf 2040051)) (node (node (lf 10256777027746147745798) (lf 136351925076026) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33539064487979) (lf 12765570287405265141786) (lf 3391773)) (node (node (lf 12953297049) (lf 131956831289446) (lf 12953297049) (lf 12953297049)) (lf 12953559225) (lf 1612345848116297798) (lf 3391835)) (node (lf 129205167022219) (lf 129207314768011) (lf 139104127639757) (lf 3408255))) (node (node (node (lf 113811198713999) (lf 16107044899) (lf 113811198713999) (lf 113811198713999)) (lf 16443187381) (lf 9003002018649834406036) (lf 16712114409)) (node (node (lf 12416393365) (lf 14630469699) (lf 12416393365) (lf 12416393365)) (lf 102816283967642) (lf 51133398229021) (lf 3277107)) (node (lf 1417385) (lf 1876181) (lf 62129454243913) (lf 3359079)) (node (lf 12685025453) (lf 14832771277) (lf 132507057856721) (lf 126453501706256)))) (node (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 132505178595529) (lf 134706483716275)) (node (node (lf 5570453523) (lf 16241770610) (lf 5570453523) (lf 5570453523)) (lf 31339772813337) (lf 66526426882133) (lf 139104597409980)) (node (node (lf 14698111123) (lf 15369683030) (lf 14698111123) (lf 14698111123)) (lf 106115557187765) (lf 6376104017) (lf 3473729)) (node (lf 3825541159) (lf 5973286983) (lf 1630362445917470794) (lf 3457393))) (node (node (node (lf 900803498022609030) (lf 15369207836) (lf 900803498022609030) (lf 900803498022609030)) (lf 8855301943827363070096) (lf 120410953392339) (lf 112434676557187076642734132)) (node (node (lf 99516071190675) (lf 16912449590) (lf 99516071190675) (lf 99516071190675)) (lf 136902151184565) (lf 1117012018962530504) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 15436914790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298010295745849426076) (lf 827491) (lf 3457357)) (node (lf 1400875) (lf 1663051) (lf 68726792478797) (lf 3449251))) (node (node (node (lf 13624500363) (lf 1687587) (lf 13624500363) (lf 13624500363)) (lf 3825639475) (lf 7852433491) (lf 1990871)) (node (node (lf 14429659287) (lf 117660629778496) (lf 14429659287) (lf 14429659287)) (lf 11584834534455804051482) (lf 120410684874907) (lf 3227941)) (node (node (lf 319523) (lf 131957099724906) (lf 319523) (lf 319523)) (lf 581699) (lf 15638257891) (lf 3539291)) (node (lf 8633913990596238000266) (lf 5436448843) (lf 8855504637150434525356) (lf 3539327))) (node (node (node (lf 11745222791) (lf 16643981347) (lf 11745222791) (lf 11745222791)) (lf 9002857885867424759956) (lf 48934106488855) (lf 16711884985)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 8389369933) (lf 3473719)) (node (lf 1876141) (lf 56629748359175) (lf 66528037642313) (lf 3506535)) (node (lf 97318524510375) (lf 114912858300559) (lf 132506990739664) (lf 136349106503696))))) (node (node (node (node (node (lf 1204359) (lf 11678187544) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 114363102445710) (lf 64329148555347)) (node (node (lf 10035244958226898321416) (lf 12483674170) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 34638441930775) (lf 12617996332616565440534) (lf 68727329235005)) (node (node (lf 50031738707987) (lf 14631419994) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 139103053766861) (lf 3391803)) (node (lf 56628540137479) (lf 127007486189767) (lf 136905372803303) (lf 3391851))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 1080978823225868432) (lf 1099011914909499570)) (node (node (lf 10403111059) (lf 548918) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 66526426882073) (lf 25636356158)) (node (node (lf 120409073868939) (lf 136353804124246) (lf 120409073868939) (lf 120409073868939)) (lf 139100906021045) (lf 193520355442768) (lf 3195205)) (node (lf 89464347826477860678582280) (lf 14027399367) (lf 130307900334251) (lf 3424627))) (node (node (node (lf 2885804043) (lf 136349911810076) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 133605361377491) (lf 139104933028053)) (node (node (lf 954862087250813074) (lf 119859250413626) (lf 954862087250813074) (lf 954862087250813074)) (lf 136901614182553) (lf 1794139) (lf 3375377)) (node (node (lf 1286297) (lf 16241279077) (lf 1286297) (lf 1286297)) (lf 35738222010417) (lf 1908965) (lf 3408215)) (node (lf 102816082665643) (lf 12175328511995280900106) (lf 68726792233005) (lf 3375485))) (node (node (node (lf 918828892453707914) (lf 14631067738) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852236853) (lf 14832804051) (lf 66528306077753)) (node (node (lf 1253401) (lf 128655746220096) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 120410617757850) (lf 3309863)) (node (node (lf 1400995) (lf 136355548954736) (lf 1400995) (lf 1400995)) (lf 696397) (lf 15504007367) (lf 3473761)) (node (lf 7315234859) (lf 7315529805) (lf 62129722695729) (lf 9664118800)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 5436448785) (lf 1666395641519816754)) (node (node (lf 14027202705) (lf 14362722390) (lf 14027202705) (lf 14027202705)) (lf 11437260579666835947558) (lf 14430134471) (lf 1711436585662906428)) (node (node (lf 10537361547) (lf 15705161834) (lf 10537361547) (lf 10537361547)) (lf 35738221912093) (lf 139103053652125) (lf 3522875)) (node (lf 127005338427527) (lf 118211393151111) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 102265050841116) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849681) (lf 63228026200147) (lf 66528306159669)) (node (node (lf 14161240211) (lf 827446) (lf 14161240211) (lf 14161240211)) (lf 66524816023605) (lf 5973286937) (lf 3219847)) (node (node (lf 51131384569869) (lf 126458467762266) (lf 51131384569869) (lf 51131384569869)) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 15637749927) (lf 14564335817) (lf 129758144512170) (lf 3277173))) (node (node (node (lf 11476770955) (lf 442403) (lf 11476770955) (lf 11476770955)) (lf 102816485367955) (lf 981902380739747986) (lf 9150688575524852891828)) (node (node (lf 47832447000599) (lf 128655343566906) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424494424216) (lf 104575551798932480008470554) (lf 3522841)) (node (node (lf 1581209) (lf 16912449637) (lf 1581209) (lf 1581209)) (lf 1441187619047669808) (lf 57731273482311) (lf 3539287)) (node (lf 102816082649227) (lf 129207314800843) (lf 139104396091627) (lf 3506557))) (node (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 12148170901) (lf 16443449557) (lf 1693419988130267192)) (node (node (lf 12416393367) (lf 138551351017536) (lf 12416393367) (lf 12416393367)) (lf 103366643826858) (lf 8389369947) (lf 3309867)) (node (node (lf 1384611) (lf 138555109113976) (lf 1384611) (lf 1384611)) (lf 1876169) (lf 1044962122311188646) (lf 3162467)) (node (lf 11879686315) (lf 14832738507) (lf 1657386792527921200) (lf 117657408552976)))) (node (node (node (node (lf 4764917767) (lf 10201374744) (lf 4764917767) (lf 4764917767)) (lf 35737416572945) (lf 12396716465226405969936) (lf 16443662547)) (node (node (lf 1812127763) (lf 15436464230) (lf 1812127763) (lf 1812127763)) (lf 11437260579116744491030) (lf 972895731106496662) (lf 139104664395965)) (node (node (lf 120407060603019) (lf 16913121404) (lf 120407060603019) (lf 120407060603019)) (lf 68723570745373) (lf 778327) (lf 3375425)) (node (lf 1035923583015338118) (lf 1035945575462789254) (lf 9150666052578913616040) (lf 3375473))) (node (node (node (lf 110511187370119) (lf 117658213859356) (lf 110511187370119) (lf 110511187370119)) (lf 132504104607913) (lf 63228026183699) (lf 68727597867061)) (node (node (lf 15944596496403) (lf 16107044918) (lf 15944596496403) (lf 15944596496403)) (lf 66524279021593) (lf 119311441666201) (lf 3350935)) (node (node (lf 14832345243) (lf 136354072559706) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 1089997568963535010) (lf 3342663)) (node (lf 15637881001) (lf 14564270217) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (lf 1089973376486105250) (lf 1744981) (lf 2040039)) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (lf 33539064422427) (lf 121510733439179) (lf 3522845)) (node (node (lf 12953297041) (lf 133056342933606) (lf 12953297041) (lf 12953297041)) (lf 12953559217) (lf 1612345848116297766) (lf 3440987)) (node (lf 6862972516324592599178) (lf 981897982156300426) (lf 139104127639725) (lf 3441023))) (node (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (lf 12685058197) (lf 1761367) (lf 16712114361)) (node (node (lf 12416393353) (lf 1876035) (lf 12416393353) (lf 12416393353)) (lf 1548349) (lf 68725718605853) (lf 3359031)) (node (lf 1482921) (lf 125358554317000) (lf 62129454243881) (lf 3408231)) (node (lf 15906250925) (lf 15906513101) (lf 132507057856689) (lf 128652524994576)))) (node (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 106114751783085) (lf 114912858284177) (lf 134706483585203)) (node (node (lf 10134659219) (lf 16644423800) (lf 10134659219) (lf 10134659219)) (lf 66524279136309) (lf 5973401673) (lf 139104597278908)) (node (node (lf 12550627467) (lf 126458199326806) (lf 12550627467) (lf 12550627467)) (lf 106115557187757) (lf 6241853521) (lf 3506497)) (node (lf 7046766631) (lf 7047028807) (lf 1630362445917470762) (lf 3482023))) (node (node (node (lf 900812294115631238) (lf 126454307012636) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466419) (lf 118211795902611) (lf 139104933028083)) (node (node (lf 117108525670547) (lf 105565599039546) (lf 117108525670547) (lf 117108525670547)) (lf 136901614280857) (lf 977398781112287384) (lf 3514795)) (node (node (lf 1269911) (lf 15704342629) (lf 1269911) (lf 1269911)) (lf 9298023808193998979228) (lf 860261) (lf 3211601)) (node (lf 58827831877675) (lf 58829979623499) (lf 68726792478765) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 1687715) (lf 24740957921293) (lf 24740957921293)) (lf 4094074931) (lf 6241853525) (lf 1892567)) (node (node (lf 118207768879239) (lf 119859653066816) (lf 118207768879239) (lf 118207768879239)) (lf 11584834534455803985946) (lf 120960977617098) (lf 3260709)) (node (node (lf 352291) (lf 133056611369066) (lf 352291) (lf 352291)) (lf 614467) (lf 128108608643239) (lf 3318163)) (node (lf 1417261) (lf 6241755211) (lf 9298226494919463764140) (lf 83572547584016))) (node (node (node (lf 13892706439) (lf 16644333688) (lf 13892706439) (lf 13892706439)) (lf 34638441930803) (lf 47834326425623) (lf 1121530463204868280)) (node (node (lf 32437539397651) (lf 16241279043) (lf 32437539397651) (lf 32437539397651)) (lf 68723839311931) (lf 6241755165) (lf 3506487)) (node (lf 1876149) (lf 56630687883271) (lf 66528037642281) (lf 3211625)) (node (lf 97318524510351) (lf 114912858267791) (lf 132506990739632) (lf 138548129792016))))) (node (node (node (node (node (lf 1335431) (lf 10200989720) (lf 1335431) (lf 1335431)) (lf 96768768688270) (lf 113813011087502) (lf 64329148555315)) (node (node (lf 82209907429028706310520840) (lf 12886327360) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 31339772698647) (lf 14564384979) (lf 68726792364093)) (node (node (lf 50031738707979) (lf 1687653) (lf 50031738707979) (lf 50031738707979)) (lf 68723570860061) (lf 121510733389981) (lf 3440955)) (node (lf 10847144904496058220550) (lf 113812943986823) (lf 132506789404873) (lf 3441003))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 1728595) (lf 2007157)) (node (node (lf 12013723795) (lf 1687606) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 8120901717) (lf 3162371)) (node (node (lf 8043618171440365453450) (lf 138552827412566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399599773) (lf 193520221225040) (lf 3227973)) (node (lf 11879653543) (lf 14564270279) (lf 130307900137643) (lf 3506547))) (node (node (node (lf 2885902347) (lf 138548935098396) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 120410953375891) (lf 139104933028021)) (node (node (lf 954862087519248530) (lf 12483076154) (lf 954862087519248530) (lf 954862087519248530)) (lf 864792845361676440) (lf 51133398278219) (lf 3457297)) (node (node (lf 1286289) (lf 16242221170) (lf 1286289) (lf 1286289)) (lf 11806208975238779568176) (lf 1941733) (lf 3424599)) (node (lf 96218878664843) (lf 120410416455883) (lf 110016382146554406048989228) (lf 3391869))) (node (node (node (lf 1171471) (lf 1876003) (lf 1171471) (lf 1171471)) (lf 7852171285) (lf 16443416787) (lf 66528305946681)) (node (node (lf 48929945346057) (lf 131954281152576) (lf 48929945346057) (lf 48929945346057)) (lf 103916399583387) (lf 1810525) (lf 3424553)) (node (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 11953940565911115726914) (lf 15504007335) (lf 3490145)) (node (lf 4094042157) (lf 7315628109) (lf 62129722499121) (lf 102264245534736)))) (node (node (node (node (lf 89070240874630) (lf 13825671192) (lf 89070240874630) (lf 89070240874630)) (lf 35737416605713) (lf 7583965257) (lf 1666395641519685682)) (node (node (lf 7674638247921714299016) (lf 14631157850) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437260579666835947542) (lf 118211661586583) (lf 1711436585126035516)) (node (node (lf 12550643867) (lf 16107815024) (lf 12550643867) (lf 12550643867)) (lf 68723839311917) (lf 995415378645057692) (lf 3277117)) (node (lf 783718705347707014) (lf 127007486173319) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766673) (lf 63227623530515) (lf 68727329415253)) (node (node (lf 14161436819) (lf 1876022) (lf 14161436819) (lf 14161436819)) (lf 66524279119897) (lf 8120901657) (lf 3285391)) (node (node (lf 10478164998020038606868) (lf 128657491050586) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139101174472885) (lf 106994141352965631956762658) (lf 3162439)) (node (lf 12416589993) (lf 15638077641) (lf 129758144315562) (lf 3309941))) (node (node (node (lf 13624254603) (lf 1335350) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 1089988771796639890) (lf 9298262528114529304756)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 1116998273120665752) (lf 12765570287955625000986) (lf 3162395)) (node (node (lf 1581201) (lf 16913309820) (lf 1581201) (lf 1581201)) (lf 1441187618913452080) (lf 57731273482279) (lf 3211609)) (node (lf 129205167055019) (lf 120410416439435) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 11745239183) (lf 15704342563) (lf 11745239183) (lf 11745239183)) (lf 16443154611) (lf 16443482325) (lf 1693419988130136120)) (node (node (lf 14563877015) (lf 1687619) (lf 14563877015) (lf 14563877015)) (lf 103366643826842) (lf 6241869853) (lf 3326251)) (node (lf 1417379) (lf 1745101) (lf 1908841) (lf 3309923)) (node (lf 12684992683) (lf 15906480331) (lf 1657386792527724592) (lf 119856431841296)))) (node (node (node (node (lf 4765048839) (lf 15369175064) (lf 4765048839) (lf 4765048839)) (lf 62126769446953) (lf 132505178595533) (lf 16443662515)) (node (node (lf 3422740499) (lf 15704899690) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 1777753) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 95507501207548606221221916) (lf 6376087639) (lf 3408193)) (node (lf 1384489) (lf 1646665) (lf 1925227) (lf 3408241))) (node (node (node (lf 110512261177481) (lf 119857237147676) (lf 110512261177481) (lf 110512261177481)) (lf 7084346957107568115856) (lf 102157552558725185994768402) (lf 112434528969722038816768052)) (node (node (lf 29139004497941) (lf 16241279030) (lf 29139004497941) (lf 29139004497941)) (lf 94300641436780481642561560) (lf 136903762026649) (lf 3416479)) (node (node (lf 14832345237) (lf 138553095848026) (lf 14832345237) (lf 14832345237)) (lf 139100905906333) (lf 1089999767986790562) (lf 3162443)) (node (lf 15637749897) (lf 15638012041) (lf 62129722712141) (lf 3408249))) (node (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (lf 1089970077883973778) (lf 5973385299) (lf 2040023)) (node (node (lf 118207768879251) (lf 12885450816) (lf 118207768879251) (lf 118207768879251)) (lf 32439015923739) (lf 121510733439131) (lf 3178789)) (node (node (lf 12953264273) (lf 136354877866086) (lf 12953264273) (lf 12953264273)) (lf 12953526449) (lf 1612345848116068390) (lf 3473755)) (node (lf 8633913991695816810658) (lf 1053955576194228362) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 13892706443) (lf 16241279011) (lf 13892706443) (lf 13892706443)) (lf 16443220149) (lf 48934106587207) (lf 16712016089)) (node (node (lf 14564139161) (lf 15435874371) (lf 14564139161) (lf 14564139161)) (lf 35738222026805) (lf 8389369941) (lf 3408183)) (node (lf 1876137) (lf 1630279) (lf 66527500755017) (lf 3424615)) (node (lf 15906349229) (lf 15906611405) (lf 132507057660081) (lf 131951059927056)))) (node (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 132505178595473) (lf 16309313747)) (node (node (lf 10403094675) (lf 16912859260) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 8120901719) (lf 139104060407996)) (node (node (lf 14698111115) (lf 128657222615126) (lf 14698111115) (lf 14698111115)) (lf 106115557187741) (lf 1585318752055656528) (lf 3522881)) (node (lf 3825606697) (lf 5973352521) (lf 1630362445917274154) (lf 3506545))) (node (node (node (lf 900812294652559497) (lf 128653330300956) (lf 900812294652559497) (lf 900812294652559497)) (lf 32439284441139) (lf 133605361361107) (lf 139104664576213)) (node (node (lf 117110136283283) (lf 12482797626) (lf 117110136283283) (lf 117110136283283)) (lf 106115288604825) (lf 1117012018962530456) (lf 3547567)) (node (node (lf 1269903) (lf 15705350250) (lf 1269903) (lf 1269903)) (lf 4362592315) (lf 893029) (lf 3162451)) (node (lf 58827831861259) (lf 50032947060747) (lf 59930564993069) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 14362001443) (lf 42333143965709) (lf 42333143965709)) (lf 7852171315) (lf 7852466261) (lf 136355684073686)) (node (node (lf 14429642899) (lf 12885729344) (lf 14429642899) (lf 14429642899)) (lf 11584825526706189451290) (lf 990912328639266970) (lf 3309861)) (node (node (lf 417827) (lf 136355146301546) (lf 417827) (lf 417827)) (lf 680003) (lf 15638257863) (lf 3375457)) (node (lf 3288703019) (lf 7315497035) (lf 9298240007367613317292) (lf 85771570872336))) (node (node (node (lf 113811198697607) (lf 16912449571) (lf 113811198697607) (lf 113811198697607)) (lf 31339772796967) (lf 12617996333166656897094) (lf 2072701)) (node (node (lf 32437539397643) (lf 16643981379) (lf 32437539397643) (lf 32437539397643)) (lf 33539064504349) (lf 8389369885) (lf 3522871)) (node (lf 1026919682631073954) (lf 12027664485213765386246) (lf 108807456308923179341512744) (lf 3309929)) (node (lf 97318524477583) (lf 113813078204559) (lf 132506990543024) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a4b7c53f0b91 0xdd24b8c7e30436 0xe942014973875a 0x1f443b94975880e) (w 0x25e6257881892ef 0x1f4438a497b8ae2 0x2594257881c92fb 0x260620c840292ff)) (q (w 0x1afc38f498380e6 0x25e64bc89568e3f 0x1ee24c2c0fb05dd 0x262638c89878f76) (w 0x262e3dc87bb0f31 0xdd2261c3ad0985 0xd0444144b5896a 0x263e3dd8762931b))) (q (q (w 0x264e29289918f72 0x15c433549958cde 0x1b043e786a4932f 0x1ae43dc866e9333) (w 0x26763e8875e9337 0x1d7c4cfc7d10f9d 0x268e29289a18d4a 0x1c0a4d2c9770f69)) (q (w 0x26a63af89a78fa2 0x26ae4a984130fe5 0x5ac395875d0dbd 0x1aec3bc49ad86ce) (w 0x1ed24d8c559135f 0x26ce352899f933e 0x1ed433649b5932e 0x26e61e684dc936f)))) (q (q (q (w 0x1e524ddc3eb12e5 0x26fe3e789bd8fa2 0x106620c841d06e9 0x27061fd83b10055) (w 0x172439387b30f19 0x1da436445c986ce 0x1c9e0e7820a8d93 0x21023c6c0fb05e1)) (q (w 0x1a924e1c93109de 0x1afc3ed49c58fb2 0xddc20349c78d4a 0x272e17d88409393) (w 0x8224e6c4130a49 0xd0445049cf8102 0x145448b49d1867e 0x51441a49d38a26))) (q (q (w 0x12bc48b881109de 0x27562928523093e 0x14944ebc6690be1 0x1c543af8795069a) (w 0x59c128800e93b3 0x1bc63e086f093b7 0x164a4eec2a30519 0xd1a4efc3a90ac6)) (q (w 0x26f43b949e185fa 0x105c1ba49bd8bd6 0x16ba4f1c3a50726 0x1a6a4f2c20700aa) (w 0x1c524f3c1ef03e2 0x17342fd49e9934e 0x20cc1e6883e93d7 0x16142fe49ed906e))))) (q (q (q (q (w 0x27c62e685aa93df 0x27ce476831f11a9 0x22f24fac2b902fd 0x27ce4f983330656) (w 0x27de3e387c90ec1 0x3a4fcc0811205 0x20445349fb90c2 0x1d400749fd9106)) (q (w 0x2806441884f13ff 0x27fe44089ff113d 0xd2a501c6c10f89 0x1da43b34a05867e) (w 0x148c504c71d140f 0x283635c86f89417 0x283e3e387c90e2d 0x4540074a118696))) (q (q (w 0x1f443a84a138226 0x1c2a50bc75f142b 0x1f2438246bd8d7a 0x1af635e87589433) (w 0xd2a50dc865001d 0x22040074a0b9416 0x287e42b800e943b 0x3a510c853001d)) (q (w 0x1f543524a23888e 0x271e4e386fe8fab 0x138a4fac2bf13e9 0x12d2512c505078e) (w 0x20448244b38966 0x1dc48244b5911e 0x1dc0074a279436 0x28a628a88611206)))) (q (q (q (w 0x1392515c3ff0929 0x145446d4a239446 0x240c040888c945b 0x21a40074a2f8a2a) (w 0x3a518c37510d3 0x24aa519c11b023e 0x144c49b4a358a26 0x28e63e886f4946f)) (q (w 0x1c5251dc9890cdd 0x152434c4a3d9472 0x1eec3a34a3f8a8e 0x290e3e887429483) (w 0x213c0074a458f6a 0x29263ce87d6948f 0x236c45482a31249 0x293628283749497))) (q (q (w 0x293e454849f1171 0x1f1a528ca430ebd 0x1f0c36c4a538f92 0x50a380c16b0e02) (w 0x88c0bf4a558102 0x246c430888d0636 0x27d252bc1f31186 0xc74190894f1102)) (q (w 0x296e10e817e94b3 0x1bca52ec081040d 0x1abe36e824b0d5e 0x297e48d886102fd) (w 0xbb2530c72306cd 0x1a6a531c16502ce 0x27d4532c5470a92 0x22040bf4a6394c6)))))) (q (q (q (q (q (w 0xafc5318a67929e 0x1ad43704a638572 0x2a427046b582d6 0x296e1118a5a8dc3) (w 0xd2a534c32105dd 0x4840a14a6b9412 0x29be28a88c294db 0x222a538c077143d)) (q (w 0x286a539c07700ea 0x29d6090811d0232 0x50a53bc1cf0409 0x29ee08e8a7980ea) (w 0x221a538ca7111b1 0x27f253ec8d90102 0x3a53fca7d0682 0x16ba540c11d0232))) (q (q (w 0x8ac1ac4a83839e 0x2a1e50c86f6950b 0x148a544c9f70a4d 0x1f243a94a8b8a2a) (w 0x133c546c7450ea7 0x2a461c18404951f 0x211a549c3cf09b9 0x1f3a54ac2fd05f6)) (q (w 0x2a5e352834b12fa 0xbec41e4a998622 0xbec4684a9b9196 0xc4444f4a9d9086) (w 0x15c42ab4a9f9052 0x2a8e425800e9543 0x81a552c85d001d 0x1802553c079039a)))) (q (q (q (w 0xebc2c949e393c6 0x1f62554c5ff0bfa 0xecc3004aab8ed2 0xfac2124aad875a) (w 0x2abe2028407075a 0x2272558c6bb0f35 0x16ba559c88d093e 0x109255ac1ef03ee)) (q (w 0x1e0a55bc36b06de 0x262c3384ab98fa2 0x101255dc5eb1317 0x8ac1674abd871e) (w 0x5d41654abf835e 0x5e416642cb859e 0x2ac12b42cf82e6 0x1e92560c2ed05e2))) (q (q (w 0xfac1ec4ac38f76 0x2b1e2028ac5880e 0x1c54564c7d10f41 0x43c19e4acb8c1a) (w 0xbcc13882c902e6 0x16cc2fe4acd85da 0x19b428c856f0d12 0x2b3e3e287b50cde)) (q (w 0x18042fe83f50bb9 0x1012568c177036a 0x12d44828ad3871a 0x2b5628981211502) (w 0x12d4482838d1589 0x15c56a812114ea 0x1e0a56ac1650a26 0xcf24bec34912fa))))) (q (q (q (q (w 0xbbc1388ad7828a 0xb2256cc2cb15aa 0xf5a56dc17302f2 0x13842728add87da) (w 0x12d4570c08115bf 0x6a40ec820915c7 0xba41648009035e 0x2b641348257015e)) (q (w 0x2b6c32d81650a26 0x14c06d814295b3 0x2b6c56c81db00ae 0x38a56cc1650596) (w 0x24029814301da 0x3b41654ae58006 0x2b6c0ec4ae78286 0x5945728ae70102))) (q (q (w 0x48456d81da95cb 0x274c4818ae500ae 0x2b6628a816515b2 0xa4c36580e501a5) (w 0x6043568abf1152 0x248410582070d56 0x24c2da888d0002 0xb74097868f037e)) (q (w 0x1c0c36987c705b6 0x1c5c36086b70dea 0x4427f83490e2a 0x29bc4fd8835152a) (w 0x48408d811f0222 0x217c478891f145a 0xa5c35189d3124e 0x24e07d8ad90a2a)))) (q (q (q (w 0x18a4122852b1595 0x230448a890d069a 0x229c48889131216 0x125426d840711b2) (w 0x64c0028029024e 0x82c10381a9041a 0x196c32e82970d46 0x2b960d48190957f)) (q (w 0x223a574c38d0055 0x2b94574800f0236 0x2b642898abf1116 0x3dc0a280f50cba) (w 0x2afe04982cb01b6 0x2b960b681710591 0x2b3408c826904ad 0xd22566cae50cb6))) (q (q (w 0x14ac31482451596 0x237449988c50622 0x24bc41b8935125a 0x2afc08f8a371156) (w 0xb2c0a28ae5159a 0x1a8c049865d0cb6 0x24e56c8513052e 0x3a55fc5130969)) (q (w 0x222a565cae500fa 0x2b2c5528acd80f6 0x2afa56cc09300a2 0x24e0498ad90236) (w 0x2b660498a2f15cd 0x111c27280f71455 0x2b6456582cb01be 0x3de0498ae700ee))))))) (q (q (q (q (q (q (w 0x283e3468a0f0691 0x20cc515c4ff0622 0xb2c48881450c52 0x240c48989150cb6) (w 0x2b2e14b86a311b2 0x2b2c04080f7111d 0x144c28a809315ce 0xffc25984948127)) (q (w 0x111c06b84e5078e 0x28ae3518a2a81ef 0x2b2e3d187c90ded 0x18343468a030f41) (w 0x101a501c245060e 0x2b960078ad9871a 0x280a573c9910a4d 0x5341664aeb89fe))) (q (q (w 0x3c0b6817115db 0x2bbe03e80770126 0xffc288846b0929 0x111c27284e1078e) (w 0x12d4578c0df0236 0x24c0a48aef0a26 0x1ae43e54aef945e 0x2b72579c7b90d1a)) (q (w 0xbcc27284e100a6 0x91421388c10242 0x2b76306860b047a 0x243c4fa8231159d) (w 0x19b42578571101e 0x1e8436087b50cde 0x2444314852b15ba 0x197432d88a71216)))) (q (q (q (w 0x240c4828909121a 0x145414b8aef10ba 0xbba4fac0930a26 0x914460812106a6) (w 0x1b043d0860d047a 0x203c257866f0f6a 0x2444314852b029a 0x197432d88a71216)) (q (w 0xa5c4818905121a 0x37c0074acf8a26 0x50c1e78add81c2 0x10242024aef89ca) (w 0x3c27f838d0a4e 0x48408d811f105a 0x182c122842715de 0x152c295865f0c1a))) (q (q (w 0x17fc4d54af58c06 0x1a2429385b30812 0x248257bc83d09fe 0x16cc2da84090bfe) (w 0x20d427f86890a4e 0x48418388a095f3 0x109c27f8aef0d1a 0x14ac57a860b1056)) (q (w 0x2bd657c865d15ee 0x102420985ff12b5 0x13fc34485270b66 0x258a57bc83f0fea) (w 0x16cc2da84090bfe 0x210c27f86890a4e 0x2bdc57c8af50cb6 0x1ae43d087c70ec6))))) (q (q (q (q (w 0x1edc3dc86c10d6e 0x258a57ac66f0f6a 0x1fb257bc9210cb6 0x164a57cc7f90cb6) (w 0x18042a283a90abe 0x10142098af715a2 0x151c2ee4afb8812 0x18042fe841715fb)) (q (w 0x197432d895495ff 0x247432c89229603 0x15c455d4b039602 0xda42ee4abb8b6a) (w 0x2bfc2a285931552 0x196c4ae45dd95a2 0x177457b8abb123e 0x2be457d8b030a96))) (q (q (w 0xa5c1678af50c52 0x2b3c0a783570292 0x27d628a809313ea 0x27d257ac20b1119) (w 0x5c41664af7895e 0x9c41774af982da 0x294c3db4afb84d2 0x16d43368689160b)) (q (w 0x177428c897f12f6 0x207c314835713ea 0x206c32e865b059e 0xa5c57c8af71022) (w 0x53428a8093159e 0x2b5417645198126 0x914462835305de 0x1b043d0860d047a)))) (q (q (q (w 0x204c257866f0f6a 0x24cc2958629029a 0x197432d88ab125a 0xa5c28c89d3125e) (w 0x227a28cc0930a26 0x1dcc2aa81810412 0x15c433887b50d82 0xd5c25785dd12ce)) (q (w 0xa5c0a682cf1046 0x19744ac852b122a 0x25ee4b0865b12d6 0x28744fac14915e1) (w 0x249c4bd807700fa 0x145428c8a37122a 0x27d400745198126 0x2bba4bdc07700fa))) (q (q (w 0x12524fac1430922 0x101c567caaf09b6 0x47c09e800f071a 0xd5c2ee89f50236) (w 0x25ec0a682cf029e 0x244c49289350cba 0x144c049851910fa 0x8ac2fe40938a2a)) (q (w 0x16cc2da8921111a 0x1c0c36087c50d1e 0xc1c12284ff05b6 0x4840888a6f106a) (w 0x14664e986a301f6 0x1a3c1478a390f89 0x2b045378307048a 0x177635185b303e2)))))) (q (q (q (q (q (w 0x223446181c5040d 0x2b063e2868f060e 0x8f412282ef1185 0x2b0436086f5051e) (w 0x17742fe89210b6a 0xd4c0a4883509fe 0x14640a180c906ae 0x249c48f88a914be)) (q (w 0xa5c351892310c2 0xaec32b86790ca6 0x146628a80930582 0x17761a489e905b5) (w 0x48453782fd048a 0x274c351814301f6 0xbbc05382569583 0xbf4461812115f6))) (q (q (w 0x297a56ac86105ea 0x82410581c5035e 0x230c446812115f6 0xa3c14982450302) (w 0xd2438a86c10dea 0x22a456080c915aa 0x28b428a8923124e 0x194c14b86a30a32)) (q (w 0x1466049865713a6 0xbbc17981ef03b1 0x195c51785189583 0x1f0435340938126) (w 0x5ac00086d70a33 0x2bbe315866e95ab 0x2bde47586571459 0x180257cc4af0cdd)))) (q (q (q (w 0x25ec4744b0787f6 0x1e8e3e487a29613 0x2a9408d844715c5 0x29cc25a888b00f6) (w 0x183456487b495c7 0x2c4257823d0cde 0x3dc2708137100a 0x46c06f844715e2)) (q (w 0x2274007852b0c52 0x226c449884b113e 0x2b8c040807d112e 0x12d453986570cb6) (w 0xa3a09bc513145e 0x2b2e351860d1596 0x197448580811129 0x249209bc137145e))) (q (q (w 0x249c48e86290caa 0x1e843064b0b9606 0x2bc44094b0d8d82 0x2bc60a68149101e) (w 0x237447080f71015 0x200a587caf111b2 0x2a9450f897b029a 0x2c4e0a6880e9623)) (q (w 0x289c5888a7100ee 0x2c4c46c4a27961e 0x4fc513807d14e3 0x4dc15482a30a26) (w 0x180c330854b0cbe 0x249c4bd88ec961f 0x220651b89151102 0x24b4485897b11c5))))) (q (q (q (q (w 0x2042588c65d10da 0x2c565258b13829a 0xa8c1548b0f1622 0x145428981370cc2) (w 0x255c32e8924961f 0x195432b891c9623 0x21f44bd4b119622 0x28bc32b89351226)) (q (w 0x3da58bcb0f0a26 0x1f403b800f0236 0x252c489887d1042 0x28ba58cc935124a) (w 0x2bdc1508b190cae 0x144c09b8b0f162e 0xa8c4404b0f8a2a 0x25ec57b48818c52))) (q (q (w 0x24d4489887d0542 0x220449288811632 0x2c5e32b89229103 0x196c4924b1b8ca6) (w 0x24ca58ecb1b12d2 0x196c43c89111612 0x2c7415182a9162a 0x144c09b8b0f1636)) (q (w 0x196c45b4b098a2a 0x3dc4034b0f9152 0x3c451811b0566 0x22e403e807712f6) (w 0x22bc42788ab114e 0x144c5848a2f0cae 0x1a9c0004137826e 0xe941ca497b8d52)))) (q (q (q (w 0xc00480e29613 0x12bc4cd87ca962b 0x2c2c588868d0552 0x7b41ac47cb924e) (w 0x91458e499b863a 0x2c7e14982950552 0x82401281ad0325 0x16d4490822b0bfa)) (q (w 0x76a590c8610b66 0x604104820b043a 0x1f1436086f5163e 0x1f2c2a58b210d1e) (w 0x247c3518a6f060e 0x52441a84ff1022 0x2c5445480c9124e 0x218409b8143029a))) (q (q (w 0x1e0c2ce4b23911a 0x1e542958b258d82 0x6ec20985ef1246 0xbbc1788921049e) (w 0x8341aa822b14b6 0x167a52dc8611236 0x139436083bb0f06 0x3c34780a90f8a)) (q (w 0xd6401281bb05ea 0x2c8452d8209040e 0xa3a52dc8610a96 0x8f4590c6c10dea) (w 0xbd433782ef0f6a 0x2c443e582a9095e 0x22345918a5b1616 0x2c540a787ed1152)))))))) (q (q (q (q (q (q (q (w 0x24c35181430192 0x13fc0a68811123e 0x4dc4e98149106a 0x294c3cb47cb924e) (w 0x16d420985ef0d1e 0x1e5e106822b1242 0x81c1ac81ef03b5 0x53c3f6888d0f2e)) (q (w 0x47c43084ff123e 0x20d449383070242 0x1f2c0908a6f0292 0x1e5e09b89d30126) (w 0x10123e5cb150285 0x1b840a14a5b804e 0x47c3e546e18236 0x1e5e28a87969647))) (q (q (w 0x2c262038b090805 0x2232593c1ed03b5 0xbc0d24b29840e 0x34c37387ed0af2) (w 0x1b2c35c808d02d6 0x1c6414984050dae 0x60401486a90d5a 0x1a9c3558349041a)) (q (w 0x452582070416 0x2c0c58d8b1d111a 0x90c0dd81bd037e 0xb6c16e8245047e) (w 0x246435186f50e06 0x22a4008885f11e2 0x223400d820881a7 0x24842fe867701f2)))) (q (q (q (w 0x8342d985b51022 0x1a3c0598a4b0542 0x1f1409783490696 0x34c36086d10e2a) (w 0x2ce45482fd0d46 0x34e1058b270411 0x13fc0598025111a 0x4440078a6f106a)) (q (w 0x3ec08f81210236 0x249c430891f0126 0x1e5c51685151206 0x82a059c9d3026e) (w 0x2c7c5918181164e 0x396168886101ca 0xfcc0d2c4650a21 0xf3c20184e509c6))) (q (q (w 0x51406c80d513f6 0x39444646778286 0xd2c38a86c10dea 0x2232072c6a3041a) (w 0x1bd458f81810412 0x3941a487150d82 0x39615086a305fa 0xbbc38a82f50691)) (q (w 0x38c37a80a70d82 0x1a8c0c080250526 0x8b449046a78192 0x4e434781590b6a) (w 0x5fa355c2f509ce 0x24840ac82270646 0x167c20285b5011a 0x138c4fd83bb004e))))) (q (q (q (q (w 0x8f417786ab0dc2 0x1bd43c187c7051e 0x1c5438b86c10d6e 0x6ec0f6820d069a) (w 0x2234353820b0412 0x2c8c15080e51186 0x32445486771022 0x249c48180b30286)) (q (w 0x145448f891b10c2 0x1a8c4e98797145a 0x59410540b3826e 0x34e06980e582c6) (w 0x239c40582a91575 0x239457b88ed11c6 0x208233bc0b30cba 0xd22355c2a10546))) (q (q (w 0x91417e82df13d2 0x1a8c58e896d11a6 0xb72356c65708ea 0x1a8c17e834913d2) (w 0x1b463148a2a8d97 0x1b9e36588d1105a 0x14ac17d897d0b41 0x25644b5884711aa)) (q (w 0x1aac35686e712c2 0x197432b86a30cee 0x1b9a33bc0b30cb6 0x22e440388a30566) (w 0x196c32b86771176 0x7c455483590166 0x6ec0ed8b2703de 0x2cc32e86570126)))) (q (q (q (w 0x5641158aae8cef 0x62433b8207011a 0x125c261837301a6 0xeec26d8409092a) (w 0x3c1c68407080a 0x47c090811b0222 0x3944fa813d01f6 0x130e0598657026e)) (q (w 0x2baa0c8c1630321 0x209c429852b0c52 0x21c4427886d10f2 0x19de50e800f10fa) (w 0x64457483b1007d 0x8d419d83588323 0x64219dc17302ea 0x101419d80e1083e))) (q (q (w 0x48408d8677071a 0x197432b8093023e 0x52426180b30cb6 0xbcc33b4093826e) (w 0x37c005816502ce 0x4dc0a189f501c2 0x2cc32d865d0cae 0x101c0a78ace8323)) (q (w 0x24c33b80e1071a 0x64408f81210236 0x197432b81370292 0x2262049c0b30cb6) (w 0x221a0c8c8951576 0x644356c8830546 0x1aac5154191913a 0x239441f895f0c52)))))) (q (q (q (q (q (w 0x195c0c888b312ba 0x227c059865b0cba 0x102420f8495092e 0x101c202815909b6) (w 0x44433b80e1071a 0x4dc08f81210236 0x2cc32d865d0cae 0x27d2049c0930986)) (q (w 0x4dc26180931096 0xa8c36840938166 0x252c41d8947129e 0x125425988e1115e) (w 0xe3420383c709b6 0x48408d81110cee 0x53406d8143023e 0x197432b81370126))) (q (q (w 0x28aa049c0b30cb6 0x236441981918546 0x48427044c38c52 0x244c26188a68cef) (w 0x1b4632d89110cae 0x14ac35582451595 0x243448588d91182 0x141c1eb805b05e2)) (q (w 0x124427084e50272 0x4440a181450192 0x18a4453865d0da2 0x196c48886571226) (w 0x16c105888a8da3 0xa4c55284e50302 0x32407080df0922 0x48436081430dea)))) (q (q (q (w 0x280c33788c10f6a 0x14ac27f82a9095e 0x24344858833101e 0x1b9e314865d0d46) (w 0x1b9a3cbc05b09c9 0x24543688149029a 0x24c48888a71226 0x2cc32d8657026e)) (q (w 0x1b4628989048127 0xbbc202838d14e9 0x1a3429382f50812 0x23140a4883709fe) (w 0x1d8c306823d048a 0x1adc35c87a10f8e 0x1ed43db87b90d82 0x204c15484af0cde))) (q (q (w 0x24d431488ab029a 0x196c28989330cae 0x8f402d82f28dcf 0x37c56584071436) (w 0x50c064849301c2 0x196c49988ab021e 0x3ec38382da90a7 0x3243d281430d72)) (q (w 0x91417e8acb0c1a 0x28ac41b8853118a 0x18a437388dd0546 0x24b449989350a56) (w 0x1a8c289892f1156 0x1b4432d865d0cae 0x2cc09b8093146e 0x2ce20d83748127))))) (q (q (q (q (w 0x10ec1fb84010bbe 0x4de27284e3091a 0x1b9e351824505c1 0x1a3a35fc6bf0e19) (w 0x13fc18385ab0b66 0x246c49388350a6a 0x1454203838d071e 0x214e314868c8e1b)) (q (w 0x195c27f83071226 0x25f648189151066 0x46c088800f0e1a 0x1c3630185150126) (w 0x1a2c0858307106d 0xe3431485b31436 0x14d420389350b56 0x28dc36886570cba))) (q (q (w 0x24c38689d3146a 0x1a32386c6030a26 0x19ba501c4ff060e 0x51424b88130552) (w 0x286c070838d092a 0x109c50188370216 0x195c49a86290c1e 0x144c4e98a370da2)) (q (w 0x1b043e287b5048a 0x1c1c35c87a50e06 0xf34088897c9457 0x24c02b870d1456) (w 0x1b043e281650a2a 0x195c489470d8e06 0x14d42d5497d9206 0x25f44fa83cd1236)))) (q (q (q (w 0x18a42d98b110a96 0x13fc1838a030d1e 0x20d2515c6030a2a 0x204255dc83313ea) (w 0x2362565ca2d0542 0x2b2c32b89f50d56 0x249a567c149028a 0x2aec515891513ea)) (q (w 0x28ae28a8093159e 0x36c49a82a91025 0xa3c51589d30cae 0x1a8c38681430192) (w 0x1f1412281650a26 0x1adc37b87030d82 0x1ec513470d8e0a 0x222c15182a9144f))) (q (q (w 0x109c27283cd1226 0x144c04988810c1e 0x289a440c6570a2a 0x144c48a888b0d96) (w 0xf3403e8a228d97 0x1b2c3148af89447 0x220451189151226 0x1ed412281650126)) (q (w 0x1ae43d287030d82 0x12d432b80530e0e 0x1b2e28981bb0e1a 0x220603d807d1115) (w 0x594365811b001e 0x144c38684b500a6 0x289e1e685aa8d97 0x1c32515c5290b55))))))) (q (q (q (q (q (q (w 0xaa457c4abb945e 0x514575c80f159f 0x244c3148a031066 0x12d407d8a23122a) (w 0x14c55d86570d96 0x1b043da87c50e1a 0x59428980930e06 0x20cc0a488d88d97)) (q (w 0x288c48a830705fa 0x1c360b2809300a6 0x1e5e2488797001d 0x1c340a180e101be) (w 0x52446e470d82ca 0xc1c55dc2fd106e 0x1c36289870d146e 0xbf441a81491459))) (q (q (w 0x3ec3868927060e 0x91436586e705b2 0x1b2e0dd85150d46 0x16ac20085650a69) (w 0x4e428883f707e6 0x119422780af05de 0xf3409084e509c6 0x274c48d89031186)) (q (w 0x130a386c5150126 0x73c041814f028e 0x288c48a89131182 0x1400480df0286) (w 0x1b2c38686570126 0x130a57cc1650c06 0x2b3400744c3828a 0x50c0298a231657)))) (q (q (q (w 0x180c365870d0126 0x1e5a596caf902ca 0x1c3457c8b2d01c2 0x1e5e0b286030d96) (w 0x3c1e6807d15b1 0x48402b811b1182 0x1b2c38680930f2e 0x2b3a3cbc1650c06)) (q (w 0x2372573c4af15ce 0x2b9c409814d0322 0x20dc20284ff0812 0x29d4087807d071a) (w 0x195c28989350c52 0x2be655f81428323 0x1e5c46281cf111d 0x1b2e28980930d96))) (q (q (w 0x3c3cbc08115b1 0x48402b811b03aa 0xf342d581f1026e 0x22bc4538b2d8a6a) (w 0x22ac45481650cba 0x144c04986030d96 0x1f451446cb8a2a 0x177c1ba841b0806)) (q (w 0x187c2d581f107ee 0x13942718449087e 0x154a597c093079a 0x1a3c33185b31456) (w 0x1f143ba85271406 0x1c1436086b70ebe 0xb741bb84090e06 0x13fc18384070806))))) (q (q (q (q (w 0x29bc4fd883500fa 0x48402b811b0222 0x248c1e68b2f01f6 0x1a8c48d89271206) (w 0x2c7458181bb0126 0x2cb23bac5150d96 0x1dd432d8911128e 0x2c0c2a581650126)) (q (w 0x24ca3bac5150d96 0x1dd4515c9d30cb6 0x16c2365c5130d96 0x251c43c83cd0a6a) (w 0xa457a47759222 0x47c4fd807d080e 0x16c430f84e50236 0x1dd432d8903079a))) (q (q (w 0x24c581854b1456 0x1dd636585150a26 0x138c3e284e70d11 0x28a43d0811b0d82) (w 0x101c122807d0c1a 0x152c2b28b0b1152 0x16bc29485350b66 0x240c38683cd0b62)) (q (w 0x24c48d8861124e 0x1dd430186cb0a2a 0x5a42a185348e1b 0x203c57884c29453) (w 0x1f1c35b87b7159e 0x111c27084e70d12 0x229c2d685b30a26 0x245432b89130c52)))) (q (q (q (w 0x197451485b1079a 0x24c36586030e1a 0x21741e98b2b0eea 0x197451485b1079a) (w 0x24c36586030e1a 0x217456e81430eea 0x28a42d883d3079a 0x1b2c3ba86030cba)) (q (w 0x1f12261c70d0126 0xc1c50182db134e 0x4444608833048a 0x18a426180fb0242) (w 0xf3445389151226 0x195c32e8a290b62 0x1b2c04986a30e1a 0x2372261c7750c06))) (q (q (w 0xbf4386c813029a 0x1c0c3db82db159e 0x1f143e386c10d6e 0x195c49a86290d46) (w 0x644462824501f6 0x280c55d4af18a26 0x6444628af10d16 0x144c32b89350c52)) (q (w 0x16cc1e88add15f2 0x197429a85ad0b62 0x28dc36888651156 0x180c26189d3146a) (w 0x24c28986cb0eea 0x64635d86fa8127 0x130e02b80590b61 0x4da365c3cd080d)))))) (q (q (q (q (q (w 0xf342d885ab03e2 0x4de32e865b1452 0x17f42ff83af0841 0x14c02a85b08df7) (w 0x280e28a89028eeb 0xd3251bc9d3079a 0x236410d8abb8546 0x149c257880f029a)) (q (w 0x1e6c35d871b0eca 0x1bc3f584130bd6 0x111c27084e71116 0x243c2b88acd154a) (w 0x1a8c2d685b30b9a 0x29c2578c65d1216 0xb6429382fb095e 0x1b0435d87030eca))) (q (q (w 0x2bd635187950f36 0x149c57cc9910ce1 0x203c25782a91617 0x17c410d88d9029a) (w 0x243c2b8841315ea 0x1fac46086fb048a 0x6ec03781cf03fa 0x139c28488331116)) (q (w 0x24c552844709c2 0x244432b8913114e 0x2b3432e890b0cb6 0x2b740a18af10b4e) (w 0x1974514809310ba 0x244c45383cb07a6 0x28dc32d83cd0cae 0x2bc62e685ac959b)))) (q (q (q (w 0x24c238dc6bb0e35 0x12d40a14b2b8c02 0xf44289886515ba 0x2b3651b8acd0da2) (w 0x82a596c6270d31 0xb84597c1810376 0x1a8c37a8703051a 0x2cce01482089663)) (q (w 0x177635182fb0bb9 0x2cd634f846f0a1d 0x2ba259bc1cf040d 0x5fa59cc1a70362) (w 0xbb459c85d5064a 0x2ce60e78b370b5a 0x1a6a38dc71b0f35 0xf34432479b966a))) (q (q (w 0xbd434e4b3590ba 0x2b3c16d8b3b8c4e 0x1b0435b87b50e0a 0x2cf635186f50dee) (w 0x82c1aa85a70d3d 0xa340c0888b0412 0x23640a6880f167a 0x230441982450bba)) (q (w 0x244426c81210222 0x1a8c36888a71226 0x28dc32d86570126 0x2cfe566813f01f6) (w 0x24c42b884130be1 0x23740a7822b0fde 0x1b0438a8795069a 0x73c46282451662))))) (q (q (q (q (w 0x223c104820b041a 0x2d0628986a30302 0x15c4209898b0be1 0x144c106822b1262) (w 0x1b9c543828c9317 0x81c46281bb048a 0x144c351898b166e 0x104c2b78b2a9317)) (q (w 0x1ed429386710812 0x2cf436084e70ebe 0x1a8c122828d0dea 0x223a543c4af0a26) (w 0x204c3f784af1316 0x24b45a0814d029e 0x195c28989350cba 0x223a4c5c0fb027e))) (q (q (w 0x9144628a751672 0x1b0437a828d047a 0x1a8c106834d0e2a 0x2d0451a865b1452) (w 0x195c49a865d125a 0x262c46e80fb027e 0x2cd456e88ab1456 0x24c51b8acd00b2)) (q (w 0x2cae59f83cd0a26 0x2adc59cc5cd0d31 0x1254228846508ce 0xe340ac84050966) (w 0x196c53a8119021e 0x51441b4b3d827e 0x91454385dd1026 0xf243f78b3d118a)))) (q (q (q (w 0x19744968b41146a 0x3ec09f8657126a 0x22ac515898b11ba 0x2b3402c8b3515ba) (w 0xf342898093146e 0x177259acb2b167e 0x2cdc44745dd848a 0x51c41b85dd118a)) (q (w 0x262c46e8b2b166a 0x2cfc1e688ab1456 0x4fc51b851301f6 0xaa4386498b959a) (w 0x1c3645589350546 0x244c15182a914e1 0x262c38683cd114e 0x262e51b86570a26))) (q (q (w 0x3ec09086e71011 0x27d403b8a22946f 0x1b043818a371447 0x15c420985eb0f2a) (w 0x6ec2d985cd103a 0x1f7451485b10b56 0x207c40c8803101e 0x1c0e32d865d0552)) (q (w 0x28de08d813f15c9 0x25f45148a230986 0x197432d870310fa 0x262c04984750cae) (w 0x29c628a89248e07 0xe1c1fa85cd0849 0x101c20185350b56 0x240c48d886113f6))))))))) (q (q (q (q (q (q (q (q (w 0x47c08d813f0a2a 0x194c32a898b0126 0xd640fe81d4959b 0x175434b814305de) (w 0x2400680a9015e 0x28a422785b10b56 0x2b3427284e30a02 0x262c04986550ca6)) (q (w 0xaa44084ae5829e 0x1c0c5728a710a2a 0x1c0e14b814d029e 0x28de511811f146d) (w 0xa8c516885711b2 0x3a538c7031316 0x101c08f811b071a 0x195c43e8b191446))) (q (q (w 0x19f2572c97d098a 0x28c25c80f9076e 0x1a4422783750152 0x13942718a250a02) (w 0x52c5148acd0b56 0x2b945258acb1236 0x2c744be854b0c06 0x262c04985151622)) (q (w 0x29c457b82a1052e 0x195c45447038e06 0x1454566c8b914e3 0x213c51b88a695cb) (w 0x1c0c4c585151152 0x28de12286108e07 0x2bde32a86530a69 0x274c32b85130e19)))) (q (q (q (w 0x5a429a47038e06 0x20dc2ee88c49633 0x50c0a380fb14ea 0xe341c18493084a) (w 0x237455f84070806 0x1c0c28988ab1456 0x16ac2e985cd0da2 0x274c32e865b1632)) (q (w 0x2afe049898b146a 0x101c20183830849 0x144c0a784b51657 0x16ac2e685d3157e) (w 0x1b4432e865b1632 0x262c04989d3146a 0x28a40b285b0957f 0x288e32e865b1446))) (q (q (w 0x2afc4c5813f145e 0x3c59981d49633 0x138c3708b230242 0x1094280814b011a) (w 0x17542e685d306ea 0x16c42d581650a8e 0x2cd62038403074a 0x1374526c5011499)) (q (w 0x159432f861f167b 0x2cd40b4854315ee 0x2cd62038403074a 0x46c28085051461) (w 0x288c1c684dd023e 0x100c1d28b35091a 0x262c0498b19080e 0x28cc2724a23957e))))) (q (q (q (q (w 0xe2624683891633 0x9142098af50bd5 0x243c46087eb0ae2 0x23c57ac90b1066) (w 0xeb41da802b03f6 0x1940ea800f092a 0x47c090811b027a 0x195c48988a709ca)) (q (w 0x14242738a231222 0x17342ea85b30376 0x16ac2a383750712 0x59404985050a02) (w 0x196c32e8a290b62 0x50a59ac98b157e 0x2cd459fc4d70922 0x146c2f54b35957e))) (q (q (w 0x53c3608af50f2a 0x177412288d91662 0x20cc48788c10ae2 0x48408881d51216) (w 0x2cd427180fb023e 0x6ec2d985d50b9a 0x28a42d885ab02ca 0x196c45389131222)) (q (w 0x262c04986570cba 0x146e5118abf0e06 0xbbc2c8817504ad 0x6421181d50772) (w 0x3c1ba806b00f6 0x121c223843b0d2e 0x17542e685d3091a 0x138c0b280530a8e)))) (q (q (q (w 0x4fc2d885ab09ca 0x197432d851b1452 0x24c5118a030cae 0x139200ccabf1316) (w 0x27ea035c123088e 0x108e24980270a2a 0x121e0bc864d13cd 0x146e2848a1309c1)) (q (w 0x164625980d70929 0x1c0e30585b31659 0x1a72243c48703b1 0x2b3c273898b8c4e) (w 0x12bc3af87b50a4e 0x288e09184e09427 0x12341c18a4d1525 0x293255fc3cf080e))) (q (q (w 0x2bd620384dd0706 0x1a62596c79d0f11 0x81a598c69f04ee 0x81a59ac1f103ea) (w 0x1a7c5a0c1ef03e6 0x69c1034b43966a 0x69c0128192968b 0x2bd25a3c2070416)) (q (w 0x123408f811b10d2 0x21a61c684930286 0x284a432c51310c9 0x15641aa87730fa2) (w 0x34c4474773950e 0x204c3f787730302 0x177446e814d029e 0x24c50d810b106e)))))) (q (q (q (q (q (w 0x14ac46288ab01f6 0x144c5158019125e 0x604105888e950f 0x53c40987ef0ee6) (w 0x20dc2ee88dd029a 0x14ac5438057021a 0x24d4496870d118a 0x144c49788ab1456)) (q (w 0x197432b80190126 0x219454080fb06ee 0x82a2eec4930286 0x1de2386c0d300ae) (w 0x1a8c2ac828d0322 0x102443485dc8323 0x1776049838d0806 0x2174484838906e9))) (q (q (w 0x1b4426e85010a0a 0xe2624680930bba 0x1a7c34c82770c99 0x13641b785dd87de) (w 0x24c36883d71212 0x16432d86570032 0xdbc1f685dc8ee7 0x640498a3507b2)) (q (w 0x212a2eec65b0cae 0xe3442ec00f01ca 0x1642ee811b0ee6 0xe2624981430712) (w 0x1c24432c24505b5 0x1e2410386bb110a 0x176c2cd81db0bee 0x1a6417a85b303ee)))) (q (q (q (w 0x12544dd846d0d3a 0x64351800701c2 0x24c51f812101f6 0x136c3b98405078e) (w 0xeec02c85dd09b2 0x3945514a2b8712 0x46c515885c946b 0x225a515c0590bba)) (q (w 0x176c0ed85f7040e 0x11b434e869903ee 0x21c456e84951376 0x48400c8a2b150f) (w 0x10141e38093147e 0x177426c84db0ee6 0x2252515c38900b2 0x176c0ed85f7040e))) (q (q (w 0x11b434e869903ee 0x21b456e84951376 0x48432e80190a56 0x10141e38093147e) (w 0x177426c84db0ee6 0x2a1c515838900b2 0x24c51f81210032 0x136c3b98405078e)) (q (w 0xe2402c85dd09b2 0x17dc103889a9457 0x1a640fb85db03b6 0x12544dd846d0d3a) (w 0x196c00c887915ba 0xf1c0498a3f0242 0x136426d8773080a 0x2a1e1c480590bba))))) (q (q (q (q (w 0x76c2fb82071105 0x1a7434c81f70bb6 0x2b7424a89bb08da 0x10145438a2b109e) (w 0x136c51f8773078e 0x1642ee812109b2 0x17761c480190126 0x222a3b9c513111d)) (q (w 0x16c5a3877313ea 0x50c07080df001e 0x1e123b9c65d0bba 0x2c51a484f8f92) (w 0x50c06f80e10ee6 0x124427245dd8bba 0x6f40b547738286 0x1b9c36b862d0af2))) (q (q (w 0x1c143548acf0ce2 0x1b0435b872f0f6a 0x64437a86f706fe 0xaa40158181051a) (w 0xdd44078397076a 0x11ac28284970966 0x11d435184dd092a 0x241c477885b0022)) (q (w 0x1974485852b1212 0x2baa0c8c245080e 0x1a7446c8627029a 0x1c1c16d82f505f6) (w 0x1e9436086b90f6a 0x109c59f86110f42 0x20cc29582450322 0x1a8c486890b1182)))) (q (q (q (w 0x229c32e80190126 0x196c48886571226 0x384088812101f6 0x1dcc08f811b154a) (w 0xe242ee84070da2 0x292c1548b128323 0x140421f84dc8713 0xa4386888c876b)) (q (w 0x138c08f812113f6 0x24c48d8a4d0dc2 0x100c1d289d30032 0x14540c88a03080e) (w 0x189413582528967 0x119c22745dd8d3a 0x1b4620d84048d53 0x8243b9c5f70bb5))) (q (q (w 0x5e413781d90d36 0xe245908a128f43 0x95c3018653163a 0x101440884090f42) (w 0x3c21180d9004a 0xbbc178823d014e 0xf1c00c80930d46 0x22a4064891b079e)) (q (w 0x12cc43081210286 0x64428a8a0313a6 0x56420e8a4c8f43 0x188c06c840509c2) (w 0x29c12b800f0846 0x4840a1891b079e 0x274c259851510c2 0xcac19281911406))))))) (q (q (q (q (q (q (w 0x108e04987a10642 0x26ee06c80d5001d 0x56435382250411 0x108c56089bb1596) (w 0xcac1908a5f145a 0x22a43d08329064a 0x6404981210286 0x274c50184b3079e)) (q (w 0x108e0c8851510c2 0x604353c0d31119 0x185435447a1963e 0x142437084e10d3a) (w 0xd2417a82fb106a 0x1e8437a86c10e2a 0x24c3518a2d1596 0x3242118a6f0032))) (q (q (w 0x21844dd88111152 0x12cc4e98a03079e 0x16824fac1910a2a 0x943534a2b8a56) (w 0x108c00c86a7801e 0x274c50183cf10c2 0x28d60c885150966 0x2a1e588852b1639)) (q (w 0x16cc34d8627159e 0x1b043da859f0b42 0x1bdc35b87850dea 0x10142048a128def) (w 0x2d1c2a583851622 0x293437b81bb111a 0xeec0498a350dc2 0x22a448d8019123e)))) (q (q (q (w 0xf3c43089bb1022 0x145425989d31406 0x1bd637a86c10322 0xd5419881db1651) (w 0x24c35187a10dea 0x3242118a6f0032 0x21844dd88111152 0x12cc4e98a03079e)) (q (w 0x1bd628a819113ea 0xf3c37a811b0d4d 0x644e98a030966 0x644211851510c2) (w 0x1bd62d9869e8d4f 0xb742cf86f785ea 0x1c163c287050d46 0x10140bf87731661))) (q (q (w 0x2d0c10380290312 0x246c0dd888d0e1a 0x62452f478590c2 0x9dc446870d1686) (w 0x1e242cf85b30d32 0xbd416e87090d76 0x46c00787850d46 0x280c1e383cf10c2)) (q (w 0x50c07d89d309b2 0x247c2118a6f0d4e 0xeec00c81910a2a 0x22a23d0c0930966) (w 0x1b9c58e49bb959e 0x53440889bb15ca 0x1c2416e82fb145a 0x189c2cf87890d76))))) (q (q (q (q (w 0x1e8434f869d0b66 0x1e1438286b70f6e 0x44426c800f106a 0x1a9c0a180fb0236) (w 0x247c430842314de 0xeec1e383cf0a2a 0x6444e98a030966 0x64600c80930d46)) (q (w 0xa32211c6bf05b1 0x642259c6b90df2 0x83430046a7945e 0x1aee237869e8d6f) (w 0x1c8c373c7c10e7d 0x10341b384370df3 0x1e942938aef0c22 0x1b0435c875f0f6a))) (q (q (w 0x1ae628987830f0e 0x1c1620985711615 0x166c44282450d71 0x17ec1aa85b305e2) (w 0xecc3828899155a 0x12bc24a8487072e 0x139c2808a4d0552 0x5641dd83fb07fe)) (q (w 0x146c27284e1100a 0x46c223852b01ee 0x22443f18add0122 0x2a8c44b88931112) (w 0x212c44d889d112a 0x27f403e808100e2 0x144c57184b514e6 0x1a9c32b865d0cb6)))) (q (q (q (w 0x660c880190126 0x1c8c049c7c10e6d 0x28ba07bc3670786 0x660c8801908ea) (w 0x64603e80811545 0x1a721e1c56f0ce1 0x8342f743ff8642 0x146e2da868e896b)) (q (w 0x50a353c2a911d5 0x50a35cc07d004a 0x16d42f7470989b6 0x1cfe3dd87768e6f) (w 0x15623bbc307105d 0x20420147838a56 0x1e1e01484068f0b 0x8ea3c4c11b0285))) (q (q (w 0x6cc2c947a182f2 0x221a3d2c5fb0bfe 0xe9c1ba486181a6 0x26ee2328374874f) (w 0x19ba4fac2ef1179 0x14ac4724a03894a 0x215c56e4a1391c6 0x1c0e381859a90af)) (q (w 0x3a516c081080d 0x1f1434748039006 0x1e542f746c18d82 0x428c8722945f) (w 0xc4016851986ce 0x3a407580b9016a 0x8fc1218ad48e47 0x1a5413b86508487)))))) (q (q (q (q (q (w 0x5b60b6800e8ca3 0x20d2236c46d0d31 0x223a51ac9170206 0xcf2537c88d0a2e) (w 0x14ca560c69504ee 0xdc1ba45338a86 0x29ac290403782ee 0x2b563b4879e9597)) (q (w 0x227a56ec3cd0801 0x1abc0b54ae58d3a 0x13941f684e08d5f 0x15a62b48a2895d7) (w 0x267e352899f0cdd 0x26842904af58c52 0x2c4e3a987d29617 0x13b458fc6a50996))) (q (q (w 0xad40754b218a26 0x197429a4b29805e 0x7dc34c45358cb6 0x137402c83d6967f) (w 0xc441a44b4989c2 0x28ee51d83489697 0x1a925a6c12105dd 0xb5c3084b4f931a)) (q (w 0x1b043a84b518b42 0x122c23946c18996 0x8d42fe448b891e 0x2d562da859a96a7) (w 0x14925abc5850c01 0x14625acc48314a2 0x1802214c4330852 0x9dc17645198ade)))) (q (q (q (w 0x264c3384b5b84de 0x26b24c9c571095e 0x2d7e2158b5d8482 0x82a5b0c4ed09a1) (w 0x1442014b45968a 0x285c2904b6380b2 0x1c4c39c4b65899e 0x2d9e00083c50d66)) (q (w 0xf245b4c5d30b55 0x2b5656a876696d7 0x2db62b9840f0bd5 0x1a924e3c9c7051d) (w 0x263c29047d78fae 0x12bc290498f8e8e 0x2dc62738b0a96df 0x2aae3528aab0e95))) (q (q (w 0x2c2a5b9c7d30d49 0x7c40ea4b7589fe 0xcac4144b7793b6 0x2de627684ef113e) (w 0x2c2a572c4ed15ca 0x139c5724b7b89da 0x1f1c3e487d295cb 0x2df634487d38d4a)) (q (w 0x1482396c72d06cd 0x1f1e3e387c90ec2 0x120a5bfc4ed0d12 0x1dec3a185590516) (w 0x1d9c3af87690fa2 0x2e0e29485b09703 0x154c3528a490ef1 0x2e0a524c8990ae2))))) (q (q (q (q (w 0x26943384b8383e2 0x225444c85710aa6 0x2e1603b8142934b 0x154a5c3c4090a45) (w 0x27dc34449bd937a 0x18fc44f84ed0a3e 0x14c5bb4b898c4e 0x221a5bbc6210b62)) (q (w 0xc1c17e88290292 0x1a3c17a82ed110a 0x147c3b387690f9a 0x10942e6889f09da) (w 0x2ddc31285a500e2 0x16cc4258ab31712 0x1004204840706de 0x19c25bbc653072a))) (q (q (w 0x29bc5bb4b898552 0x147a5bbc88f0cb6 0x1d2a4cec7cf133a 0x74c4ed474b8ed2) (w 0x2e3635f87da9717 0x222a5c7c6a505c2 0x2c664258b1916ee 0x227c31385b316fd)) (q (w 0x196c537888f0c7e 0x2dde329865b1566 0x20a43b5871f1695 0x51429088870d5a) (w 0x22141a18b7f829a 0x2e46276888313b6 0x130c02a80ef0285 0x194c44e85a31722)))) (q (q (q (w 0x1ab40ab87e281df 0x1ed42f586710826 0xc844424b918f2a 0x1a945c9c8870686) (w 0x1f3c5a7c883169e 0x15c45c88b958fa2 0x227c2e6869d1132 0x16cc260846b01de)) (q (w 0x194c44e865b112a 0x2e460a6888681df 0x2dc25cbc3d11115 0x28444284730686) (w 0x2e5c425800f13b6 0x223c07786251106 0x2ddc312865b14de 0x1bfa077cb190b46))) (q (q (w 0xaa44e346ff8e42 0x2acc0774b71819a 0x28ca077c6530cb6 0xf344454a339096) (w 0x3be58c80ef172f 0x2c6620180230801 0x2e041bb8191080d 0x1d9c3b487d90d4a)) (q (w 0xc58c84090a3e 0xddc4de47d9800a 0x1024212806d080e 0x226444585711632) (w 0x2e0618382da937b 0x1d225cccb191115 0x13723a4c4830f3a 0x2dde2378b77172e)))))))) (q (q (q (q (q (q (w 0x2e6e2f58ad50a3d 0x2b945cd84091731 0x14a42d881f103aa 0x212c44c89bd0ae2) (w 0x2e6600188950b66 0x6440a18027080d 0x18942d881d505d2 0xc42587d90a52)) (q (w 0x26344434b9d800a 0x2dfc5d0c14d173f 0x22545ce888a96ff 0x227c27685d11106) (w 0x29bc5598b990b9a 0x2234329889d16ee 0x223c1b780ef0cb6 0x2e760a488289733))) (q (q (w 0x26945d1c14f0d59 0x1d741bb876f0a62 0xd9c036872b080a 0x103c209840b0fc6) (w 0x224442488890812 0x227a5d2c8990b2e 0x139c2768ae50bba 0x15c45cd45dd9096)) (q (w 0x22542d98899174a 0x2d8417a878c974b 0x1f443e687510d1e 0x14843b3875f0ed2) (w 0x194c5598a6f111e 0xd0c585478d8cb6 0x173444f878d110a 0x169c1ea85dd174a)))) (q (q (q (w 0x2acc5cc83bb0b46 0x11541b785b30c06 0x227444180050006 0x223c0778b770ca6) (w 0x177a2eec65b14de 0x16cc44989bd1706 0xba40ea478d912a 0x22124dec6210b62)) (q (w 0xbd41838b8385da 0x1da43e6868e9733 0x102428f8ba78ece 0x222c26e84e71632) (w 0x26f431285a51732 0x64559878d0ba2 0xed4281889f1052 0x16cc42584e509ba))) (q (q (w 0x227432d800306de 0x17740778b770ca6 0xed611a835881df 0x19642ee8b9701dd) (w 0x1776329889c81df 0xe523c6c0710fc5 0x222c4dec4011632 0xfd41f7865b16ef)) (q (w 0x196444980ef06ea 0x2e6650b852281df 0x2e0e17a82fd1705 0x2e962898ba51115) (w 0x1a925d4c1211109 0x1d743d749bf937e 0x98c1b386390e56 0x17ac33586710816))))) (q (q (q (q (w 0x15c43ca87b516da 0x2eb62b885529757 0x2ebe3b18a410901 0x1f44204875f0a3d) (w 0x2ece13b82ee9763 0x2ed61f783f516ed 0xf442768ba5001d 0x7c42ea85b1113e)) (q (w 0x2e545d54ba59096 0x2e942ef867f0d3a 0x22444448ab31116 0x227444c85b31126) (w 0x11944478a6f112a 0xdd422a8443087e 0x18543018893176a 0x196c32c80ef0c3e))) (q (q (w 0xeec4de44438ca6 0x1d5428f84cb0812 0x1d1c3e887bb0ebe 0x2dfc40247438e86) (w 0x220c3a18481019a 0x2acc44584ed111a 0x10fc4478a6f113a 0x17342e7889f06ea)) (q (w 0x196432d86530886 0x3be44980ef084e 0x2ea2221c63d0d31 0x294428f47438686) (w 0xd9a537c4830e8f 0x7a42e4472b8e56 0x2e564c8866a96ff 0x154c2ac819d0b05)))) (q (q (q (w 0x26764ce86a4974b 0x221a37cc6f906cd 0x1da43ac4ba98696 0x2eae09284e48eb3) (w 0x22625c6cb8d0d49 0x292444a4bb5936a 0x2ed65da88949493 0x1024209878d0809)) (q (w 0x1f3c3e8875f0a3e 0x226452486a506ee 0xd0c44247cf89da 0x2ede28086988fa3) (w 0x26f420380710849 0x16ac02d83d49773 0x1d8c2904bbb8b5a 0x2e3416d4bbd89da))) (q (q (w 0x22545d68898971b 0x2f064c48348977f 0x1a6444f4bc38ce2 0x5fa5e2c4e709da) (w 0x2f1e5a985fd0462 0x1d224d0c9a10a45 0x2efc4d28779050a 0x1a9458984ce850b)) (q (w 0x9c21284048e93 0x9440c88143029e 0x189402d8b8b05d2 0x10123bcc5ad0b56) (w 0x2d8403e87511762 0x16a417980fb1502 0xa141bb8bb90776 0x22143bc85290c42)))))) (q (q (q (w 0x212c4c68343110e 0xdbc559888b1106 0x196c4468653113a 0x2acc5bd84ed01de) (w 0x2e4a142c65b0ca6 0x29243a8c883131a 0x279c17181d48ef3 0x16b42d5862500b6)) (q (w 0x1ab45e14b8b8d36 0x2c4c2684b93910e 0xc844428103169e 0xddc5dc83bb1726) (w 0x1d445c585290ef2 0x142c17a84e71052 0xa1444f869b0d32 0x212c44c85711116))) (q (q (w 0xdbc44e889501de 0xa1632d86531566 0x15523bcc31f05dd 0x1dec3de86710506) (w 0x16a43ec8a808507 0x5fc18d82ed05de 0x15bc2fe8b530462 0x212c29486210506)) (w 0x2acc44e888d1126 0x2634443865b0ca6 0x1dee4418343110a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(12,95),(27,954875282531164297),(53,986406529451647123),(73,3187019),(89,8892357580805304344780),(105,8633913992245169733770),(114,11745386638),(119,1094505017351143598),(123,247615211787412703327658983434),(155,76170997632377407489564826),(182,92918531571846),(200,113809252540554),(210,1135028616293875868),(289,16616688732438838669006218255830958086),(321,1059713247471715549821366951991),(322,332155970283568113375851987151867089764443),(357,136352328261784),(359,136351858401432),(413,76171218835662161023672476),(452,9150548897406420197431),(467,1026940026280837319),(474,1085473625686343849),(481,1693481561116835896),(511,1139544860908855483),(524,1026937277300465809),(529,15975159623998677336106),(532,16617195862012035563948733504382124038),(545,1139547611231781084),(566,1139540462862541013),(579,42041866003513379682089702459127906442),(581,73752592532275843088703636),(601,15532437764030356406310),(602,1657421977235587152),(609,129207784136843),(652,132505111232617),(653,14020088508102268911676),(665,128658297348258),(666,125359561040034),(692,133056142303399),(712,68916704763853643288092819),(740,2515288693821595292415957181939756),(750,16308879480),(808,9150688567827801735357),(827,120960977617083),(851,9150449786876590481433),(852,1103514963975757970),(853,1116976274834137143),(854,105564794200121),(855,2312442300355490579888528234397714),(858,15089887040847405711394),(859,132506722107441),(860,113810661916807),(861,1139545411738575036),(862,2842939),(863,3547451),(864,309517654286876930768894509116),(868,3514641),(869,1058466322848465038),(872,1085481323140268174),(880,120960977100942),(883,3187027),(888,3186995),(890,139102986403949),(891,139102985756733),(892,12507342888122402275394),(893,8892393606303452627088),(895,3547447),(896,11548112178695171801122),(897,7505387898412235848170025041674314),(898,36574175471424535953604625),(900,986404330495197326),(902,8633913992245169840270),(909,3023169),(911,3547457),(913,3122240455364105195389349438561857214248787978),(915,1058448728514674830),(917,14831632641409805779010),(918,15052993570294320398402),(923,13577366650333239574576),(927,3449191),(929,986383986308145207),(931,1544786355409322064),(932,3468402267056396288026),(933,3514711),(936,139100905914431),(937,3416411),(940,3514715),(953,71637488915328902368731308),(954,129207784038539),(955,7084252354570109820987),(956,869297544366366874),(957,4772690266993981108062615218040001173557837887),(961,13208386729563971436582),(962,114363102478511),(963,932356184748441735),(964,120406590775438),(966,113811131588624),(971,968387732895555719),(973,9335115470669551730844),(976,8855301946026721869968),(977,3416435),(978,74962293209726508034818248),(995,209463274078296),(997,963854992854335627),(999,326709291747869370129149114107672511840318),(1000,102266258841655),(1001,25569247294),(1002,28186492990),(1003,28454928446),(1025,684627416971264024),(1063,3416427),(1065,14020088512500852293692),(1067,968379483135492160),(1070,80273879416966),(1072,70729244834940910874738752),(1074,94904919870141509616984090),(1076,76472638732917312979525774),(1088,1171591),(1207,13429788191944845393964),(1208,864786795631353905),(1209,1026940026280878284),(1210,113813011112078),(1211,3383655),(1212,1117019161626460249),(1213,14351864145614343323654),(1214,13825409110),(1215,1117024659184681049),(1216,932357836364718222),(1217,932357836364963985),(1218,103366643826715),(1219,3449209),(1220,3088705),(1221,139102986403957),(1222,11677474879),(1223,188572553150552),(1224,3088737),(1225,36574175471425634928361497),(1226,4464634535077439209528),(1227,13872496542763753201752),(1228,27716730942),(1229,869297544769151147),(1230,423388948413939774),(1231,4464634535077439062072),(1232,51683221176382),(1233,51682952740926),(1234,594280738511622300216936939576),(1235,3383611),(1236,2892091),(1237,1080990364070625361),(1238,2028448957264014187371642338213922),(1239,3481959),(1240,1914086473058533414),(1241,25300811838),(1242,36574286196931022201487422),(1243,1855549574715605048),(1244,1058466873409683663),(1245,1026942225236984008),(1246,8486466158589753508040),(1247,24763940926),(1248,517521505822737438281596846215),(1249,1080983767806247005),(1250,28723363902),(1251,3468267139824309649430),(1252,113813010628679),(1253,8855139778499468304443),(1254,1585329197550338065),(1255,113811266068646),(1256,12482781247),(1257,14631485535),(1258,12987489730266156220496),(1259,111225640025567413313937456),(1260,1020099166546584232057572409392),(1261,1094477525801844870),(1262,93696215424967663082160166),(1263,9150634524630796533927),(1264,96718677547956825963823152),(1265,596757225119620152176533700742),(1266,8707921645472109117579),(1267,139104596893867),(1268,2629947),(1269,1139543212648366288),(1270,914316493377454108),(1271,1121528814205984944),(1272,1139543212648317130),(1273,851266649557827642),(1274,7084396498901283635258),(1275,3121505),(1276,117659489394774),(1277,963850593868234838),(1278,1171510),(1279,1134987380043858044),(1280,80273946492982),(1281,13872496542762007986201),(1282,1441187618913476656),(1283,3514721),(1284,2892097),(1285,28413151322177056641876016),(1286,3449143),(1287,37783211921949166332772408),(1288,1715907196317302832),(1289,8634112159971199967296),(1290,3383643),(1291,2892123),(1292,3416379),(1293,981864992377716826),(1294,1134987379708313724),(1295,864771402066083904),(1296,837749804301860922),(1297,990912328639144083),(1298,1139531116141191322),(1299,1062978719844098255),(1300,16242229475),(1301,13355960682153647882282),(1302,113813011087535),(1303,1855545176132026416),(1304,7822338331537795268742),(1305,120408201453702),(1306,8043744272225300602907),(1307,13651108582383788974135),(1308,3383607),(1309,36574286084320138648584248),(1310,2629943),(1311,16980418780),(1312,3449175),(1313,3383639),(1314,3088727),(1315,80273610948662),(1316,594280738511622300217339592766),(1317,1117010368217661497),(1318,1139536064883155144),(1319,136353803870262),(1320,2892119),(1321,3416445),(1322,113811198787734),(1323,7896075762191498395706),(1324,7121294495598213537916),(1325,936862532081139847),(1326,113811266068650),(1327,963869287847886934),(1328,14315123807345938333762),(1329,58337607614452419158810748),(1330,16980418748),(1331,1135006073687965820),(1332,1139516821147631770),(1333,1589806406750928944),(1334,120409073827982),(1335,28413151358217949496786966),(1336,16710811702),(1337,1171595),(1338,102814740168794),(1339,1058448728581857446),(1340,96217603424395),(1341,102816082477195),(1342,12886073408),(1343,12886073407),(1345,1062978718233223343),(1346,1085473625686343855),(1347,65977879126102),(1348,209463139827792),(1349,193520221216848),(1350,2842967),(1351,12654889823513367691290),(1352,968388282987126926),(1353,990912328639307915),(1354,1134992872366907451),(1355,423374103261970480),(1356,4612109392530649776157),(1357,8486340029205837258813),(1358,8929061886975671803965),(1359,1135002774078496829),(1360,13208413754460270542886),(1361,95667310641286),(1362,113259496685702),(1363,932347939015483531),(1364,74962293209726508034556072),(1365,23019110462),(1366,132505715417264),(1367,8855414550312466382990),(1368,3481969),(1369,136353804566617),(1370,129206173802669),(1371,131955691233424),(1372,3383659),(1373,11806461178467313967152),(1374,1040445877024571527),(1375,76472970792329436642525323),(1376,9039899997201130422428),(1377,3449203),(1378,70730204169238078947442826),(1379,8634058125027579117706),(1380,3383667),(1381,28413151358205853660839984),(1382,8053768246),(1383,1693419988129865753),(1384,76171219020309195453202601),(1385,968388282986643591),(1386,3023201),(1387,9298023808193998979225),(1388,968387732895285383),(1389,136352328261805),(1390,1058466322915647686),(1391,8634062630277010899082),(1392,70730241067212230855090314),(1393,1053960524130279514),(1394,1098981125093302363),(1395,4464634533977390506009),(1396,64987400504012844940984455),(1397,120410617782426),(1398,1116998822876577960),(1399,13872496542212319518776),(1400,1139543212648317098),(1401,1697925786780794940),(1402,37783396492988639521259576),(1403,136904500338850),(1404,1589837195895308344),(1405,102816753819802),(1406,1135037413930401964),(1407,76171219020335036056862892),(1408,14429339750),(1409,7651246166),(1410,3121529),(1411,8892375592454631850127),(1412,8486466158039661658246),(1413,51683221241918),(1414,1860050425496748082),(1415,7651115062),(1416,8053899350),(1418,117657945956491),(1419,136905438937174),(1420,114363102478471),(1421,16711041110),(1422,8053997654),(1423,3468402267056396386366),(1424,562999986703908926),(1425,986405976340021387),(1426,1860046026913366058),(1427,8633913993345017069706),(1428,84629271881429188815798289),(1429,72543482209186732198461582),(1430,3481963),(1431,96216797241383),(1432,139104060407989),(1433,896313094615187591),(1434,130303873360014),(1435,1058448728581857422),(1436,1139544862318485724),(1437,139102985822269),(1438,9335079442422691348680),(1439,1139544860908822701),(1440,103915594293390),(1441,1139531663749259406),(1442,96218677321870),(1443,8486290497310544814222),(1444,8634067138824709456076),(1445,11806479192865823457309),(1446,120409141239986),(1448,7505387856700126030729720984199195),(1449,1085497268139204777),(1450,13356005721448725102666),(1451,1121528813870252208),(1452,3468384250458729398294),(1453,134702725243050),(1454,156546505837489599997375281427295467012130),(1455,1282428976319317288370401428343151755761352738),(1456,12765709900643585048602),(1457,114363102093451),(1458,3468402267056799105050),(1459,262466260686382163557678661638),(1460,1139539913509281994),(1461,1139539913509298381),(1462,1657386792527913033),(1463,1585333595596881945),(1464,36573474423075646063656985),(1465,27918057534),(1466,563001636373905437),(1467,8486466158589417947310),(1468,851283145587925083),(1469,563001636575445054),(1470,4612208495364099768382),(1471,2515288693821595292415957181939761),(1472,94905288805022433448009754),(1473,6567824610042640343101),(1474,113809789468811),(1475,193528073011292),(1476,13872496536165005320217),(1478,3468267142023601340442),(1479,3468267141473241481242),(1480,11678195776),(1482,1589837196700745816),(1483,129207314768046),(1484,190771576406096),(1485,34156139369259239916372048),(1486,12953436188),(1487,12886327359),(1488,11678195775),(1489,95667243393081),(1490,7302553858654636807934968194465862),(1491,1589839395187032124),(1492,11806780993964241027120),(1493,986403780672577675),(1494,13208413754460270772294),(1495,13023824702788267032598),(1497,1103484725191131290),(1498,594280738511622310112944390206),(1499,1139544861982810325),(1501,8707921672962785788108),(1502,1891580569281323096),(1504,1697892797807820856),(1506,1099008063128182875),(1507,72846488539944669513416866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457737,get4 s2457737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d4c11a81b506b1 0x72c171824f02fe 0x22143bd85ad0c4a 0x212c4c68343110e) (w 0x17f23bdc8831126 0xd34338820d0ade 0x20123ecc8870d5a 0x19c41548a81829a)) (q (w 0x1da43bd89c49627 0x222c276851f0ece 0x224c3d288950812 0x194c32d8ab3050a) (w 0x15bc589477b81de 0xcc4197817f16a6 0x1da438e87bd0fb2 0x1d44273851f0ece))) (q (q (w 0x1dec44f869b0d32 0x212c14287a50812 0x227444180ef1126 0xa1632d86531566) (w 0x26723a8cb9709c9 0xf3427389bd0812 0x1d443a1888b1372 0x196c3298ab31106)) (q (w 0x1f3a142c285111e 0x1d9c44f87690506 0xfcc294851f0d32 0xf244de85ab0812) (w 0x22642b88bc51116 0xfcc5bb4283912a 0xa0c44783cb09ba 0x1e9420b888a8507)))) (q (q (q (w 0xa141ba8ab30506 0x196c44180ef1126 0x227a141c653113a 0xdd4447863f177a) (w 0x1eec44583c9079a 0x189c44989970f72 0x15bc5e386ac850b 0x1eec3dc866b0cde)) (q (w 0x222c1e6888f177a 0xdd4321863f113e 0xa1444c87a507d6 0x189c30985ab1566) (w 0x3bc449884b0506 0x64329889d112a 0x15bc33542838cb6 0x190e32c8282850b))) (q (q (w 0x28ea3a1c7431105 0x5a429947518566 0x63e0b1818e8a67 0x19320cac1630329) (w 0x1524327464d8a92 0x14de0b485368c9f 0x75212bc16704ad 0x5940eb41d582ca)) (q (w 0x76e0b281da83af 0x64a0ecc16503b1 0x15144ef419382c6 0x192e2a4864a8ecf) (w 0x94a12ac16704a9 0x151c2ed425382ce 0x16562a285948bb7 0x164a2efc5470bbd))))) (q (q (q (q (w 0x1dc0c845938a8a 0x1da60b48af68323 0x19423bdc165164d 0x5a429a465188de) (w 0x70e0ae81c28a6b 0x18e22bfc53d0afd 0xd741e246398a82 0x160629e8580878b)) (q (w 0x18ea2c1c53d0b05 0x150431b463b8a82 0x92e0af824a8c6f 0x172a124c15f0491) (w 0x14fc2e345cb8a7e 0x10e61af84388b8f 0x70221bc35f086d 0x56c0c341c182ba))) (q (q (w 0xe061ad8380830f 0x14ba1bfc35b06fd 0x584296452f82c2 0x14c60b085308a5b) (w 0x2d823b9c5470ee5 0xe1c4e047b98a26 0x1f3e19f89e08f77 0x298a3ecc34113b9)) (q (w 0xe24492484b94b2 0x3960728b468713 0x2d9a4cec0771645 0x274c4ea49c186ba) (w 0x275628a8b5893a7 0x10a24eec51316f5 0x1454537442986be 0x27862898b6493bf)))) (q (q (q (w 0x2d7a243c165090d 0x1ac40004a5986be 0x635980008d63 0x5aa359c6d702d5) (w 0x1b6c0b546d78db2 0x1b6e36e816a8db3 0xd9a0b5c6df02d5 0x1ca41b346dd8e4a)) (q (w 0xfa639d83e886cf 0x1b4a352c7db0d49 0x1e7436346d38f92 0xfa63ce83e88d8f) (w 0x1b52366c7210d99 0x1f043b646d58e42 0x1c863e0872e8dbf 0x1b8a367c7c10d9d))) (q (q (w 0x1f0437446e38f82 0x1b5e3e186d68dd3 0x1b6236ec7c30db9 0x1e4c39946d98f66) (w 0x1b6e3c986da8e4b 0x1d021b3c79306cd 0x1d7435847298eba 0x1cae3ae872a8d63)) (q (w 0x1bba361c7130d85 0x1c4c38846ef8e26 0x638980008e23 0x3a0b1c163001d) (w 0x5a4007417182e2 0x5960b2800e82d3 0x3a0b3c167001d 0x2164007416f82de)))))) (q (q (q (q (q (w 0x1cbe436800e8e27 0x3a399c879001d 0x209c007473b90ea 0x1d7643e800e8e83) (w 0x3a3b6c871001d 0x1c0bf400f8fc2 0x2e005817e800f 0x14ba006c00d02fd)) (q (w 0xd84296417f86c2 0x14be1b085308a5b 0x14b20bfc53b02fd 0x14ec297452d8a76) (w 0x14c62a185368a5f 0x194229bc1ad0ecd 0xfd43b946518a92 0x1dce0af8a588ecf))) (q (q (w 0x58a3c9c3770801 0x164c300479d8052 0x1ece57e81f502e6 0x2e023e0c3431105) (w 0x1c0b347c38206 0xbec1a447c98016 0x1f860c884048fb7 0x26b2413c3f70bfd)) (q (w 0x15e44d64859873e 0x15c0ec486d8aee 0xbbc0f781d890e3 0x24056887585e6) (w 0x21f64cc871490f3 0x12024dfc9bf0bdd 0x26f252cc66f148a 0x109c3124a63878e)))) (q (q (q (w 0x100402a83d894df 0x7d457e4af7880a 0x1f5a589c5fb0c02 0x225c44c8b55165a) (w 0x1a740fb85da9647 0x2d1e08782ee964f 0x7625a7c30f0d69 0x21f41a64b5980a6)) (q (w 0x2d8638a8a0496bf 0x15bc1a689890ce1 0x2d962ff85fb041a 0x2c00680071545) (w 0x2dde154899e96cf 0x26b25bdc005024d 0xc8434f4b81837a 0x26fe2da89be9717))) (q (q (w 0x95a52cc0cd14b1 0x2e4e17882ed0232 0x224c15d82c116cd 0x21f643e8348972f) (w 0x10123e0c7c11109 0x2ec602a8003072a 0x133a5dcc9bd07b2 0x2ef634687c30c12)) (q (w 0x16aa25ac5b30969 0x119c34e4bbf8b66 0xc44508868c9787 0x177a508c62909ea) (w 0x16ac2d88bc583e2 0x2f260668480978f 0x29625e5c02102c5 0x2bcc3374a598552))))) (q (q (q (q (w 0x2f36313860a95e7 0x2eea5e7c72b0efd 0x197444a4bd18b9a 0x171c395878e97a7) (w 0x4842714bd583d6 0x2d8c58c8aa297af 0x3745514bd989b6 0x18a444f45918b22)) (q (w 0x170c2e089ac97b7 0x16ec2de89ac97bb 0x28ee17e8a3a97bf 0x1914593cb270d31) (w 0x2f8e322869897c3 0x17f25e3c3cd178d 0xbf454b4be58ba2 0x13d40818bbc97cf))) (q (q (w 0xd3438d85f0977b 0x2fa613b869e8e37 0x1a6434f82770c99 0x2fae1f685aa84ef) (w 0x172a5f6c4090bf5 0x2fbe2d0859b03ca 0x1a7a5b3c89316cd 0x15fa5bcc4e716f2)) (q (w 0x14341ba457f8346 0x1ad43c8450d8a16 0x2fce51b888497e3 0x134a236c46b08d9) (w 0x67c3364b5196a2 0x1a225fac57d0be2 0x25c44ec4bf78b6a 0x20140a98151110e)))) (q (q (q (w 0x149427784af1052 0x7ac2e34bf98a46 0x1e920f5c6890d1a 0x51441445c78cba) (w 0xe942fd4bfb89de 0xebc2fe4bfd8752 0xd344434bff8bfe 0x19c413186389803)) (q (w 0x196444a4c038cd6 0x167c44b4c059136 0x2d22603c5b30b9a 0x220a604c5cd0bae) (w 0xa0630784810502 0x190a605c3ef07ad 0x30364498375087e 0x19ba607c11109c1))) (q (q (w 0x303a2bfc66b0afe 0x1df42bf4c11884e 0x26c21b457f8dba 0x16aa04dc60d0c16) (w 0x2a8a21bc5cf0796 0x13742718447022a 0x139c2228c0e822b 0x2dfa607c4ff1052)) (q (w 0x15c42f585f107ce 0xf9c1ee859a96ff 0x305635a87809827 0x14823e3c7c70d19) (w 0x7aa60bc3491412 0x26a0f5c72b0f1e 0x7bc0ea46f98df2 0x3066270869f05ce))))))) (q (q (q (q (q (q (w 0x29345fe85910929 0x9da2c8c8931832 0xf4c2c8843b09aa 0x28a42d585ad0796) (w 0x2fda2c8c5cd0cba 0xc841784bf78c52 0x1a7430e82ee9833 0x2ebe5d785208c3b)) (q (w 0x95a60dc2fb1595 0xbcc1788c1d84d6 0x25bc1b28c02983f 0x98c35a87910f62) (w 0x265c33881e9033e 0x1d8c55889870be2 0x15c428f8b9b0eca 0xeb41d989ea92df))) (q (q (w 0x1ebc4c38c028767 0x13a45bf872b0f32 0x25be2b8896f09d6 0x2e6e06e80d71545) (w 0x308627180ad089d 0x308e18e81cb05e1 0x9da612c4270c1d 0xf5c2714c278bae)) (q (w 0x267c59d83489853 0x30b614b83489857 0x140e283850306e9 0x16ac2d883f71789) (w 0x1b6437581c28a0f 0x1bae32b888c8db3 0x13dc27d8bcf0b01 0x148c29281a10746)))) (q (q (q (w 0x2ac450385eb0bde 0x166a2c0c7d7138a 0x109c1dd860b0d02 0x20a408884e109c6) (w 0x2e9c2914bc589fe 0x20a25e7c4ff060e 0xeec3814c2f828e 0x1c0e27084e3084e)) (q (w 0x30c644382c31009 0xdd2619c5cf0b55 0x300225bc4b9096e 0x25ca600c297172e) (w 0x2d9a4b9c46b07e6 0x308426e4c35835e 0x175455a869e9843 0x30de17e8348956b))) (q (q (w 0x2812089c11309c1 0xf2c5b44c3985fa 0x191c192869c96d3 0x1acc37481c09877) (w 0x1f54561860a8383 0x30fe0a387e2987b 0x31062ea83370d3d 0x2d9a621c64716cd)) (q (w 0x2622c335066e 0x22145a881bf086a 0x13ac2748b790e5a 0x168442488891122) (w 0x2b2a623c59b0b66 0x31044144acb85fa 0x1342620c4e709de 0x17fa624c521142e))))) (q (q (q (q (w 0x31144144c4b8812 0x313627384ef0d3a 0x1372627c6590a65 0x1e2a628c3f707de) (w 0xfcc1ba4c53940e 0x315e185834898ab 0x30d262cc3eb0bf5 0x30d62fd86010ba2)) (q (w 0xd6262dc5d90d35 0xeec3c94c5d863a 0x2ef61838bbc8f27 0x1012617c103185d) (w 0x132a62fc37700e2 0x290c50a847f0f26 0x141c1b78c208f27 0x125c5854c61978e))) (q (q (w 0x3de02580f698c7 0xe02632c3c71841 0x44e0873506c6 0x133c00a8049012a) (w 0x256240847f0996 0xd8e2138a3309c9 0x26824e0c1f103a9 0x1a45514c678812)) (q (w 0x24c1e2406980da 0x16aa049ca6100db 0x97c31d4c699452 0x26e2635c60b0c22) (w 0x2f22636c46f08ce 0x2f841ba4bc98942 0x31961b78c6497c3 0x2f8e5268be306e9)))) (q (q (q (w 0x30c2637c4130a45 0x2c2c2f484a1069a 0x26643af87150a46 0x29c1774c31852e) (w 0x148c205809298e3 0x24a639c4cf0092 0x133c24e84990092 0x24e50a87930996)) (q (w 0x132a3c9c3cd18c1 0x127424c875f18e6 0x2dcc58589990ea6 0x10c444488911132) (w 0x4641378bb298c3 0x2e5c11a867d16ce 0x189c33e4bb39546 0x31ce1a68689052e))) (q (q (w 0x1dac3b0871f14a6 0x24c1ed84ca98eb 0x1f146394093942a 0x31d429180930e2a) (w 0x7541068bb3110e 0x16cc2e8805313c6 0x100c58c836b0b16 0x26f42d585b10802)) (q (w 0x222c44488911126 0xd2a049c597111a 0x17fc0f5820d0d06 0x2ece2f085b307ca) (w 0xe54013801d01f1 0x2d9c1268190803b 0x22142d385d11706 0x9340344b8385fa)))))) (q (q (q (q (q (w 0x72c5b3823704f6 0x10145c185ad0bfe 0x16341ba80c1003a 0x195433c86730b16) (w 0xf2444987690cae 0x221c17e888505ea 0x19f415e8c348183 0x1a2454f80c10c4e)) (q (w 0x5344438bb30d82 0x148c402849d0932 0x1d843e28bc90a42 0x1d4c50a871f1482) (w 0xeec265875b0eaa 0x222c44488910126 0x10c444188930ed2 0x195c446859718c2))) (q (q (w 0x2d9a049c89f0caa 0x279c34d81d5064a 0x16b4339858d07a2 0x24c2e689eb0b56) (w 0x224c3b4888b18c2 0x319c2cb8657111a 0xdf406884848127 0xef41e08a6112f6)) (q (w 0x126430884cb048e 0x29045618753093a 0x14ac3ea8b731616 0x22442188093112e) (w 0x195444a88491112 0x24e32b888d1106 0xc8c61a864f0cf9 0xbbc34b8bc70a22)))) (q (q (q (w 0x75409184e5015e 0xea40298aa31842 0x100c58c836906d6 0x16ac0f889bd0802) (w 0x17ba060c3cd0b62 0x319c060423795aa 0x1da432b86551116 0x318c049888f1126)) (q (w 0x2f3433e40c19136 0x1f545618c3106c6 0xddc2a9888b1632 0x222c4de84010752) (w 0x1cfc44688951136 0x1eb463542478faa 0x12642a9836708ee 0xe5c29185210bc6))) (q (q (w 0x227c2d985b717c6 0xeec1e38b230b36 0x22244488893048e 0x14ac44686611116) (w 0x213c3ea8ac30e7e 0x22544cc875f16e6 0x91e44c889b112e 0x8340fa8c010cf9)) (q (w 0x30844f18b130d22 0xda41b5858b17fa 0x224c4de84011632 0x18c4120860c86c7) (w 0x227c2dd872b02d6 0x2f8c0c1837908aa 0x162c2aa855306ea 0x16cc0f285fb0ade))))) (q (q (q (q (w 0xeec1e3859b0b42 0x2244449824706c6 0x223444588491112 0x1f54561873f0a56) (w 0x1a9438f8b73109e 0x2e1c44d8897112a 0x223c06089990ebe 0x195432b88830126)) (q (w 0xe02049c89b18c6 0x306240847f002a 0x2c2a04ac4310129 0x14c20142479566) (w 0xd9e1e885b106c7 0x193e1dd854b18d1 0x6423adc3c91865 0x2a8a54fc9b9088e))) (q (q (w 0xd9c58c81d500d6 0xf342d585b103e2 0xd9e0568bd880d7 0x2e0e1e689b909c6) (w 0x2b423f81911391 0xf344dc84e3084e 0x2e1e4c885209393 0x2ece398840b0db9)) (q (w 0x16e42f681df0b39 0x1554395819b02d6 0x102c315862d0ce2 0x22645da8571081e) (w 0x14ac42488891122 0x1cfc4cc87b50f2a 0x22545b9884f0faa 0x2f3636e87308c57)))) (q (q (q (w 0x2ece2918bb306fd 0x2f725ecc36b0a1d 0x104c5fc4c01854e 0x1d7c35681570fc6) (w 0x84410b86b497f3 0x55c443834d1863 0x104c20587e30e5a 0x212444488910a46)) (q (w 0x223c5fc866d0c5a 0x1ed4291840900d6 0x222c4cc87150ebe 0x129c25588930a6a) (w 0x22642b884af100a 0x148a035c65d112a 0x1f1434481eb07ca 0x178444488910ebe))) (q (q (w 0x227c2cb86291332 0xfe42e341eb913a 0x109c58f45c78706 0xf445cd85c7092a) (w 0x16442d5888f0776 0x12ac24b81eb0b9a 0x1ac2578805094e 0x226c049889d1616)) (q (w 0x1ae44588930a6a 0x15c42aa80171765 0x222444888991492 0x26643af852b08ea) (w 0x129c25587d50e7e 0x7ae32e88951616 0x16462bc81830aa9 0x18342de85bb16b9)))))))) (q (q (q (q (q (q (q (w 0x19b22e3c6290d12 0xbb258fc55504fe 0x6ec4438b5d8642 0x16cc106859d069a) (w 0x148c20485fb0c02 0x221458f856f0cd2 0x1c54306823d048a 0x2dcc42787b50ebe)) (q (w 0x16442e3889f03d6 0x2c2c25584a70e7e 0x26643e287d51586 0x220c32e88950a56) (w 0x171e44888891092 0x107c03380870fc5 0xf840ef8401080e 0x166c2ce83bb07b6))) (q (q (w 0x1b5c36185bf0066 0xdfc39887350dba 0x154c2aa8377002e 0x16442e3862d0cc6) (w 0x12ac25384af03d6 0x1b1439f884f1616 0x14ac4cc87d516e6 0x220c44a806b112e)) (q (w 0x222444884750cba 0x24c44e888b1092 0x182414740679136 0x24c033824680d7) (w 0x29346368b3880cf 0x25432784ca810f 0x285452185970862 0x7ae54086ac8127)))) (q (q (q (w 0x1d8c4c3866f159e 0x2b3c44143e19106 0x1cac3d786368b23 0x171e09181908b7f) (w 0x193e132845f0b7d 0x1a455183d10805 0x1a3c32786888d8b 0x10141c386c48c9f)) (q (w 0x1392398c069083a 0x260239ac4490246 0x1cc403483750792 0x5c1bf47319126) (w 0xfbc2fd49818aaa 0x2e6e2318642963f 0xdd2059c4170165 0xece2e683b308da))) (q (q (w 0x12ea236c1af0c01 0xfbc3d944bb9736 0x94e13582528f67 0x1e9258fcb1f1625) (w 0x16245a947b38f66 0x2ece12882f29737 0x19c32d8653048d 0x16ac1f689ba80cf)) (q (w 0x3bc30a861f0d32 0x19c2077c8930c86 0x279c0ec42479366 0x187e17782f10c2e) (w 0x1d7c5218a150129 0x24c3af40958a42 0x1cac3d749b38a42 0x16745b680f69377))))) (q (q (q (q (w 0x1f5c591884f1562 0x2224448852b16e6 0x3de44b88990b6a 0x4541c68a9f080d) (w 0x13fc41484e7079a 0x222c03384ed111e 0x45407b8bd2822b 0x19c27684fb09ee)) (q (w 0x101a08ac89f1136 0x290c4e44b23871e 0x2e0c20485250ebe 0x2726445806709ce) (w 0x149433583a10afd 0x13822bfc75f0f6a 0x109c0894b838882 0x273424f858097a7))) (q (q (w 0x16d44cc875f0826 0x2224448889901ee 0x106c54840f7912e 0x10ec22383750322) (w 0xf1c2708893022a 0x13fc414811109c6 0x13b4447888b09ce 0x30fa08ac067113e)) (q (w 0x28ec44240f781ee 0x221c40288790566 0x50c0a481450322 0x120430780c9047a) (w 0x18a42bf8a431592 0x22442a58655113a 0x223407b85e11112 0xf342708427022a)))) (q (q (q (w 0x223c273811109c6 0x13fc414889b1116 0x19c27684f709f6 0x1e8c5e240f7913e) (w 0x225c2958b73109e 0x20a408884e3079a 0x13b444784e709fe 0x2aca21dc88b00ce)) (q (w 0x225407b85818caa 0x227c44d81150876 0x13b44478c0f01ef 0x44a08ac067113e) (w 0xddc3f041138892 0x14942048c1108fe 0x26644e2875f0e96 0x3dc0898115111a))) (q (q (w 0x223c27f88291116 0x19c273889f09da 0x10ee3298ab28227 0x3de07b81150226) (w 0x2b4a089c65d1119 0x11ca034c6c500d2 0x22745da86270912 0xdd421e80bd0cae)) (q (w 0x100c20283c90706 0x139c449806900e2 0x222c03384ef1052 0x27343f185250812) (w 0x1a644c89990ebe 0x178c2aa80170aa5 0x31ac263859b188e 0x225433f852b0c56)))))) (q (q (q (q (q (w 0x1e8c42789c50eb2 0x1ebc3ea873f16e6 0x224444c840f0e56 0x19c27584e91112) (w 0x1c4034889680e3 0x3dc4cc875f0a4a 0xf440ea4069911a 0x31045bc85ab0b5a)) (q (w 0x5c00040718b9a 0x15542a98791086a 0x15bc2e58b51037e 0x2de42fd81e5110a) (w 0xeec2eb859b0b42 0x2124444840115ee 0x178444784eb0cfe 0x2c208ac8970a56))) (q (q (w 0x189c11e848b0216 0x182c308843d017a 0xeec26384030322 0x16cc2eb859b06ea) (w 0xe0c2a9856f0bf6 0x1494204811506ee 0x1d6442787a30e7e 0x27145b987d50ebe)) (q (w 0x1c444b852b1332 0x44c44a8a2900d2 0x20a4446889b1126 0x139c07b888f09de) (w 0x2dfa034c88b00ce 0x227205ec51d0956 0x1e5405e81138cae 0x28a403888991332)))) (q (q (q (w 0x22442cb865d112a 0x223c274867f1112 0x44a05ec88b00ce 0xe0e44a852b1492) (w 0x5c2aa85710225 0xe6c530872106fe 0x222444888990706 0x223403384e909d6)) (q (w 0x22543ea873f0a56 0x2b945f988828707 0x36c24a842708ce 0x195c44e84af100a) (w 0x45420b841b06ea 0x14ac24b888f1126 0x131c5f74115912e 0x1e3c5d286630c16))) (q (q (w 0x154c1d1872b0efe 0xe0c2f0811506ee 0x1d6442787a30e7e 0x14ac4e28b730faa) (w 0x2f444b865d112a 0x2224448888d00d2 0x13ac07b867f1116 0x19c447889b09d2)) (q (w 0x134c617897080d3 0x1d7c38f8a15140a 0x19aa05ec8870ed6 0x2aac06041158f6a) (w 0x22244488a610e42 0x103c29243838862 0xccc44280bd0706 0x139c34e8ae505ea))))) (q (q (q (q (w 0x13bc41484e909d6 0x2f607b843100ce 0x15ec1cdcb950a49 0x189c1c18435881e) (w 0xeec32a889d017a 0x19c27484eb0802 0x222c447889b00d2 0x30205ec8990a96)) (q (w 0x1ab21c1ca610e42 0x13bc414843d8292 0x290c1c1857b0ce2 0x19c27584e90a96) (w 0x227444c88911112 0x1a4218875f0caa 0x1d8c4c3889b111e 0x2f605e84090a4a))) (q (q (w 0x122617a83331751 0x122e1bb8aab08fd 0x226c0348431017a 0x1d2c3d340bd911e) (w 0x1c7c10684888c57 0x182c2c487a90bfa 0x14a434f8627188a 0x2f403885cd1672)) (q (w 0x19c277882909ce 0x223c44d80690862 0x1f8a05ec0f71116 0x273423f840918be) (w 0x27143af874b0a4a 0x28a403888991332 0x19c07b888b017a 0x223c44d80690862)))) (q (q (q (w 0x14942078382817b 0x26644e2875f0e96 0x1ab644488911132 0x1ada362c36f184d) (w 0x1a7462684890b12 0x290c38f857f0c4e 0x2bdc1bb847f0e9a 0x139c44488910d8a)) (q (w 0x22742f084ef1052 0x13a42a586ad0caa 0x10c405e806709d6 0x3dc034889b111e) (w 0x10f433844899116 0x261c23f8383073a 0x14943af87631486 0x152c44488910812))) (q (q (w 0x13ac2448655113a 0x19c277882909d2 0x223c44d80690862 0x311c1e080008707) (w 0x541bc80970e5a 0x1e8c240847f0c22 0x2dcc3a58759109e 0xe0c44a852b138a)) (q (w 0x222444880bd112e 0x13a427580f71092 0x226c034843100ce 0x2fec0334015911e) (w 0x1a400a84a1100a 0x16044e44015911e 0x1a632e888d002a 0xf8205ec11b0321))))))) (q (q (q (q (q (q (w 0x1afc16d82f51316 0x91420485250ed6 0x4841c78885080a 0x227444180bd1466) (w 0x138407d889b0caa 0x222c03384e7084e 0x1e321c1c0f7002a 0x22644cc875f139a)) (q (w 0x69c0c743e19116 0xdd42c3856d0c02 0x13840c8807d0882 0xf1c2028893017a) (w 0x139c20283e10802 0x14c4445801500ce 0x1974446848b00d2 0x10244d140698706))) (q (q (w 0x19742c08069031f 0x178c2fd889880d3 0x16cc1bb85530ade 0x2f42cd8409080a) (w 0x1d7c427873f0a4a 0x14ac4cc8b730faa 0x13844dc83bb112e 0x222c03384e709ba)) (q (w 0x226c0348895002a 0x1c0c2048366834f 0x1d7c42787a30a4a 0x225c295899916e6) (w 0x7542e384068707 0x16c444684c3091a 0xf344e48ab509c6 0x54445806709ce)))) (q (q (q (w 0x69c0348a2901ee 0x19c27381a70706 0x2254445801501ee 0x2caa0d3c89b00d2) (w 0x31b43548731153e 0x17340ea82e70d3a 0x16c42d584c3015a 0xf345b48ab509c6)) (q (w 0x5444584e71372 0x19c0348a2901ee 0x26c3b988828707 0x189c373860b0c1a) (w 0xe8c0ce869914c2 0x154c2ac81e50b66 0xeec1bb85a10b36 0x22244488403080a))) (q (q (w 0x1e8c427852b1116 0x22543ea873f16e6 0x198c4c0855283cb 0x298439086e70136) (w 0x223432b889d0956 0x2f8204dc8891122 0x6042f080d90f76 0x15645d28a33078e)) (q (w 0x31ac213847709ba 0x1cac402877f0f5e 0x127c24e84a11566 0x2f40f2809b08ea) (w 0x1e8c39f8c130e06 0x14ac5b987d5109e 0x22444498383112e 0x131433f84e71112))))) (q (q (q (q (w 0x225407b80151116 0x69c22e889b00d2 0x106c4f5401580ce 0x186462286430b1e) (w 0x1c42e68b390d3e 0x1a6277882909ce 0x14bc5d18c5f1349 0x102420986df0fc6)) (q (w 0x22741cb896f14c2 0x196432980ef112a 0x22442cb80691132 0x19fc44588491112) (w 0x13ac07b80150c06 0x1a6033888f09d2 0xdd42eb84430f49 0x2ec41b783d880e3))) (q (q (w 0x1c632d89bd00e2 0x15c43f18ba30ce1 0x10c042409b939a 0x301c2148033008a) (w 0x334068820d0af2 0x18046018415098e 0x1ebc39e847f0906 0xddc5fe83a90d86)) (q (w 0x2bdc396872b0dba 0x22640388369072e 0x213c29284090136 0x1b243a58a07130e) (w 0x22744e287d516e6 0x194c4418895111a 0x224c03486590cb6 0x222c42488891122)))) (q (q (q (w 0x180c07b867f09ce 0x223c27484eb002a 0x196c21d403380ce 0x176a019c0150066) (w 0x17a41a6404586de 0x261c38a85250ce2 0x27143ea8999140e 0x1c632d801480d3)) (q (w 0xf1c512836709b9 0x26e32c8014810b 0x94a042c3f50109 0x138431280ab05ca) (w 0x2a8c1c387e0817b 0xd9c1ba84e3079e 0x224c05e843f0892 0x1a6434e888b010a))) (q (q (w 0x14cc03384e7031e 0x223407b80151392 0xce04d803300e2 0x220c4cf8b7703d5) (w 0xcc31e889d0c4e 0x17c2019c0f7002a 0x19e20989cd15aa 0x54038843b0065)) (q (w 0xce2188480802b 0x17c2038c43108fd 0x2a3424240858ae2 0x1af416e409b8996) (w 0x3be323869c817b 0xb7207bc5f30d31 0x1ac43d7418f8d7e 0x7960fa869a834f)))))) (q (q (q (q (q (w 0x7ae27f8ba70a41 0x7d4049c093111d 0x195c11c888d0f26 0x222432a8a29029e) (w 0x94e44d83591092 0x1cb444a85750d69 0x18bc205840f0caa 0x1a242f78313062a)) (q (w 0x225c2da85ed0d1e 0x1d845588a5304a6 0x13fc290875f0eca 0x222444881491052) (w 0x125c44f88991092 0x94e44d8359041a 0x24e44687930125 0x13fc32a8a290cae))) (q (q (w 0x16d444b81491052 0x1d9455885ef0b66 0x1f8c20989cd0ebe 0x222444d82530466) (w 0x125c44f88991092 0x2732129c359041a 0x94a11bc413046e 0x24a129c88b0ca6)) (q (w 0x16d444b86570ed2 0x1d84529868f0b66 0x20a427f85210ebe 0x212444488930292) (w 0x226c17a889f1132 0x1f1a049c4971116 0x52441482e589fe 0x194c049436785ea)))) (q (q (q (w 0x26b2049c67b04a6 0x103c2be8633062a 0x17b4344868f0816 0x1d845588a530bde) (w 0x13fc12c85210eca 0x554117882916ce 0x224411b87e30466 0x8be10688491112)) (q (w 0x20144e689910b21 0x8ce0aa81530fc6 0x1974446842b0501 0xc4c2be889517ba) (w 0x1a3433589970cde 0x290c5648a53130e 0x14843af87610ec6 0x10d4119882909fe))) (q (q (w 0x212444488910c52 0xdac0a684be8467 0x8cc44d865b0976 0xd6411785b5112e) (w 0x19c2117c89d092e 0x220c2b883971802 0x196432d88950976 0x261c34785b5112e)) (q (w 0x14843b0876314a6 0x18d431984ff1136 0x5241b388290c52 0x2224448822f05ea) (w 0x8be44e84971092 0x1834217827d0491 0x1dc4378852d0c16 0x9265ee86b50d66))))) (q (q (q (q (w 0x2bca117c22f1131 0x18a460242538c52 0x261c338866f0ae2 0x13fc13ec5210ec6) (w 0xa5c24b81491052 0x2264049889d045e 0x18cc5ee4093913e 0xfc4031422f8c6a)) (q (w 0x15f42bd824880c7 0x265c18a8313060e 0x2fdc344866f0cd6 0x1d7c56486290d1a) (w 0x1d8c4c3876114a6 0x18a411986888493 0x15f415a86708467 0x103c2bd85f08503))) (q (q (w 0x2f242158bdc856b 0x223418985730aea 0x195c346889b112a 0x220c31386530caa) (w 0x212444488910cfa 0x1d84529875f1486 0x524414814d100a 0x104c2f8856f046e)) (q (w 0x1d94558814f0fc6 0xe0e1ac820d0a42 0x227411985711809 0x1f8c20985f10706) (w 0x22641ac820d029e 0x1d8452987651562 0x24e44f80930a42 0x222c4d98793111d)))) (q (q (q (w 0x195c3b4889b111a 0x212444488930ca6 0xe0e08184ce8467 0x15ec33882a91105) (w 0x5344028281045e 0x16d444b8233113a 0xbd41b3868f0b66 0x1d8c52989870126)) (q (w 0x222444885210ec2 0x24e44f88991092 0x2014117c4a10dd5 0x12bc5404233829a) (w 0x24e0498233113a 0x24c119c4ff1739 0x109c1414093913e 0x195403089e106d2))) (q (q (w 0x4640fc8257111e 0xbb407d8743023a 0x16d444b8c230396 0x1f041a983570b66) (w 0x5240a782bb172e 0x1544304829080c3 0x223406689df1792 0x195432b889b112a)) (q (w 0x18434485eb0ca6 0x1bfc1618805052e 0x2ac43af8a430ed6 0x148c3b08a530eca) (w 0x220c0a787e30826 0xb0c402822f002a 0x227c13e889880c3 0x2264030889d052e))))))))) (q (q (q (q (q (q (q (q (w 0x227c119889f0126 0x227411980608397 0x53440281cb095e 0x18644f88990126) (w 0x24e01280a902c5 0x291a0e5c4ed1595 0xacc45c41f98216 0x8ce0e782f2845f)) (q (w 0x9f641581111155 0x9f2141c3070d1d 0x2f7213ec4ff09da 0x7e21b3c57b0afa) (w 0x73444141f9821a 0x201c25088a887c3 0x305a20ac0d501be 0x315a159c4af0566))) (q (q (w 0x98c346442f855a 0x133221ac30b0692 0xd2221dc523142e 0x1392155c2f70556) (w 0x9ac179443d8242 0x394536444385e2 0x122e3b3869e8913 0x12364cc82fb16c1)) (q (w 0x22bc006800b148d 0x131e314860a8977 0x812266c6551171 0x13bc4f045738456) (w 0x12ee00384ba8aff 0x1a7a2c0c5610409 0x1bc10345878656 0x171e11682068b23)))) (q (q (q (w 0x82230cc1cf05e1 0x884103462f8bf2 0x46c06a81428cf7 0x18be2b0862e8d5b) (w 0x82a361c079080d 0x15ac10446c98ad6 0x2d140c9820a8dcf 0x1a72378c1d10dd7)) (q (w 0x10c4547473184d6 0xf243c2473d80e2 0x1dce014820a8e87 0x13723bfc11b09c1) (w 0x8123c6c4e3015a 0xf643c2478f83b6 0x1f1e11682088f77 0x312a3f0c10f05e1))) (q (q (w 0x281c34485270b66 0x1ede3db87bd14a6 0x197a43cc0810809 0x21e24b7c5330c4a) (w 0x93c1764971958a 0x47408c8a469303 0x16b41f783d4932f 0xdac26049a58b62)) (q (w 0x26ec60144bf897e 0x12ee45784ba8983 0xe9a4d9c25105dd 0xe9e201840507da) (w 0x26ee32a865d149d 0x272625784a11599 0x64a519c0730411 0x7d434f4a3b8ad6))))) (q (q (q (q (w 0x124c0714a4983e6 0x6b40c94a81804e 0x2a3e0c58204951b 0x2a4618e831b0975) (w 0x2a7e17880ab05d9 0x1e92555c1f30bfd 0xe141ba4ab387ee 0x16b2512ca25156b)) (q (w 0x119c3264ac58ed2 0x29342704acb8c2a 0x104c544851a959b 0x2b4e20d84009513) (w 0x95a572c5b30b39 0x7c41034b2b84de 0x2aa25a8cafd0bee 0x10825b0c1730442))) (q (q (w 0x37c3c44b7787d6 0x2de6135833c8f13 0x31525cac0a702cd 0x2e7627284e308ca) (w 0x1bac0c9817303b5 0x1bac02b8ba381a6 0x2e9e2de868a974b 0x307a5d4c38b0dd5)) (q (w 0x12bc3824bb5839a 0x5940b1820a8e0b 0x2fbe1158158978b 0x100c1c5805b0dd5) (w 0xbec5024bf3880a 0xbcc18d825697f3 0x27042d54bfb85e2 0x104c3f649c18b62)))) (q (q (q (w 0x100c1d28b9c9803 0xf342d84c03880e 0x1cdc56a8526980b 0x1a6c1fb850e8a4f) (w 0x9143074c078d3a 0x1c161548704981f 0xdfe1ad8bcd06fd 0x10925e6c56f0aa9)) (q (w 0x1e8c3074c1187e6 0x307e122828c982f 0xb62611c23118b9 0x7dc2ef4c27848a) (w 0x30ce2098962985f 0x50a61ac44f09c9 0x138a61fc11b0152 0x2eae5d5844f08ca))) (q (q (w 0x113a582cb050d15 0x11244fd4c4188ca 0xe1e1c386d0988b 0x106c58983a90809) (w 0x14045e18acc8da3 0x106c1ca4b1386d6 0x1ede3db866e9787 0x2bca623c629095e)) (q (w 0x1462579c629095e 0xc0416c45198812 0x286a626c343047e 0x2af262ac0d501b2) (w 0x14ac2ce4c5780fa 0x31861f683d898bf 0xe52631c52b125d 0x14ac3064c698752)))))) (q (q (q (q (q (w 0x31b62c585fa98d7 0x31ce2d683ef0b61 0x148263ac9dd11b9 0x17442d64c7789fe) (w 0x16b461782f098f3 0x108c3524c2f98e6 0x2e64268442385fa 0x23a25ccc6a309de)) (q (w 0x1cca63dc7f90452 0x31f64a3800b000e 0x31fe2d984e71715 0x3206111821d000d) (w 0x320e111821d0f91 0x2c00381650409 0x3216005800702c6 0x232400580071441))) (q (q (w 0x322609082f2990f 0x322e52383431441 0x323646283431155 0x323e0e68075040d) (w 0x2f2a648c49f13c1 0x2f2e103820500a2 0x2d9a649c43113c1 0x1a7c45d4c95863a)) (q (w 0x59264bc4e709ea 0x326e1788c99839a 0x2f2a64ec11d05e1 0x346424c9f953e) (w 0x327e64f82f0990b 0x11942284ca1838a 0x11bc3264ca389ae 0x19b2652c69f0d36)))) (q (q (q (w 0x3450f4b05960a 0x7140e68007194f 0x2c6534ca991c2 0x2f2a653c8e1000e) (w 0x1ec50f4cab8442 0x18041fa8afc995b 0x2b6c56b4caf8bfa 0x2b5e0a682710cfe)) (q (w 0x812658c07b1681 0x7bc0f98cb10326 0x2b5c1628b9f194e 0x287a56bc14d04e2) (w 0x82c03a807b153e 0xd0c45e8b9f1952 0x29fc1044cb19146 0x32ce0a681af173e))) (q (q (w 0x35465ac1190285 0x278453788e8996f 0x2ba446d849f0e7a 0x3d4015837711b2) (w 0x43c46e882f09ea 0x14cc35180fb0242 0x23ac06c82730b2e 0x32cc6588269057a)) (q (w 0x228c1a188bd15ae 0x5c406c8143029a 0x32cc658820b039a 0x228c1a188bd15ae) (w 0x5c239ec14d173e 0x1cf4537c07500f6 0x2b5c6598cb1173e 0x464177473d829a))))) (q (q (q (q (w 0x32cc65882690e7a 0x5344518343117a 0x1d4656473d95ae 0x71c03d816495af) (w 0x2ba611082050412 0x50c090897111b1 0x36403d80030b2e 0xd0c01488bd195b)) (q (w 0x5345cf88a30326 0x19ba39ec73d0352 0x47450f4b87970e 0x9c44fa4cb18232) (w 0x228c164834304d2 0x6a413482c893eb 0xd0c65888bc9967 0x32e65cf88a3031a))) (q (q (w 0x3b465dca7f0285 0x32e60a6873d1972 0x236c218865911d1 0x1d7c50a84cf0cba) (w 0x50c07d84ff0d46 0x32c44304cbd94fa 0xaa430cc5716c6 0x46c08f8a1f071e)) (q (w 0x10242918cbd11ba 0x236453e814310c2 0x218627f85970d46 0x20ba53ec3431145) (w 0x51407680f510c2 0x3d665c873d029a 0x5345c8808111b1 0x2d0417888bc8e7b)))) (q (q (q (w 0x228c65383430392 0x21860a682bd058a 0x22f239ec73d0285 0x2d8e0e78a7d94fa) (w 0x22f265cc14d0416 0xb241a1827105da 0x6a45c881fb1146 0x2d8a65ec14d1966)) (q (w 0x7d45624b63829a 0x238465e82bd194e 0x32e40d48b63040e 0x2e440a680f511ca) (w 0x27d239ec73d027e 0x6a4658886190c2 0x2b5c1a18cb9117a 0x36406a8b9f1146))) (q (q (w 0x53407a88e50e7a 0x6a40a6886081eb 0x18f412b473d9972 0x7d4430c2ed0d36) (w 0x2b1615e8ca70652 0xb245c8c27105d9 0x1cf408c8ac51966 0x23b44518343117a)) (q (w 0x2d8c103814d01ea 0x81239eccb90352 0x329c562c1af0352 0x73c54f82710652) (w 0x2b5c4518343117a 0x53407a88ed0e7a 0x5aa39ec14d110e 0x32425b1c72b0432))))))) (q (q (q (q (q (q (w 0xe3446d4c918862 0x32c46488cad11b2 0x9c417788eb01f6 0x1cf44728269057a) (w 0x228c1a188bd173e 0x5340a2882f09de 0x8240d78ca89923 0xca45c94cb38416)) (q (w 0x6a46538ca91973 0x29fc6488cbd9966 0x228c1a188bd173e 0x53447480f511da) (w 0x18f40f282069923 0x329c1648ca90652 0x32b2659ccb30352 0x11942264cad8052))) (q (q (w 0xfdc3b387ba997f 0x82434e869b11b2 0x27d40e68cb1195a 0x9cc15e827105da) (w 0x32cc0ba817904d2 0x239446e8c9114fe 0xd0c45e8b9f0e7a 0x53407a88ed1146)) (q (w 0x94456b8cb28f77 0x3cc05849f584d2 0x32cc56b80d50892 0x2e7c4fa82ef04e2) (w 0x1eec09080f511da 0x5344518343117a 0x9c453f8cbc81e7 0x22f45cf80f511da)))) (q (q (q (w 0x53407988a30686 0x2bc5708cbc93eb 0xbbc0e6826904ae 0x48407989f505e2) (w 0x228c1a188bd0f76 0x53407a88ed173e 0x1aec32640f38e7a 0x82c0e480d281eb)) (q (w 0x1cf62ec8b608d77 0x1eee0e485d50b59 0x27d60e28b4105e1 0x139c27784e3111d) (w 0x3b40a68cba96c3 0x2e461348b909923 0x25bc527842713c1 0x6bc25d8273057a))) (q (q (w 0xa41c7838d0412 0xba40e288a712e2 0x1ec08e80fb039e 0x20ac4cb898d09de) (w 0x228409088ab021e 0x3cc1a08c91067e 0xcfc5c888a0995b 0x32ce65680f30682)) (q (w 0x80e0d781a90405 0xc442d988611175 0x2ac41a785ef05ea 0x148c3b587650e3e) (w 0x32ac45a821b0826 0x32cc10184bb0592 0x52c3f284ef195a 0x43c03d88ab1056))))) (q (q (q (q (w 0x22844cb81210232 0x53414b86a3131a 0x32440798341067e 0x3d607a864a81e7) (w 0x211a164c413121d 0x1faa325c4ed09de 0x1ffa430c6a3139a 0x204a4c6c845095e)) (q (w 0x264a648c935095e 0x225444c8cab8826 0x32b644e88050fc6 0x2a2253ec9d114f9) (w 0x20ac3f2830704fa 0xd0c45a88b31176 0x2c96592875e84fb 0x321e64383430975))) (q (q (w 0x2322659c4ef1059 0x32f600684bb0686 0x81a660c5cd0bf9 0x19740c94cc380f6) (w 0x330c10281a9198b 0xd0c4418a7d06ae 0xc1c27f8af29987 0x16cc62f88b295e7)) (q (w 0x19c42b785fd1982 0x1d7c3b18ab9130e 0x229c29b887898bf 0x10244fe86010412) (w 0x2bcc45d4cc79106 0x22d4663852518be 0x197458788b11956 0x1f942578cc30376)))) (q (q (q (w 0x5241ab814f1056 0x1a8c1a188071172 0x29f423a80f3052e 0x6a40c94af38cae) (w 0x317e103820500f6 0x330e3e880811181 0x235427f86290f6d 0x76c0a485cd105a)) (q (w 0x6a40c98aa90006 0x233c62f8cc30412 0x197446888cb1956 0x29f414b86a30cb6) (w 0x22843e888c9059e 0x202432b88d3095e 0x232a3dbc0f315e6 0x8ac4678cab0cba))) (q (q (w 0x29f414b86a30f6e 0x195c46988a10fa2 0x1ede0798af31012 0x5fe35a877102fd) (w 0x2bcc3db814f0fcd 0x1d400747b794fa 0x287a3e8c07b00de 0x291c0078341029e)) (q (w 0x9a413882ea95e7 0x80c1038357058e 0x38409e8af3039a 0x80e3e887b701e6) (w 0x3cc163c6570595 0x330e0d4820898bf 0x82401489710fd5 0x81c090811d039e)))))) (q (q (q (q (q (w 0x2bcc62f8357029e 0x1f441018143023a 0x314c2d042038f6e 0x20403787ea8fa3) (w 0x46406f814315e7 0x50a101c7b70406 0x331e0708c5380f6 0x5942238ae10f11)) (q (w 0x73c0e68121198e 0xbbc1a982c695c3 0x17f455c8ae49993 0x13bc290890f0ebe) (w 0x2b8c41984af1956 0xa5c351897d101e 0x2444295847501e6 0x6d4486865d1216))) (q (q (w 0x80c0798657059a 0x2043db81cf0376 0x2bec66489db03fa 0x59406f814301e6) (w 0x2b8e3db81cd198e 0x2b9615d82c1000d 0x243c5728cab1225 0xa5c484880f1216)) (q (w 0x14842d98b2495cb 0x12bc2778aa90a56 0x20cc4858ae51222 0x1a8c4be880f120a) (w 0x195c32d847501e6 0x25c40be890d0cba 0x8240d48029059a 0x6ec10180f30cae)))) (q (q (q (w 0x2b840e781c5039a 0x317c1ab81650f6e 0x734571813f0232 0x52416342038f6e) (w 0x2802101c0f30406 0xb1e03d8ad70682 0x327a500c13f05e1 0x80c62f835706a6)) (q (w 0x32c4bd42038f6e 0x4841784ae38d66 0x2c9612b82ee95cb 0x20e5ca80830285) (w 0x1114592cafb1649 0x2b9402d8164888b 0x29d4447844509ca 0x226a222c2030f6e))) (q (q (w 0x227c44e8061188e 0x3cc14b86a3100a 0xd5c101865b188f 0xd4c222864b0cae) (w 0x18e2222cc5f0292 0x99c05a802d034e 0x3a40758acf06ca 0x1d8c36689870e46)) (q (w 0x2d8425785210ed6 0x220c3f18829113a 0x22444448849100a 0x16c30181430192) (w 0x19fc1788b2500a6 0x2a8c020811d088a 0x1edc07982970d46 0x53c0a486570406))))) (q (q (q (q (w 0x32b2020cc5f06a6 0x19740ec81b51982 0x2bec17882cf059a 0x2407982970d46) (w 0x227c27f8c46834f 0x69c4d982679052 0x80c3db80410232 0x53c1ab81490cae)) (q (w 0x24da020cc5f06a6 0x69e325883709fe 0x222a1b2c6a3170d 0x285426883bb15b2) (w 0x12bc27785210ebe 0x1a8c4028829113a 0x2c9407d813f01e6 0x195c101865b111e))) (q (q (w 0x1462f83530292 0x2c92101c7b70082 0x1410181210cb6 0x317c3db83530082) (w 0x80e31e869a8083 0x169c222c4071115 0xa5c3518cad16a6 0x76432c81b501e6)) (q (w 0x9c32982cf059a 0xbc405380e3164a 0x2c5457d8b9f05de 0x263c019464b81e6) (w 0x201444d84a10e47 0x4f432547b78d46 0x1045cf814f0282 0x22741e18afe8c97)))) (q (q (q (w 0xa5c4458653059e 0x1d8c4c383c381e6 0x223c3db8b9f00c2 0x33425086a30a42) (w 0x10444680f3100a 0x25ec1df872a931f 0x4ac359816b09a2 0x2ffc2d9868f062a)) (q (w 0x223c3db898f0c86 0x285442488891122 0x2dc05a876114a6 0xc441480e90172) (w 0x1b34075802d005e 0x1f8c14b80cd0ed6 0x1d7c5218bc9084e 0x10444684a10a42))) (q (q (w 0x2e7c03080f3100a 0xf0a017c89f0d46 0x19e43004031981a 0x14041826707f6) (w 0x14441b58031164a 0x2bac0a182ef00a6 0x48457284e509c2 0xd5c0a48061005e)) (q (w 0x1d8c4c3864b029e 0x1d7c5218bc9084e 0x10444684a10a42 0x1a8c0798805173e) (w 0x76433a89e6805f 0x1404183cd090e 0x50c1778b2500a6 0x48457284e51626)))))))) (q (q (q (q (q (q (q (w 0x192c0a787b7111e 0x2f2421380cd1126 0x1284290875f1486 0x20145cf8041111a) (w 0xc601786a301e6 0x22743d7863906c9 0x131421c86530e52 0x2d43af8a431792)) (q (w 0x1b3407480b9016e 0x128435185210ed6 0xa5c020888d019a 0x20145cf81491052) (w 0x180c017867f01e6 0x644445402f8062 0xc432581431366 0x13441dd84448063))) (q (q (w 0x285401880fb027e 0x1d7c521848306ee 0x33425086a30a42 0x10444680f3100a) (w 0x1aa2017c02f111e 0x1a74177861d015e 0x223c44f812109c2 0xbc27384ef09fe)) (q (w 0x1045cf81491052 0x1a8c5d7402f9106 0x20e18d8c948063 0x73c05ac3f70bb5) (w 0xbb205cc69d0d36 0x73c4d240e9864a 0x329c1a084ba81e7 0x99e0e785b08257)))) (q (q (q (w 0x82a1dfc1911789 0x19644b743c380f6 0x1964298856c8873 0x121e06689d4888b) (w 0x2a7c31281cf189d 0x1a7230ec9b3015a 0x9cc05ac69b016a 0x135e26b8cbe8c97)) (q (w 0x822354c6250cb6 0x213c5aa4729831a 0x7c01282088f6f 0xfcc526850e931f) (w 0x31e24d2c46f0a1a 0xf8c42c4aa38392 0x17ac0f3819f04c2 0x21662f6868b0d12))) (q (q (w 0x17f256cc36f0841 0x14c0ed4aff835e 0x6a40b98ac50412 0xc841ac4b13835e) (w 0x17345f48b3896c3 0x1a6c4d2869e97d3 0x191c192869a934b 0x11b62c6846c981b)) (q (w 0x1a6a623c2c116c1 0x191c34c4c4f8b9a 0x72e00c81ca98bf 0x100a52cc4a514b1) (w 0xfb457b4c79879a 0x2d7a57bc9bd072a 0x26c43eb4c958542 0x10c404d49b18a56))))) (q (q (q (q (w 0x33264e488068137 0x332e45c84a5100d 0x1652664c3431991 0x128441043af875e) (w 0x12bc4084595893e 0x46c08f8162999b 0x33460a48126999f 0x334e2ca8ccd1249)) (q (w 0x335640784a11205 0x207a66bc4a11035 0xcc41ac4cd98942 0x14c1024cdb843a) (w 0xb440a68a7c80a7 0x1e45f94cc99992 0x27960e889e497e7 0x1842029c0530411))) (q (q (w 0x18ae21880330c56 0x33760d981ad0411 0x1b4266fc0df1789 0xf644ba46d186d2) (w 0xcbc2454ce186d2 0x2d0c0ed8007040e 0x2a2a245c0d30312 0xeec20484d1142e)) (q (w 0x145c0408a2d080a 0x33962c68cae99c7 0x50a60dc33f1835 0x32d665a8163023a) (w 0xbbc17881cd1729 0x22a41a088da99cf 0x1bbe377873899d3 0x139c37ac6f50bdd)))) (q (q (q (w 0x192675c7950e73 0xbec5054065809e 0x35406c8a469417 0xda41b784bc99db) (w 0x1da2677cb1507b2 0x150c29a47698a86 0x1d9e0fa87668a6b 0x18a651c0ad1945)) (q (w 0xa451d404f809e 0x28ee24f8ccc80c7 0x1f225dbc63f176d 0x106c63647c9801a) (w 0xce28b8032999b 0x2e7a39ec17b0e79 0x32f464342c7858e 0x18600c8060990f))) (q (q (w 0x16fa155c33f0555 0xc5f945bf8a82 0xe9e23583a697e7 0x298a65ec17319c9) (w 0x14fc5ee4a6386d2 0x10ee289843a97bb 0x2f9a1b3c53d06cd 0xcfc2114be7867e)) (q (w 0x108e29e886c867f 0x3252436c0191959 0x144c04a4c958682 0x2f2628a8bc8812b) (w 0x1872038c51700e1 0x25cc1d3425184a2 0x18760048bb4874f 0x26a4b8c08112e1)))))) (q (q (q (q (q (w 0x7c42ed409b8a2e 0x159c3108a28976b 0x33961678c5c995b 0x33c602c84d907b1) (w 0x33ce66486a30a49 0x139c2704cf58ebe 0x33e609f820699ef 0x324e66481031925)) (q (w 0x2dea67dc52b0aa9 0xe540a18b7b8006 0xeec4ea89750192 0x40c67184d106ee) (w 0x285466486a31156 0x29f40a4882b19ea 0x229c32c865b13fa 0x180c587888305a2))) (q (q (w 0x21445a4ce38686 0x2aa2042c20d0456 0xf1c245827d16a2 0x28b420283cd09b2) (w 0x332401481890d72 0x8240a4814f115e 0x2ac445c88b1010a 0x229c53e8cf30eca)) (q (w 0xd0c16889fd1106 0x33f61e68c0296a3 0x2d4467fcccf1746 0x338c4ce80850412) (w 0x194c32c88b91162 0x2ac40a688af0cb6 0x27f453e8cf30eca 0xd0c44188a705a2)))) (q (q (q (w 0x2afc3c48c8a99c7 0x1824211839a9a03 0x10b405b805f00ba 0x2784097813105be) (w 0x62468088ab0206 0x214c45d832f190a 0x1041ac82f51682 0x332435188b90cbe)) (q (w 0x269c42688a5115e 0x1f940a6880719ea 0x1b540a4882b029e 0x33cc3b08a530ed6) (w 0x22c467188b714fa 0x27f410381bb0412 0xd0c44188a705a2 0xf3451588b280bb))) (q (q (w 0x33fc0148a2d0776 0x195c6498c8d133a 0x81c0dd805d14e2 0x33d455c88af0412) (w 0x29f40a4882b029a 0x220c45382d113fa 0xd0c4588ce3116e 0x9f426c848a80bb)) (q (w 0x16b451684050d72 0x33240fd80630326 0x27f40a4814f115e 0x22d42f785b30446) (w 0x229c4ce820d0456 0x21445c8657029a 0x33cc3b28ab11162 0xb441a18a7d1106))))) (q (q (q (q (w 0x2dc51380d2816f 0x16cc6498c8d133a 0x22e42f78a710cae 0x8341158085116a) (w 0x5344588a2900ba 0x1d9455881491056 0xb444fe8a7d19e6 0x338c45b8883114e)) (q (w 0x15945df405d8686 0xf3445a84070bde 0x824069820d0456 0x27f467987651562) (w 0x324c646899d1106 0x20ac67188b71152 0x5341a188a70292 0xb4402e865d14fa))) (q (q (w 0x16e42db89ac810b 0x321c15a85ef04b2 0x834115821d116a 0x2ac4456884d114a) (w 0xf34459818b0eca 0x201c594856b145a 0x22e40a787e5029a 0x33cc3b586cd0caa)) (q (w 0x50c06484810856 0x324c646818d199e 0x220c53e81491056 0xb4445389fd010a) (w 0x33243518cf51486 0x19744548ce3116e 0xd62097c34300ba 0x76c0f7827d859e)))) (q (q (q (w 0x28b41e6812f040e 0x32344ce80850ad6 0x197432a88a91926 0x53467188b700ba) (w 0x27f453e81491056 0xd0c44188a705a2 0x6344ce8c8a80bb 0xf3451640858cba)) (q (w 0x4be64581db0052 0x2da15acabf1339 0x4bc5a882070ed2 0x322c4418b43010a) (w 0x229c27f88bb056a 0x323437088af029a 0x29f40a4882b09de 0x174273834313fa))) (q (q (w 0x1bd445a408585a2 0x824106822b06aa 0x139c27f88bb010a 0x1d9455889fd00ba) (w 0x29f40a48cf31056 0x1761a182d11106 0x8ac3f284131169 0x29f410480858452)) (q (w 0x1741a182d11106 0xa42b18a8c816f 0x53c20987e4825f 0x4bc53e8601116a) (w 0x229c02e8409080a 0x21405b82d10686 0xd0c44182d114fa 0x1761a189fd00ba))))))) (w 0x76a042c6a303d5 0x169c02d80b783e2 0x2043c2820703d7 0x56b))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,11677712446),(12,95),(14,569517707961641409315949715604),(23,846779546699415615),(24,3394597274164025352214),(25,12618090910408166268950),(27,954875282531164297),(32,14429921343),(34,1080994218402029740),(39,111611974123661),(41,96768768655499),(46,516155),(48,138554572808366),(49,13356040359),(50,918845935957803149),(51,4169432586702557675537),(52,36574175430889938740559928),(53,767558189680284468151704805398),(54,1751958534264283146),(56,12618090910408166268998),(65,869298644482113704),(66,4612172455569883889693),(67,626470506330030856276081762504),(73,116009685147786),(74,2332739578539273610330769466081314),(77,34760011924705551143452694),(89,1085492868750647503),(90,9335151511563211866284),(91,1067481767030907018),(92,626471413208682846405227020459),(94,12802319643320634392602),(96,846849518089057878094811643976),(105,8633913992245169733770),(114,1035924132972388494),(116,1139513522210095274),(119,1139547609687883957),(121,71032730812578761746538634),(122,9150688575525389566132),(123,9335151512112900833489),(137,14429831288),(138,1855549574715605080),(149,864790096045735999),(151,15637995687),(155,76170997632377407489564826),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,282281160255261575416230772770),(195,1324114368224616454),(199,15975159623998677270554),(200,13892731023),(201,126455112851590),(202,126455515504774),(210,1135028616293875868),(211,138553096110173),(224,247605539200120032794440384522),(225,1342130966025822218),(229,37782289566731082345701424),(234,837765199746654346),(235,1053944579064430763),(236,1053937981860438154),(237,1053944578930204810),(242,1139544858761240749),(245,130305752514731),(252,86322065752118),(257,1139547611231781052),(279,1116928445541433369),(281,1058448728716075162),(283,4169450601101067157521),(289,16616688732438838669006218255830958086),(291,4464580491881910616120),(292,3936251688831021646868733900778557884997058589),(293,11289920815357093109778),(296,9003105586046356021395),(297,37783396492987540009615416),(298,133053390684339),(299,133052988022930),(307,1058470170803527855),(315,9335169527061367455956),(318,9150454358653925695640),(320,13872496541112807530521),(321,14020088505352482938909),(322,1693481561117065304),(341,1441187618846318617),(345,36573474445595293937795097),(346,8744693553472757694639),(355,105562915332159),(356,131955220422673),(357,136352328261784),(359,136351858401432),(370,4612208487667115458589),(413,76171218835662161023672476),(415,4612109392530448465962),(433,936862535503929483),(434,4464634533977927442488),(435,2535600816102142132265419658395682),(447,30226318708690562383929350),(448,1468229558448218118),(449,104575551798932480008347677),(451,1085481323139809415),(452,1117010361103884343),(461,4464634540575400067152),(467,1026942225639661710),(471,1117024664621293736),(473,9335137998015148269772),(474,1085473625686343849),(479,932341339932147846),(481,96218677297287),(482,1486246156249423882),(496,102815813951542),(500,128452353245149422426865676),(511,1139544860908855483),(522,83022993629238),(524,1026937277300465809),(529,2454431560583041301546289728946210),(532,2028466291749516060052333485178886),(535,11806479223652350410805),(538,114859759342597481028894773),(539,1085496717980950733),(540,74962403921718345767469234),(541,3394610782213994266650),(542,120410617757883),(545,102816485294234),(546,1053969871657287846),(566,1121528812326559913),(579,3247018814125625499673),(580,8486488665040870523022),(582,3468280653921995063325),(601,15532437764030356406310),(602,1657454966879428688),(603,1121521666105114777),(605,98967590600758),(607,136354006220952),(608,511805285337479959051515661745160391819330),(609,129207784136843),(611,13651153631026661310546),(614,15503130678),(619,995413179554291858),(641,1026942225773822109),(643,9298240006267967611082),(646,1139536064882999453),(652,132502963167313),(653,14020088508102268911676),(659,37783101309053563637989424),(662,194620672491619),(663,194621209395299),(664,16242262243),(665,15705358563),(666,1859799),(667,136355079839911),(692,133056142303399),(697,1085473624813813926),(703,409875950105501722),(704,1049465718582927530),(705,13282196226605859799080),(707,1139540462862295197),(712,96768768688273),(713,1117020816129196200),(714,136349643120727),(735,297140974714950986839901093940),(739,1085463728873414798),(740,2515288693821595292415957181939756),(741,13429788193594314162220),(749,1080994218401956012),(750,16308879480),(751,1135039063399170220),(780,1058449279075868826),(782,1089973925906169995),(783,626471110755867013863351468170),(789,284755831186615783449415794710),(791,8892380109248801398926),(795,13724918087124272185396),(796,13724936101522781667380),(797,13724936103172250435636),(801,1094503916161794222),(805,76473413581726355199271084),(806,1117027414004367540),(807,517249969341432039186687935647780430217282),(808,136355885326525),(827,120960977617083),(829,1085463729074946190),(850,28991799358),(851,9150449786876590481433),(852,73753441132047226266411154),(853,1116976274834137143),(854,120406792102030),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,14315123789751604543522),(858,15089887040847405711394),(859,132506722107441),(860,113810661916807),(861,6862977020473640075402),(862,2842939),(863,3547451),(864,309517654286876930768894509116),(865,932356186829086859),(866,9335169527061703000269),(867,3481873),(868,1040440927074992270),(869,1058466322848465038),(870,3547417),(871,3186971),(872,9298244509316563935374),(873,3416349),(875,14499591230488700059682),(876,262473513392650549699564290058),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(880,120960977100942),(881,3186983),(883,1040440927142142094),(884,3186987),(885,1035924132972314758),(887,2711851),(888,8671005638774582501510),(891,139102985756733),(892,503637179181652529255754080857739783372866),(893,8892393606303452627088),(895,3547447),(896,11548112178695171801122),(897,7505387898412236316570225952514146),(898,36574175471424533738758161),(900,986404330495197326),(902,8633913992245169840270),(904,3350845),(905,80273610948675),(909,34155991687204314250936368),(911,3547457),(912,3187015),(913,34760085716187645571948566),(914,3285319),(915,1058448728514674830),(916,1040428282691043463),(917,14942313105852063088706),(918,15052993570294320398402),(919,1035908187906162790),(920,1139544860908757171),(921,1089951383434608754),(922,1094495119531794579),(923,13577366650333239574576),(924,111230510303786039700488240),(925,1080944184179867760),(926,9335169526511208620205),(927,3449191),(928,702641815480746012),(929,1058460275534569647),(931,1544786355409322064),(932,3468402267056396288026),(933,3514711),(936,36574286084320138648584217),(937,3416411),(940,3514715),(941,1085496717980852429),(942,1116972981198831736),(947,130307833077937),(948,2040035),(950,1053922586415644778),(953,896312544523829383),(954,129207784038539),(955,7084252354570109820987),(956,869297544366366874),(957,1053944579265749130),(959,120960977617043),(961,13208386729563971436582),(962,114363102478511),(963,932356184748441735),(964,120410952851598),(966,120960977551507),(967,70729023428980979902234762),(969,623994928667413969166757707983),(971,968387732895555719),(973,9335115470669551730844),(974,109412615340170),(976,8855301946026721869968),(977,3416435),(978,74962293209726508034818248),(985,5111781311226121239412233716981960),(987,15385147569556775780426),(988,1558314196654440474),(989,1139539913509036205),(992,12483674175),(993,94905288935628472513347613),(995,1085463728604979342),(996,1026919683100868776),(997,963854992854335627),(999,11806479192865622130736),(1000,1589829498911146026),(1001,25569247294),(1002,28186492990),(1003,28454928446),(1004,11437526296992653131814),(1005,11806208975238712459293),(1008,103366643761309),(1025,684627416971264024),(1043,1085489020191482032),(1061,7121285487298574753916),(1063,3416427),(1065,14020088512500852293692),(1067,968379483135492160),(1068,34714767393885933500583382057903757640672481845282),(1070,80273879416966),(1072,12987435648587183882303),(1074,94904919870141509616984090),(1076,76472638732917312979525774),(1078,74962256289185971425116216),(1080,1053937981860438171),(1082,8633918497494601515146),(1084,114363102445743),(1086,423374103261970488),(1088,1171591),(1207,74962403881183750097879218),(1208,8634058125027579388042),(1209,125359158403281),(1210,113813011112078),(1211,3383655),(1212,1117019161626460249),(1213,14351864145614343323654),(1214,13825409110),(1215,1117024659184681049),(1216,1094478076094881962),(1217,932357836364963985),(1218,103366643826715),(1219,3449209),(1220,3088705),(1221,139102986403957),(1222,1116978479696125980),(1223,96768768532615),(1224,3088737),(1225,36574175471425634928361497),(1226,4464634535077439209528),(1227,102814740168758),(1228,27716730942),(1229,869297544769151147),(1231,4464634535077439062072),(1232,51683221176382),(1233,51682952740926),(1234,9335115476167445512380),(1235,3383611),(1236,2892091),(1237,1080990364070625361),(1238,2028448957264014187371642338213922),(1239,3481959),(1240,34760565381074805980643366),(1241,1094478076094660755),(1242,36574286196931022201487422),(1243,1855549574715605048),(1244,1058466873409683663),(1245,15502876726),(1246,8486466158589753508040),(1247,37783101309054662612598832),(1248,8670987639222433071242),(1249,1080983767806247005),(1250,28723363902),(1251,3468267139824309649430),(1252,5973131289),(1253,8855139778499468304443),(1254,1585329197550338065),(1255,113811266068646),(1256,12482781247),(1257,1585386929964130384),(1258,396364601333694486),(1259,111225640025567413313937456),(1260,1020099166546584232057572409392),(1261,1094477525801844870),(1262,68725584363582),(1263,3394597274163891191830),(1265,596757225119620152176533700742),(1266,1062978716488294539),(1267,139104596893867),(1268,2629947),(1269,1139543212648366288),(1270,914316493377454108),(1271,1121528814205984944),(1272,1139543212648317130),(1273,851266649557827642),(1274,842269349196808334),(1275,3121505),(1276,117659489394774),(1277,963850593868234838),(1278,1171510),(1279,1134987380043858044),(1280,103366643761295),(1281,13872496542762007986201),(1282,1441187618913476656),(1283,3514721),(1284,2892097),(1285,232760535631274448010181214237),(1286,3449143),(1287,37783211921949166332772408),(1288,309521584070549411514892550173),(1289,8634112159971199967296),(1290,3383643),(1291,2892123),(1292,3416379),(1293,981864992377716826),(1294,1134987379708313724),(1295,864771402066083904),(1296,837749804301860922),(1297,990912328639144083),(1298,626467483757186866425871523994),(1300,16242229475),(1301,13355960682153647882282),(1302,113813011087535),(1303,1855545176132026416),(1304,7822338331537795268742),(1305,932341891634348177),(1306,8043744272225300602907),(1307,13651108582383788974135),(1308,3383607),(1309,117657945710681),(1310,2629943),(1311,16980418780),(1312,3449175),(1313,3383639),(1314,3088727),(1315,80273610948662),(1316,139102986313901),(1317,1117010368217661497),(1318,1139536064883155144),(1319,136353803870262),(1320,2892119),(1321,3416445),(1322,113811198787734),(1323,7896075762191498395706),(1324,36574286111353832382849049),(1325,936862532081139847),(1326,113811266068650),(1327,963869287847886934),(1328,14315123807345938333762),(1329,8486488679886492393677),(1330,16980418748),(1331,1135006073687965820),(1332,1139516821147631770),(1333,1589806406750928944),(1334,120409073827982),(1335,99517547561103),(1336,16710811702),(1337,1171595),(1338,102814740168794),(1339,1058448728581857446),(1340,96217603424395),(1341,102816082477195),(1342,12886425663),(1343,12886073407),(1344,109411608748178),(1345,1062978718233223343),(1346,1085473625686343855),(1347,65977879126102),(1348,37783101309053563637825553),(1349,193520221216848),(1350,128108541042822),(1351,1040428282691272873),(1352,869298644482064438),(1353,990912328639307915),(1354,1134992872366907451),(1355,423374103261970480),(1356,4612109392530649776157),(1357,8486340029205837258813),(1358,8929061886975671803965),(1359,103366643761299),(1360,13208413754460270542886),(1361,1085496717980590253),(1362,113259496685702),(1363,932347939015483531),(1364,74962293209726508034556072),(1365,1085497266528559277),(1366,132505715417264),(1367,8855414550312466382990),(1368,3481969),(1369,614091105752709613889171071176),(1370,8523422699330979070151),(1371,131955691233424),(1372,3383659),(1373,11806461178467313967152),(1374,1040445877024571527),(1376,9039899997201130422428),(1377,3449203),(1378,101716571013289),(1379,8634058125027579117706),(1380,3383667),(1381,136355885244596),(1382,9335079442422691332250),(1383,1693419988129865753),(1384,76171219020309195453202601),(1385,1085481323207401670),(1386,3023201),(1387,864787345521631296),(1388,959381633421082768),(1389,136352328261805),(1390,1058466322915647686),(1391,8634062630277010899082),(1392,986406528444915883),(1393,136123914015001898205888760669593382567946),(1394,120409141239978),(1395,4464634533977390506009),(1396,1085463729074913426),(1397,120410617782426),(1398,1116998822876577960),(1399,13872496542212319518776),(1400,1139543212648317098),(1401,11745222672),(1402,37783396492988639521259576),(1403,4746653366473757432139193024839814),(1404,1589837195895308344),(1405,102816753819802),(1406,1135037413930401964),(1407,1085497268139139241),(1408,14429339750),(1409,7651246166),(1410,37783396497499936803749944),(1411,8892375592454631850127),(1412,8486466158039661658246),(1413,51683221241918),(1414,1860050425496748082),(1415,7651115062),(1416,8053899350),(1417,1053944579802652841),(1418,117657945956491),(1419,136905438937174),(1420,114363102478471),(1421,16711041110),(1422,8053997654),(1423,9298244509318241714379),(1424,562999986703908926),(1425,1040445326933213319),(1426,8929070911222122234002),(1427,9335151511563212128460),(1428,84629271881429188815798289),(1429,134706416214162),(1430,3481963),(1431,96216797241383),(1432,139104060407989),(1433,896313094615187591),(1434,130303873360014),(1435,1058448728581857422),(1436,1139544862318485724),(1437,139102985822269),(1438,9335079442422691348680),(1439,1139544860908822701),(1440,103915594293390),(1441,1139531663749259406),(1442,96218677321870),(1443,103366643826845),(1444,8634067138824709456076),(1445,11806479192865823457309),(1446,120409141239986),(1447,1012672734756945604285477224482),(1449,1085497268139204777),(1450,13356005721448725102666),(1451,1121528813870252208),(1452,1053937981860438159),(1453,134702725243050),(1454,1139516821147631786),(1455,423374103261937712),(1456,1139516821147680944),(1457,153824246902122092289668271055942927532049),(1458,596758433233301074223645048888),(1459,98967724851368),(1460,1139539913509396685),(1461,1139539913509298381),(1462,1657386792527913033),(1463,1585333595596881945),(1464,36573474423075646063656985),(1465,27918057534),(1466,563001636373905437),(1467,941365585442832528),(1468,9298023808193931870364),(1469,981886983818403975),(1470,4612208495364099768382),(1471,4103505916690493054526937070523963172245274690),(1472,145657470096019569166547312004427082432546),(1473,990912328840200339),(1474,113809789468811),(1475,4464634535077707710520),(1476,13872496536165005320217),(1477,1139540462862344379),(1478,3468267142023601340442),(1479,3468267141473241481242),(1480,102816753819818),(1481,1089974476467503274),(1482,98416425255046),(1483,1121502422503899308),(1484,3357667750071486357530),(1485,1085497268072095913),(1486,8412701700842472407194),(1487,12886327359),(1488,11678195775),(1489,70730646787495460602986630),(1490,70730646787495461475434630),(1491,14020088509751536091181),(1492,64987400652645378418655366),(1493,599229175598864247485581377675),(1494,13208413754460270772294),(1495,3468402265407464554518),(1496,69521130771167260804972683),(1497,1094477525197996179),(1498,1080994218401956011),(1499,1139544312226996437),(1500,579425459663930110651060027592),(1501,8707921672962785788108),(1502,63145348290970495287153816260730904605),(1504,1697892797807820856),(1505,72846267097940547285344390),(1506,788210208669253766),(1507,76171182131347190535807180),(1508,1540278906819895321),(1509,792729753094414482),(1510,1612416766616289318),(1511,4612172458869559615517),(1512,76473450479738995181469900),(1513,990912325082046547),(1514,2271899778577775247328590166507581),(1515,120960977551547),(1516,995415378108162204),(1517,1135002771730112627),(1518,2535581007851665260734022372622370),(1519,20771398481735503198137239968799850530),(1520,626472924366164552817562976456),(1521,76473745632148873740386504),(1522,1085496718383251629),(1523,563001634830377008),(1524,1139543212648267957),(1525,1062978719844114637),(1526,132506990739537),(1527,8892127876879786115216),(1528,13466573562360965169186),(1529,968388282986913931),(1530,113652604392412726822567977),(1531,114852565094406983399596124),(1532,1441187618846277661),(1533,8929093429219252453522),(1534,132506990485703),(1535,132506990485680),(1536,963849492678492241),(1537,8412701699742960402574),(1538,1058470171944542378),(1539,9335151499467107565724),(1540,76473450488742895968469198),(1541,1067481768373346442),(1542,1139547610761617589),(1543,13651113095329265180727),(1544,1080985420631179408),(1545,1630361895557636173),(1546,13318999609771288756258),(1547,1878064824006098994),(1548,1139516821147566234),(1549,28413151358205853459415069),(1550,133053592002706),(1551,93695994050526330485137446),(1552,8929215044004330766538),(1553,1085473625619234989),(1554,1666447868389384242),(1555,94904919870141509616984106),(1556,70730278001249820706291850),(1557,6490997537323797552339409535746104),(1558,1441253589946712124),(1559,76171182131347188388020378),(1560,123616834470152191827386402),(1561,1090003058870067217),(1562,73148092724476231900414098),(1563,11806479192865823481912),(1564,1441220604597854256),(1565,1139547609687875765),(1566,4280162592940142247998),(1567,120410684416142),(1568,1089992620221554834),(1569,9335174032306101125288),(1570,73450324179379335143145558),(1571,9335174003719671251113),(1572,3468402267056799039514),(1573,132506990280785),(1574,11585118260682304167978),(1575,1139544862318485692),(1576,130306826453197),(1577,96217603424391),(1578,981868841540862042),(1579,127007553347719),(1580,1085497268139303115),(1581,1139544862318100653),(1582,869297544769175725),(1583,1139547610761887925),(1584,1053963823470960778),(1585,8634058074443668545626),(1586,8929215044004330725581),(1587,114905274089534),(1588,1049465171377447046),(1589,13651113095330943262770),(1590,1121528814205796553),(1591,1585329197550370833),(1592,846779544618852499),(1593,129207784546474),(1594,8043645175991202480190),(1595,1585335794620104733),(1596,1058466322915647630),(1597,8929021365024385925136),(1598,8929034874177625145458),(1599,1139516821147066461),(1600,8412584591307564245127),(1601,68915892971992665942253714),(1602,8412526042313250930856),(1604,120409074057386),(1607,102816149790859),(1608,1117012564556595289),(1610,423374102792110105),(1611,8707709930654252056605),(1612,842269349062525062),(1613,6936818041062713081990),(1614,103366643761291),(1615,846779546095444138),(1616,846779546095444141),(1617,133055739748507),(1618,9335169527061367193780),(1619,864790096045736000),(1620,58035339234529919429312576),(1621,36574175471425633317494801),(1622,15235178663),(1623,9298244509318241452204),(1624,864793943195304000),(1625,837755298839748666),(1626,842264949606695046),(1627,102814606057614),(1628,9335142475223274987690),(1629,105563452260415),(1630,9298280541963685331113),(1631,995415378779332754),(1632,1139543212648366256),(1633,833262699832221838),(1634,118208775643270),(1635,118209245298823),(1637,1116976276444995638),(1638,1121528814205788361),(1639,120407731691654),(1640,8043649713130431463562),(1641,136353804386393),(1642,117661569843289),(1643,1053925882802675799),(1644,1089954680358510679),(1645,1139516820946280621),(1646,128104850071694),(1647,7932888164652555518086),(1648,8634058125027780444298),(1650,9150454358104169881752),(1651,6936818041062713122950),(1652,117660629778495),(1653,124528694319546960622256176),(1654,84122774093878),(1655,70730204205270724592730263),(1656,1053963822531436699),(1659,120410617364573),(1660,96768768688283),(1661,13208386729564038815782),(1662,8670996655768945770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da16fc42709bd 0x2bf205bc20500a6 0x2f0c516434386d2 0x151c2fe442b8f0a) (w 0xd0c2c9448b8a8a 0x158e67083948687 0x16c58446d592e2 0x218416487f68deb)) (q (w 0x25b2430c6a30a4a 0x5fa4cec9590ae2 0x2ae44c3859d0502 0x752140c75f0ec6) (w 0x7562d685ab00b6 0xe1a1a8c3510d35 0xde421449e180fa 0x2afe2778c48944f))) (q (q (w 0x25d257ec07f14b5 0x2efe2128b51879a 0x177e2d68c730bbd 0x2f0e4aa857112d1) (w 0x2c624c00d1789 0x321e10e82231902 0x1c005800d0eb9 0xddc4ea4c8b9296)) (q (w 0x248c3148926991b 0x2afe3518abe9927 0xd92664c1cf193d 0x1cc0474ce3895e) (w 0x82429b8404811f 0xc7418d8c8499e7 0x17fc1fd85aa99eb 0x34062e68b8a99ff)))) (q (q (q (w 0x1a7a681c4af0109 0x10c43054d058bb2 0x176407a8c5a8c17 0x312e625899481eb) (w 0xd9625784ff06c9 0x252c4a38629129d 0x28743148c7c929f 0x1c005800d0eba)) (q (w 0x73c2d6494f929e 0x2c0068168943b 0x58a683c543000e 0x87462e4d09801a) (w 0x259c314896298bb 0x7060f081c09a17 0x1c3a0f0c15d0096 0x119c13d470f8db6))) (q (q (w 0x2ccc2034d0d88d2 0x18a445c4b3380fe 0x88c1ac4d0f916e 0x332c4544d118582) (w 0x344e2b8866c9997 0x138a591c07f1645 0x337433e4d15822e 0x31be3518c6e9a2f)) (q (w 0x192a68ccc310e59 0x1a8c5b7464b82f2 0x346e31a89ac96df 0x193268ec4a50065) (w 0x11605a8ca5008a 0x12bc68fc4131329 0x1dd439346a38d46 0x1140fa8ca49a43))))) (q (q (q (q (w 0x177c0fa85ac9a47 0xd0e1a18cae9a4b 0x214a67bc42719ed 0x27dc42947d38fa6) (w 0x88c54749f78a42 0x34a60918bca9a4f 0x349a695c3cd1379 0x9141474d2d839e)) (q (w 0x34c619282ee9a5f 0x200a679c08119e5 0x1c40b800b001a 0x2cfc34e4d33902e) (w 0x2c003876c967f 0x2a7a69ac93f001a 0x1c0b24d37838a 0x1c5524d39801a))) (q (q (w 0x34ee484800d0016 0x17f430085d70841 0x1f063e080149a7b 0x764004805b1869) (w 0x143c3e08ae50242 0x1a740a4846b0032 0x17d433e86530cae 0x2a1434d85cd0bae)) (q (w 0x2a1462183590462 0xed61ac8231076a 0x58c0b2857316cd 0x122a61ac32f0662) (w 0xcbc0038c4386aa 0x2a69fc3b50662 0xcc41978c351886 0x3261acd3f076a)))) (q (q (q (w 0xcbc1988c351886 0x2045d14c35876a 0x34f401d81b9032a 0x53c00480051982) (w 0x175c33e8aad096e 0xc8432a85fd0d26 0x8d41da858d02ee 0x1a4c5a9403b986a)) (q (w 0x2e8e25b867c832b 0x1f40a18a81080d 0x2c22621c16d024e 0x310e621800300ee) (w 0x1641fd8cef0285 0x1f02621cc4307b2 0x2a4c27081db1796 0x195c25e84631886))) (q (q (w 0x1a4c34b86550cfa 0x180420b841b0bfa 0x330419983310642 0x16340a680190076) (w 0xee61a8235076a 0x65433e8aad1a79 0x163411a83b50076 0x2e5a01dc14f186a)) (q (w 0x1c0b181650ae6 0x151c2ec800b001a 0x65601d82c10576 0x19d40ca83510bf9) (w 0x1a6a01dc03b0cf2 0x20421041958642 0x6040dd820486a3 0x12843a38032876b)))))) (q (q (q (q (q (w 0x12bc5854421819a 0x12f600c880908c7 0x118e00c8463103d 0x81a3a3c05d183d) (w 0x2a4e001802103b6 0x1cba007c00b001d 0x24ec005800d000e 0x24ee0068c7c8e5f)) (q (w 0x2e325cbc05d0fad 0x11c0e14b8d80ba 0x307e02e82d905b6 0x35e06b80dd02c9) (w 0x2d7a06ec431181d 0x1bc2e34b5f8546 0x2f605e84d08b8f 0x1caa607c1890411))) (q (q (w 0xc2c5a74c3589ee 0x2d3e0fb8c9e8617 0x1ec2621c1bb0b3d 0x13dc3964c7d9862) (w 0x31f431b4cef89f6 0xf4c2d84c7d84c6 0x30d627d8c349a7b 0x5fe314863502fd)) (q (w 0x1ad269fc013030d 0x1a2a6a0c2a7053a 0x1722332c5ed0cca 0x6344fd45c987ce) (w 0x3516596859c9a87 0x20d26a3c4ed0a45 0xbd418f851b09fe 0x352e03f80d29a93)))) (q (q (q (w 0x2c626a6c07913f5 0xf3c2014d4f879a 0x354e03d89fa9aa3 0x35564f781f1195d) (w 0x355e2da8d45172d 0x297a0c7c18f0d49 0x292a6acc2270442 0x3ec52a4d5b8ca6)) (q (w 0x269c69782db0192 0x3576122805d1472 0x26626afc6551495 0x358e38a8d618032) (w 0xbf402e8d658692 0xc01489709acf 0x35826b4c20b0dd6 0x359c46d4d6b80ba))) (q (q (w 0x81a6b6cd5b1186 0xcfc5f381bb041a 0x91448180810032 0x236c45488c31246) (w 0x16642684d6d9ada 0x13fc4d045998d1e 0x268a6b7c0190826 0x347a6b8c01919a6)) (q (w 0x20441548d1f99a6 0x52441a4d73829a 0x351e2098d469aeb 0x1fb402e8d6f1ae9) (w 0x35b411589210452 0x13d448b4d779186 0xad615a85fe9af3 0x35bc20489211206))))) (q (q (q (q (w 0x1fb441a84ff1342 0x1740a781490032 0x35b66b68d771186 0x2a126bbc3a50c01) (w 0x3302134c26b04d2 0x2ffc2864d7b8b12 0x18026bec5d90d3e 0x18021d8c3b70762)) (q (w 0x3462633ca8d18ce 0x2ffc5264d7f8816 0x360e0108a8c9b03 0xe0a6c2ccd3133d) (w 0x116c31d4d8789de 0x362637186b28c77 0x30921dac3b505b1 0x1a92612c4e10c4e))) (q (q (w 0xa846b24d8b8032 0x22a40a288111b1b 0x363e461805d11b6 0x8346c8cd630699) (w 0xa846cac05d1b27 0x646c24d979022 0x1a74313863d124a 0x35b449388c300ba)) (q (w 0x36663138b389b0b 0x366e0c089f90411 0x6435286ff0e8e 0x248c6cec2a100ba) (w 0x20441508d971b0a 0x363c17a88a9028a 0x1c526c2c8c311b6 0x8346c7cbf91ad6)))) (q (q (q (w 0x361441a88db1186 0x219602e88649b2f 0x1743298a4b10f9 0x230c6c2883505f6) (w 0x307a43ec01911b6 0x1acc30886e9150e 0x13841518299084e 0x1e8c07d8a350692)) (q (w 0x854107871f0d7e 0x2a5c3528b73171a 0x1fb443e8923048a 0x217c48c814b0032) (w 0x20d417d88a900ba 0x367e46d88c31b0a 0x248c12283b50e8d 0x1c5451c89a710fa))) (q (q (w 0x367c40882a10692 0x20d417d88a900ba 0x365c46d88c31b0a 0x2b0c612869c876b) (w 0x2e343ea80fb146a 0x18f434e487d80ba 0x2ff42af87a48c7b 0x10242fd890310f2)) (q (w 0x17448d80191416 0x21941518b1c984b 0x1dac38f86bf0692 0x293400c8a350a46) (w 0x246c2ff8bff0812 0x1fb26c2c4e700ba 0x281c29184130296 0xacc1a488110e3a))))))) (q (q (q (q (q (q (w 0x365e46d89251496 0xb643f681bb0b21 0x1a9454b86bf0436 0x1a9602e8b1b048a) (w 0x2c2a6cfc05d1615 0x368600c805d19a6 0x5144088d9d1635 0x20441508d951b42)) (q (w 0x236c45488c3028a 0x34a6cac3b509ce 0x18c2e6820b00b6 0x2046b68927184a) (w 0x139c46188db1206 0x6ec6134c25876a 0x18c612820b1636 0x240c04088790806))) (q (q (w 0x282c20488a9044e 0xed4273805d0032 0xbec5028715134e 0x236c4618d95106a) (w 0x357458d4c25841a 0x52c4088cd30542 0x248420987ed1206 0x306c5028715184a)) (q (w 0x22a402e80191416 0x20d417d83b509ce 0x83446d88c31b2a 0x2a4c2b08a8c940b) (w 0x17342ec80b70c02 0x281c2918d850812 0x365c1a489210e3a 0x249c454805d0032)))) (q (q (q (w 0xbec1da84e71ada 0x236c4618d95106a 0x319a60dca4b140a 0x17342ec80b71526) (w 0x1a9449086551b0a 0x35b449388a900ba 0x230c17d83b509ce 0x236c00c8c1b140a)) (q (w 0x100a1dacd95106a 0x35ca352c9751822 0xcbc492869d0c4e 0x2682502c7ed0032) (w 0x104c00c84e700ba 0x297c50289210fda 0x2484114821d0446 0x249c45488c30456))) (q (q (w 0x2c4a502c3b51ada 0x1a72589c1b51982 0x3046197835904e6 0x6b430084091ae1) (w 0x17434c8b39016e 0x306e6b689271186 0x306c31386931895 0x640a6838919a6)) (q (w 0x30441988a5f124a 0x22a46b68927076a 0x197c0c48c449837 0xf4c2d38a8f040a) (w 0x2b2c34c83ef0bb6 0x3ec51a84e309c2 0x1afc4324a3594be 0x32ac4e68b030ed6))))) (q (q (q (q (w 0xe243f6881119a6 0x64492814f029a 0xccc17a88a9146a 0x230c60d89210662) (w 0x35b44938a051822 0x262c68f4a35876a 0x1fb41668b131242 0xd640a7814d0712)) (q (w 0x22a400c8c11146a 0x24941da8d6d124e 0x367c461498b940a 0xed400c814d19a6) (w 0x3ba4c5c98b09ce 0x88c10e8a5f065e 0x17427789a081df 0x24740c28294940b))) (q (q (w 0x6ec0008a8f0196 0x219416c80ff01fa 0x194c3968923048a 0x283425684a909fa) (w 0x1f544d189a11432 0x217c48c88f116e6 0x20443f6841300ba 0x297c41a814d029e)) (q (w 0xbd419783310666 0x222000c03b1242 0x13f409682ff16c6 0x39c36384ad0952) (w 0x1f5c4d189a110fa 0x217c48c88f1138e 0x2484209883500ba 0x18f449182450076)))) (q (q (q (w 0x1fb452f881103ba 0x5240a682970576 0x41ac814f1a22 0x262c07788a90032) (w 0x230c6b68927076a 0x1fb420989a08003 0x248402e8019029e 0x262c00084e70076)) (q (w 0x230c6b68927076a 0x15641ce85828003 0xfdc1ba40898aaa 0x1552065c5ff155a) (w 0x444640e78a5e 0x3be32280b28003 0x3fe306863b0c21 0x1ad436f87b10a5a))) (q (q (w 0x18b4306412d8d66 0xbfe3b7816b0a5a 0x32a199c5cd0bfd 0x2b435440cb88d6) (w 0x15c60143b58c4a 0x297a235c5b10eea 0x1d3c258452d8b1a 0x7d42d744b18dba)) (q (w 0x51c41a463b83da 0x1a6a363c7ed0d53 0x89c58946dd84e2 0x1b7613986dc8dbf) (w 0x1e3a3a7c52b0c21 0x2ffc4d2478f80a6 0x117c31c487d8bfe 0x172a31cc66d0ce2)))))) (q (q (q (q (q (w 0xf7c2e5498b97e2 0x2dcc42785a087bf 0x2e7c00a45cb8a56 0x2ab663a88ec946b) (w 0x12ea565c2a31055 0x32ba589c323064e 0x10c43074b63838a 0x148424f891297e3)) (q (w 0xbcc0f7833c9823 0x1fc1044c1b85de 0xd6c1af8484984b 0x31162c68600984f) (w 0xd32394c07f0e51 0x1c3c18c4c4b842a 0x1c3e03c8b448633 0x27ba633c3111065))) (q (q (w 0x82a63ac1f703e6 0x13fc48a4d1f80fe 0x30466088d5d9066 0x35b645885851169) (w 0x1faa1dbc3b70079 0x92463742c98592 0x13b4482424989fe 0x87c1034d718a42)) (q (w 0x8bc403421f838a 0x1a9c405422f8d56 0x2c69c46a78d56 0x24ee4a3893a9a73) (w 0x1f92682c3291a09 0x302a6b9c7fb0546 0x11c40634c0b8b4e 0x13b43f74d85813e)))) (q (q (q (w 0x13e43964d958ffa 0x35c07c4d9789fa 0x150429e866a81af 0x1a341f28bd48a7b) (w 0xf6c2684bd58d12 0x13ac5b989a10ea6 0x367e1858cee9b3b 0x3e003800d001d)) (q (w 0x1a2a6d0c3a10b7d 0x9145c64da384c6 0xa8c24f86709b4b 0x2c862188b209b4f) (w 0x243a6d4c24f05dd 0x297a6d5c90d0b6a 0x2b2c4224dad8646 0x36be15189129597))) (q (q (w 0xa8c6454db1914e 0x343a04db38976 0x1cea6dac00b000e 0x36de0058007001a) (w 0x24a443188f31359 0x250447d89ac90c7 0x7dc6574db990e6 0x41c3584dbb8bfa)) (q (w 0x1c0415b4105820a 0x12045138482856f 0x289e277882e8e03 0x6cc6dec1ed1a71) (w 0x370619880f49b7f 0x25844ad803b12bd 0x233c68988d29b87 0xcbc6834dc59196))))) (q (q (q (q (w 0xcbc05a4dc78662 0x5e411c4dc982f2 0x1f1428d423982ea 0x373611883589b97) (w 0x3400580071435 0x2e6e2e68b9a9b9f 0x244a6dbc9431b6d 0x373a6e8c80f095e)) (q (w 0x12bc4694dcf9256 0x37566e885209ba7 0x3a6ebcd3916b9 0x12bc4b6400f8fe2) (w 0x374c40447f19046 0x376627f88449ba7 0x376e29084ed1229 0x37764b384ff1081))) (q (q (w 0x377e6ea84ed0fe1 0x378641184a1124d 0x376a6eccdd912d9 0x128440c4ddb9bbe) (w 0x243c655890a9bbf 0x378e40789130fd6 0x379648a8dab0d1d 0x3702260c4610981)) (q (w 0x17340ea4dc182f2 0x24dc6488d7083ab 0x12a43964d719bb6 0x37326edc40b081e) (w 0x1c6844dcd8662 0x79405a4d098016 0x379e2b8824683cb 0x32ba659ccb31189)))) (q (q (q (w 0x5cc11a8de98b12 0x102c20784c09bd7 0x268c58589b50f6a 0x2702260c5711332) (w 0x342c6354ded879a 0x1cda685c96312b6 0x16d45be4def8826 0x37ce0b285b09be3)) (q (w 0x30826dac83b1b69 0x37d61b783cb0a0e 0x37de3f884ff1319 0x37e640e84a11241) (w 0x37ee3ef84131081 0x37f620484050591 0x230a66bccd7123d 0x20d26ffc8090942))) (q (q (w 0xd92700c7ff0942 0x2344469882d0c52 0x380e02e880911aa 0x3612678c3ed19e1) (w 0x17416d427984f2 0xb7602e82dc85b7 0xb62170c05d05c1 0x1743e142d980ba)) (q (w 0x192e138864a8f87 0x37026c2c5131b0d 0x144c6a34d878076 0x2aa62458aa89a8f) (w 0x3d20e5c05d0395 0x5740e040f582f2 0x5fe0b0817e8383 0x172205ec05d0179)))))))) (q (q (q (q (q (q (q (w 0x14fc4c545c98a7e 0x278e24589e29317 0x10825c7c05d171d 0xd045af44218a2a) (w 0x90e0af824296bf 0x1c8a0c7c05d031d 0x1745de45138a26 0x2ef60bd8d7c8e47)) (q (w 0x1c0228ac5151821 0x17469747018a2e 0x5fe2a0817e9823 0x18aa505c05d1415) (w 0x122c06545178a2e 0xcde19b8bbc8197 0x2eaa315c4371be9 0xdac56c4bbd80aa))) (q (q (w 0x2594685895295b3 0x11941b78c289a17 0x1f7a232cadf089e 0x34e2614c7ef09de) (w 0x1f246eb4d2f83e2 0x3706081857e9afb 0x2ef2033c57100cd 0x14ac28b4bbd8012)) (q (w 0x375e08188468a2f 0x37d618e831b1915 0x381618e831b1275 0x24b2703cc2711e1) (w 0x1f9a704c83d0206 0x17446788cb00ce 0x230e24f88c280cf 0x2aa2041c0830f81)))) (q (q (q (w 0xec401e43438686 0x1cce3c687328763 0x1e3a705c49f124d 0x9742114e0d835a) (w 0x155400b837e9c1f 0xdfe0fe8402802f 0x322a42ccbdd10b1 0x2482708ca5f093e)) (q (w 0x234a709c965093e 0x8a403348c39186 0x13bc49a4067841a 0x385e0b285de9c2b) (w 0x2f7205dc0bb01f1 0x1e3270cc86f11f2 0x13bc2894e1b879a 0xbcc6988ca89c3b))) (q (q (w 0x46408787409953 0x109c2738bae8e83 0x34f25d7c4e509c6 0x5941794d3d83a2) (w 0x289c46e4e1f82ce 0x388628484e0944f 0x103c22b825b1a31 0xd245858d9d171a)) (q (w 0x12340818a051b0a 0x266438a82fb09de 0x123602e89c50eb2 0x137a5c6c1470ff5) (w 0xf3c60144df891e 0x368e6d183489a33 0x388e08c811d0eb9 0x38960af81610c21))))) (q (q (q (q (w 0x1d3a1b1c05b06c5 0xac4625474f8862 0x389e0a2881e9897 0x26664cc87151855) (w 0x30ae57881ef03a9 0x1cc26c0c6971b01 0x29541eb473184de 0x2cc2004a7994f2)) (q (w 0x23b427f882e9c53 0x26a64d482dc9c57 0x14602c80511611 0xb72710ce2111d9) (w 0xbca4f4cbf913d2 0x4945d54bf9839a 0x46c5c14bab8012 0x1ecc2a28b1e9707))) (q (q (w 0x15142a385fa8f67 0x38b61d48392963f 0x2192223c4471445 0xf3c5d54e2f81f6) (w 0x38ce55c859a9c63 0x386271ac2311a71 0x2b841794e198b6a 0x385e0b78e169c6f)) (q (w 0x385a5edcbdb1135 0xc4428d4e1782d2 0x76c0b980629c73 0x38e44934e3b81a6) (w 0x38e641a891f1242 0x38f608c811d0e75 0x2e4a71fc1cd0dd5 0x86c3f34e418ca6)))) (q (q (q (w 0x391605180c49c87 0x391e070807d0285 0x39260e78d25166d 0x24da725c6a71145) (w 0x2dc2ff4dd79bae 0x30de02e8c36816f 0x6408183070179 0x393e0708b949c9b)) (q (w 0x2f9a721c1471c85 0xfcc4134be78032 0x2ace1f98ab2904f 0x209e1f6863b104d) (w 0x394615381830525 0x2682729cd470fd1 0x271c45149a18032 0x122a72ac0191c96))) (q (q (w 0x32445854e57841a 0x17345ff4e598032 0x2f661b48bd89cb7 0x239a585c0191615) (w 0x8bc1a649cb9396 0x28d600c8a349cbb 0x1a22633cc671229 0x643e046899b56)) (q (w 0x93c0e287c88f83 0x37a60b98de89cbf 0x397e1788e5f05dd 0x52730c227181d) (w 0x54c16640158032 0x39960878cc69cc7 0x327a4e0c5291381 0x399e1a4820d05ea)))))) (q (q (q (q (q (w 0xfde1fb83ed1505 0xd324c2c24f1309 0x646f14a839cce 0x2d40f28ce49bc7) (w 0x643a44ce58642 0x38d611a8e348e93 0x1f22733cd610ebd 0x2d7464f824f0446)) (q (w 0x39a61908a65039e 0x11fa5c3c019170d 0x64292447f8032 0x148600c85208a4b) (w 0x13424e6c0191399 0x6426744d18032 0x132e00c84ca899f 0x147a291c0190a45))) (q (q (w 0x64241451f8032 0x121600c84848907 0x134a240c0190901 0x644ec44d38032) (w 0x2a6600c8a9893b3 0x2bd2360c0190d81 0x644c94af58032 0x271e00c89c69327)) (q (w 0x267a5b8c01916e1 0x643ea499f8032 0x2dce00c8b728fab 0x1f5a4e2c0191389) (w 0x6452c47d78032 0x2e3e00c8b8e94b3 0x2f3a391c0190e45 0x641594bcf8032)))) (q (q (q (w 0x8de00c82368567 0xb92060c0190181 0x644d142e58032 0xcfe00c833e9347) (w 0x26c21c1c0190705 0x6461e49b18032 0xe6e00c839a987b 0x32aa4cac0191329)) (q (w 0x6464a4cab8032 0x282e00c8a0a992b 0x2df24dac0191369 0x643e94b7d8032) (w 0x2f600c80bc8fa7 0x2e5a5afc01916bd 0x646ab4b978032 0x166600c85989aaf))) (q (q (w 0x2a5a4dfc019137d 0x645024a978032 0x172e00c85ca940b 0x63a6cec0191b39) (w 0x64613418f8032 0x375600c8dd4984f 0x13026d2c0191b49 0x646f344c18032)) (q (w 0x37c600c8df09bcf 0x35c263bc01918ed 0x640414d718032 0x91e00c82468107) (w 0x381a5bac01916e9 0x644fb4e078032 0x1a600c806893ef 0x12325d7c019175d))))) (q (q (q (q (w 0x644cc448d8032 0x6600c80669333 0x52033c74b0905 0x3932735c48b0456) (w 0x20400a4e4d89ea 0x39be11080149cdb 0x2bdc4de800318c1 0x318608180bc95ef)) (q (w 0x39c610380210325 0x32121c1c6bd0705 0x81a739c2c10576 0x2e4a6c1c2051b06) (w 0x39d65b083210576 0x2d841908a651ce5 0x297a73bce75038a 0x311c73a82bb038a))) (q (q (w 0x148a73ac92716c2 0x12b43964a6b94d6 0xf9c2f744a98952 0x102c3af87950a46) (w 0x1ad41858da287cf 0x17645554da399de 0xafc15c893a9557 0x39ee20089109cf3)) (q (w 0x22da73eca5316e5 0x35845174e7f8546 0x3a060e78b44945f 0x210a741c5d30b5d) (w 0xf247414e85828e 0x285e50b84d09d07 0xc2a743c1e70d69 0x3a261a683490332)))) (q (q (q (w 0x202a745c0cd1145 0x2a456f4e8d8296 0x291450141238246 0x3a3e31488ec948b) (w 0x291668e86291489 0x236436a81cf0dd5 0x2e7c23a805d117a 0x19545144e918caa)) (q (w 0x107452688ec9d27 0xddc30288790d1a 0x2ae452984830b42 0xc43af87611486) (w 0x23a40ac84a10a42 0x4e4273880b11c2 0xee274ac65305ea 0x10744b78a330ad6))) (q (q (w 0x56466e8037044a 0x23b45668ca90a02 0x129421c88e904a6 0x3a544758e4b097e) (w 0xbd447281231582 0xeec0dd81cf038a 0xbcc17784e70272 0x23845118aeb09ca)) (q (w 0x46400480c908ea 0x202c5cf80a9014e 0x17445e814101aa 0x240028e90806f) (w 0x94e4b888d8844b 0x1ed4521848306ee 0x11d421c86270cde 0x20ba1dcc8eb173e))))))) (q (q (q (q (q (q (w 0x23a452289f31c3a 0x23ac72584a50772 0x23744058009044a 0x22f408c8b9f0466) (w 0x50401b82ef00ba 0x46405380a901aa 0xde064805d117a 0x2e7a112c2f50a35)) (q (w 0xdc50f802704a6 0x2d144fa800a84a7 0x12fe179824f0773 0x17445e81cd11c2) (w 0xb1c5cf82530c3a 0x17445e813d006e 0x140c1c38ade84a7 0xbbc136813b09aa))) (q (q (w 0x2384003823b0646 0x9b6027805d117a 0xbbc11b85b513e5 0x5d4113825711ce) (w 0x27d44c7820d04da 0x187450f88e5058e 0x2e7c02e88bd027a 0x287c06c81590fd2)) (q (w 0x17445e813d0c3a 0xdbc2274237973e 0x23443c8adf07ae 0x12845d7898f046e) (w 0x202c01380c908ea 0x94c30e8a1f01b2 0x2e7c02e88bd027a 0x109c7104237806e)))) (q (q (q (w 0x2ac44738bc90e6e 0x1d7c3b282271486 0x564250852504da 0x263c204808d041a) (w 0x238457e8c0313ea 0x4f41638b9f1146 0x17445e825311ca 0xdc50f80d91016)) (q (w 0x7341dc425391b2 0x94c0e684be84db 0xb1c5cf88e1046e 0x17445e813d006e) (w 0x3074127800a846f 0x27d45a2802502c6 0x73c39386190466 0x2e7c163813d046e))) (q (q (w 0xdc02e88bd11c2 0x31dc5288482806f 0x48465d42378942 0xdc02e88bd11ba) (w 0xb1e3af89d284a7 0x32d21dcc13f0e4d 0x1c9c4b844bf831a 0x29ec04084bf071e)) (q (w 0x15fe24f857e92df 0x1c9c145878311c9 0xa41dd88a30136 0x102443c878506ee) (w 0x23644b788e31516 0x1d5c50a89af0ebe 0x2b5c41784ef099e 0x3ec08c8cb1021e))))) (q (q (q (q (w 0x131401b805d117a 0x26e44382530862 0x26c145ca5511b1 0x2b1a04dc887006e) (w 0x15dc1cd47838052 0x1e1421486270812 0xeec1e083bd0872 0x127c2bf8abf084e)) (q (w 0x194c475839b88ea 0x2b1c0148d1f05d2 0x3ec42a88df11ca 0x26c474813f023a) (w 0x238c087882f0022 0x32c446c8b9f12de 0x22f401b8253098a 0x10245cc409b80ba))) (q (q (w 0x28b443c83c18776 0x2e7c04d87270052 0x4fc65880fb04a6 0x22f4087882f11b2) (w 0x29545cf409b80ba 0xde01b88d90136 0x26e1c6813f0809 0x94e2d685d1185d)) (q (w 0x10a601b885711b5 0x2384673826b04d9 0x393c0a0813d01c2 0x236c5cf805d117a) (w 0x28b22bbccbb006e 0xe3404d83c18782 0x48441788dd11b2 0x15dc07d8cb1021e)))) (q (q (q (w 0x22f401b88db173e 0xf0446e457780ba 0x4841c6809b105e 0x22f407d8cb1021e) (w 0xdc46d8b9f00ba 0x4ac19181588137 0x2fcc17581f3011a 0x10a40e6870f154e)) (q (w 0x29fc04d814301b6 0x2e7c02e88bd11b2 0xde01b88db0aee 0x297a04dc4310e91) (w 0x113a175c0011876 0xfb41ea43c1987e 0x2c0038c488853 0xf641bf81d88aef))) (q (q (w 0x34e21bfc1ed06c6 0x191433e81af0dba 0x7b42fc85f70166 0xc03c86f48aff) (w 0x1bd22e8c1d703b6 0x1bd60ec8b590006 0xaf616282bd1a71 0x52443cd830029)) (q (w 0x2e445c9496f94ba 0x19f42f989a493e7 0x291673882048be7 0x18042eb858b1771) (w 0x2a2e19985ff16ae 0x52560c7690b59 0x29c60e4ad78f0a 0x2ee652a8014973f)))))) (q (q (q (q (q (w 0x11b62c6846d0cf9 0x52443c5d1110d 0x16c5d54c1d80f2 0x3a2c4054bab83b2) (w 0x8be1178e4a9893 0x5231ec32b0c79 0x4cc34f4ca981ca 0x330e6618c849977)) (q (w 0x19f20ebcbab03ad 0xddc43c40f781ee 0x392e1108a349757 0x10c42674e718bfe) (w 0x3a46526869c9d17 0x31a40138b7b14a9 0x303461581fd080a 0x2aac1ec8af11a72))) (q (q (w 0x1a6c5d883ed0a1a 0x19cc2fa89bd0d32 0x1da458f858b0b1a 0x39b25d8c6571516) (w 0x1bac00a4a7f94fe 0xc3758a349d2b 0xdfc53f840307b2 0x2ec44f585fb0bae)) (q (w 0x2ec632a86571516 0x34370869108d9 0x19142364e97963e 0x2c7c1c3800706ea) (w 0x100c1e78e9710ba 0x195453f865714c6 0x29345c140079762 0x1bac3e0438786ea)))) (q (q (q (w 0x19f457d81db14fe 0x5c408d83870b16 0x195c5d88a63163e 0x1c32385cd0caa) (w 0x11b603b8d50870f 0x9d4013870908e5 0xdd45268e91080a 0xe1c4f08b1900fa)) (q (w 0x298c58f80070c8e 0x19545d8846d0cae 0xe1e6668be2800f 0x298c1c385d9000d) (w 0x2c7c32a86571762 0xe1e2fc8886800f 0x29aa077c54901dd 0x4ac27382f5041a))) (q (q (w 0x238451f8a650916 0x11b60be817702f6 0x11ce2c68aff0cf9 0xe1a095c12b1341) (w 0x2dec35c438794fa 0x30ac67f8209151a 0x29342fc8a29070e 0x1a5c204846d0836)) (q (w 0xc94329867d0cae 0x10240958271066a 0x4ae34b869508e6 0x7bc0f98a7d12dd) (w 0x2c52095c12b0652 0xc0288b8501da 0x29742fb89a480a3 0x10242368a350836))))) (q (q (q (q (w 0x17344d240ed8256 0x6a40318ac6870f 0x15fc2f9820900a2 0x20432b80ef149a) (w 0x3b451a841b070e 0x146204846d0256 0x330a076c0ef0d39 0x19d434c85d90bee)) (q (w 0x20407780f704e2 0x144076c0ed146a 0x3b2028c40908da 0x1024236805109ce) (w 0x2eea003c655000e 0x3282028c5ab07d6 0x7bc34f40ed8442 0x3be2ec8af1104e))) (q (q (w 0x183407bcac30fa9 0x9c660486988257 0x20cc33e82fb1859 0x9c452685090b16) (w 0x109c4be8431120a 0x91430686110c4e 0x1f5456189090cc2 0x229c1a08d610e2a)) (q (w 0x271a236c00711b2 0x19f4585829708f2 0x9c42738a4d0b16 0x109c3048431120a) (w 0x229c46c83411212 0x1c330897d1222 0x1adc6c842718c4e 0x19f44d082970812)))) (q (q (q (w 0x24242738a4d0b16 0x1c46c88a70682 0x15fc09087028aff 0x2dcc42787d51586) (w 0x230446c88a70682 0x17ce003891108da 0x34ec2c68c2d0cf9 0x1a7461d82f50652)) (q (w 0xca42398d3a8d2b 0x3ec1778d310d2e 0x241434a84e70136 0x9c4308823d0be6) (w 0x1c543ea8ac30c4e 0x236445383411ac2 0x25f4488846d1182 0x2682138c0070cc2))) (q (q (w 0x11b6273869117da 0x302426e8c591691 0x24142f9867308da 0x9c461e84270862) (w 0x23641a0866112fa 0x1c4888597114e 0x11b620489a084e3 0x14ac138447398da)) (q (w 0x1c48586531222 0x15fc21442718caa 0x17342d5805b1672 0x1c138890d15e2) (w 0xfb423983748aff 0x2a5a239c90909ce 0x34ec2c68cc1041a 0x11cc34f82f503de))))))))) (q (q (q (q (q (q (q (q (w 0x16ac2bf86470c8a 0x229c46c834115e2 0x1c138890d0b9a 0x1c3298a28800f) (w 0x73c54140078caa 0x1a0c34d891484e3 0x11ce17a85b30c4e 0x70a2bfcdb111b1)) (q (w 0x12120e1c3c50dde 0x39f434543c58e96 0x1a4660b8b728be7 0x17fa34aca9711b5) (w 0x9c400a441f883e 0x1bbe1e684e48d6f 0x2a3c2ae8be514bd 0x15760e78d59040a))) (q (q (w 0x36b2381c4ed0a41 0x125c4d14827864e 0x221e2c4860090bb 0x1f2a116c22d083d) (w 0x20d220fc1d916b2 0x13b427789270c7a 0x87464f463d89ce 0xe423e5c1c5063a)) (q (w 0xc7452f40238046 0x2cb43eb43918636 0x17ce2da85f292df 0x7de0fb81f51991) (w 0x104c29184ef1ae9 0x29fe6ed852294d7 0x100c20283c71569 0x2bc12b4ab58832)))) (q (q (q (w 0x2c66209852295ff 0x2d664f981f11949 0x2e0e0a78cab0fd9 0xa4c12e80970d5d) (w 0x1c7c37f8349051a 0x36446c582170422 0x356c168885f1232 0x33a400088a91246)) (q (w 0x1954244409791b6 0x3582244c001039e 0x1da42ef46af99d2 0x7cc6af8a449763) (w 0x2ec40bc81731726 0x444685e1039e 0x2a1c5e64bb19496 0x30d25ddc67d1622))) (q (q (w 0x17bc2f6816b0742 0x37c43458345061e 0x1f5439f8bbb0c4e 0x24645d8891f0b6a) (w 0xa5c67488f110be 0xa6414f82a31496 0x1f143ca88db1152 0x25c30189270d5e)) (q (w 0x139c1e38d14861f 0x31dc2908917106a 0x125c25b89030e06 0x246c0008927061e) (w 0x22a415088111496 0xc3e357875f11b6 0x27ec5f0807f0911 0x246c610878d06d6))))) (q (q (q (q (w 0x3194718888d0bc2 0x2b0c37c44898002 0x2a1c3ea83970c4e 0xf3448f8be1164e) (w 0x23c448c8c650912 0x180c67485e11236 0x13bc27e8903122e 0xc3c15184e709f2)) (q (w 0x292c46d88a9012e 0x2c441bb89b08913 0x13e663c8405123e 0xbaa37cca871879) (w 0x73c7418b450a1e 0x87c27c86f9123e 0x1cc22a845f08ae 0x103c20587ed0962))) (q (q (w 0x2c6429089030812 0x23c448c84890a46 0xa845258ce9111a 0x1d7c46d88a90546) (w 0x418780970d5e 0xa844088145106a 0x12ca10fc8db1152 0x85c18c87d504ba)) (q (w 0x1c541a4834d03ce 0x217c48c81291ac2 0x1342175c67f05a2 0x10b4395430f89de) (w 0x367429184cf081e 0x245c5b9875309de 0x8f417780fb0242 0x5ac3ea8a0d051a)))) (q (q (q (w 0xbd40f38309042e 0x1c543af8349069a 0x20d4478885f1232 0x236c04b821f05d6) (w 0x358400088a919d2 0x63468f409799d2 0x2d2c10d86c685d7 0x249c6b087151b22)) (q (w 0x33a446d821f012e 0x245c1908b4c812f 0x87e27f84ef124e 0x87c58c814f0fd9) (w 0x2c6463f85ee88af 0x115c41a44898826 0x4146823d0292 0x1f5450680971152))) (q (q (w 0x249222bc9c5140e 0x191c20989cd13ae 0x88c1148a5f0fda 0xc845b080b5041a) (w 0x12c614b8c5d0bc2 0x8341148c010e6d 0x12c44938d4906b2 0x1f1422b8297123e)) (q (w 0x27146b08ab1140e 0x115e000888d0fae 0xe2467144b1812e 0x9bc323821f124a) (w 0x52441a80b50c4e 0x2c6210fc14d1022 0x249c27f873715aa 0x295c10e8a5f043e)))))) (q (q (q (q (q (w 0x1784168820d0446 0x104c0a48835123e 0x390210fc14f0fda 0x344415d8a5f038a) (w 0x1d845298bf7124a 0x22341ac84ff1632 0x189c35144b38002 0x39d44928ce509f3)) (q (w 0xd6414b84b3124e 0x52441a891f0bc2 0x53c3f6814d1022 0x22a44468603043e) (w 0x281c58c44b38002 0x249c6a484ff0f9a 0x1fb425986a38642 0x12c40a4814f106a))) (q (q (w 0x12c648f80970002 0xd6414b89931639 0x20443f684130d46 0x5240a6814f106a) (w 0x247448f88a9043e 0x444689230cb2 0x245c31e89a0843f 0x246c6888e5f0242)) (q (w 0x20441c48b828c7b 0xe2631e8925029a 0x115a31ec7ed0826 0x115e04b84b1043e) (w 0x8cc1768a5719f1 0xb4473485df0c42 0x115c3e581cf0bc2 0x12c60008097111a)))) (q (q (q (w 0xe442ef8d2d1451 0x1abe3e581cf0642 0x2a7c2b38a6f0e4d 0x1f2c0e785e10bbe) (w 0x2e4c3e585df1452 0x115c25886af039e 0x25c00085e1111a 0x4fc6a1820a8d8f)) (q (w 0x73c30c8a9f023a 0x264e21288788df3 0x4fc1058bd90052 0x16c44fd84d90852) (w 0xfdc37c8a290986 0x8a43638731026a 0xbb454f8c9f1726 0x73c25886af0c32))) (q (q (w 0x22342f0809708ae 0x2a7c53740978002 0x8141118a5714be 0xb440e787270f96) (w 0x25c0c08001111a 0x53c53587ec87ef 0x248c25989c5140e 0x41fb8121122e)) (q (w 0x24740a7863c88af 0x115c3018659043e 0xfdc000888d1152 0x19641c4891c88af) (w 0xe26000888d1152 0x39dc68886471b79 0x268c4938cd3016a 0x178448d83891ade))))) (q (q (q (q (w 0x53417881c507ee 0x1fb42098149106a 0x22340008457029e 0xe24259821e8713) (w 0x344469c421f87ee 0x71405a826f008a 0x53c35187ec8713 0x410f831f106a)) (q (w 0x38e210fc3f7123e 0xfde41a892709fe 0x248c48e852b01fd 0xfdc33f86530caa) (w 0x30c440887b1028a 0xa84151829904fe 0xbd41a4834b1496 0x1784454885f1232))) (q (q (w 0x1c542cb88db012e 0x33a43ea8ac30f8a 0x189c6354457843e 0x5cc32a80b5123a) (w 0x198454344b18b2e 0x36442f385228967 0x12c434f827f09ce 0x7142ce8a5f0b66)) (q (w 0x17844548b930376 0x2cb446d8097111a 0x33a43ea8ac30fae 0x12c6491821f0002) (w 0x18f60bc86470169 0x165c31e84b30961 0x2682258c6530bc2 0x1ad43958d970816)))) (q (q (q (w 0x129c255830902d6 0x1a41a482170422 0x24644928a4b16be 0x33a445488f110be) (w 0x2c2a259c21f11b6 0x12b429246a394fe 0x12c425944ad881e 0x1aa422b875f0e2a)) (q (w 0x104c39c8b188963 0x236c25887ed0436 0x115c3ca875f043e 0x12c610d8dee88af) (w 0x84435184ad1b45 0xa8464a8e89042e 0xfdc2da81451022 0x217c48c8457124e))) (q (q (w 0x25c2f088a911e2 0x165c10f88db19d2 0x35843e2875f0e2a 0x1a521fbc21f19d2) (w 0x30ec3298b9305ea 0x814106821f19d2 0x25c0c08001039e 0x115e44683f7123e)) (q (w 0x8142f087691a49 0x25c0c08001039e 0x12b644683f7123e 0x13644fd807f01e5) (w 0x348434b8619153e 0x1c9c0e785ad0b62 0x223425684570ed2 0x247c04b81810002))))))) (q (q (q (q (q (q (w 0x2d7c454445787ee 0x73c102820d095b 0x115c49280970302 0x87c46d83f7123e) (w 0x15b204bc001111a 0x87e104860107fa 0x297c6ac85890316 0x8242fb837e87ef)) (q (w 0x8f40e682ec87fb 0x6040c687d913f6 0x82c68f8d4c88af 0xc945ad869a8967) (w 0x1a8e0e78af08d2b 0x197a354c6dd1949 0x15ac1fe46af8cc2 0xff60408a2d0242))) (q (q (w 0x2bec13983ff19e2 0x361c351890307ee 0xd6435485d7193e 0x1abc33083210456) (w 0x248425688db0d8f 0x2482256c001012e 0x1b1e00080970d8e 0x33c42eb86a307f9)) (q (w 0x2e4457d82730d3a 0x2b6c1fb83250dba 0x404b89210d46 0x192405f827a87fb) (w 0x17641fb8325049a 0x27ec30085fd0166 0x2a9c48d818d0ac2 0x248433083fd139e)))) (q (q (q (w 0x12b41068001012e 0xe9401140bf8d8e 0x62c44382090ada 0x2fc48140238b12) (w 0x16742d9887c817f 0xd2454182f50376 0x35843eb8715165a 0x292c05f891d0a56)) (q (w 0x8343638ce911b6 0x248c48d8661095a 0x25c49086a3123e 0x14b42fe40bf8002) (w 0x7142ce85b3181a 0x2e8c40843f78376 0xa842eb869307fb 0x360c5418ac50bfa))) (q (q (w 0x22a41fb8c9f148a 0x1c5446d80011236 0x33a43eb8b2d1ac2 0xfde04b89210076) (w 0xa842eb85f507f9 0xd343238c0d052e 0x1c541fb820d1ab2 0x448e852b1ac2)) (q (w 0x33a448f891b1152 0x25c490803b11b6 0x1a8c05f89250caa 0x25c49080011246) (w 0xfde2a58b10817f 0xbd41c88a4b1609 0x42b785f5193e 0x16cc33080971242))))) (q (q (q (q (w 0x2b426c8a2287fb 0x9ac4fd83d50466 0x327c010877507f6 0x16c42fb8b3714ee) (w 0x2b60e785ad18e6 0x115c08b84b301e5 0x186454f88350986 0x294c34582f50622)) (q (w 0xd3438a87171472 0x8ac67488db1496 0x16cc33088a9041a 0x248400081cf0b5a) (w 0x2b43004457812e 0x115c5478a5f07fa 0x455181cf0b5a 0x32ba056c0971242))) (q (q (w 0x236a1fec5fd169e 0x22a4106822b16be 0x2a0a22bc0971242 0x236c525866d1312) (w 0xff41c8856f19d2 0x422b8c9f151e 0x12b633080971242 0x12b2259c1191795)) (q (w 0x26da256c927015a 0x19846748a4b1ac2 0x4f425f82088a5b 0xe4413482ef027e) (w 0x32bc52f856f0a5a 0x12b40e284571bd2 0x41fb8c93015a 0x2fc49380971242)))) (q (q (q (w 0x32bc2b7852c815b 0x248400081cf038a 0x2b435743f7812e 0x12dc64a8810895b) (w 0x2e445ad85f50cfa 0x83448d8c730b5a 0x9fc044452d9ab2 0xc2c30687810c93)) (q (w 0x2a5c4d78ac3053e 0x14ac3eb87d51b22 0x247442f8919123e 0x1a4c0e7852c8d27) (w 0x1a4e4928921041a 0x18042d883fb1205 0x29146c18207197a 0x1abe04b89210d47))) (q (q (w 0x15bc4d78d9b0aa9 0x247c657852b0fae 0x1a4c35781cf038a 0x248c4548ce911b6) (w 0x249c04b89210002 0x2494056891d017e 0xe441ac4693895a 0x73c0e28cbd1ce6)) (q (w 0x1a8c363c22b1236 0x12b449286930456 0x2fc04b89210002 0xeb45bb44ad815a) (w 0x19f42d8808b07f6 0x81c65e82c10c02 0x8ac3638a451b06 0x22e04b89210002)))))) (q (q (q (q (q (w 0x16cc340846d0bfd 0x14ac3eb8b2d0b3a 0x1abc0dd81cf123e 0x247404b89210002) (w 0x18a4492808b19d2 0x1672160c627124e 0x1f5c54b8b2d0d06 0x6ec0e7891f0a56)) (q (w 0x7842ce43ad923a 0x2cb414f86830b36 0x14ac3eb8d91152e 0x8341d6852d123e) (w 0x22c67488db0582 0x189c3148631124a 0x249c056891d095a 0xb444548919017e))) (q (q (w 0x248c04b89210002 0x2b622b89248117 0x8cc5078d291af1 0x33a446d8a4b106a) (w 0xbd41c8882704d6 0x249c64980ad193e 0x157432a892502ea 0x73c04b89211452)) (q (w 0x2b6000808b0a62 0x73c05685cd0d29 0x22c2988a290aba 0x223404b89210002) (w 0x189c1288d528117 0x24946698995015b 0x82402986010812 0x6d415f82970076)))) (q (q (q (w 0xc8411a83590352 0x40458a5f111a 0x2232029c0971242 0x419080bf81da) (w 0x135a0f0c0971242 0x17340ec843904a2 0x34c40ca83ff00ae 0x14c127864116ba)) (q (w 0x248401d832103c2 0x14e000808b012e 0x93c72f84d70871 0x303a0ecc25102ea) (w 0x327c0e689fb00f6 0x17340ec8a5f1ab2 0x246c34e869b04a2 0x1804059890283b3))) (q (q (w 0x246c2eb83750b1e 0x21f43208d590c7e 0x7643208a5f1ab2 0x2484000808b1236) (w 0x7660458653012e 0x22c3298a4b1ac9 0x33a40f0c8db05ea 0x1024291405380a6)) (q (w 0x14e02981d884a3 0x766177887105d9 0x2fa029c0531119 0x25c49080530652) (w 0x334c63b40538002 0x20d46b0875f029a 0x249c1c8831f0b1a 0x404b892100a6))))) (q (q (q (q (w 0x27e466e40bf83c2 0x2fc674888d0722 0x19641a140bf8002 0x6d473981e1839e) (w 0x8ac54280ed193e 0x248448d8ce9111a 0x14c000808b012e 0x2be463b42bf817e)) (q (w 0x3b40f08c9e8583 0x2484029808b002a 0xafc05f8001012e 0x337405683f683c3) (w 0x22c64f8a85039a 0x249405f800100a6 0x7840da80971242 0x2b60458653111a))) (q (q (w 0x364205fc6530115 0x5411588db1496 0xafc056820d017e 0x2492056c0971242) (w 0x8ac46d865316be 0x22c04b89211152 0x268205fc88d041a 0x2d8c1fe41e189da)) (q (w 0x8cc64789da857f 0x81410380210966 0x14c05682bf039e 0x2fc04b89210116) (w 0x2972029c001111a 0xae4542408b839e 0x293c27f89f6812f 0x22dc45d88b9015b)))) (q (q (q (w 0xc8c64240bf9056 0x39f434742b9864e 0x1e942d189bc8723 0x14d43b485430a66) (w 0x126424e872c875b 0x195c329846487ef 0x1f421fdc0050006 0x128401885210c0a)) (q (w 0xacc26688b087fb 0xace45b88a30b96 0xd4c5488d17017d 0x14c1fe82b30642) (w 0xbbc57082f50272 0x13641dd84e70c4e 0x343a159c1bb116e 0x279c0c988bb0caa))) (q (q (w 0x76c069898f02e6 0x35b222bc6270ef6 0x343c4df867d0b96 0x8343b3869b1176) (w 0x2bf44c78b250812 0xb8c5ca80a707fa 0x115c57082b300a6 0x3246768807074e)) (q (w 0x22dc4578a790102 0x13641dd84e70c4e 0x16c1eb81bb1166 0x15b2159c88307da) (w 0x2b9401282b3050a 0x14c445c84d919ce 0x14843b189870cb2 0x197432a8ced1996)))))))) (q (q (q (q (q (q (q (w 0x10640ac428589ce 0x4e405f85010642 0x22bc202828505ea 0xf5c32c865d0caa) (w 0x2fa142cced07da 0x339c526850305ea 0x220c142838f070a 0x1954457805d1142)) (q (w 0xfb41eb86590cba 0x2c2a05fc4d90286 0x50c05f8ced1996 0x195432e84d909ce) (w 0x18745d040bf93fa 0x26ec4518b0b13a2 0x1540a18b15029a 0x197426c84e7017e))) (q (q (w 0x945ca40bf8cb2 0x220c142c7270466 0x187c3b3898e870b 0x229c20284070b4e) (w 0x9c60c86170d36 0xc841778b95003e 0x107c13481e4874f 0x173411c43fd82f2)) (q (w 0x2d8434d83fd050a 0x393c59282571656 0xbbc0538c19074e 0x50460c83e10642) (w 0x22ca11cc14d029e 0xbbc0e9823d18d6 0x343c42982f505e2 0x195c58788b11172)))) (q (q (q (w 0x2c5423a865d0cb6 0x2b7c1348992874f 0xe145758179083e 0x2bac33b851106d6) (w 0x144c24088ab084e 0x95c7278a8100a6 0x53c0a080c9014e 0x1d8452983a71486)) (q (w 0x272463b875f1592 0x52441584ff100e 0x22dc0a682391176 0x229c36582b284af) (w 0x109c1bb84e50cee 0x144c24084831156 0x27dc34688b914e2 0x32412b82ef05ea))) (q (q (w 0x1d7c52184ff0282 0x272463b876114a6 0x524415814d100e 0x95e11c88bb116e) (w 0x95c1798b9f05e1 0x16b45ef88b284af 0x1a3c31986350b66 0xbc431082f50d1a)) (q (w 0x213445288ad05e6 0x346a134c6531172 0x16f42dd866b08aa 0x19dc2cf854d0a22) (w 0x22b445983d90b42 0xeec45d884d114a 0xabc31a8a028567 0x17c1f485c502d6))))) (q (q (q (q (w 0x10cc08086b10e02 0xacc1e688ab0f72 0xfac1dd82690376 0x229c20284070812) (w 0xde4594842706ee 0x22e4240848306fa 0x19643298b0f1162 0x261c1d382570c06)) (q (w 0x285455c8ac914a6 0x1d843b186cd1486 0x31dc3b5875f0eca 0x22b411c88bb09fe) (w 0x504064884d114a 0x524415814f0fca 0x4060a688071392 0x201c4e4805d1615))) (q (q (w 0x5060a681011142 0x38406f861d148d 0x196407242398cb6 0x19da072c1cd0c3a) (w 0x194c21c86d50ca2 0x148212bc0810cb2 0x139c3c58a07082a 0x14ac33b83bb0b42)) (q (w 0x6ec45886d51612 0x2a412b88b705e6 0x8e46738b95148e 0x20407282851166) (w 0x300a134c99714aa 0x22aa157c8af017e 0x4e441582af1c3a 0x1c7c106834e8567)))) (q (q (q (w 0xcc2b5874d0412 0xacc33b88ab12e2 0x9a432a8ccb045e 0x228c0548257116e) (w 0x33b45238b9505ea 0x339c0808053050a 0x2954064823901ca 0x8ea11cc081132e)) (q (w 0x149212bc5f919ba 0x1e2c50382698942 0x14c45b852b0b42 0xace4588409100e) (w 0x89c0ac8b131cbd 0x32ac45a434f915e 0x194c45c822f069e 0x95c22288b10566))) (q (q (w 0x295414281011166 0x1f9420383bb100e 0x274a080c081011a 0x22e472e871d140e) (w 0xca12bc8a30812 0xace250852514a2 0x14c12b8653116e 0x174204820d100e)) (q (w 0x325c41542579156 0x95c0a483550282 0x34c36585a71156 0x7b40dd81011142) (w 0x263c57e8d1f080e 0x32407080d9004e 0xc0408a550d72 0x17e466e83ae8203)))))) (q (q (q (q (q (w 0x1e120a0c6550ada 0x169c2e68975084a 0x72c45d869f0ba6 0x51445188071392) (w 0x4d40a481470266 0x1400188ab024e 0x8241068d1f0202 0x72e04087271142)) (q (w 0x95e45182fb13d1 0x30c30a862304f5 0x1a9455b84dd0782 0xd540a68c8106ae) (w 0xe3404682570456 0x4443658c791056 0x83445081cb079a 0x347c10487270376))) (q (q (w 0x40407d8005115e 0xffc69240c38102 0x2adc5ad8cad0a1e 0x2a441158c8105da) (w 0x53c09381cf166e 0x1400188af0292 0x285c29141cb8312 0xeec07d825789de)) (q (w 0x1b2c20388ab0812 0x21e4080810f1056 0xd3e04080c30052 0x51440389c91345) (w 0x72c1a7812714fa 0x21e436583c90812 0xc0618029080e 0x30e0408101000a)))) (q (q (q (w 0x2cc20e5c4ff1341 0x2d0c25d8a930ece 0xd3e00180d30312 0x20ac1a781cb1175) (w 0x2b1c26c84090222 0x174014840710f2 0x40400188a101a6 0x22e21a7c0c30102)) (q (w 0x10c445b86530736 0x148c3af8a15099e 0x269464b88bb0396 0x22b445784090ece) (w 0x338407d8011109a 0x14c455810f1056 0x22c40408209071a 0xba417388b3071e))) (q (q (w 0x4844b880291a3e 0x4041a780c30006 0x22d432987b28023 0x167c29585b5116e) (w 0x22ec3ab8b2d0b42 0xeec34f8c9709a2 0xdfc2018af707de 0x8240dd82e70022)) (q (w 0xe3c01488b11a3e 0x25c4670882b071a 0xd3c090810f1156 0x40407d80c31166) (w 0x1baa008c0810006 0x38ea061c0810d92 0x101420180c300b6 0x13bc4ef41018102))))) (q (q (q (q (w 0x14c0a2882b1376 0x124c54085d11156 0x2e140e38b9d0192 0xfe471d800900ae) (w 0x22bc1bb83a50186 0x8e408084090102 0xabc0c940578022 0xf640b98ccf0dc2)) (q (w 0x16c0ed8a4701a6 0x20402b840707d6 0x71e00882390202 0x291c1ec80bf0dc1) (w 0x20ac4dd8dc0817f 0x2c5445581450862 0x2fc02c8b85079e 0x196432e88b700a6))) (q (q (w 0x101c1f581c70dd6 0x2284040810100ae 0x201a02bc0110472 0x29540648ced0566) (w 0x19740298659116e 0x1bac36588ab0812 0x30c20383d110f2 0x2fe00880570102)) (q (w 0x3ec2698a15058d 0x10244558431017e 0x22dc45c80530776 0x197420388790d96) (w 0x1bac06186590caa 0x2fe02b80110102 0x2282080c4ef1341 0x8e408d88ab140a)))) (q (q (q (w 0x74452381f91056 0x10240088057017e 0x228402e89a2838f 0x71c52a841503f3) (w 0x74452382390812 0x71e0088057017e 0x31a2157c103061d 0x22d445d89eb0abe)) (q (w 0x51c3f284130e06 0x1d4c3af82af1056 0x120c0fc87451486 0x32406f841500a6) (w 0x22ac1bb8a471142 0x22ec17a879a83f3 0x20ac2778e4d18c2 0x7e452a42c79156))) (q (q (w 0x8e445082c70216 0x440e88a470376 0xf241dd8c79080a 0x2040e384030b4e) (w 0x2712008c057017e 0x112456f405780ce 0x4600888a680cf 0x2df205fc2fd0721)) (q (w 0x192c02241c78c52 0x2f617e80bc83a3 0x22f20fcc96f0b41 0x5211cc8d30546) (w 0x194427042c78466 0x194c30b861505de 0xd3e5768358861f 0xde60b985d91551))))))) (q (q (w 0x1fea1bec245171d 0x2d721bfc7dd0552 0x188429981950b4a 0x1a0cac6590c26) (w 0x28f461b43858766 0x33415943919822 0xace462880911a2 0x2fc34584610c6d)) (q (w 0xe6e6b087c505fa 0x21e20d80870165 0x23421d2c3cd08d5 0x29463843a79ad6) (w 0xece2578b1c814b 0x1ac03501f1 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(3,1139547611097399488),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(8,1433654),(10,1425470),(11,59485062437019639940397353019881619527),(12,4868347815632005959108420971462719),(14,569517707961641409315949715604),(17,596756922740528242234702028969),(23,846779546699415615),(24,3394597274164025352214),(25,12618090910408166268950),(26,65289410679054060817121415),(27,12885426239),(29,139104932995265),(32,14429921343),(34,626472622208523650349258932396),(39,111611974123661),(40,8707921672962785812686),(41,1753174),(43,396364600662540310),(46,516155),(48,138554572808366),(49,13356040359),(50,918845935957803149),(51,73450877604216796861325450),(52,4464621020978478563384),(53,767558189680284468151704805398),(54,1751958534264283146),(56,12618090910408166268998),(65,106115557081256),(66,4612172455569883889693),(67,76473450479740094760231119),(68,891425031574052344718489354278),(69,1058459724436340911),(71,62871780364736984255660168),(73,116009685147786),(74,2332739578539273610330769466081314),(75,8892199941622327533721),(77,4243165518152533000218),(82,103366643605651),(86,614082941629129016219057700893),(89,1085492868750647503),(90,9335151511563211866284),(91,72846414644858892733243558),(92,626471413208682846405227020459),(93,65288783476244755810246792),(94,309512818472836928721450778650),(95,4612172457769041379387),(96,103375185313602399407587400),(97,932354536018100358),(101,1085489020795486384),(105,8633913992245169733770),(107,534855083523260583858530238600),(110,111829918476942290041921591),(114,6899870498174692081803),(115,108211921663782136115421222),(116,1139513522210095274),(118,1085470876840091821),(119,9335137998015013953709),(121,71032730812578761746538634),(122,9335169527061702738093),(123,3039294),(127,921139219441970303187357696050),(128,50033148280861),(130,122407096840672632358789126),(137,14429831288),(138,1855549574715605080),(145,70730241049204429214081162),(149,522480785270751282),(150,4125806661722910743014263376384913609589063714),(151,15637995687),(155,76170997632377407489564826),(160,571996610170284746407102693518),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,37783396502000237560561704),(195,1324114368224616454),(199,32989308600346),(200,13892731023),(201,126455112851590),(202,1139544311622803643),(210,1135028616293875868),(211,138553096110173),(224,30225396254380090508771338),(225,3911052058432744284170),(227,4612231017211466842174),(229,68724845953053),(232,626472622208523650349258973356),(234,76473450479738993033724076),(235,73148646149317538956542123),(236,8633923006042299809964),(237,1053944578930204810),(240,68725584298046),(242,9335151511563211866289),(245,130305752514731),(251,1067482316853862573),(252,481939041164967978),(257,1139547611231781052),(271,596757225156504630374375481510),(274,14020376745075893166172),(278,1085497266461335697),(279,136352327991353),(281,1058448728716075162),(283,4612077870079822471190),(284,9150449853946866901047),(289,2028404386284037923462673126735878),(291,544992735422562360),(292,170161290366662387679477983088646499311633),(293,11289920815357093109778),(296,23624032348),(297,76170997623352613229904026),(298,133053390684339),(299,409871551522119706),(307,1058470170803527855),(308,193519885615129),(310,68915671611061580860604555),(312,96722736381154319414050872),(315,9335169527061367455956),(316,134700644655253),(318,9150454358653925695640),(320,264157013802066686670622294039328351100254361189892121),(321,14020088505352482938909),(322,71031291772857638706069642),(325,864787346058559552),(341,1441187618846318617),(343,1558295503815794717),(345,599228872334166440738636120119),(346,8892267506062434107567),(347,2434136759790973803798492227059736),(348,68915745429563624255717533),(350,9187505471138766872729),(351,76171219020335034714685615),(352,4612231011162810417181),(355,1058448728715903038),(356,131955220938833),(357,136352328261784),(359,136351858401432),(364,1414163272303001642),(365,1414163272303001626),(366,1414163272302936090),(367,990912328102002771),(368,1414162721943142426),(370,563013731001794589),(373,1040445325121503367),(383,549957784193497929607120731413282958934050),(389,123617277192009961460531234),(391,1103515514066919578),(396,2515266397298923014271456770277404),(409,1139543212648169648),(411,1139543208688459933),(413,76171218835662161023672476),(415,562985691509047338),(417,623996742093032377854448730280),(423,9150454358654194155688),(424,7711657867097484165263),(433,114363102224523),(434,37783396497475194570645529),(435,2535600816102142132265419658395682),(444,9335169526511208628397),(446,517946396431958042),(447,9150269686871960772624),(448,1468229558448218118),(449,11621863147636018077725),(450,76473745654670720771915968),(451,76473450479740094089068732),(452,344405969339219948460769910626377151144107),(456,37783174906860530037088278),(461,7545365893840223675289281323556916),(466,8670996659618042208395),(467,227065393004658),(470,8892366596250829185224),(471,1117024664621293736),(472,8892123369431062618246),(473,62678136176665),(474,9003105606939358675099),(475,1049431081818857606),(476,1058448728514674843),(479,932341339932147846),(480,8929210537655790100622),(481,96218677297287),(482,1932092074401251350),(495,13429788193594314154028),(499,226506979254320),(507,15052993573043837698114),(509,9187532511430510329991),(511,1139544860908855483),(524,1026937277300465809),(528,34760011924705551545983001),(529,2454431560583041301546289728946210),(532,995415378242396298),(533,72846267097939447437975686),(535,11806479223652350410805),(538,114859759342597481028894773),(539,1085496717980950733),(541,3394610782213994266650),(542,120410617757883),(545,102816485294234),(546,1053969871657287846),(547,990912328974688403),(561,8928908745346887942206),(562,599233709255209296722970951818),(569,113257550291005),(575,1540279456911474758),(576,1540279456911474710),(577,1540279456911376406),(578,1540278906820018198),(579,3247018814125625499673),(580,911230263721087768530166087697),(581,16175112368),(582,279804675381591002585202180125),(596,15052993573043099418649),(600,13577366650333239451665),(601,842269899086971035),(602,1657454966879428688),(603,1121521666105114777),(605,98967590600758),(606,6862873409089941520442),(607,8523238031402606968974),(608,2515318406800869481699317691990078),(609,129207784136843),(611,13651153631026661310546),(613,1558296054712647754),(616,1558296054712582170),(617,1558295504352788506),(623,66499000721093873307435159),(636,74051171072403270929686545),(643,9298240006267967611082),(646,1139536064882999453),(649,4243165518152600313878),(650,12987642871350889250903),(651,284758551601751309691830812694),(652,132502963167313),(653,14020088508102268911676),(655,193520221225040),(656,23623073880),(657,23623073872),(658,23623041104),(659,37783101309053563637989424),(663,194621209395299),(664,16242262243),(665,15705358563),(666,1859799),(667,136355079839911),(670,206716307021912),(689,4746653365566915461945481910894726),(692,133056142303399),(697,1085473624813813926),(699,8412526041763293757582),(703,136353267843129),(704,1049465718582927530),(705,13282196226605859799080),(707,1139540462862295197),(712,96768768688273),(713,1117020816129196200),(714,136349643120727),(716,7708172341677700124820318760296474),(735,297140974714950986839901093940),(739,132502896590993),(740,307042076882487431396084695084),(741,4243233078743140909098),(744,70730646913613845308473515),(749,1080994218401956012),(750,16308879480),(751,9298240006267967209642),(761,4612208498113751007292),(773,13651113095330339184727),(780,1058449279075868826),(782,1089973925906169995),(789,76171255918323485374070989),(791,8892380109248801398926),(795,13724918087124272185396),(796,931043344219167655751412285492),(797,129206173704365),(798,9335174029561348718773),(801,1094503916161794222),(804,59822521210098784730594229708680224808),(806,1117027414004367540),(807,517249969341432039186687935647780430217282),(818,7708226811039945284971416212938800),(827,120960977617083),(829,1085463729074946190),(836,114856808354500723073777756),(840,522480784197009458),(850,8855432564711244300430),(851,1116998270905163831),(852,9335169527061367193785),(853,1116976274834137143),(854,120406792102030),(856,14942159955973048975366),(857,14315123789751604543522),(858,15089887040847405711394),(859,11806974655895244881976),(860,113810661916807),(861,6862977020473640075402),(862,2842939),(863,3547451),(864,37782916774058281973399612),(865,932356186829086859),(866,9335169527061703000269),(869,1058466322848465038),(870,3547417),(871,3186971),(872,9298244509316563935374),(873,3416349),(874,4746653365566915461932287771361414),(875,14499591230488700059682),(876,262473513392650549699564290058),(877,14794739135668052885538),(879,9335137971074227364009),(880,120960977100942),(881,3186983),(883,1040440927142142094),(884,3186987),(885,1035924132972314758),(887,1058466323049865370),(888,8671005638774582501510),(890,70730646913613844503167147),(891,139102985756733),(893,8892393606303452627088),(895,3547447),(898,36574175471424533738758161),(900,986404330495197326),(902,8633913992245169840270),(903,932341341543014539),(904,3350845),(905,80273610948675),(909,34155991687204314250936368),(911,3547457),(912,3187015),(913,940939013525403965817992208413),(914,3285319),(915,1058448728514674830),(916,1040445325188653191),(917,14942313105852063088706),(918,15052993570294320398402),(919,1035926881885814886),(920,139102986346675),(921,73148129640476875603099762),(922,1094495119531794579),(923,13577366650333239574576),(925,1080944184179867760),(926,9335169526511208620205),(927,3449191),(928,842258351731556380),(929,1058460275534569647),(931,11437499272096421175334),(932,414381199000584218),(933,3514711),(935,111829881547431942942285874),(936,36574286084320138648584217),(937,3416411),(940,3514715),(941,1085496717980852429),(942,1116972981198831736),(947,130307833077937),(948,2040035),(950,1053922586415644778),(953,896312544523829383),(954,129207784038539),(955,7084252354570109820987),(956,869297544366366874),(957,1053944579265749130),(959,120960977617043),(961,70730204160208885702017159),(962,114363102478511),(963,932356184748441735),(964,120410952851598),(966,120960977551507),(967,8633913992795529773222),(969,623994928667413969166757707983),(971,968387732895555719),(974,109412615340170),(976,8855301946026721869968),(977,3416435),(978,74962293209726508034818248),(987,15385147569556775780426),(988,1558314196654440474),(989,1139539913509036205),(992,1523886),(993,11585118278274758623261),(995,1085463728604979342),(996,1026919683100868776),(997,106115422871725),(999,11806479192865622130736),(1001,4612231017210392854588),(1002,3440702),(1003,3473470),(1004,11437526296992653131814),(1005,11806208975238712459293),(1008,103366643761309),(1016,1135043455740772441),(1025,684627416971264024),(1061,7121285487298574753916),(1063,3416427),(1065,14020088512500852293692),(1067,968379483135492160),(1068,2329668603827925542803029412029136331589442111276283396130),(1070,14563278910),(1072,12987588805061455315007),(1073,539769061058762446553242501160),(1074,11585073225236054728730),(1076,76472638732917312979525774),(1078,74962256289185971425116216),(1082,8633918497494601515146),(1084,114363102445743),(1088,1171591),(1121,1117010367815032890),(1181,1089970077414260850),(1191,76171477310752275358351477),(1208,8634058125027579388042),(1209,125359158403281),(1210,113813011112078),(1211,3383655),(1212,1117019161626460249),(1213,14351864145614343323654),(1214,13825409110),(1215,1117024659184681049),(1216,1094478076094881962),(1217,932357836364963985),(1218,1094478076094881819),(1219,3449209),(1221,307042983687456028022492430370),(1222,1116978479696125980),(1223,96768768532615),(1224,3088737),(1226,544999332492476472),(1228,76472675203001665288912952),(1229,869297544769151147),(1230,9298276032309361516649),(1231,544999332492329016),(1232,6174670910),(1233,5906235454),(1234,9335115476167445512380),(1235,3383611),(1236,1589803657770385434),(1237,1080990364070625361),(1238,2028448957264014187371642338213922),(1239,3481959),(1240,4243233078742872473638),(1241,1094478076094660755),(1242,4464634545523806371902),(1244,1058466873409683663),(1246,8486466158589753508040),(1247,4612194984014522073136),(1248,8670879544034477555811),(1249,1080983767806247005),(1250,3506238),(1251,279253966913945622),(1253,8855301932278463569979),(1254,193521630511121),(1255,113811266068646),(1257,1585386929964130384),(1258,396364601333694486),(1260,124523824041323385426788400),(1261,1094477525801844870),(1262,68725584363582),(1264,132505044328583),(1265,72846340956976084891861126),(1266,1062978716488294539),(1267,139104596893867),(1269,1139543212648366288),(1270,914316493377454108),(1271,1121528814205984944),(1272,1139543212648317130),(1273,1089974476467544234),(1274,842269349196808334),(1275,4612231017210393067580),(1279,1134987380043858044),(1280,103366643761295),(1281,13872496542762007986201),(1282,50033148256285),(1283,3514721),(1284,2892097),(1285,3394561233270834855965),(1286,3449143),(1287,37783211921949166332772408),(1288,309521584070549411514892550173),(1289,8634112159971199967296),(1290,3383643),(1292,3416379),(1293,981864992377716826),(1294,1062978719843836079),(1295,864771402066083904),(1296,837749804301860922),(1297,990912328639144083),(1298,626467483757186866425871523994),(1299,981890282352779328),(1300,16242229475),(1301,13355960682153647882282),(1302,113813011087535),(1303,508966136889983024),(1304,7822338331537795268742),(1305,932341891634348177),(1306,1573038),(1307,13651108582383788974135),(1308,3383607),(1309,117657945710681),(1311,16980418780),(1312,3449175),(1313,3383639),(1314,1035924683063902376),(1316,139102986313901),(1318,1139536064883155144),(1320,2892119),(1321,3416445),(1322,113811198787734),(1324,4464634531228745654297),(1325,936862532081139847),(1326,113811266068650),(1327,963869287847886934),(1328,14315123807345938333762),(1329,8486488679886492393677),(1330,16980418748),(1331,1135006073687965820),(1332,1139516821147631770),(1334,120409073827982),(1337,1171595),(1338,102814740168794),(1339,1058448728581857446),(1341,102816082477195),(1344,109411608748178),(1345,96720965439677298989580344),(1346,1085473625686343855),(1348,37783101309053563637825553),(1349,626472924402985975673557475504),(1350,128108541042822),(1352,869298644482064438),(1353,70729023428980979902242951),(1354,1134992872366907451),(1355,35738289143856),(1356,562985691710357533),(1357,8486340029205837258813),(1358,8929061886975671803965),(1359,103366643761299),(1360,13208413754460270542886),(1361,1085496717980590253),(1362,113259496685702),(1363,932347939015483531),(1364,9150670557827942449320),(1365,1139543210836074669),(1366,9298140903427403153470),(1367,8855414550312466382990),(1368,3481969),(1369,74962293182703810289180872),(1370,69823878784447326914224270),(1371,131955691233424),(1372,3383659),(1373,11806461178467313967152),(1374,1040445877024571527),(1375,3357703778868505321498),(1376,136905037275306),(1377,3449203),(1379,8634058125027579117706),(1380,3383667),(1381,1116978473857392668),(1382,9335079442422691332250),(1383,1693419988129865753),(1384,76171219020309195453202601),(1385,1085481323207401670),(1386,3023201),(1387,114363102478398),(1388,117112015798416),(1390,1058466322915647686),(1391,8634062630277010899082),(1392,986406528444915883),(1393,136123914015001898205888760669593382567946),(1394,120409141239978),(1395,4464634533977390506009),(1396,1085463729074913426),(1398,1116998822876577960),(1399,13872496542212319518776),(1400,1139543212648317098),(1401,11745222672),(1402,4612231017210124419128),(1403,579425459774628592790428836040),(1405,102816753819802),(1406,936862533691826311),(1407,133055068405939),(1408,14429339750),(1409,7651246166),(1411,8892375592454631850127),(1412,8486466158039661658246),(1413,6174736446),(1414,1860050425496748082),(1415,7651115062),(1416,8053899350),(1418,117657945956491),(1419,136905438937174),(1420,193521630543889),(1421,16711041110),(1422,8053997654),(1423,16175112400),(1424,4612203982418153652286),(1425,1040445326933483655),(1426,8929070911222122234002),(1427,9335151511563212128460),(1429,134706416214162),(1430,3481963),(1431,96216797241383),(1433,932356185352691847),(1434,130303873360014),(1435,1058448728581857422),(1436,1139544862318485724),(1437,139102985822269),(1438,9335079442422691348680),(1439,139104597278893),(1440,103915594293390),(1441,1139531663749259406),(1442,96218677321870),(1443,103366643826845),(1444,8634067138824709456076),(1445,11806479192865823457309),(1446,120409141239986),(1448,1058466322848489614),(1449,1085497268139204777),(1450,13356005721448725102666),(1451,1121528813870252208),(1452,626472622208289437329911087277),(1453,134702725243050),(1454,1139516821147631786),(1455,66524816007216),(1456,1139516821147680944),(1458,596758433233301074223645048888),(1459,98967724851368),(1460,1139539913509396685),(1461,1139539913509298381),(1462,1657386792527913033),(1463,1585333595462426649),(1464,4464503913093844582425),(1465,3407934),(1466,68725382823965),(1468,9298023808193931870364),(1469,981886983818403975),(1470,563013732344234046),(1471,4103505916690493054526937070523963172245274690),(1472,145657470096019569166547312004427082432546),(1475,544999332760977464),(1476,13872496536165005320217),(1477,1139540462862344379),(1478,136349978918928),(1481,1089974476467503274),(1482,98416425255046),(1483,3473467),(1484,3357667750071486357530),(1485,9335137998015349399721),(1488,11678195775),(1490,70730646787495461475434630),(1491,14020088509751536091181),(1492,64987400652645378418655366),(1493,114363102257223),(1494,13208413754460270772294),(1495,8080583716077814079510),(1497,1094477525197996179),(1498,1080994218401956011),(1499,1139544312226996437),(1500,113809789468734),(1502,73148092724462484783751307),(1503,594282251329500161835642519694),(1504,1697892797807820856),(1505,9150675058121249792105),(1506,788210208669253766),(1507,76171182131347190535807180),(1508,1540278906819895321),(1509,792729753094414482),(1511,563009332418404381),(1512,76473450479738995181469900),(1513,990912325082046547),(1514,517249969260297448407461202620828797698114),(1515,120960977551547),(1516,121510666248348),(1517,1135040158682259573),(1518,2535581007851665260734022372622370),(1520,626472924366164552817562976456),(1521,76473745632148873740386504),(1523,68723839295536),(1524,1139543212648267957),(1525,1062978719844114637),(1527,8892127876879786115216),(1528,13651113095329869389874),(1529,968388282986913931),(1530,113652604392412726822567977),(1532,842270998598467723),(1533,8929093429219252453522),(1534,132506990485703),(1535,132506990485680),(1537,8412701699742960402574),(1538,1058470171944542378),(1539,9335151499467107565724),(1541,1067466375008968842),(1543,792729753027199111),(1544,11437499272096421175318),(1545,1630361895557636173),(1546,13318999609771288756258),(1548,1139516821147566234),(1549,76169411027718040785748122),(1550,113809051181118),(1551,94911671576630870917136428),(1552,8929215044004330766538),(1553,1085473625619234989),(1554,932341891634348167),(1555,188022327369750),(1556,981870490338172944),(1557,76473450479738993235148974),(1559,76171182131347188388020378),(1560,123616834470152191827386402),(1561,1090003058870067217),(1562,14942425704639981224002),(1563,1441220604597854264),(1564,1441220604597854256),(1565,1139547609687875765),(1566,522480785270915134),(1567,120410684416142),(1568,1089992620221554834),(1569,1630397080600928330),(1570,1121528812326486185),(1571,9335174003719671251113),(1572,864774697177841687),(1573,11806461178467313852433),(1574,11585118260682304167978),(1575,1139544862318485692),(1576,130306826453197),(1577,96217603424391),(1578,981868841540862042),(1579,127007553347719),(1581,1139544862318100653),(1583,1139547610761887925),(1584,27808651491857247890653213),(1585,8634058074443668545626),(1586,8929215044004330725581),(1587,1135020366264541245),(1589,13651113095330943262770),(1591,1585329197415915537),(1593,129207784546474),(1594,1121528813870096557),(1595,193522435817501),(1596,1058466322915647630),(1597,8929021365024385925136),(1598,19940793260981850140194676532354359330),(1601,68915892971992665942253714),(1602,8412526042313250930856),(1603,8412584591307564245134),(1604,120409074057386),(1605,1116991675178483832),(1606,896264710197477398),(1607,102816149790859),(1608,1117012564556595289),(1610,35737819283481),(1612,842269349062525062),(1613,6936818041062713081990),(1614,103366643761291),(1615,846779546095444138),(1617,133055739748507),(1618,9335169527061367193780),(1619,864790096045736000),(1620,1035921382918176830),(1621,4464621029224211488785),(1622,15235178663),(1623,9298244509318241452204),(1624,864793943195304000),(1625,981886983817895994),(1626,842264949606695046),(1627,102814606057614),(1628,9335142475223274987690),(1629,1139540462862049435),(1630,9298280541963685331113),(1631,995415378779332754),(1632,1139543212648366256),(1634,118208775643270),(1635,118209245298823),(1636,1058449279075877039),(1638,1121528814205788361),(1640,8043649713130431463562),(1641,136353804386393),(1642,117661569843289),(1643,1053959970750283865),(1644,1089954680358510679),(1645,1139516820946280621),(1646,128104850071694),(1647,7932888164652555518086),(1648,8634058125027780444298),(1649,4464634533976249663513),(1650,626472622282310626644432740504),(1651,6936818041062713122950),(1653,124528694319546960622256176),(1655,15053106169082238533698),(1656,128657693171867),(1657,9150634513636217192623),(1658,68915893012529460567990440),(1659,120406858768467),(1661,13208386729564038815782),(1662,8670996655768945770638),(1664,9335137998014611202235),(1665,37783396461446397820117017),(1666,1139543211641364653),(1667,124806650757288),(1668,1026919682631073959),(1669,7505115550093248009750285254524978),(1670,7859263338288086687922),(1672,1121502422705234089),(1673,13872496542763753201720),(1674,990912328102273181),(1676,8412701699739739078795),(1678,103367622207080622914215958),(1679,932341341542989959),(1681,626472622208523650349258932401),(1682,9298240006267967250602),(1683,1040437628540108969),(1684,8080516174183870578843),(1685,71032878391039350506381512),(1686,8671010152272834715817),(1687,1067478468093370536),(1688,1139513522210095258),(1689,810742502202212376),(1690,1053941280395296874),(1691,846779546028318867),(1692,1026919682631098536),(1693,113261778665640),(1694,1058470171944280203),(1695,1324114368224616471),(1696,123617129618052973334986786),(1698,1914089222441812010),(1699,1585335795895197713),(1701,70729798237268071574225031),(1703,1058466322915647623),(1706,623997044324487282614945054891),(1707,4612194984015730008106),(1710,138552290803805),(1712,3383358),(1713,2629694),(1714,35738289143864),(1715,68723839295544),(1716,70730646931628243079741582),(1717,3383355),(1720,12987642871351694966936),(1721,1116971876787626000),(1723,1085495067035623600),(1725,9335137998015349260457),(1726,76472970675220451356410024),(1727,18777373889420711876228171802628988962),(1728,76473450448211049077776560),(1729,1049465168827113642),(1730,1558295504352665629),(1731,1139543762806513837),(1732,10884029392041627942946),(1733,3539006),(1734,292768064666525721),(1735,35738087718941),(1736,35738289111088),(1737,97311141642296),(1738,1135026962529230864),(1739,15052993575241854238749),(1740,1139543212648267893),(1743,2535548816574497813508442351271970),(1744,2434178864865653283477311055216692),(1746,517946946456313882),(1747,13872496536164938293303),(1748,1094478076094881946),(1749,1080992567254818925),(1751,1117005961648087095),(1753,9150395803062139101241),(1754,810742502202245148),(1755,1080962878159519856),(1756,594245071879327059109264850984),(1757,9298244509318241558704),(1758,1026919682966642856),(1759,1049464069583937707),(1760,409875950105747485),(1761,8633945489401927565418),(1762,931005871798895159290219675704),(1763,1139535513248047272),(1764,9335151511563211907253),(1765,15200680128819680215100),(1766,1139543209829400749),(1767,981883686357368922),(1768,136353267515481),(1769,1116994972370542650),(1770,1585403422101930076),(1771,9298140883638609731611),(1772,1135043456009175133),(1774,1135039057962598493),(1775,1035911484024758359),(1776,1135024764043100249),(1777,74962256289203563611160632),(1778,114857251103395488465649724),(1779,4464621029226359275576),(1780,9298244509318174343337),(1781,9298244509318174482601),(1782,71032730817082911062605962),(1784,4612208498113751253054),(1785,8670987639219748421766),(1786,9150454359204419666040),(1787,9298275991629310173273),(1788,1080981568514555993),(1789,1080949682140225564),(1790,1080972771884908625),(1791,963872585039945786),(1792,963856092365529116),(1793,623996742129709652536212316216),(1794,8929093430319905046642),(1795,188030850195478),(1796,8486484144393913065499),(1797,1135024762164027481),(1798,70730757467960454830981289),(1799,20106703344296274342267210407799521314),(1800,9150548929847785488473),(1801,1117024663345430617),(1802,1117012562409136157),(1803,9298240006262598221958),(1804,579393721486876025016562384936),(1805,1058466873409659027),(1806,4243161012903637917718),(1807,842257802512646278),(1808,66196437121189355780538432),(1809,1116995522328051832),(1810,203417369329699),(1811,133051443986456),(1812,8892357580805170086086),(1813,1135012669683376192),(1814,1049465170840576134),(1815,11585253399457786454071),(1817,1860046026913366090),(1818,8892357570357997478059),(1819,8080642281020952273050),(1822,1080966725309087856),(1823,8486344543253510054022),(1824,1121499673859096746),(1825,6862895922688219889713),(1826,954879131560116373),(1827,118211392782471),(1828,76171182131347188388061326),(1829,132504037499053),(1830,4612095886679368613917),(1832,93696215596104448922165270),(1833,106392556324398745244098624),(1834,74960485050413645193166870),(1835,16175112241),(1836,9150566928847762833470),(1837,1139543212648112304),(1838,11807033183448947212336),(1839,73450656103665879947215002),(1840,1085463728806281351),(1841,9150454357004926648477),(1842,968376735967191175),(1843,2891838),(1845,132506520657982),(1846,13892706366),(1847,132503030833214),(1848,1085497266528583853),(1849,75264044855604722401665196),(1851,76473745659151227903410351),(1852,8929093428119875035250),(1853,1089985472590561394),(1854,3121214),(1855,1089937637928083513),(1856,1058448728514699406),(1858,133050638680092),(1859,123616354679158742884614178),(1861,12765664863547799822362),(1862,105562847576088),(1863,9298023770806375309376),(1864,9335151504965135564988),(1865,16712089827),(1866,1035921382314131518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2c5b485351841 0x6cc4f543e186de 0x28c07c43e98666 0xb1432b844f0152) (w 0xdac1b48039096e 0xb1619587e08073 0x258a1fcc4970cf9 0xcac5a343fd844e)) (q (w 0x74e0e98c9c882b 0x69627181a509c9 0x4aa065c9730195 0x1d3c481412b8a56) (w 0x2414488890d1216 0x2c2c67b8480883f 0x192219c7d51482 0x31ac41f406587e2))) (q (q (w 0x225428b888e87e3 0x10e644d888d112e 0x148a22ac5131261 0x18a45f8445795aa) (w 0x6a457d8d3888d7 0x221421e888e88db 0x33411b44ad80ba 0x53c11586a4846f)) (q (w 0x46c51080290412 0x139421e84dd023e 0x13360408a2d00ba 0x5344048dff090d) (w 0x47c510838d00a6 0xdc02e88c91806 0x2952243c3770682 0x121c090814d1502)))) (q (q (q (w 0x102451684cd187e 0x2041a080370f0a 0x13360668482890f 0x173470144cf8942) (w 0x234c1fa82a9084a 0x195c29a865b0b56 0x2044ba8b7b174a 0x133c029838b029e)) (q (w 0x32cc291875f1486 0x1e142048149090e 0xd0401b814d1012 0xe2e02e8a2d06ee) (w 0xe2c52a80df1501 0x1d7c52184cf00a6 0x53465988090a46 0xd0401b805d0292))) (q (q (w 0x1e142048a2d06ee 0x2ea458a438b890e 0x165226bc027039a 0x14c1ca89d50caa) (w 0x9c26b8bc501be 0x5341bb80810192 0x208a26bc341006e 0x133c40d881d0e6e)) (q (w 0x1d7c3b28a431562 0x1a9434f81a70a46 0xb9c106822b0ece 0x14c10582090e4e) (w 0x4645e2838d0052 0x25d426b814314f6 0x102451683770102 0x5240a784870f0a))))) (q (q (q (q (w 0x121e1a08037029a 0x9c67383550dcd 0x714739835889af 0x1b5226ec20719ea) (w 0x121c1c544d789ae 0x33d466e82be8717 0x19dc2888ce7156e 0xa1443c8ac707d6)) (q (w 0x144433b44878102 0xbbc72f83c10712 0xfac1158223156e 0x263c142820b158e) (w 0x38435c802715fa 0x53c0408ce70006 0x58a1e0c13d0292 0x2041048aa7131e))) (q (q (w 0xdb41b884248a07 0xd5467383c115fa 0x4f40a785030456 0x204c11b89368783) (w 0x135c4b84503906e 0xa16040813d050a 0x33d4243818b0729 0x288c288836b06e6)) (q (w 0xc841048285078e 0x37c05480a506aa 0x4f41e080050012 0xdc0a4814f0102) (w 0x31bc40e42858682 0x29043af84cf0fba 0x140c2688755142a 0xf641f78b8b034e)))) (q (q (q (w 0x824393822b19e2 0xddc1c6802900a6 0x3ec1dd8341006e 0x320c3988d248783) (w 0x8ac0e782ed195a 0xd54212836d17b2 0x73c3938a5d0456 0xf0443c8ac707d6)) (q (w 0x29ec0908119178a 0x5240a682850286 0x2041a08037029e 0xf060a48b7a850b) (w 0xf341e88a210d72 0x3314071448780ba 0x2e6407d8a550d72 0x104c41683bb118a))) (q (q (w 0x135e02e87e7119e 0x23546ff84ff0a4d 0x136c557869f092a 0x176c35c80250052) (w 0x135c1e783c71442 0x5341aa882d0826 0x88c10680810292 0x1f9c11588cf043a)) (q (w 0xdc24388cd0452 0x2882281c05d0682 0x194c4694517804a 0x37fc0a082b30032) (w 0x3840138afd00a6 0x5345bd8a550826 0x1dec1e685a90292 0x140c105805b1442)))))) (q (q (q (q (q (w 0x1f9c11588cf0102 0x1741a080370452 0x46c5cc88c48033 0xaca281c05d01f6) (w 0x2b3c46986530dc2 0x189c2928763130e 0x27413d80531bfe 0x140c52a80a701be)) (q (w 0x5341ab83551012 0x640a4882d0826 0x2044648c870776 0x8a43f3822b119e) (w 0x6602e8341006e 0xddc46986cb0c79 0x133c573850f0a22 0x9ec029862708de))) (q (q (w 0x290c05380df013a 0x140c404875f14aa 0xd5c1aa84131632 0xeec0a4882d029a) (w 0x233c04088c9190e 0xdc11487e70456 0xfb4273805d0682 0x145c069409d8032)) (q (w 0x29e02e83cd079e 0x82c1b18afd02c9 0x29c5ec84d7084a 0x20452a8149029a) (w 0xdc11482230456 0x27400c83ed0682 0x136402c8cd0814f 0xdc00c809d014e)))) (q (q (q (w 0x194c55440198682 0x16d429588cf11a2 0x1d7c55c859f0b42 0x1a7c46a84ff0a46) (w 0x21e40a48409105a 0x7c40f78cf11196 0x1ae439480290312 0x121c51088cd03b6)) (q (w 0xeec1a0803700ba 0x81c02d81bb0412 0x180202cc0810032 0x104c20288cf025e) (w 0x2e24469409d8812 0x15bc5468585014f 0xe0213dc05d0bfa 0x92c01686f30e4a))) (q (q (w 0x32ac075860904be 0x1741548acf0522 0x194c1e682b2805b 0x19540c9817303b6) (w 0xb4469805b00ba 0x9ec4678425072e 0x261c1f58bc903d6 0x21e436686ff1486)) (q (w 0xddc3b5875f0ec6 0x14c6ff89d50a4a 0x140c52a80c901be 0x1f9c4168809013a) (w 0x2440a78149029a 0x81c0c08059000a 0xeec14280190412 0xdc02e80810716))))) (q (q (q (q (w 0x37c66a40198682 0x2a9465a8dab010a 0x62474082f5122a 0x323c1048d11188e) (w 0x174460890909ba 0x93c74980f2805b 0x73c0e982ed15ca 0x357422b873680b3)) (q (w 0x34ec31e8085922a 0x834111821d06aa 0x327a04ec90d121e 0x311c31e82031a5e) (w 0xd0401b83211cee 0x2414210863681d7 0x7145e48ae508b6 0x1043d68d3b00a6))) (q (q (w 0xd6468886db0576 0x379434482f50626 0x1d7c3b08a4314a6 0x21429182190426) (w 0x27407589151aba 0x23044848907121a 0x20cc3f5885b00ba 0x243c0a6880f0292)) (q (w 0xdc330814f0592 0x1da4617409d8682 0x33240168321027e 0x73c0a48833029a) (w 0x34ea016c05d1182 0xb4111835500b2 0xd0401b809d0f96 0x1c9a016c05d1182)))) (q (q (q (w 0x186409f813d097e 0x34b43e58d3b0636 0xa0202cc05d1182 0x8341098c9f0376) (w 0x2142da82490c6a 0xd0401b8ce5122a 0x23bc02e88c1120e 0x32ac292883310b6)) (q (w 0xaa44ca8627121e 0x24346e88913101e 0x24546ae8224810b 0x1644868ce5010a) (w 0x378c3b0862714a6 0x37441548525132a 0x243c164802d1226 0x1fac0a4805d1182))) (q (q (w 0xdc0a6880f029e 0x15bc160402d8682 0xc74042c915195e 0x27602e88c10642) (w 0x281c34e84e716dd 0x19c469d87bd04e6 0x2eba075c56f036a 0x26543138c070242)) (q (w 0x17f42048ad91816 0x21464f80eb0c02 0x1041678053019a 0x3744154809d150a) (w 0x524419814f1226 0x8ac647814d101e 0x1744608341006e 0x34dc7394085805a))))))) (q (q (q (q (q (q (w 0x33d403d8a85154a 0x21401d8cbd09ba 0xdc1158c8f1212 0xb402e88c10682) (w 0x144451180f2810b 0x2b641fa8cad015e 0x18042fe8aa50466 0x360c1908021027e)) (q (w 0x1646648205040e 0x8ac6478085039e 0x23040a78149005a 0xd0401b805d0032) (w 0x38a42b283ac8033 0xdbc3ad83c9082e 0x340c44e402d86d2 0x18042ff858d0b66))) (q (q (w 0xb0202cc08305ea 0x163444e82a9095e 0x1a3c2d985fd0ade 0x1024291876114a6) (w 0x201417a808300b2 0x13fc1a080371742 0x164017835880b3 0x17444281491052)) (q (w 0x226a02cc341006e 0x2b4c32184ad0a26 0x8dc5e48377084e 0x13fc5d08805019a) (w 0x20a463b875f1486 0x20e1a080370292 0x22741548bdb06c9 0x2e84402865b0cae)))) (q (q (q (w 0x261444d4085913e 0xf344478513157e 0xd5427f80830776 0x164118823516ce) (w 0x21402980cd113e 0x17444281491052 0x2e844028341006e 0x201404280530942)) (q (w 0xdc0a488291742 0xaa467140838682 0x313c273889d0c4e 0x20c68083210076) (w 0xd0401b8ba1100a 0x12b2041c05d110a 0x216213888f079a 0x14c0668bc91a3a))) (q (q (w 0x21b432c865d1136 0x2e84402889d0552 0xd0401b8083029e 0x2f242108084813b) (w 0x195c32980531136 0x2c643af8a43013a 0x22642098ba1100a 0xdc0a787e30106)) (q (w 0xf345eb40838682 0x20c27384ef111e 0x17444281491052 0x2d52041c341006e) (w 0xa040bf81c10096 0x1c14544857d062a 0x12bc160805d0b6a 0xaa41b286350c52))))) (q (q (q (q (w 0x13fc5b7875f1572 0x7641278b668097 0x2161188355046a 0x2f6c025889900b2) (w 0x224442482a906ca 0x53c3f18ba1100a 0x17444281491052 0x20c44b8341006e)) (q (w 0x2b9421c404b913e 0x1bd411e80cd0942 0x201432b81d900a6 0x19541aa82311742) (w 0x227c02c8083010a 0x2214025889d00c2 0x222c1a0803700ba 0x12bc089888c8097))) (q (q (w 0x1665d088050942 0xc845c98e351a45 0x1d7c1dd8e3280c3 0x1d9c290852b0806) (w 0x1a6c27388950b66 0x9bc398865d0322 0x1840bc81d9049a 0x225c449889b0cae)) (q (w 0xc84020835900b2 0x18632d805d110a 0x21444c84f903c9 0x21602e88850642) (w 0xaa4042802f16c1 0x53c3f18ba1100a 0xdc02e88850642 0x21604185dd0682)))) (q (q (q (w 0x2b940eb802f1335 0x21444d8e1d111e 0x1640308053019a 0x20a4041804b0642) (w 0x222c5d088050292 0xd0401b8019110a 0xbe441801980ba 0x6601780190021)) (q (w 0x2692017c5f70475 0x12e4ba84030ece 0x33c45c583ef1769 0x321c13782ef0096) (w 0x1f2c0e780b50412 0xfac202404b8642 0x6400a4059880e 0x20e039840480c3))) (q (q (w 0x2394471812b11d1 0x2762828c64810b 0x38da075c2e71a51 0x5e465c41138242) (w 0x5fe194893a8257 0x6461b586451d21 0x520e0c49f0a41 0x2940a141d780fe)) (q (w 0x7962a38d2e83b3 0x1a101c11d0e81 0x141436240078076 0x6461b981908427) (w 0x1f6a091c0090245 0x24033421980ba 0x7de0fb8a1c80cf 0x1e92065c48b0195)))))) (q (q (q (q (q (w 0x29944d24225963e 0x8de5b4862a846b 0x1b62124c3691565 0x17405f424b82ba) (w 0x97e01d8384817f 0xb201cc1770071 0x474136402d86e2 0x8e113802284db)) (q (w 0x2d62042c0370109 0x73c1c4427b8652 0x9261b882488503 0x9b2142c1251779) (w 0xdc72a426d80ea 0x94e0e782528523 0x189213dc17904f5 0x1fc60742b3861e))) (q (q (w 0xb0606c8c528577 0xbbc1ff81950769 0x127c5c341958642 0xca41928d06859f) (w 0xc4e0928bf8861f 0x2e9a18ac2a9170d 0x29946be4363860a 0x16d45e743658642)) (q (w 0x37840e58e008703 0x357458543859346 0x3cc3ba8e808713 0xe5e69282068717) (w 0x1442ff8dbf0bf5 0x22ea028cc730b9e 0xeb64b68823159e 0x267a1dace671ba9)))) (q (q (q (w 0x72452243c98552 0x8e611c88a087db 0x22d447382a312c9 0x1a7c25a83588873) (w 0x121e0288bd088af 0x30da256c2a91955 0xc4446a44b58546 0x1392267ca95105a)) (q (w 0x16c226bc4e31882 0x287a26ec5ab03ca 0x1b0a27cc11f0236 0x1e2450f83cf09be) (w 0x202c25088db1c8e 0x139c276814511ba 0x268c0e589a1105e 0x137e52a8081006e))) (q (q (w 0x140e16086ad143d 0xdc00a840909bd 0x2a4c5a188ec89bf 0x1364204808d0396) (w 0x5640148a2d080a 0x44427c80d3105e 0x145e04080370242 0x2042018afd0e11)) (q (w 0x13542c381588a4f 0x23b4516808d0ece 0x137c013898f01a6 0x287c2938a550d72) (w 0x34a296c081187e 0x14b409084db0f0e 0x14b60408c3f143e 0x2340ac84df1c41))))) (q (q (q (q (w 0x29542818afd131e 0x145e28b84df8102 0x109433a82790069 0x127c4758007164e) (w 0x38ac24b849511b6 0x145c0a585231346 0x358426c84090ebe 0xa4516840500b2)) (q (w 0x484040803701a6 0xd626f813d0222 0x6ec13cc9a90a45 0x139c476820b060e) (w 0x25d459e84090052 0xf3463c86cb1372 0x3ec04088e1006a 0x4444178121117a))) (q (q (w 0x1284219403589be 0x1e24064880b11b6 0x13e450f8a550a06 0xd60408037006a) (w 0x140c01386cb0a59 0x20461f8a1f14aa 0x217400e44df806a 0x8ec0ba81af018e)) (q (w 0x31e2048037156e 0x2cc2d5843f1451 0x2340ac80c70bee 0xa410480d30d76) (w 0x25d4203838d071e 0x47c01a84db0a4e 0x48408d811109f2 0x137a01ac08111c2)))) (q (q (q (w 0x20447080351a32 0x13b459c88ec806b 0x4643ce40c789ce 0x7ac2fe44df8e4e) (w 0x13e60408b3714ba 0x5062d481fb0281 0x50410585670b59 0x18bc51684f90bee)) (q (w 0x311227cc08110f2 0x7a43594503844e 0xd240cf868f086a 0x77c12544358696) (w 0x145e16d82d9008e 0x2192293c0c9138d 0x287400a452d8d7a 0x22cc55d895e8a9b))) (q (q (w 0x154214455d91ca 0x20cc17d88d880ab 0x219459d80dc8abf 0x237206ec7a31432) (w 0x35ea2c3c8130542 0x5c2a9458f844e 0x1656154882a802f 0x2c2c41984ef1209)) (q (w 0x16965c688448b43 0x12022cac5950ffd 0x1ae5218a3900d6 0x16a61ed83e50b35) (w 0x66e0d1819b0aa9 0x16ee47586a70691 0x232a028c43700a1 0x268a2e2c8cd0a56)))))))) (q (q (q (q (q (q (q (w 0x2046b445cf893e 0x177629a85b08ba7 0xa2e01b828b0029 0x2f42302c9db0465) (w 0x36a230ac5cd17d6 0xc6c4c0461f8636 0xede0db83b68c43 0x52312c38713d5)) (q (w 0x2462315c019006a 0x14ec49489450c16 0x11ac3fe460b8a82 0x75a235c7ef0ff6) (w 0x7c52d41d78032 0x1fa44e688e6803f 0x18ce51d87508c5f 0x38fa31ac0191839))) (q (q (w 0x2fa31ec00300f2 0x190e5f389a10bce 0x192e1198b790c31 0x52328c1750f41) (w 0x350468946758c7a 0x1a4e31382ce8d13 0x216234ac65d1079 0xab615682b10cd2)) (q (w 0x1d7c28f85e3038d 0x55c41742b19ac2 0x37ec2f1868b0616 0x68c2f088251072) (w 0x17bc1308e8682af 0x96c17f451f8d16 0x147c2da85c306ce 0x15ec6778c3502ae)))) (q (q (q (w 0x20e44da866b0346 0x13dc3148831104a 0x1f143da87950b2a 0x55e3ea8ac31ac2) (w 0x170c0d1cd411055 0x14746778bf50a3e 0x1ed43e281570956 0x209441c8d610f2a)) (q (w 0x68a0abc6291062 0x209441c882d060a 0x96e57a88448347 0x35843da8d130d29) (w 0x55c12d849f106a 0xbfa0abc8450c52 0x344c2be836704ba 0x96e2e186290cda))) (q (q (w 0x9840d182d1062d 0x1cac388825b055a 0x2b0c2e185c10e5a 0x1f4c0e387950f8a) (w 0x209441c8d610faa 0x1ed43148df11062 0x211425384ab1ac2 0xac408a41a382ae)) (q (w 0x18a40ab81a31ac2 0x7dc2ef4115908a 0x11ec5504157839e 0xa9c7288183048e) (w 0x60e6c586ff0ae2 0x68e07080df0eb9 0x71e3fa821b11c9 0x7de01b83410021))))) (q (q (q (q (w 0xc625080cd0061 0x50a12dc35519e9 0x19f212ec0e10782 0x188451442ad876e) (w 0x2cdc1158c87072e 0x195c02942b1839e 0xbfe32b895e85a3 0x3212182c4af19ae)) (q (w 0x25e245825b012e 0xe6a18bc1ef0b01 0x30c430383978f62 0x16d4626859d067e) (w 0x362c35f8b97165a 0xe6e02e82fd0be6 0xe5e02e8c31072d 0xe6c3038da10bd9))) (q (q (w 0x2ac4626859d067e 0x362c35f8b97165a 0x17417e85f308c2 0xede2da80bf07c6) (w 0xf8c1db83a11701 0x1f3c4df85ed053e 0x362c38f8b971562 0x17417e85f308c2)) (q (w 0x21dbc5b5017e 0x297448943c18cba 0xe6c00a81bb08f7 0x23fc43d83b7041a) (w 0x234c4af805d1292 0xe6c14c8c368737 0x234c02e8d8b0e3e 0xede106847a8737)))) (q (q (q (w 0x17423dc6ff1b15 0xa94571451f91a6 0xa540a688210536 0x23fc43d851f051a) (w 0x257c0de81bf1292 0x234c02e88b905ae 0x1d43ae80910302 0x6ec10282070042)) (q (w 0x139c22b4091913a 0x1f5c4d0896d1562 0xd544b284130702 0x2114048822b06ae) (w 0x257c469805d0292 0x8a42c84091913a 0x22740dd80910ff6 0xedc02e8a968123))) (q (q (w 0x22740dd809111d6 0x1d72048c8d305aa 0x5842ce407980f2 0x103c67741bf82ba) (w 0xf0a16acb0b1346 0x4740b442d7831a 0x381454f82f105ae 0x55c51481cf1a5a)) (q (w 0x118c66c8b1c86af 0x25521c0c0191616 0x45c3bc43b78caa 0xe961d28dec8787) (w 0x115e581849f12d1 0x118e1e68d4f0e65 0x22da28fc3bb0f71 0x3584675457b9b4e)))))) (q (q (q (q (q (w 0x86c20980191342 0x164627386f68afb 0x23a42bec2f50af9 0x52c4b187f9029a) (w 0x51c2be87f88b83 0xa846c8457d953a 0x64103820d116e 0x4fc2e0881f1136)) (q (w 0x226c2be81cf0c32 0x17ba2bec96305ea 0x35841c087950b22 0x1704103820d0032) (w 0x1fe44b184131136 0x16462be88e9029e 0x16442e0c0811221 0x170444d45919136))) (q (q (w 0x1a941f084248b83 0x24441e68c7916a2 0x17042098a051266 0x210c2c881cf11a2) (w 0x23a40a787f90292 0xf8644d89630afa 0x109610487c717dd 0x23a22bec4091755)) (q (w 0x89c10f45918696 0x359210fc5890316 0x25ac17e80191cfe 0x159c551458991a2) (w 0x6420481ca8b83 0xad615a889a8c0f 0xad4106822b0b21 0x258c6c5871f0c0e)))) (q (q (q (w 0x210c183889b0032 0x2c6215ac96b11a2 0x2f9c3af8c7b09fe 0x83444d80191ac2) (w 0x40c67e89328b23 0x70a303c94701f6 0x13440f1804300be 0x28643a9813105ba)) (q (w 0x164442140438da6 0xe9c6e5405f92d6 0x13fc0c7860712ba 0xad402f82070376) (w 0x210c183889b0102 0x133202fc96b11a2 0x17c4884131894a 0x63e0e78b5a80bf))) (q (q (w 0x24ec12d8cdb00bd 0x70e1a9889b128e 0x2ce20bfc32502fd 0x4d434f41e39b02) (w 0x396c1c342b58266 0x25a42578e2686a7 0x2ffc11a85fe870f 0x13360b98e0c874f)) (q (w 0x4aa2c8cbc30be1 0x8ac6194607838a 0x19a644d88e918f6 0x2b1a34ac60112c5) (w 0x3382351c40700b6 0x1a9e1ca8b0900b6 0xece40f8cd90765 0x13bc42189a3028a))))) (q (q (q (q (w 0x1a22357c0191342 0x16dc34c872d0c4e 0x17ac58785b30b72 0x25a45e1849f0956) (w 0x261c4a288fd10ee 0x139c6b087950faa 0x644d189a108ba 0x5cc52245b792aa)) (q (w 0x226a344c5db176a 0xe427046b994ba 0x7bc2e8893b01d6 0x191c344869f0d72) (w 0x33646328b2717c2 0x251c2db8b1b0cae 0x268427389a31136 0x24cc4ae85e10032))) (q (q (w 0x195422b40eb8d5e 0x3ac48844578a96 0x3ae00c89a308ae 0x268c58d814519b1) (w 0x642dbc1cb1086 0xe1c075896b0d13 0x3ac4b581cb1086 0x2342075c0191346)) (q (w 0x79c664816b0602 0x6842f2868b05ea 0xc0644d894510ee 0xd9c2ba83b712d1) (w 0x234460f823f0d6a 0x2a5c4748357116e 0x21dc2f786870b86 0x1e5444d894511fa)))) (q (q (q (w 0x645b98a191ac2 0xd9e4b585970bc2 0xc04331868912d1 0x11746b087c506ce) (w 0x1bb467780eb1346 0x644d088fd186a 0x307a180c96b128a 0xd5c45b88d1047e)) (q (w 0x22da11fc5971136 0x8fc4748d650532 0x8fe00c8b731432 0x6644b48555076d) (w 0x1a0411f86b517ea 0x17ac2f8868703d2 0x1dbc376852f0602 0x23f443b8c3519de))) (q (q (w 0x1f5439f8987128a 0x644d08d610f2a 0x25ac07585970bc2 0x127458b896883d3) (w 0x644d181e90956 0x12ac24e8b1c83d3 0x25a45bf8b02847f 0x1e544a288fd1636)) (q (w 0x19fc2cb80191ac2 0x244420c84628603 0x17ac2b7867d0c8a 0x86c14b85c90ff2) (w 0x23f454b8d650422 0x125c6b08795128e 0x34f433f859709ce 0x25a444d86551452))))))) (q (q (q (q (q (q (w 0x117411f8301093e 0xf8400c89a31342 0x7a41d9814d11d2 0x1784357893301d6) (w 0x2ce2075c0191346 0x210a0f4ccc10ce6 0x7a44b581cb028a 0x268c66c849f12d2)) (q (w 0x258c00c89a109ce 0x30dc468423f81d6 0x9c644d801904e2 0x54c47443018546) (w 0x12bc40f8b0f0602 0x72c4218b1b12d2 0x644d18d610e2a 0x35c5784301847e))) (q (q (w 0x9dc29a81b508e2 0x7a42c981b713ca 0x396c59c83b30cba 0xc044b58cc10b9a) (w 0x125c44d823f1246 0x644d084e71346 0x70a06bc0eb12c6 0x2a140a984cd065e)) (q (w 0x19b20dbc89b16c2 0x23a415183491676 0x6de00c856f036e 0x153c1ee8e0f0fb1) (w 0x1f620e1c59d0b3e 0x327c0c088d105a6 0x19b40e181bb040a 0xbd40f3869d0c4e)))) (q (q (q (w 0x21dc1518b5f0692 0x28344c3889b11fa 0x2cb46b087150faa 0x70e27380190fae) (w 0x16cc0e1814d11d1 0x1f544c381b70bfa 0x11742738d610e2a 0x258c06b895d1342)) (q (w 0x268c257881f01d6 0x1bdc1a441b78032 0xa5c73c88e90386 0x2c04587873d036e) (w 0x139c6b0871508ae 0x257444d89a108ba 0x248c075896301ae 0x25a4257881f093e))) (q (q (w 0x125c00380191346 0x3ac4b180191346 0x3ae2c28d5481af 0x6406b85b712d5) (w 0x70e1518d64836f 0x6dc1c341e98616 0x35c4b581cb1086 0x2c3a06bc0191346)) (q (w 0x35c10681b796be 0x8fe00c89a3093e 0x8ac4b184570b21 0x226c4b4823f11d2) (w 0x644d18d610f2a 0x257211fc0d7041a 0x1ba44b583670e6e 0x16cc530872d18be))))) (q (q (q (q (w 0x17c42f783e70746 0x87411189631276 0x226c4a288fd0456 0x11742738d610f2a) (w 0x83400c89a31342 0x24ea180c23f01ae 0x16cc32385ef07fa 0x25ac34f8a490d3a)) (q (w 0x127445b829f1b3e 0x251447e88771636 0xbd410684e71136 0xc044748a971b22) (w 0x268406b820d047e 0x646b087951346 0x54420687f881af 0x22dc14f830b07ee))) (q (q (w 0x23f443b83811636 0xc444218d91128a 0x147400c896b152e 0x127c0db415181ae) (w 0x25720a8c15112d2 0xeec30c82f11886 0x139c3438d15022e 0x5444ee8b0b1266)) (q (w 0xc4461c884311a2 0x358438a889b12d6 0x2a5c17a87d7165a 0x260c3fc41178032) (w 0x176c20983ef1222 0x24ec281896307c2 0x102444d8c3b0d3e 0x2d7c45b415185ea)))) (q (q (q (w 0x1a7c0f88e40836f 0x6dc4b48c3b02a2 0x139c08b8a9705ea 0x54606b80191616) (w 0x6de45b8c951c4d 0x6454b8151153a 0x102c003896282a3 0x1c1fb8b1a800f)) (q (w 0x6dc421830d0d6a 0x22dc5af829f12d2 0x35c4a288fd10ee 0x646c88a9704c2) (w 0x1e08b8151092e 0xddc2b58aa112a9 0x1cc51984050302 0x226c20989110ff2))) (q (q (w 0x80452241178812 0x544202891082a3 0x226c0d685610a6e 0x25a408b89630c02) (w 0x102400c87d50e7e 0xddc73d415181ae 0x2c0a0d6c3bb0812 0x167c0d685570af6)) (q (w 0x226c0a882050376 0x16cc3eb8b2d130e 0x15bc199895d0bfe 0x25a408b89630c02) (w 0x102400c87d50e7e 0x546003820d01ae 0xe7c25382651359 0xd24123866d03ce)))))) (q (q (q (q (q (w 0x358438a87d5130e 0x6ec2cf83db1cfe 0x5440c08199040a 0x18042d9895d0ade) (w 0x45c4b185ff0666 0x251447e887712d2 0x2cb43ea873f1136 0x35c20480190fae)) (q (w 0x1fe20a8c007041a 0x226c20989110106 0x2a2c48840838812 0x2dc0bf86570322) (w 0x167c0d685570302 0x255452283750376 0x162c2d985d712ba 0x17fc199860116ae))) (q (q (w 0x1cfc44d89470a06 0x643eb8b2d0faa 0x2de10680d70812 0x8240c08557076d) (w 0x24443fc837700e6 0x2dc4b184130106 0x643ea873f1136 0x1a5205bc20d01ae)) (q (w 0x54405b856f0bd2 0x1c10680d70812 0x30d43278b0a816f 0x83c208840d02d6) (w 0x79403982590ff2 0x6040cc82050412 0x1f144a288fd10ee 0x2dc4b580191ac2)))) (q (q (q (w 0x17fc2d985030cc2 0x1024003820d1136 0x2eac2ab415181ae 0x643ea873f02a2) (w 0x18042b78b5712aa 0x83406b84091136 0x2c2a0a8c911000e 0x5ac61a872b094e)) (q (w 0x312c1078411081a 0x5fe6b08715085e 0x22dc1518b4b1d09 0x5fc3fc8d610e2a) (w 0x2dc4b5815112d2 0x251400c80d7000e 0xe5a0a8c87711fa 0x22dc14c88d10b12))) (q (q (w 0x167c4ae827102ae 0x81c1dd85690376 0x1fe403984030412 0x104c2f380831222) (w 0x2dc4b5815112c6 0x251443b8007041a 0x2cb46b087151136 0x35c20480190fae)) (q (w 0x554032808e800f 0x1fe2047c1730356 0x2de00388e9029e 0x2a1412d832d00bd) (w 0x360c0f881e51ce6 0x18042818b570bfe 0x19fc05b841312c6 0x19a4204889b128e))))) (q (q (q (q (w 0x17e00388e901ae 0x824201808f00c5 0x20c48887f900e6 0x25ac01d89630826) (w 0x19a4204889b00be 0x17e00388e901ae 0x14dc300811712c5 0x226c0398209080a)) (q (w 0x102400c87d50e7e 0x17c4b480070cd2 0x1012041c91101ae 0x1802047c209025e) (w 0x1fe4209896319e6 0x19a402f89110106 0x226c06b8409000e 0x17e1a98332800f))) (q (q (w 0x1802041c3cd0f2d 0x1704102408f811e 0x845468b06816f 0x8653b8b3704ce) (w 0x2de0e48221016d 0x89206bc5f51b05 0x20ba08bc3690bae 0x18a42f9412f8206)) (q (w 0x5fe32d800682a3 0x8ac6dd827d195d 0x6ae32c80068323 0x436086810b02c9) (w 0x298205ec4ed0179 0x12220d6c4e909d6 0x8a0dbc7950ebe 0xb34022821f0cba)))) (q (q (q (w 0x35820f2c53104f6 0x8340db821f8032 0x8ac11487dd103a 0x200c599880e836f) (w 0x9cc1ff8cf10232 0x33244f981cd15f6 0x8fe19081b706b2 0x213c5b980410cbd)) (q (w 0x79440c852b0b3a 0x206c2d981bb047e 0x332473b86a913e6 0xc8400381b706b2) (w 0x1ec4ed8a68836f 0x19040ca423f827e 0x11b40d482e906ca 0x8220cac32114ca))) (q (q (w 0x327c0e68195047e 0x65619083590f96 0xd9431086410171 0x6541158223043a) (w 0x137c20240b98642 0x10a409f8c07156e 0x4d4261826709b2 0x6a61ff83210c32)) (q (w 0x8fe190811d0c31 0x8fc0b3818d0771 0xbb454f81a91452 0xc8405a8619039e) (w 0x8fe11582290172 0x2f1401580cd1919 0x2f64015c03f0022 0x4f408c81b719a6))))))))) (q (q (q (q (q (q (q (q (w 0x2e409a814d0242 0x334c015403f80a6 0x53409e8119036e 0x176c1b480530172) (w 0x8a4164803f1716 0x7ec0fe81cd0c8e 0xc8413782ef16b6 0xd9411f818f0456)) (q (w 0x2994025402b8446 0x7f40fd802b0642 0x88c1b2823f16b6 0x6345e2402b8456) (w 0x2bec09f81190412 0x19fc42581cd03ca 0xd6473b89f3039e 0x197c19080b90056))) (q (q (w 0x181c05c802b1cee 0x22d2015c0610172 0x24d201fc81d019a 0x12142188813094a) (w 0x30a4290404b8906 0x14844e180b9939a 0xfc4e18454827b 0x2ac30b8b2a831f)) (q (w 0x79623e80528157 0x373211fc52b000d 0xec0bc81731cc6 0x90e12182d884b3) (w 0x372132c653000d 0x6ec2ee40dd89ce 0x9ee309800684e3 0x7e213ec6790bf9)))) (q (q (q (w 0x73c4af865b047e 0xeec00c89570376 0x8fe1c6807f080e 0xe340018121158d) (w 0x28bc4b242e980fe 0xba450e85b30bee 0x8fc5e5820d0a6a 0x101420480050032)) (q (w 0xba11fc38d00fe 0x14d404685ad03ea 0x1b2c52e8b4504ba 0x7d61c6807f080a) (w 0x1a0c31386a112d9 0x2cb42cd860d0b66 0xbd43ea87d71586 0x1c122852b1b4a))) (q (q (w 0x257c678865b1172 0xeec07d801912ae 0x234c1c6807f080e 0x1a7c05e896c85d3) (w 0x974099813511d6 0x24d45bd81bb03d6 0x234c17486cb03ea 0x1fc20383bb01f6)) (q (w 0x94203fc23f071a 0xc942028a07034e 0xd2c6d980290e3a 0x388c08781210416) (w 0x2f2c040820d03e6 0x23ac17a80190232 0x28e414982f31bea 0x322c1a5826b0e2a))))) (q (q (q (q (w 0x82c5a0820d0302 0x23ac17a8019040e 0x2f604088b91bea 0x11ec14a413385e2) (w 0x64176823d026b 0x2f60c088b9017a 0x2f468f80790415 0x2d1203cc1330232)) (q (w 0x32403c40bd8102 0x1e605e80810286 0x24d41dd840904ad 0xa44228407080a) (w 0x388c08781210416 0x1e603c80fb0102 0x4ce0e780bd9226 0x32220f5c06f0285))) (q (q (w 0x244a0facadf015e 0xa14232423f8102 0x9765d9800684af 0x23b4472815111cd) (w 0xa9e1538bdc850b 0x67c12282990a2d 0x93e1278006833f 0x1932174c641000d)) (q (w 0x276c00343018c06 0xd4e30185308617 0x11421abc61b000d 0x18fc00343678c06) (w 0xe1e21f80068703 0x113a1d1c6030895 0x180c22943b38c06 0xee62248006876f)))) (q (q (q (w 0x197a1eec623000d 0x180c12a43e18c06 0xff63018a2884ab 0x1a13bc60304ed) (w 0x180c610440b976e 0x10be39a80068823 0x2fea21fc6030f25 0x180c30e44498c06)) (q (w 0x113e3018ca28897 0x2c92228c9b3000d 0x180c07a44538c06 0x1156301894e81eb) (w 0x11222bc6031949 0x180c6c340458c06 0x11b63018d0a88c7 0x84a11bc603046d))) (q (q (w 0x180c23242138c06 0x11c63018b9288cb 0xa02033c067000d 0x180c01c42818c06) (w 0x107e301841e8073 0x272042c6030109 0xacc003409d8c06 0x4ae301812a8567)) (q (w 0x1a23dc60309ad 0x180c305447d8c3e 0x122630280068907 0x742266c60315fd) (w 0x180c0db41d18c06 0x1e0ca8006836f 0x233a0cac60304ad 0x319c6b242579396)))))) (q (q (q (q (q (w 0xd0401b44d78032 0x2d7c03f89128683 0xc1c6897080ff 0x145e70a8844871b) (w 0x8341c6807f11b1 0x195c03d82090e4e 0x331c09080110cba 0x13cc278842280ff)) (q (w 0x242c477883319f6 0x262c2ce44f182be 0x14ac10d82151826 0x20dc49687ef0622) (w 0x8560f3815f09e2 0x242c1de84230cd9 0x13441af842d0c12 0x25f410a89050e92))) (q (q (w 0x27143ac8d610f6a 0x57c3eb8b2d135e 0x2a0c46c415f83ce 0x3e42348366842b) (w 0x8bc2d08497092a 0x34346844311852e 0x218a1b3c36706e6 0x268c27883e30742)) (q (w 0x26bc6b0875f0a42 0x91c57781a10fae 0xb2c1b38495092e 0x35940f3815f0296) (w 0xb9c46c897d1b22 0x11d410a81bb038a 0x1c540c4865d01f6 0x90411e8d610f6a)))) (q (q (q (w 0x6c1c68311051a 0x38473286570052 0x4843ea8a0d000a 0x1fc0c08341198e) (w 0xe34486817f0022 0xba00dccc70242 0x287443c8b35011a 0x62400d8b3701e6)) (q (w 0xc29a807f0052 0x6e03d8cc70242 0xffc22780cb0929 0x1c6428b6104e6) (w 0x331c115848b0686 0x1f2c32b8189031a 0x1e00d80e10052 0x1040e881a71341))) (q (q (w 0xb9c0bf812106b2 0x1f2c32b8e651796 0x53c00382c9000a 0x6c6638121071a) (w 0x10600c89a0805f 0x2ac672807f834e 0xbc1aa81fb05da 0x53c32b80070592)) (q (w 0x5346638121071a 0x1fa003ce650036 0xb24020402f8592 0x2b3c70a898c80ff) (w 0x3584503898710c2 0x17bc3ca879f0f32 0x139c34f85b31386 0x33940db862700fe))))) (q (q (q (q (w 0x195c008817f005e 0x1094173820d0592 0xe34003820b0412 0x53466381211cca) (w 0x1e03d801b029e 0x14d472480ab0351 0x2cdc1aa822b05da 0x6c0a78007039e)) (q (w 0x55a003ccc700f6 0x59c0b4822b16ba 0x73c08c811d1796 0x34b41fe84888037) (w 0x1f2c2a18d0704da 0x1fe0e7801b0886 0x18042238ad90a21 0x19740b18a8d01e6))) (q (q (w 0x171c2b9826d14ba 0x31cc0ab85470456 0x3064221807f143a 0x1c0e781490036) (w 0x2ae10f875e8037 0x360c0408ae11ae2 0x36ec6f58cbd19ba 0x534115848b19ea)) (q (w 0x5cc568415f8036 0x53432b81908353 0x7146c141b78036 0x8ac24585851ce6) (w 0x74457d82cc83a3 0x57c54281a9036e 0x57e115801b029a 0x180456c8301180d)))) (q (q (q (w 0x34e406f81b514aa 0x2bec229814f15c2 0x30641908b6106f2 0x5fc32e81490076) (w 0x57e115848b02be 0x29a40e682810615 0x1c60c832114ca 0x114464d415f82be)) (q (w 0x1d7411f81d8836b 0x295431e8cde836f 0x7d20e8c0070102 0x6c57084490896) (w 0x7d600c83b48037 0x57c0e8801b034e 0x19740bf814d0292 0xefc552401b8cae))) (q (q (w 0x57e08c8007023a 0x57c70f401b8036 0x195c09941d1800e 0x6c1a08d650546) (w 0xbd452a801b11b2 0x74406f815f153e 0x359415182fe83f7 0x2a7c17a81fb11ca)) (q (w 0x7ee0e8801b0682 0x32c57a899912c1 0x38b46bb40cb892e 0x256c06584950726) (w 0x6dc2ae82a3038e 0x358438a86570cba 0x1bc52a8341000e 0x57c06f814303fa))))))) (q (q (q (q (q (q (w 0x744171801b11ca 0x8fa065c1fb039e 0x6de32b8d650546 0xd0406582ef05ea) (w 0x57c0e880df0286 0x6c0fd81cf11ca 0x6c1a081b68197 0x71e17782f5036f)) (q (w 0x73c47280cb015e 0x37c0a1801b03f6 0x32e0bf815f03a2 0x61c29584730b39) (w 0x267c31686b30dc6 0x2cb46b087b50a7a 0x6640ad81e70fae 0xb2c0a284d6830f))) (q (q (w 0x278c3e480450372 0xe4c1b5836d0756 0x4c0c38497092a 0x8f4126828f0fb2) (w 0xbbc69b81bb0402 0x2d7c17a8a83041a 0x1c14581b70546 0x50c32b823f02fe)) (q (w 0x1f545068d610e2a 0x74406f8a550cba 0xd04065859702be 0x71c14540138036) (w 0x6c00980cb815e 0x57c0e880df0286 0x50c00d80ca8027 0x91a065c15f01be)))) (q (q (q (w 0x8fc24a82a3092e 0xa2c32e86571c5a 0x50c00d8341000e 0x32c2b7815f14aa) (w 0x440e880df0026 0x29ec03a80e4800f 0x2a5c3af862e8027 0x4c00340cb9ac2)) (q (w 0x166416e400782be 0x4e08184f5060e 0x1bc2072c3830f85 0x35120afc00300ea) (w 0x24d20c3c7d70a56 0x281c6b841b7893e 0xbec2778278838f 0x26c446541d18206))) (q (q (w 0x6456b41fb919a 0x9b62078d7e842b 0x9ce45182450109 0x26a13cccb31615) (w 0x4444142818206 0xb2e00380148517 0x1042166c2f5152d 0xb8e1b783cb0a0a)) (q (w 0xcc17fca410fa9 0xc066b183468067 0x392a188c09105b1 0x17645ff82318462) (w 0xde2190c17b149a 0x1cf451a43438356 0xc8434f833106cf 0xcc613281ab0bb2))))) (q (q (q (q (w 0x33ec6b2827f0c19 0x232c45e88cd0b8a 0xd043ea8ac30e7e 0x183c07d82de86f3) (w 0xfac1bc82451b4a 0x1f5456186271556 0x2f8c2b784630682 0x7bc1fe8af10b16)) (q (w 0x176434f82f518ea 0x2cfc0bd83311a0a 0x1a7c0f985fd0642 0xd9a16fc5d90642) (w 0xc8619882df08c6 0x7cc2ec83170bf9 0xcc416f80f50642 0xb7e1988463146a))) (q (q (w 0xc5e0bc832908ad 0xc62190ce4b066d 0x96419043318532 0xec5768dcc84b3) (w 0x145a190c17302f2 0x3fa19bc9a10b9e 0x1ad43d687810c92 0xde614c829f0db6)) (q (w 0x364c6b282f5074d 0x1784463885106f2 0x1cfc2ec81dd0cfe 0xc841a087d51586) (w 0x5cc0e28a448707 0xd047378a35071b 0x97a1c1c3210706 0x28d2077c17b01de)))) (q (q (q (w 0x1714076c32901da 0x3bc33083210706 0x3b445e438387fa 0x22f21c1c3210706) (w 0xc5c11c82f51aca 0x232a18bc5d901ea 0xd0418b838301da 0xbec6d240ed8642)) (q (w 0xc5e704883d11c6 0x24a45788c6306f1 0xa8c081815d0376 0xbec10c886505b2) (w 0xff40ee867f0bc2 0x362c35f871f048a 0xd043ea8ac30e7e 0x96419080ed062e))) (q (q (w 0x189c139438385be 0x6ec17a8af10d36 0x2374081837d1b4a 0xb7c19085d90706) (w 0x20fa1c1c0ed07fa 0x3bc1f843938a56 0x176434d80f50c4e 0xa8c1c9837881df)) (q (w 0xbd40f78d6515e2 0x2094417883901de 0x1cfc56183170706 0xff407682450faa) (w 0x9640ee867f0bc2 0x3b616f83210682 0x2a5c565820d13dd 0x4bc46e40ef9aca)))))) (q (q (q (q (q (w 0x7765e0866c825f 0x17f40f785811469 0x3b432a80f503e6 0x772076c5d90642) (w 0xc841b340f58546 0x3d470a80ee83bb 0xb7c1a089a1144e 0x17f42b7832104b2)) (q (w 0x17640ee85ff0812 0xc8472580ed04ca 0x316c0f9834281df 0x99407680ef0c4e) (w 0xfcc73840ed81da 0x1a7c34d846f0a1e 0x96419080ed05ea 0x17a076c5d905be))) (q (q (w 0x6c01540ef8456 0xa3c69f828c8037 0x96624f8de683bb 0x30216fc6971445) (w 0x33742bb40c18862 0x9561358254862f 0x2962190c4311b81 0x335458543438c52)) (q (w 0x2024277828086cf 0x3042140c7ff1026 0x4742254383819a 0xe8606c81708727) (w 0x1492096c2f90259 0x14b46c243a794a2 0x210445a82570757 0x69c1b343b5919e)))) (q (q (q (w 0xef6503852086cf 0x28d21e5c4311791 0x8040ec43eb8056 0x35921f8c119153e) (w 0xc9465383f39b66 0xe4c0b183f105ea 0x19540c5818d0682 0xc3c578442d8022)) (q (w 0xb7c50e44478476 0x10c448242df8716 0xd1c38a8ac90c22 0xd0421e88d90546) (w 0x1541b78276868f 0xef438e405587aa 0x9dc1a588d884ef 0x139c0ac80f9092e))) (q (q (w 0xd1c2d180551446 0x6bc0d882df0a52 0x2e5405080af088e 0x2a7c11982f5047a) (w 0x8341a083930232 0x1bc04081cf058a 0x322407940558266 0x20402a816702d2)) (q (w 0x29dc0e7872705ae 0x10b400886550726 0x8345af88d880ab 0x9bc09f82ee8143) (w 0x359417a80b5008a 0x2d608c8aa4808b 0xc94177824d1549 0x34ec01180448267))))) (q (q (q (q (w 0xd4c46c82a30266 0x1ec04080b5047e 0x1161c9802b0682 0x822099c2a30691) (w 0x4402a80450142 0xac029842d0caa 0x25c2050c6551226 0x6be0908e23071e)) (q (w 0x32dc3a6871f1cb9 0xe3c2188c99090a 0x3244b8893506ee 0x5620d8c1af0286) (w 0x32dc3708501156a 0x17e40d983ae84df 0x6ce62b838f0ada 0x339c0d8832b04dd))) (q (q (w 0x252c47581af0286 0x441a086550726 0x2d7c01a41b19932 0x12a137c209041a) (w 0x9bc4b8837705fe 0x6c408c81430192 0x2840d98c99196e 0x1141058209041a)) (q (w 0xd04216805506a6 0x14c1c986550022 0xd0a022c02b07d6 0x237440588ed0862) (w 0x12c3a6871f0266 0x12e00c897106ee 0x208c252806b1405 0x1c64529898710a6)))) (q (q (q (w 0x139c1a487150e2e 0x32402580350dc2 0x7640a1822f05ea 0x640408119196e) (w 0x6ca025c3930022 0xefc02ac729031a 0xe4c32a83530096 0x159c27c81568097)) (q (w 0x73c39382d70186 0x8bc6b240a18102 0x2f146738cb705ea 0x6bc0a188eb0032) (w 0x15404083930caa 0x14c05083530096 0x53458a40558caa 0x19541d740a194f6))) (q (q (w 0x88c11581cf088a 0x315c175838f031a 0xb946da40c38e52 0x8240c5845514ce) (w 0x334c17a831b06aa 0x52465b865503b2 0x30c1df81190102 0x385a02ac0550142)) (q (w 0x73c39383f105ae 0x6be090802e8187 0x11940d8c01906cd 0x1405080c3035e) (w 0x50c0ec80e28187 0x5240a680c3035e 0x154114822b06aa 0xfc407140c3808a)))))))) (q (q (q (q (q (w 0x534104818d097e 0x373c2108d32835f 0x2a440a782c9034e 0x48c0d7831f0636) (w 0x12fc0c5814d01c6 0x1540298209031a 0x144c49a41af966e 0x69c14b87bd0ce2)) (q (w 0x15bc0918a85038e 0x122c65780e304b6 0x3ac04b814919a6 0x63425f80c9035e) (w 0x82459b82070316 0x14c02280550186 0x37a457d8c84812f 0x122c542813f0c32))) (q (q (w 0x34b46f540c38456 0x8ac24580c319ea 0x6be00c83848187 0xc7c037814d0592) (w 0x11404b80c300aa 0x71e03f83528367 0x114c0578adf0361 0x5240a6813f05de)) (q (w 0x55c50081fd06b2 0x1ec06181b3038e 0x11402a80a1012e 0xbe0a2802e812f) (w 0x202c40e821b1cb9 0x2b0c38f846b005e 0x2b7c3ea8d8b16e2 0x1bc0ba8023099a)))) (q (q (q (w 0x1ec1a080b5047e 0x8f41a9805300ea 0x18a42188690805f 0x2d44ff81951436) (w 0x9340178d3a8143 0x2d4177823d0142 0x1954008823f0682 0x15410281cf00a6)) (q (w 0x1d403d8097008a 0x80c50889fe805f 0x8fc050ccb114ea 0x19541788a9f0032) (w 0xbc10681fd00f6 0x35c2017c097008a 0x51409c84e11cce 0x110c179833d099a))) (q (q (w 0x30c08c80a08187 0x1954008823f0682 0x11402a8205041a 0x286017807b012e) (w 0x1f4c6f482b91c55 0xbd447088ed050a 0x4411f83410386 0x2840e781fd0caa)) (q (w 0x25c022802f05ea 0x122c15c864a805f 0x299a050c1570966 0x110c6db8d3502a2) (w 0xbd405080b5195e 0x28405a82f08143 0x159c2b0823f0682 0x1d403d86550022))))) (q (q (q (q (w 0x1d60ff82010316 0x237441784f50fa5 0x1d401740a191da 0xbe04b804500aa) (w 0x1d61178cb702e1 0x6417a8d650141 0x2846b288ea8143 0x24c56f801900ea)) (q (w 0x81c0c684bf05ce 0xbd41048c8f166e 0x30fc23240938646 0x48418986770466) (w 0x1f4c27384f511ba 0x2a5c47688eb105e 0xc8c1358093041a 0x24e02a81f705ea))) (q (q (w 0x322c2bb8633102d 0x32a050cca708aa 0xd4c1048023041a 0x2846698e810316) (w 0x24c19e8147028a 0x24e0fb805505ea 0x1c7c1a5828511d5 0x824011820d1b16)) (q (w 0x154740818b06a6 0x395c6db402383ee 0x287469a81510602 0x322c2bb8db30a8e) (w 0x8c6538a671a0e 0x1d46b2402383ee 0x8341048c8f031a 0x1d60fb88d9152e)))) (q (q (q (w 0x74c1f882d702c5 0x8a050c1cf0e4e 0x58a011c05500ea 0x145203ac18d07e2) (w 0x2c540a28d610ebe 0x7dc029807514f6 0x2d665b83a080eb 0x271c49a823d1699)) (q (w 0x15b42b78011048e 0x334c019805706ee 0x7dc02980b5045e 0x82c0e680a106a6) (w 0x43c63388d88023 0x32400840b58286 0x2bd2008c075016a 0x299c64582a31c22))) (q (w 0x5b203ac4bb194e 0x73405a80a5004e 0x62c66e8b450ada 0xd4c011801100ea) (w 0xbc02a80930142 0x46022809703ee 0x11c0610caa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362820694),(3,14429937839),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(8,74961924175742198984573043),(9,940939013525403961419945697309),(10,1425470),(11,7261360160768999016161786257309768),(12,63),(13,139101174456495),(14,569517707961641409315949715604),(15,114363102060679),(16,596758131813975853199575613615),(17,1040449174217523315),(21,139102583791803),(22,132506923425997),(24,3394592767814343778329),(25,4243161012903638188054),(26,986402130733948992),(27,12885426239),(28,9187428918740993122419),(29,139104932995265),(31,1080947480969535511),(32,753744),(33,8458027275819726496210583738859537),(34,9335092950471250641011),(37,41875428523062971632751863768992866391),(39,111611974123661),(40,72846451628441024945823924),(41,1753174),(43,396364600662540310),(44,113813212414094),(46,516155),(47,9335137998015148032176),(48,174),(49,13356040359),(50,111611974221965),(51,8634062628074497925234),(52,4464621020978478563384),(53,8376924879037196996799359030321174),(54,1751958534264283146),(56,12618090910408166268998),(60,9150517408498885935224),(63,8670992137874325233798),(65,8670956121173276352647),(66,70730646814484620961644594),(67,76473450479740094760231119),(68,891425031574052344718489354278),(69,1058459724436340911),(71,8892267506061763010702),(72,9150639005135377096731),(74,2332739578539273610330769466081314),(77,4243165518152533000218),(78,9335038907277064642675),(83,931005869806079291896577318937),(85,353),(86,614082941629129016219057700893),(89,1085492868750647503),(91,1085496718316134573),(92,12987489698381862674520),(93,65288783476244755810246792),(94,1116995523670524024),(95,563009333223759931),(96,846849518568709254457613541448),(99,73753367385587379451158592),(105,8633913992245169733770),(107,8892398124748231794858),(110,8458391237142673787398800298926106),(114,37782326473739374294351901),(115,108211921663782136115421222),(116,1139513522210095274),(117,76171514199766513923522731),(118,139104395567159),(119,76473450479740093015228591),(121,71032730812578761746538634),(122,36574286156377732686512183),(123,3039294),(127,921139219441970303187357696050),(128,50033148280861),(130,122407096840672632358789126),(134,94018781536390),(137,986406528444940463),(138,74959156763271189135605788),(139,9335169526511208890573),(145,8634062628076712550547),(149,1139513521673158771),(150,276878198151856822737083150989925393887339331652485154),(151,8043645193032022056987),(152,12618117929805699014681),(153,11806461178467314008119),(154,279253416822489110),(155,76170997632377407489564826),(158,12987588811659330846808),(160,4766938248330156740082952647827598),(168,37783396492999086156791868),(171,9298240006267967332527),(175,129208052736139),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(183,95117554827398),(191,1761394),(193,886401642303803698613202640937),(195,4243237584543737692202),(199,594277111070220290611777044567),(200,623996742093032378955101233304),(201,126455112851590),(205,1612345298024603689),(207,52174531574135881825911143057186021425),(209,1117010915222438008),(210,9298145413631751454874),(211,138553096110173),(212,9298244509315087335593),(213,1892466),(214,14315123812294747291714),(215,1135024764311765072),(218,6936818041062712983666),(219,1117012560395837527),(223,199018853261347),(224,193522167414871),(229,68724845953053),(232,3357667745123415703581),(234,76473450479738993033724076),(235,13892706439),(237,1053944578930204810),(238,767611684168092490685460398120),(240,68725584298046),(241,626471413245788026278073835696),(242,117653314789399),(244,8295815049477050233388489333080098),(245,96217603424401),(250,136353267515484),(252,481939041164967978),(253,579425458482892557694504747046),(265,9335169526510470668403),(266,13960339658),(268,1441187618846343197),(271,413),(274,9150670557827942711496),(278,1085497266461335697),(279,136352327991353),(280,16174686381),(281,1058448728716075162),(282,1139540462124204220),(283,8670987648570161209459),(284,1116998273186873401),(287,136351187067000),(289,427411269541433626037819477481425268195334),(291,544992735422562360),(292,1117025214175879373),(293,32040223802813787805122570),(295,102816485367922),(296,23624032348),(297,76170997623352613364146330),(298,103916332540019),(299,8855301948774091194429),(300,4464621029226292166712),(302,842266599142613106),(303,9335174030111171969228),(306,2039922),(307,1058470170803527855),(308,193519885615129),(310,2292159898610926715681485860773922),(312,129207046324267),(313,70730646814484620961644603),(316,8043618171435868471354),(317,16443531378),(318,1121528814205608112),(320,539798077935106641481139994648),(321,14020088505352482938909),(322,5111761502068322471545551217737788),(325,54),(328,9150449835255571824662),(339,170161290326087660115566784926380273860642),(341,1441187618846318617),(342,75264635254997320633229446),(343,1558295503815794717),(344,623992812678263218750029684878),(345,68312389427989571186147442),(346,139104059891867),(347,2434136759790973803798492227059736),(349,932341891634372743),(350,9187505471138766872729),(351,76171219020335034714685615),(352,96217603448967),(355,1058448728715903038),(356,131955220938833),(357,14429937726),(358,103908211408944),(359,544999332760969272),(360,2039894),(362,123315045795672342588309566),(363,127005338452103),(364,1414163272303001642),(365,1414163272303001626),(366,1414163272302936090),(368,1414162721943142426),(369,9335110967620351402099),(372,139104664068210),(373,1040445325121503367),(386,1053925882802675737),(389,842271545871089778),(391,1139535512979595432),(392,6369290704535133238451958136061979),(394,4464634533977927376921),(395,8597209658031483486350),(396,2515266397298923014271456770277404),(400,4243161012903638163485),(408,168796670661240459779924057783216931880988),(409,1139543212648169648),(411,9150566931046450462782),(413,76171218835662161023672476),(415,562985691509047338),(416,12885418039),(417,37783396492984790827851801),(423,9150454358654194155688),(424,7711657867097484165263),(427,134705409581170),(433,14020088509751536082989),(434,9334921798841533825192),(444,276899572657911084732245871725231149004965029429477410),(446,517946396431958042),(447,9150269686871960772624),(448,139104664330354),(449,93695994163116321169399833),(451,120410819158130),(452,1135020366264729662),(454,1035930730445004973),(456,37783174906860530037088278),(457,102816082387059),(459,170161124192880507379636556270046649131042),(461,614088988508747883508341940279),(465,981902380739747955),(466,71032804635591001771557038),(467,23019061328),(469,284753715123569972545816076314),(470,13873086586885323587700),(472,8892123369431062618246),(473,963886882650996851),(474,4868253730072293001979691482628122),(475,981902380672106611),(476,120410684416114),(478,28790456408),(479,932341339932147846),(480,15503671382),(481,986394433817034909),(482,1932092074401251350),(484,4464634531777159290905),(485,12618090910408098897945),(494,14161436786),(495,13429788193594314154028),(496,136354878636147),(499,226506979254320),(500,1139543212648169641),(502,8671005639326553186472),(505,74960042418685043517407292),(507,15052993573043837698114),(508,1121530463204606041),(509,9187532511430510329991),(510,15436898419),(511,1139544860908855483),(517,1139540462795399282),(520,8117553798412569755763),(522,139100771729565),(524,1026937277300465809),(527,916146359718113035518802288690),(529,2454431560583041301546289728946210),(530,8892118864732729049230),(532,995415378242396298),(533,72846267097939447437975686),(535,986399381619105906),(537,8080367507011749265430),(538,64475265903537215234865257122152022050),(539,1085496717980950733),(540,1117024661869035577),(541,3394610782213994266650),(543,623994324019996184869802205299),(545,102816485294234),(549,842269347921617011),(554,76171477031524700146016371),(566,7505115550093174195750185911320626),(568,846779546363838579),(573,8080637785666051260531),(574,869297544567668850),(575,1540279456911474758),(576,1540279456911474710),(577,1666451723256750181),(579,626470506330030860124707995828),(580,71031291772857637833588850),(581,16175112368),(582,279804675381591002585202180125),(596,15052993573043099418649),(598,4464621029224144379921),(600,13577366650333239451665),(602,11806479223652350386231),(603,1121521666105114777),(606,6862873409089941520442),(608,2515318406800869481699317691990078),(609,129207784136843),(611,13651153631026661310546),(613,1558296054712647754),(614,116010557792371),(615,1135009371148263485),(616,1558296054712582170),(617,1558295504352788506),(622,1058470170803470504),(623,71031734548770148404281482),(641,1121528812326477993),(643,9298240006267967611082),(646,1139536064882999453),(649,4243165518152600313878),(650,12987642871350889250903),(652,132502963167313),(653,14020088508102268911676),(655,1558357079889764378),(656,23623073880),(657,23623073872),(658,23623041104),(659,680077632351952946),(665,15705358563),(670,206716307021912),(678,1062978719843835966),(687,927847086824071227),(689,4746653365566915461945481910894726),(699,8412526041763293757582),(702,113811198189639),(703,136353267843129),(705,13282196226605859799080),(707,8043645190834743615543),(711,9335137998015349252265),(713,1117020816129196200),(714,702645112874147868),(720,981897978934132798),(722,136347495137296),(724,1630361895557537869),(733,792356585627693820366958329911),(735,297140974714950986839901093940),(738,8634112156672665083962),(741,4243233078743140909098),(743,66526292607038),(744,70730646913613845308473515),(745,8634112174271025766570),(750,129207046324394),(751,9298240006267967209642),(761,4612208498113751007292),(778,76473450479738995382894798),(780,1058449279075868826),(786,76473450479742294387392700),(789,120410416349248),(794,13892706443),(795,13724918087124272185396),(796,931043344219167655751412285492),(797,129206173704365),(801,4612194975767178231867),(808,1080969475833340048),(818,7708226811039945284971416212938800),(826,1035941726299185214),(829,1085463729074946190),(840,522480784197009458),(841,1103448435333980216),(849,8634058125027579355278),(850,8855432564711244300430),(851,4746653365566915461945483857084550),(853,1116976274834137143),(854,120406792102030),(856,14942159955973048975366),(857,14315123789751604543522),(858,15089887040847405711394),(859,11806974655895244881976),(862,2842939),(863,3547451),(864,37782916774058281973399612),(869,1058466322848465038),(871,3186971),(872,9298244509316563935374),(875,14499591230488700059682),(877,14794739135668052885538),(879,9335137971074227364009),(885,1035924132972314758),(887,1058466323049865370),(893,8892393606303452627088),(895,3547447),(902,8633913992245169840270),(903,932341341543014539),(905,80273610948675),(909,34155991687204314250936368),(911,3547457),(912,3187015),(913,940939013525403965817992208413),(915,1058448728514674830),(916,1040445325188653191),(917,14942313105852063088706),(918,15052993570294320398402),(919,1035926881885814886),(925,1080944184179867760),(927,3449191),(929,1058460275534569647),(931,11437499272096421175334),(932,414381199000584218),(933,3514711),(940,3514715),(941,1085496717980852429),(942,1116972981198831736),(947,130307833077937),(948,2040035),(950,1053922586415644778),(953,896312544523829383),(955,7084252354570109820987),(959,120960977617043),(961,70730204160208885702017159),(962,114363102478511),(966,120960977551507),(967,8633913992795529773222),(987,15385147569556775780426),(989,1139539913509036205),(992,1523886),(993,11585118278274758623261),(996,1026919683100868776),(1001,4612231017210392854588),(1002,3440702),(1003,3473470),(1004,11437526296992653131814),(1016,1135043455740772441),(1063,3416427),(1065,14020088512500852293692),(1067,968379483135492160),(1068,2329668603827925542803029412029136331589442111276283396130),(1074,11585073225236054728730),(1076,76472638732917312979525774),(1082,8633918497494601515146),(1084,114363102445743),(1088,1171591),(1121,1117010367815032890),(1208,8634058125027579388042),(1210,113813011112078),(1211,3383655),(1212,1117019161626460249),(1213,14351864145614343323654),(1215,1117024659184681049),(1219,3449209),(1222,1116978479696125980),(1223,96768768532615),(1224,3088737),(1226,544999332492476472),(1228,76472675203001665288912952),(1230,9298276032309361516649),(1231,544999332492329016),(1232,6174670910),(1233,5906235454),(1235,3383611),(1237,1080990364070625361),(1239,3481959),(1240,4243233078742872473638),(1242,4464634545523806371902),(1246,8486466158589753508040),(1248,8670879544034477555811),(1249,1080983767806247005),(1250,3506238),(1251,279253966913945622),(1254,193521630511121),(1255,113811266068646),(1257,1585386929964130384),(1260,124523824041323385426788400),(1262,68725584363582),(1264,132505044328583),(1267,139104596893867),(1269,1139543212648366288),(1270,914316493377454108),(1272,1139543212648317130),(1274,842269349196808334),(1275,4612231017210393067580),(1282,50033148256285),(1283,3514721),(1284,2892097),(1285,3394561233270834855965),(1286,3449143),(1287,37783211921949166332772408),(1289,8634112159971199967296),(1290,3383643),(1292,3416379),(1294,1062978719843836079),(1295,864771402066083904),(1297,990912328639144083),(1298,626467483757186866425871523994),(1299,981890282352779328),(1301,13355960682153647882282),(1302,113813011087535),(1304,7822338331537795268742),(1306,1573038),(1307,13651108582383788974135),(1308,3383607),(1311,16980418780),(1312,3449175),(1313,3383639),(1314,1035924683063902376),(1318,1139536064883155144),(1321,3416445),(1322,113811198787734),(1324,4464634531228745654297),(1326,113811266068650),(1327,963869287847886934),(1329,8486488679886492393677),(1331,1135006073687965820),(1332,1139516821147631770),(1334,120409073827982),(1337,1171595),(1341,102816082477195),(1346,1085473625686343855),(1350,128108541042822),(1353,70729023428980979902242951),(1355,35738289143856),(1356,562985691710357533),(1357,8486340029205837258813),(1362,113259496685702),(1366,9298140903427403153470),(1368,3481969),(1371,131955691233424),(1374,1040445877024571527),(1376,136905037275306),(1377,3449203),(1379,8634058125027579117706),(1380,3383667),(1381,1116978473857392668),(1382,9335079442422691332250),(1385,1085481323207401670),(1388,117112015798416),(1390,1058466322915647686),(1391,8634062630277010899082),(1396,1085463729074913426),(1398,1116998822876577960),(1400,1139543212648317098),(1401,11745222672),(1402,4612231017210124419128),(1403,579425459774628592790428836040),(1412,8486466158039661658246),(1413,6174736446),(1414,1860050425496748082),(1416,8053899350),(1418,117657945956491),(1420,193521630543889),(1422,8053997654),(1423,16175112400),(1424,4612203982418153652286),(1425,1040445326933483655),(1427,9335151511563212128460),(1430,3481963),(1431,96216797241383),(1433,932356185352691847),(1434,130303873360014),(1435,1058448728581857422),(1436,1139544862318485724),(1438,9335079442422691348680),(1440,103915594293390),(1442,96218677321870),(1444,8634067138824709456076),(1445,11806479192865823457309),(1446,120409141239986),(1449,1085497268139204777),(1450,13356005721448725102666),(1455,66524816007216),(1458,596758433233301074223645048888),(1461,1139539913509298381),(1462,1657386792527913033),(1465,3407934),(1466,68725382823965),(1469,981886983818403975),(1470,563013732344234046),(1482,98416425255046),(1485,9335137998015349399721),(1494,13208413754460270772294),(1500,113809789468734),(1503,594282251329500161835642519694),(1506,788210208669253766),(1507,76171182131347190535807180),(1508,1540278906819895321),(1509,792729753094414482),(1513,990912325082046547),(1514,517249969260297448407461202620828797698114),(1516,121510666248348),(1520,626472924366164552817562976456),(1521,76473745632148873740386504),(1523,68723839295536),(1524,1139543212648267957),(1528,13651113095329869389874),(1529,968388282986913931),(1534,132506990485703),(1537,8412701699742960402574),(1538,1058470171944542378),(1544,11437499272096421175318),(1546,13318999609771288756258),(1549,76169411027718040785748122),(1553,1085473625619234989),(1554,932341891634348167),(1555,188022327369750),(1556,981870490338172944),(1557,76473450479738993235148974),(1560,123616834470152191827386402),(1562,14942425704639981224002),(1563,1441220604597854264),(1566,522480785270915134),(1572,864774697177841687),(1573,11806461178467313852433),(1575,1139544862318485692),(1576,130306826453197),(1578,981868841540862042),(1584,27808651491857247890653213),(1596,1058466322915647630),(1598,19940793260981850140194676532354359330),(1602,8412526042313250930856),(1603,8412584591307564245134),(1604,120409074057386),(1605,1116991675178483832),(1608,1117012564556595289),(1610,35737819283481),(1612,842269349062525062),(1619,864790096045736000),(1620,1035921382918176830),(1621,4464621029224211488785),(1623,9298244509318241452204),(1625,981886983817895994),(1629,1139540462862049435),(1630,9298280541963685331113),(1631,995415378779332754),(1632,1139543212648366256),(1638,1121528814205788361),(1641,136353804386393),(1642,117661569843289),(1643,1053959970750283865),(1648,8634058125027780444298),(1658,68915893012529460567990440),(1661,13208386729564038815782),(1662,8670996655768945770638),(1667,124806650757288),(1673,13872496542763753201720),(1683,1040437628540108969),(1685,71032878391039350506381512),(1688,1139513522210095258),(1691,846779546028318867),(1692,1026919682631098536),(1696,123617129618052973334986786),(1699,1585335795895197713),(1701,70729798237268071574225031),(1703,1058466322915647623),(1707,4612194984015730008106),(1712,3383358),(1714,35738289143864),(1715,68723839295544),(1717,3383355),(1720,12987642871351694966936),(1721,1116971876787626000),(1729,1049465168827113642),(1732,10884029392041627942946),(1733,3539006),(1734,292768064666525721),(1735,35738087718941),(1736,35738289111088),(1738,1135026962529230864),(1739,15052993575241854238749),(1740,1139543212648267893),(1746,517946946456313882),(1747,13872496536164938293303),(1751,1117005961648087095),(1753,9150395803062139101241),(1756,594245071879327059109264850984),(1758,1026919682966642856),(1761,8633945489401927565418),(1762,931005871798895159290219675704),(1763,1139535513248047272),(1764,9335151511563211907253),(1768,136353267515481),(1769,1116994972370542650),(1770,1585403422101930076),(1771,9298140883638609731611),(1772,1135043456009175133),(1774,1135039057962598493),(1775,1035911484024758359),(1776,1135024764043100249),(1779,4464621029226359275576),(1781,9298244509318174482601),(1785,8670987639219748421766),(1787,9298275991629310173273),(1788,1080981568514555993),(1789,1080949682140225564),(1790,1080972771884908625),(1791,963872585039945786),(1792,963856092365529116),(1795,188030850195478),(1797,1135024762164027481),(1800,9150548929847785488473),(1801,1117024663345430617),(1802,1117012562409136157),(1804,579393721486876025016562384936),(1805,1058466873409659027),(1810,203417369329699),(1813,1135012669683376192),(1815,11585253399457786454071),(1822,1080966725309087856),(1825,6862895922688219889713),(1826,954879131560116373),(1830,4612095886679368613917),(1833,106392556324398745244098624),(1836,9150566928847762833470),(1837,1139543212648112304),(1838,11807033183448947212336),(1840,1085463728806281351),(1843,2891838),(1845,132506520657982),(1846,13892706366),(1854,3121214),(1856,1058448728514699406),(1861,12765664863547799822362),(1862,105562847576088),(1863,9298023770806375309376),(1866,1035921382314131518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457737 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe267877711d9 0x232202ace7d0a35 0x271c11e82450786 0xa5c1b983710a22) (w 0xb0c40b80cd04ca 0x1d62a485450cfa 0x24fc5b9852b0f6d 0x242473583cd1286)) (q (w 0x99453386550e5e 0xeec0bd817702fa 0x11d41b980750822 0x153449f407584ca) (w 0x1a445e9883a8127 0x28c44648245060e 0xbd40dd82eb08e2 0xf3c0a885b50b3e))) (q (q (w 0xdb42a1843f127e 0x213c2f08a6706e2 0x5ec0bb817d16e6 0x25e1b984110776) (w 0x126c251829d10b1 0x219c29c89b51a26 0x294c4c3857111ea 0x60c3eb8ab116e6)) (q (w 0x3a050c7d50e7e 0x2c7c4a18b19029e 0x35ac4d0875f0812 0x139c0bd817702fa) (w 0xce2007c8c9147e 0x5ec0be800f0272 0x28fc2a385490d36 0x4cc50481c0801f)))) (q (q (q (w 0x2d614b83f8814b 0xbd42a28d651616 0x152434d8a3f09ce 0x3c1b28ca70a8e) (w 0x30e0bd817d02ee 0x152434d82f507e5 0x3c1b28ca70a8e 0x30c0bd817d02ee)) (q (w 0x268c27b826c801f 0x122c24b89430a42 0xa5c14c820d0cfa 0x35846b28a970ebe) (w 0x219c2a285390a92 0x5f40078a6711ea 0x30e457817b02ee 0x8344d180b51b21))) (q (q (w 0x15242fd848b0812 0x61a05ac5470a8a 0x250c04980cb8b6a 0x232423881bb016a) (w 0x150c06182f505fa 0x3c1328a670a8e 0x5dc0bd86550e5e 0x2c84495409382fa)) (q (w 0x13741dd8909178e 0x3c53383710a86 0x2d60bd817702fa 0x78424b80751255) (w 0x297c0078a671346 0x5dc0be817b0cae 0x1d604988e1115e 0x2d541dd89bd1211))))) (q (q (q (q (w 0x250c05a893f0a56 0x297c3978a6706da 0x5f40078b73109e 0x2c7c204817b02ee) (w 0x195432b80750812 0x984153407584ca 0x129c689885316fa 0x26d44c38a530a3a)) (q (w 0x219c22a87d516e6 0x5dc0078a6711ea 0x103c4a5817d02f6 0x24e2048b1f1286) (w 0x35042cf81df0cc9 0x213c5298ab10d0a 0x28412c8b0b05aa 0x24fc2da8b730fae))) (q (q (w 0x27741dd892b1a56 0x5fc52f8e11137a 0x14e41b6872f0126 0x3c53388f510ce) (w 0x252c0be817b02ee 0x2c7c4a1890900ea 0x25c00a40938812 0x2c2c4ee84e71256)) (q (w 0x6ac32e84551c22 0x2c7c4a189090126 0x5dc0078a670812 0x1d44a5817d02f6) (w 0x173c52f4097915e 0x5dc0be865d0143 0x2d603a894b02f6 0x20ec2578153102d)))) (q (q (q (w 0x1d44a581cb1346 0x5ec04b800f14ce 0x28204bc17d02ee 0x5dc03a894b02fe) (w 0x19b2050c17b02fa 0x22bc6d981e90af2 0x13ec4c384ab0e5a 0x26843ea89a309ee)) (q (w 0x2d439780a108aa 0x299c47a88670a72 0x329c03a894b001e 0x5ec0be8177012e) (w 0x24e04988ae8143 0x2bd205ac0a10cba 0x252c0078a671b66 0x5dc0bd817d1c22))) (q (q (w 0x3c0d58092801f 0x25c65380a1016a 0x1d40bd817702fa 0x127c034400f8032) (w 0x9b44d040758546 0x25e1eb81a48127 0x25b2050c3c51389 0x133c45e40b59c16)) (q (w 0x6433a402f805e 0x3c059801e8187 0x58e1df801482a7 0x5c6054816d8032) (w 0x13a0bbc87900c1 0x3652027c065028e 0x32fa032c1a7028e 0x10241d3417b89aa)))))) (q (q (q (q (q (w 0x38c669801f0902 0x2a421380c900a6 0x1094191813a82fb 0x2ba47308d39009e) (w 0x136c00a8d4b0416 0x54c02c846907b2 0x5ec012807d004e 0x6424880e3162a)) (q (w 0x5f202cc00f0152 0x5f61db815384ca 0x60e02c83cd0152 0xf440c180e102c5) (w 0x166054801900b2 0x3a520b8c0e102e1 0x1dc07081838032 0x5c402d865d02e2))) (q (q (w 0x3914166813a81c3 0x19440278ab702b2 0x30944fa820d011a 0x101400a8d4b006a) (w 0x1f4012817b0032 0x16405480e3004e 0x38458a83d909b6 0xdbc1e3844c806b)) (q (w 0xd41e6817c809f 0xd605480e1009e 0x9400c84250029 0x9605480e300fa) (w 0x1f40128ab70809 0x9605480e3004e 0x53c01283b302a5 0x124401a80a90292)))) (q (q (q (w 0x641e88162804b 0xd601280d90152 0xedc00c81ab1951 0x13c1ec805b00ee) (w 0x9401a80a901b6 0xd41e78162806b 0x2a400c802501b2 0x645168014804b)) (q (w 0x14a012c025006b 0x941bb848f0142 0x9621380c90032 0x13e3ad800f00a1) (w 0x4da028c00f06e9 0x3c5264059801e 0x36007800c80ef 0x2f8a005c00f0015))) (q (q (w 0x3c5f0407d801e 0x36600784b68143 0x300a070c00f0a19 0x3c3e440e3801e) (w 0x54e0078b3c826f 0x28920b1c00f1599 0x3c0594171801e 0x5ee0078c848167)) (q (w 0x33d20bec00f190d 0x3c69c418b801e 0x6c600782bc832b 0x36f20d9c00f0aed) (w 0x3c20c41c3801e 0x21e0078086838f 0x33f20e9c00f04bd 0x3c24341d9801e))))) (q (q (q (q (w 0x7a6007862483bf 0xe920fbc00f0561 0x3c0f141ff801e 0x17e007805e83c7) (w 0xc5a077c00f01dd 0x5fc029400f801e 0x32f407581928407 0x118463e40eb8076)) (q (w 0x17cc02a8d65152e 0xd7c1b084c680ab 0x96e32e802a849b 0xa5c336856f057d) (w 0x8ac0c58a850f6a 0x18a412688891592 0x6ac12d89011bd6 0x195447f418b8b2e))) (q (q (w 0x11fa0c5c18b04b7 0x102447f849f074e 0x2974104808f01d6 0x8ac1af835b0102) (w 0x98632e88f084bf 0x23bc115872904be 0x62e2cb818b0f82 0x23fc478867f0095)) (q (w 0x3b4022404b8caa 0x165c32e804b1202 0x28d40d588ef0316 0xbec41840458316) (w 0x295407d814510ca 0x309c06480cd101a 0x1ea43d386bf0e96 0xd7c1b082450c22)))) (q (q (q (w 0x235c45f81ab0097 0x23bc02287c10316 0xbf4099404584c2 0x83417a805e8317) (w 0x97e151834d0266 0xbd40708d9901e9 0x17f402f8e5b0ade 0xd8451b40f58b9a)) (q (w 0x127c12d426b86be 0x1d2c1af835b08fe 0x9840d5826b0f4e 0x1d3438f825e84b7) (w 0x23fc1af835b08fe 0xd0446b88f10caa 0x96c45f865d0056 0x23fc24f804511f2))) (q (q (w 0xae32e88f10caa 0x1e9c3a5849f08fd 0x23c40158901049a 0xd6c32a865d11fe) (w 0x235a015c1ab06be 0x1804106822b069a 0x149433884090ade 0x290c38f875f0f6a)) (q (w 0xd6c24f847f0e9a 0x23c413288ff06be 0x3dc135404582fe 0x1c9a12dc045049b) (w 0x986040887900c6 0x8341158d9111ad 0x73c50e80d70c02 0x1141fe825b117e))))))) (q (q (q (q (q (q (w 0x8447740d78056 0x861fe8a1d0bee 0x35c010824d117d 0x86444802b008a) (w 0x23fc13085f71581 0x8ac11388d70546 0x8444481cf0116 0x12c478404591de)) (q (w 0x235a025c65704ca 0x8447f82a3029a 0x53402588d68117 0x23bc02288bf0116) (w 0x82403186ca8097 0x20c4726808111e6 0x6ec0e4817b065a 0xcea045c35d148a))) (q (q (w 0x2a1445f808b0292 0x235c0e9822b1202 0x203415482a111fe 0x8414b802b0096) (w 0x1d0a010c8ef008a 0x864778021082e 0xa1c022c6571c0d 0x23fc3ea873f0ab2)) (q (w 0x23dc1b0835b0546 0x84444404b8056 0x13fc01840218032 0x23c4480880d1062) (w 0x1c00d814d0292 0x12c1a6403186be 0x8346c5871f1482 0x1cfc2a9856f0bfa)))) (q (q (q (w 0x166c2d9835b0faa 0xd8400c87d7165a 0xac47b802111f2 0x8ac46b404b86ba) (w 0x15bc2d985fd0096 0x1cfc59685530b36 0xd6c00c87d50fae 0x8447c836106ba)) (q (w 0x86444802b11ee 0x99447b8bad11fd 0xae1b0835b0356 0x23ec015873f0fa9) (w 0x112015c0190042 0x156430888ff0512 0x290439f8ac3175a 0xd7c1b0835b0faa))) (q (q (w 0xac00c802111f6 0x174126402b91ee 0x22240188340808b 0x2714018c05d117e) (w 0x134c09288f28097 0x8cc17580fb0e26 0x1761af835d039e 0x1c3c09580e90015)) (q (w 0xbac5aa87131202 0x7e43eb81bb165a 0xd841ae805d11f2 0xac018802111f6) (w 0x2e444804b0eb2 0x2c11e80f70c21 0x2e018835f06c2 0x2e0058045117d))))) (q (q (q (q (w 0x3ec08d84d311e5 0xd7470380c914aa 0x1d643a5888906be 0x2c015865d0096) (w 0x2e01581ab11de 0x2292010c5010141 0x284c0fc400b8016 0x101a015c597006e)) (q (w 0x6ca018c3cd10d2 0x73c74089f50886 0x1160b983ec806f 0xc64277800b0125) (w 0x233a025c211042e 0x239c45a89650316 0x1ec03f405d92ce 0x1fe00d815703ee))) (q (q (w 0x2472045c61517d1 0x127c29240939bbe 0x642e789128143 0x3a600c89c481af) (w 0x27da07bc0191b15 0x77a092c4ff060e 0x6435b408b8116 0x62e00c82c682f7)) (q (w 0x6447382571ac9 0x77e00c8bb88393 0x77c119c14b0591 0x139c05581c0849b) (w 0x24841dc811b09c2 0x96e132817f12ca 0x140048b951771 0x243c130c0190236)))) (q (q (q (w 0x9be08d8a5484d7 0x6408d826b058d 0x2a452a890e84ef 0x14ac0fc83bb09ca) (w 0x256c43a865512a6 0x6ec12d800904ee 0x6408d826b05e6 0xbcc0e2802284ef)) (q (w 0x9ae135825b0236 0x11fc28387691c25 0x944200837702e2 0x2bc273808110ea) (w 0x138c07184270882 0x248408d800909ca 0x21d20b8ca070e96 0x5c41e6826b04c2))) (q (q (w 0x9ba0b8c11b0012 0x2a600c80150152 0x32406981810269 0x1bbc0048a550102) (w 0x914030811b0152 0x22d400c825b119e 0x1f344298964826b 0x172c4a981710caa)) (q (w 0x139c377825b12b6 0x2a427283bb1446 0x259c17981bb05ea 0x46c13082ef14d2) (w 0x9840898019026a 0x359447340a9826a 0x10e2089c0190152 0xbbc17a811304ee)))))) (q (q (q (q (q (w 0x98405481350236 0x3632054c019002a 0x2a448741138032 0x270c12685228153) (w 0x399c0a280d50152 0x2a44e141358032 0x3920b8c1350216 0x36940bf424d8862)) (q (w 0x95c49088b5119e 0x98600c8b0a84b7 0x38f407d814d04b5 0x96e09a810b000a) (w 0x259413284310769 0x24c44738257014a 0x2a40028e3d01f6 0x5c4085825b116a))) (q (q (w 0x4d60a68019026a 0x63a0b8c9c30a41 0x4d405489211bf2 0x95e00c8e6c831f) (w 0x3ec37581bb06f9 0x18452a80810cba 0x96e0bf8005116a 0x42c1dd82af1081)) (q (w 0x5452a80811612 0x96c4e28759000a 0x9ae00c80a91262 0x6aa085c10b1771) (w 0x42c12d826b031e 0x8344e7410b8032 0xa4c0c0834d002a 0x5600c881d0542)))) (q (q (q (w 0x1bfc00a814911cd 0x22d46b087151b16 0x6409a810b0192 0x546fc8170802b) (w 0x37c6b0875f026a 0x243c00c80a90216 0x5416588ce802b 0x10544e1410b8032)) (q (w 0xc2c4ee8b0b12ce 0x24846fc803f0066 0x24c400480050216 0x5446781350152) (w 0x641a640058032 0xfe00c834a802b 0xa4a054c019051d 0x641a4410b8032))) (q (q (w 0x5c600c89d8826b 0xa520c7c0190519 0x6454c425b8032 0x9be00c8b4a84d7) (w 0x277213bc01915e9 0x644cf42878032 0xa3600c87d48513 0x1f5a147c01916e5)) (q (w 0x645b242938032 0xa9e00586b0852b 0x1cb2158c00b0e55 0x2c4bd42b98016) (w 0xafe00585be857b 0x252161c019141d 0x644d140958016 0xb1e0058422858b))))) (q (q (q (q (w 0x30f2165c0191361 0x2c61a42cd8032 0xb7e00c84bc85ab 0x2a5a172c0190fa5) (w 0x642e542eb8032 0xc060058d9685ff 0x412189c00b17a9 0x6426041058016)) (q (w 0x646f343178016 0x91e00c82468637 0x1c6a18fc01916e9 0x6403443238032) (w 0xcae005848c80d3 0x2ab2196c0191331 0x6472c43398032 0xd0600c8e5c867b))) (q (q (w 0x26a1a3c0190e91 0x2c254409b8032 0xd2e00c8d908693 0xfda1a6c0191895) (w 0x640fc43538016 0x72e00c81ca83f3 0x15a1acc0190865 0x641c440578032)) (q (w 0xd7600c869086b7 0x35921afc0190b41 0x2c13643618032 0x1ae00c806a84db) (w 0x10d21b2c0190791 0x6432143678032 0xdbe00c85ba86db 0x40208ac0190229)))) (q (q (q (w 0x2c12141018032 0x2e00581ac8487 0xa120d6c0190a4d 0x640a842858032) (w 0xcde00c833682a3 0x1d2052c0190149 0x6409940758032 0x96600c82588267)) (q (w 0xca065c0190195 0x6413c40338032 0x78600c81e084f3 0x61a140c0190501) (w 0x640fd41878032 0x77600c81dc83f7 0x97a02ac01900a9 0x6407a425f8032))) (q (q (w 0x12e00c804a81eb 0x18200cc01900b9 0x1c030405d843a 0xdc664c8060843b) (w 0x1820dac1b500c1 0x2a4c3c743738e4e 0x94e3dd825286eb 0x421c2c4df006d)) (q (w 0xf3c0714007800e 0x64a008c11f0c6a 0x3694451438982e6 0x86c6b9438b917a) (w 0x3dc38f82eb026a 0xb0e27f82c28743 0x239446684b512bd 0xcea1d2c9611166)))))))) (q (q (q (q (q (q (q (w 0x386c6f941a98352 0x1e3400881690022 0xe9e5a080608677 0xa4a1d7c0d300c1) (w 0x1821d9ccfb135e 0x2cdc03041cf839e 0xede17a8360876b 0x26f21dfc1cd00c1)) (q (w 0x82c03043c395a6 0xb6402382da8417 0x353c1e6833a878b 0xf262768512878f) (w 0xb7616e86bd1d15 0x34e0ed838901a5 0xe263ec8b2f05c1 0x234c6e983151011))) (q (q (w 0x13b45f488d4862b 0x139c19643cf89ce 0xf4627682e4865b 0x1fec1bf84af048d) (w 0xf56314836486ff 0x2352037c06f00c1 0x21021eac8d307aa 0x96a08ac847022a)) (q (w 0xb540b543d78302 0x816102806085ab 0x25b21f5c02f1b49 0x1c7c07b439b8736) (w 0xfc607d837c87db 0x1821f9c6b50571 0x112c03043f79d02 0x104631482ce87f3)))) (q (q (q (w 0xc160a683051035 0xb1220ac0111219 0xb1202bc0570afa 0x8a44ad87f50826) (w 0xc1402b42298456 0x22cc0a6881b019a 0x7c413e8a8480af 0x24320f7c1db03de)) (q (w 0x15e32b891f00ae 0x7c61628519048d 0x8a418d827d92b6 0x206c4af82a912a2) (w 0xc1402b88b3029a 0x304446644178cba 0x1d344b083ff0dfe 0x29645e483430c4e))) (q (q (w 0x53440d80cd0552 0x1ec38643439166 0x1dfc3b6818d0242 0x10541a1842709c2) (w 0x257c0d58417123e 0x1ac3af407b80ae 0x1ec2738521059e 0x257c15483050356)) (q (w 0x105c48f80cd00ae 0x1ee459814d1036 0x2544114825904f9 0xc1420b891f00f6) (w 0x206c02b895f0552 0x7c202bc8b3029a 0x22cc1438dc30552 0x256c497814d1036))))) (q (q (q (q (w 0x1fd4209895b0456 0xb14277883f02aa 0xc1402b892f04c2 0x1ee37f80a880af) (w 0x18202bc05700c1 0x1240fc40a9844e 0x27d40304047808e 0x5560e280608093)) (q (w 0x982089c2fd0225 0x1864030418d865a 0x8a62048294838b 0x18201bc03700c1) (w 0x140c0304207840e 0x23141e488d484b3 0x304390800a84fb 0xb143a580710732))) (q (q (w 0x2412005c0e904c2 0x1c645380cd0066 0x182060c67b00c1 0x99c0304295948a) (w 0xc1615386e484cf 0xfa0cfc345033d 0x73405e412d825a 0x8841c641cd8eba)) (q (w 0xcb620782c48443 0x1c545f3819f186d 0xd0e1478a19043e 0x1521a2c49f062d) (w 0xcd4627405585fa 0x36240ee42e985d2 0xe6629e8948871b 0x244c45384b51229)))) (q (q (q (w 0x23521e4c8d91182 0x9de469823904ee 0x5c610d841302e1 0x1a21ffc65d1185) (w 0xffc034c8d30472 0x119c0b143ff919e 0x17c72d805103c6 0x13fc17241638426)) (q (w 0x78e46a882d005e 0xbec34f85091065 0xe32172c5cd05ea 0x103e17c82f7042e) (w 0x10560438077078d 0x4ca20bcb2300c1 0x6f416c440f881e 0x1a341f282be8833))) (q (q (w 0x1f1417e8041017e 0xd8c35a40bf843e 0xa8c1cd42bf857e 0xfb412f43638872) (w 0xbec63043e591a6 0x18b402543ed89de 0x2d7c0998dc5094e 0x12e450823900d2)) (q (w 0xe2651c89a70711 0x234c467804b1189 0x1ed438a88c710a2 0xa8c207404b843e) (w 0x21ac458824516be 0x87c38a89531272 0xc4a207c28d141a 0x78414384a70956)))))) (q (q (q (q (q (w 0x78610f87c509da 0xc4e0de85bd0b39 0xb4c2ce83df03f1 0x1ad43c887b101fe) (w 0xa3456182f705f2 0x6840cc83b283f3 0x14ac1b0834b03f2 0x98433382728343)) (q (w 0x8240304273917a 0xb4e05984048413 0xc8e209821b0645 0xf7e35a87b10c71) (w 0x17344f583a90449 0xea620483c6844b 0x704050842189ce 0x150429f868a8847))) (q (q (w 0x3841c08b38885b 0x89c1f48e5b0166 0xf0a070c2e91916 0x173420a808717fa) (w 0x2702113c3cd02fe 0x100c1bb8bad00e6 0x85c00a40738802 0x7b402f42e9853e)) (q (w 0x7566158af103aa 0x7b649e834312c1 0x109c5938c510d31 0xf0e30686110c4e) (w 0x5844378d5710fd 0x13d4072415d82ba 0x101c3b986ea81cb 0xfa61dd82fe82c3)))) (q (q (q (w 0x54a196c4ab0659 0x1cc0e3841d070e 0xf34211875f12ee 0x195c6e940738022) (w 0x281c0e083c082a7 0x18a40f041c781d2 0x2d44e6896683c3 0x2ff456e43878ffa)) (q (w 0x21e04384150b9a 0x7d60fa82330081 0xfc20afc15f00c1 0xf4c23d42338376) (w 0x492004c009023e 0xcb400b411f893e 0x14ac2b884eb09d2 0x241c482890f1226))) (q (q (w 0x5e146873f1216 0x9e2092c22300c1 0x54c6ff42239ba6 0x7fc040803082a7) (w 0x1e12018c3fd07c2 0x7fc13cc081177e 0xf3432b876905c6 0x20246e983d4865b)) (q (w 0x16411985dc8783 0xc7c1c34233879a 0xe1e0748a0719a6 0x16ac5e383f50f09) (w 0x9e21e9c3cd03fe 0xb8c13cc061079a 0xb8e19680310cba 0x20459186a50675))))) (q (q (q (q (w 0xf4c1fe8061079a 0x9c2171c14f05c6 0x40c157837d0776 0x1d64669898d1922) (w 0xa02081c22301d2 0x9c632b80010942 0x3a4503813d0206 0x40e0a4814f029a)) (q (w 0x24d440982a90705 0x1fc43e1833c8503 0xcb632e89788553 0x12846f0824d1025) (w 0x252126c1a71c02 0x40a04ac837104a 0x13fc141410385c6 0x1f9c6e989cc8507))) (q (q (w 0x279c0ed42e3919e 0x2040be8a5c8677 0x189c6e4833b00c2 0xa34561852b0c1a) (w 0xb120bec2450022 0xcf6196833b9356 0xb8c02b865d02fa 0x53c08180e9140e)) (q (w 0x2af45e24383829a 0x26ac030811b027e 0x1834213852b09c2 0x139c593862706ba) (w 0x334c16282610812 0xb8c1228383013a 0x281c0a7814d00ae 0x40c1468ac301d2)))) (q (q (q (w 0x54c4e642e38022 0x3a450388cf0fce 0x5f4049833a82a7 0xb8c0a986570caa) (w 0x40c0a7814d00ae 0x10241dd821482a7 0x32444c68a05055e 0x5f607487590446)) (q (w 0x233c6598b190fcd 0x4f4138817c8447 0x5340748a0702a6 0xa0a0a9c149029e) (w 0x12b43fe42718b6a 0xcf4138896d1046 0xe1c122865d08da 0x87c3e281150782))) (q (q (w 0x72a08ac28d1586 0x23543f3882d0826 0x9c43fe4283919e 0x37e418f42e38826) (w 0x6bc6fd82e312ce 0x1f1408a82830cae 0x40c02b821f02a6 0x40e0a4814f029a)) (q (w 0x4561648dd10589 0xb1408a865719a9 0x40c0a6814f0592 0x45632b8e008207) (w 0xb1413084210279 0x53c0a4817f19a6 0x40c0748a07029a 0x21142ca8caa827b))))))) (q (q (q (q (q (q (w 0x54e3ef87ff107a 0x4f608182650279 0xb14171c17f19a5 0x4f40a782c9029a) (w 0x4f608182650206 0xcee16281cb0fe1 0x1fec3ee857106fd 0x54c19d89ab0826)) (q (w 0x259c4bf831e82a7 0x1fea0a9c1531082 0x27341cc89ab062e 0x281c3da82e3058a) (w 0x53c0a680e9043e 0x298a18bc1030cfe 0x139c4e18b2702fe 0x98448786270812))) (q (q (w 0x25fc4b28365058a 0x4f40818317103a 0x5240a98149029a 0x6aa09ec14d029e) (w 0x40c132813d0206 0x3c02783508207 0xcbc1998e5b1982 0x13e0ea80ef0456)) (q (w 0x3a053c0a71011 0x1bec66080610102 0x313c1248355065e 0x13c1fe827b1672) (w 0x40c076803b0b9a 0x8cc154400f829e 0x9143f8898d09fe 0x69a077c0f70d7e)))) (q (q (q (w 0x148416284e70752 0x334a09ec0e9140e 0x3752077c13d01de 0x3bc0a9c35b1bee) (w 0x3be1e080e9140e 0x5fc669813d06b5 0x3c0a4814d01de 0x13fc314831483ab)) (q (w 0x8ce46a882d11a6 0x3014041811b02c9 0x166008805903fe 0x7fa041c6571bfd) (w 0x93420483cd0f0a 0x91432b8001035e 0x5240a6813d0106 0x20e1fe81d5001e))) (q (q (w 0x75209ec0810849 0xf2c49b41af8cae 0x33541ad42499046 0x53404181af049b) (w 0x754132800f0292 0x1a7c5ec81e8801f 0x13c6e3855b010e 0x20e07685cd1736)) (q (w 0xe3c2b28bc503fd 0x69408d813f0d96 0x4fe1e68011005a 0xef437e83210501) (w 0x19740008cd3012a 0x152c0a685970466 0x20c09f81a70356 0x40c0a78149001e))))) (q (q (q (q (w 0x2c32041c00f0caa 0x375418a875f048a 0x2fa462784e70c4e 0x13c6838dc70a52) (w 0x534076803b1736 0x40c00781ab029e 0x534077404f8106 0x3c0d5804f0292)) (q (w 0x2972007c00f0caa 0x76c030804f8456 0x23a041c0ed0022 0x1024030822b0102) (w 0x20c0be8525012b 0x5240a680e9140e 0x20e00781030076 0x6440d486d10b25))) (q (q (w 0x206030822b0102 0x13c075800303dd 0x5240a6822b027a 0x534081808100c2) (w 0xe00780830292 0xecc27e829d058d 0x263422e81bd0122 0xb146d282d912f2)) (q (w 0x16cc20482f5037e 0x1b7c5a98601150a 0x6040c98a8d0e8e 0x15c115878f06ea) (w 0x1afc37f80ed0292 0x3754147884f01ee 0x230412280e9140e 0x3c0a681030076)))) (q (q (q (w 0x203a027c0610006 0x45c5a440579792 0x5fc0008057084e 0xb8c162835f0812) (w 0x281c6ea84e7009e 0x3c00180e90e96 0x40c01d8149029a 0xb641838914809f)) (q (w 0x20612280f70d7e 0x18411581a91489 0x20408a40918376 0x5fc126408186b6) (w 0x23040a980910102 0x52402780e9140e 0x3c0818003029a 0x13e1968cd28007))) (q (q (w 0x152c02780950589 0x20632e8cd2809f 0x197421380570001 0x2041af82131692) (w 0x281c0418dd509ce 0xec00780e90e96 0xc0d58149029a 0x13c00140018206)) (q (w 0xc32a814d0206 0x3a45038152801f 0xc000800f0caa 0x26a000c149029a) (w 0x9141e1400381ba 0xee0c48060801f 0x182027c20100c1 0x1c34030405783fa)))))) (q (q (q (q (q (w 0x20e59a80608103 0x182048cb4500c1 0x25c4030409597e6 0x3ae5e5806081bb) (w 0x182077c0f300c1 0x2ccc03040f3931e 0x45621580608207 0x18208bc37500c1)) (q (w 0x29ec030413d9a6e 0x5266c18060827f 0x1820a7c1b300c1 0x2974030415384a6) (w 0x62650e806082fb 0x1820c8c2c100c1 0x50403041a58576 0x6a61c280608283))) (q (q (w 0x18205bc0b700c1 0x122403041af8ba6 0x55e0ab80608367 0x1820dfc1f700c1) (w 0x2f403041d5984a 0x76e11f8060817b 0x18203cc07900c1 0x23c03041e983d6)) (q (w 0x7ae1108060811f 0x1820f7c2d700c1 0xe4c0304007800e 0x6e00d806083ef) (w 0x1820fec78f00c1 0x1fc0304045808a 0x7fe693806080ff 0x182069c0d300c1)))) (q (q (q (w 0x2bcc03041cd839a 0x84e2c780608403 0x1820b0c16100c1 0x8b403040e181c2) (w 0x1861c480608443 0x14a000c0010515 0x8340be422b8cba 0x16b42d985ed045b)) (q (w 0x32414842338ae2 0x3ec09781df028a 0x1e5411981bb06fa 0x238c47382451ad6) (w 0x8ce1fe8001117a 0x822025c0010095 0x8343ec818104ae 0x91407b8b5f0dfe))) (q (q (w 0x37f44bf8524847f 0x8240148145028e 0x1c543af8015041a 0x8cc11f804a802b) (w 0x822025c0310cfe 0x1d1c1a58181041a 0x1aaa119c0f70dfe 0x8fe12b8233028a)) (q (w 0x24d44b2832b108a 0x234c475887b1292 0xc600080310096 0x1faa025c00111b1) (w 0x1bc0b280050436 0x83411982051102 0x6041518b5f02be 0x91407b86ff0fb2))))) (q (q (q (q (w 0x244c018804b1182 0x139c65d40318062 0x1d6415784d1105e 0x77c07d82e10e16) (w 0x22f442b88dd048a 0x93604385cd0002 0x374c0e183cf0a41 0x281c07a81450152)) (q (w 0x21c462825f0e3a 0x94e07d81de81eb 0x32cc0ac84d101b6 0x88400088c501ea) (w 0x1c5450a80870b9a 0x2bc40dd824d04be 0xf840af89f10776 0x94a06dc03107fa))) (q (q (w 0x91460880610192 0x97c38a8a3901b6 0xf8412682570546 0x27c41dd8af10376) (w 0x18601883fd02be 0x77c1f682b51089 0x18446981a3126a 0x57c2e68087049a)) (q (w 0x2bc40dd89f10776 0x18601883fd07c2 0x3ec0b180570285 0x22f442b808786fa) (w 0x2bc40dd815f0002 0x36e1fe808b07c2 0x3d6018806107ca 0x1c544d382e505b1)))) (q (q (q (w 0x22c57881bb04be 0xc403080db07fa 0x21a06dc0f5048a 0x22c07a80db0346) (w 0x57c0dd83e100c2 0xc61fe803115e2 0x5c46e9814b0fcd 0x232c10f831b00c3)) (q (w 0x8e445e88d3119e 0x1cc02940878002 0x2644290407382fe 0x52c6598dd3014e) (w 0xc8c3f38073028e 0x411c88bd0062 0x233c46588d30ae2 0x29e0bf88da80e7))) (q (q (w 0x447188df068a 0x19fc00088eb11ce 0x1d410140db8062 0x72400a816c81eb) (w 0x410f80f5000a 0xc40acc2570546 0xf7a0b1c15f01b6 0x1ed410b821105ee)) (q (w 0xa8c10f8b5f06c2 0x86410d85a482e3 0x68e10f87150696 0xbec10bc14b0741) (w 0x68c3558145108a 0x58c4b280db00e6 0x1cc07a804a80e7 0x540e440db8062))))))))) (q (q (q (q (q (q (q (q (w 0x1cec4408001043e 0x12c15180db000a 0x244a00ac15f00e6 0x5da00ac01500e6) (w 0x4bc0214073844a 0x2843b080c7105e 0x445e88dd0fd2 0x139c05240438b2e)) (q (w 0xbd459c850b0086 0x2cc20d82350702 0x89c11080730812 0x540bf80530b9a) (w 0x8a405040438062 0x29638e8a07093e 0x10c02582a304be 0x540bf80530b9a))) (q (q (w 0x6ec11640438062 0x10240e88e151416 0x3840398935108a 0x447588d3044e) (w 0x3b401880431226 0x3a343f44015802a 0x237419c8d47095e 0x1d7c018c8ed0c56)) (q (w 0x10e00088e7043e 0x95c151823302b1 0x54043815f0086 0x2452025c04b0087) (w 0xa8c043836105fa 0x10e00a80430096 0x25b417e821712c9 0x87c17e871506de)))) (q (q (q (w 0x10c46988eb12da 0x29a021c0150002 0x237419c81e1093e 0x23b446f85970c56) (w 0x400a80430bc2 0x1ce0a2822e8097 0x12e000804b11b1 0xd42c985a70bf9)) (q (w 0x4344f080290076 0x60408580c903be 0x1bfc017817d0412 0x2d7c07b8361041a) (w 0xa8c02180150002 0x76201dc2570096 0x2452021c2570222 0xa8c6b380150076))) (q (q (w 0xee025803b1182 0x2c72025cd6712d9 0x25b44a485970686 0xec475801511a6) (w 0x5146ec40a78002 0x25242cb8343017e 0x2ce24c849d12da 0xc7c05fc1451089)) (q (w 0x1aac14c80b3018f 0x25b446980a70096 0x401d88eb002a 0xee2a88130802b) (w 0x2f24025c1451015 0x23740018431025e 0x445e88d90c56 0x29e074874b051e))))) (q (q (q (q (w 0x42c066814b1011 0x86c10487e70302 0x3dc37f834b041a 0x52c13c82228167) (w 0x2cc1508809028a 0x14c053821f0ebe 0x2dac12b82650cae 0xfca06dc0150ed2)) (q (w 0xbac1f3882505f2 0x126424e819f1b1e 0x52c13c80b90906 0x3dc35f875f028a) (w 0x1da45b5828d1586 0xa6410f871505d2 0x29c12b80db0466 0x54132865700a6))) (q (q (w 0x34401940b98b2e 0x161c1a98003020a 0xbe402186b502d6 0x363c17583e70ffe) (w 0x2e440a8801033e 0x36c11982a10532 0x1c54147800105d2 0x29c07b86bf043e)) (q (w 0x54132865700a6 0x2102001c2570b2e 0x67c40e8d8f028a 0x250446782330542) (w 0x29c07b86bf0006 0x54132865700a6 0x802001c2570b2e 0xce1a582330436)))) (q (q (q (w 0x241c2af819f05d5 0x165c0a280f70d7e 0xa8440782650066 0x230448782650066) (w 0x29c00180150002 0x5432b805304ca 0x150429d860c8007 0x86c03787e68067)) (q (w 0x20b2021c34b0166 0x22f4137834b1c86 0x29e10f87150002 0x20240a2814b0505) (w 0x22f446780a70542 0x29e001800111aa 0x351c41781470fd1 0x239c47688dd0e46))) (q (q (w 0xbac0a2802e8167 0xd0c0cf82a11046 0x95c1e980b30466 0xff400185970002) (w 0x1afc10f87c50ebe 0xcc074875901ee 0x29c122828d1586 0x23641a189148167)) (q (w 0x2b0c01980b30173 0xc2cb8001051a 0x77a001c0a7048a 0x1c5406489a71c5e) (w 0x29e17e8c370722 0xe00a800304c9 0x1012059cb6b03a5 0x102456085ff00ae)))))) (q (q (q (q (q (w 0x1f1434785230b66 0x7438589a7140e 0x760dd81b105b2 0x16b41dd85b30d81) (w 0x8c402240db8b62 0x16ac2fb8102808b 0xf3402c8c79022a 0x102421d405984ae)) (q (w 0xe5408a81770776 0x5b2070c0fb16f6 0x3840ef819101aa 0x33413e40e1828a) (w 0x3d602988091bfe 0x33344ba85a701b5 0x3d40a280e1005e 0x2354462843109da))) (q (q (w 0x1640af82570002 0x14c00183fd0166 0x1ea070c0150cae 0x208c3a682a1019a) (w 0x375c1d5407b8492 0x1ec0a2802f108e 0x447689370862 0x333400e407b848a)) (q (w 0x4540c1809f0b4e 0x69c0ef8b7b024e 0x161c0a280d918aa 0x446e82fd014e) (w 0x114016815f04ae 0x14c070807b048a 0xff405980590cae 0x144a00ec0150006)))) (q (q (q (w 0x5144058c490942 0xf6c036402d905e 0x148c0198e2506ce 0x2b0c38a87c50996) (w 0x269c0838759140e 0xb6416e870b0e0e 0xb417e80db0376 0x10c4072859709da)) (q (w 0x384122807b003a 0x164000865700a6 0xc00a83fd0166 0x313a00ec01504ca) (w 0x2a40e182f50c8e 0x1f40dd8e5b05b2 0xb621b85cd15e2 0x2e2022c01d1181))) (q (q (w 0x9141468ac30066 0x3dc35f802d00b3 0x11412283fd0b2e 0x7400180150002) (w 0x22c02c8044805b 0x742cb8001005a 0x54132800307fa 0x2f9c64a88228007)) (q (w 0x41ff88bc802b 0x5b408d81d8803b 0x441e6841704ae 0x237424f800a805b) (w 0x363c565400b91d6 0x2c11f8233033e 0xa3435f8ac30906 0xc2a5859701ee))))) (q (q (q (q (w 0xb412b80530002 0xc32e8003003a 0xb6025882e803b 0x35a022c65d0005) (w 0x12e00e82c9003a 0x12c0378daf0465 0x400e88c111b2 0xe3200ec04500a6)) (q (w 0xbe417b819902b6 0x1bfc1b0834b0e8e 0xa34561803301ee 0x21ec0964045848a) (w 0xa8c14f8299033e 0x2b0c0198343008a 0x3dc14687150d7e 0x14a025c2451ad6))) (q (q (w 0x173412f865d014a 0x23141e388c080b3 0x265427384ed0812 0x234c0a28dd3062a) (w 0x20b2036c0010472 0x18a4036802f0586 0x22f411c805911aa 0x74000800311a6)) (q (w 0x139c3498c4e80b3 0x329c0298be9066a 0x1b607682130cba 0x1bfc60881451891) (w 0x18a424f866f0f7e 0x1b432e88ed00a6 0x772036c8eb00e6 0xbd40ce83c5060a)))) (q (q (q (w 0x34406787470ce2 0x1bfc35f8987189e 0x1d7c3b1862700d6 0x139c29082cf0ed6) (w 0x329c0298be9093e 0x152c07682130cba 0x14a035c855048a 0x19744768e2b0822)) (q (w 0x354058406b80d6 0x242d78a1f09aa 0x3ec09781bb0322 0x95413a82db05b2) (w 0x502004c00105ea 0x2bc44f58bfd00ae 0x14a42b7807713e2 0x2fc4306866b11ba))) (q (q (w 0x24627805f0c4e 0x1d8c35f8ac9130e 0x139c290876b0ebe 0x329c0298be9093e) (w 0x3b42e682130cba 0x2612280030002 0x1974476811f00a5 0x20bc035822f0012)) (q (w 0x400188eb00da 0x1640258059003a 0x26001854b0b2e 0x2600481ab0005) (w 0xe00486550005 0x82004c11b03bd 0x2db416a401d86d6 0xb1423b82cc8043))))))) (q (q (q (q (q (q (w 0x101433e84090c4e 0x15bc1bb88090972 0xb2c14b82a100a2 0x604021801d19f6) (w 0x195c1d78053013a 0xa3439f801104ae 0x22f446685c51196 0xc04388cf0002)) (q (w 0xd2c0808330803b 0x154c2f285e305d6 0x1a8c0c383770b72 0x7446281af0376) (w 0x1cfc33f88c104ae 0x232c4638851051a 0x233c17488cd0b8a 0x22f4001821f0e2a))) (q (q (w 0x584460401d8002 0x1f9c0dd83bb00de 0x235425880cb16aa 0x233445e88cf003a) (w 0x1e5400088cb0b8a 0xc147884f043e 0x27b429583c2803b 0xd454d82fb09b2)) (q (w 0x3ec08880291b4a 0x32400481df02da 0x441d7818104b6 0x1bfc00084c50c56) (w 0xc1468ac301ee 0x1a9a004c257048a 0x3ec0ef80270926 0x6bc0dd86a306fa)))) (q (q (q (w 0x2600182570012 0x3e1468ac3001d 0x7d2014c40f12ad 0xa4295800f09ce) (w 0x7400488d9121a 0x3042014c0010006 0x14c07f847904c6 0xe7c15886570f5e)) (q (w 0x139c02082610b52 0x1844306800f08b6 0xa3c42780f70dfe 0xa3456182450066) (w 0x242a007c6610cfe 0xa4486800f0a56 0x3e00e80090006 0x243c00b80751225))) (q (q (w 0x20fa00bc90d03ea 0x195c20f4029828a 0x5c122828d1586 0x4004800f11b2) (w 0xfaa004c01d0006 0x3e00080fb0222 0x77c1d780c907ad 0x5e00182570022)) (q (w 0x16d41b686310041 0x14ac30689150626 0xcc147884f0f2a 0xba41468ac3048a) (w 0x574485821f0e2a 0x5c46c890f03da 0x91400780f70dfe 0x7400180090002))))) (q (q (q (q (w 0x4ec32880c4801f 0x1341048ab70d4a 0x60406f809500b6 0x9c12d86a701a6) (w 0x77c0a281470192 0xb6407d82f5005e 0x6bc0dd86a306fa 0x1afc37f800104ae)) (q (w 0x74122800301ee 0xdb200bc00f0012 0x1e5448a84b100ca 0x5c46c81ed043e) (w 0xc0048001001e 0x2600b890f003a 0x1c5409983111b49 0xc07b86bf043e))) (q (q (w 0x2c029400f848a 0x237c2a5862b0cba 0x1954000800911b2 0x10c115400b8012) (w 0x2c00480010472 0x19540044017919e 0xbec05f4017802e 0x114151800f0d56)) (q (w 0x5c32a801d8a96 0x1a2004c00b0012 0x445e88d300c2 0x24132400b843e) (w 0x2e467800b002f 0x80a010c45f0c6d 0x237c47188eb068a 0x80a01ac67f0002)))) (q (q (q (w 0x86c1a040438012 0x12e09481450b4a 0xbec1d0814b06dd 0x1c5403a804b108a) (w 0x10c000800b043e 0x5fa01ac009006a 0x118416340438012 0x369c144804b87c6)) (q (w 0x14c70981c10142 0x4cc0f382f70086 0x239c4b2843916be 0x2c01a887312a6) (w 0x87c3da875f0e2a 0xd600481ab0002 0xd2026c0090355 0xc44754017802e))) (q (q (w 0x25344ce81708063 0x241b1839b186e 0x87c38a801902ba 0xd6000800b0006) (w 0x6401a80310791 0x5c10f87150ebe 0x394a00cc04d0002 0x431588dd028e)) (q (w 0x1f14138882f11b2 0x239c005821f0ebe 0x5c476800311ca 0xdec2ab40318002) (w 0x38642f28951030a 0x15427b824b0486 0x5741b68211072e 0xa3439f80f70d7e)))))) (q (q (q (q (q (w 0x1f1417e842d17ce 0x1c5461b829f0532 0x86c01f4035843e 0x5140a5802f0ffa) (w 0x1164136403f8002 0x9841558bc904d2 0xfc00a88231bc2 0xc4005804300a6)) (q (w 0x1d2c10f875f0e2a 0x259c4a6887f01d2 0x9fc0734015802e 0xf142f2877112a2) (w 0xd41cb8c3100aa 0x1cfc07b86bf02ba 0xbf42168be7051a 0x1c5461b82990f8a))) (q (q (w 0x117c6dc4035843e 0x1a34107839f081a 0x37743fb831f0396 0x1f140a2814b1082) (w 0xa7c14c8be705fa 0x207410f8715186e 0xc400a80350226 0x2c00b80190cc2)) (q (w 0xafa004c0030012 0x2e1a9849d0932 0xb62004c04d0011 0x77a00ac1bd0606) (w 0x236400bc2570102 0x304400cc1810192 0x1bfc45e80318e8e 0xd6000800301ee)))) (q (q (q (w 0x18ac51381c704e5 0x23ac01a88d90002 0x1d1a01ac0010006 0x51411782910032) (w 0xc07b86ff006a 0x6600088bd048a 0x289c01ac62b11b1 0xec085403f828a)) (q (w 0x8bc4058c49048e 0x1bfc3a58261007e 0x238c24f80f701d2 0x640bf81ab00a6) (w 0x10200cc00111d6 0x1ad418082b9081a 0x9043f3882d069a 0x12ac3ec814b028a))) (q (q (w 0x7c40c08dd3094e 0x1bfc10681e703fa 0x3dc5af83610e2a 0x2400c80ed043e) (w 0x234c46388510006 0x7f201dc0010472 0x2d7c01fc181041a 0x682021c0030fb2)) (q (w 0x21ec4ab852b06f2 0x3c17c804312be 0x64076867f0bc2 0x213c39f80f70dfe) (w 0xa345618033051e 0x24001803b048a 0xee01d8019003a 0x102a021c4090141))))) (q (q (q (q (w 0x18c0bb82d30ece 0x81c048820b035e 0x3b400182570ba2 0x136004817f0356) (w 0x45c54680430c01 0x2d7c3af820d03fa 0x6ac0768003043e 0x2401d817f00a6)) (q (w 0xec02689130032 0x10e24f818c8077 0x63c0cb82410631 0x7f408b81810326) (w 0xd841a5820d03ce 0x2144076867f0006 0x2400088bd118e 0xa8413280f70dfe))) (q (q (w 0x22f401d81451012 0xec32a81290002 0xe7460a8582809b 0x64c0fd8cfb032e) (w 0x8340fe81170302 0xd841a5830d0612 0x214433080ed0bc2 0x445e88cd118e)) (q (w 0x994146873f1196 0x146004803b0006 0x52c175820f0fcd 0xa841bc8809061a) (w 0x2b0c13285c500a2 0xc465828d0e7e 0xec330867f0bc2 0x445e88c710a2)))) (q (q (q (w 0x1954026882d0012 0x3124168404d8076 0x14600081451822 0x132402380990211) (w 0x1b6c0de802b06fa 0x3fc3d587ad0d9e 0x202c028829b054a 0x198433f8129028a)) (q (w 0x215401980f70dfe 0x4509861111ca 0xa3456182450006 0x1bfc018402b8076) (w 0xc6000800301ee 0x3fc3d680150db5 0x20bc01882630336 0x2144718a130056))) (q (q (w 0xc000885511ca 0x3dc35f86610cfe 0x2b0c12280330e7e 0x56026803b051a) (w 0xd2a015c41906f1 0x3b40018747007e 0xc600480f70dfe 0x67c40d8d8f0051)) (q (w 0xcc07b86bf0006 0xa841468ac3048a 0x14ac0fc802a8053 0x213c39f80f70d7e) (w 0x2b0c1228033051e 0x96a015c29f051a 0x60415e8b1101a2 0x83c07e81fd0d66)))))))) (q (q (q (q (q (q (w 0x363c43283c5041a 0x1fcc0a2883d1536 0xc01588190296 0x1984076867f0bc2) (w 0xcc07b86bf0dfe 0xec1468ac3048a 0xa7c15082990012 0x195c0f2403f8062)) (q (w 0x389443582cb04b6 0xc4014803f02b6 0x3dc37f8245002a 0xec026828d1586) (w 0xec32a803b04ca 0x6040648016802b 0x5e00187471822 0xa6204820d011d))) (q (q (w 0x9dc6e9814503c5 0xc600a800111a6 0xee4758e8f0109 0xbf4017823f1229) (w 0xc4122803b001e 0x3e00180150002 0x16cc34382510bfd 0x32f414a81bb030e)) (q (w 0x1c5409a834b041a 0x72a018c21f0ebe 0x20b417582570052 0x20240a2802f1182) (w 0x232c46a80310542 0x5400088cd117a 0xa6004800f0006 0xae43f802b12b1)))) (q (q (q (w 0x8340dd8cbd0529 0xae0158be7067e 0x5e000801711b1 0xe2c1e28099054d) (w 0xc60008855048a 0x98429185a90691 0x2240c280310d0a 0x5ac36b86b50efa)) (q (w 0x184400b819b056e 0x284c47686310626 0x2154472808511c6 0x1bfc10f875f0bc2) (w 0x213c39f80f70d7e 0x9140198661051e 0x3c014828d1586 0x40018009002a))) (q (q (w 0x11443f81a0802f 0x213c10f8715186e 0x2b0c1228033051e 0x5c0f6802b051a) (w 0x242f08029048a 0x3c3308003002a 0xb7c34282888013 0x4cc01781451ba6)) (q (w 0x87c38a88d30472 0x5446a8001117a 0x5e0048265001f 0x237425780130059) (w 0x1f1401a88ed0672 0x1d6407b86bf043e 0xc472801701d2 0x23aa009c0150002))))) (q (q (q (q (w 0x24000801304ca 0xb1402582608027 0x5143f883ad048e 0x4cc17c802f05ee) (w 0x21fc4ac896d0546 0x87c3da87150002 0xa60098017002a 0x13ec0bf800b00a5)) (q (w 0x1b6c3d680210d1a 0x52c06387fb041e 0x21ec1b78299053e 0x10b425a8be7186e) (w 0x41d2802905fa 0x87c3e287150012 0x4c00b8003002a 0x6aa000c00904ca))) (q (q (w 0x400c800f003a 0x614580010caa 0x5a2001c563158d 0x584217826703ae) (w 0x40e780c3079a 0x41e6826707fa 0xfe42668ade8013 0x2e000844305e6)) (q (w 0x2007c24f0001 0x73c0004013864a 0x5e1858000802b 0x200cc1210001) (w 0x43c000401d823a 0xa608c80008043 0x2015c2ed0001 0xbbc000402d85e2)))) (q (q (q (w 0xc61798000805f 0x2019c1550001 0xc740004035877e 0xfe19480008077) (w 0x2022c3270001 0x29b4000404785ce 0x13612e80008097 0x2028c3f90001)) (q (w 0xdcc000405581de 0x126024800080b3 0x202dcd310001 0x308c000405f827a) (w 0x18e09f800080c3 0x2032cc1b0001 0x714000406988e2 0x1b60c5800080d7))) (q (q (w 0x2039c1530001 0x62400040758246 0x1f61fb800080f7 0x2040c17b0001) (w 0xed40004085861e 0x2265a68000810f 0x2045c2b30001 0x6a4000408f8256)) (q (w 0x26623e8000812b 0x204ec1b30001 0x55c000409f8186 0x2960df80008143) (w 0x2053c0bd0001 0x1e400040a98886 0x2ce644800080f3 0x205cc3710001)))))) (q (q (q (q (q (w 0x6d400040bd83d6 0x30e10e8000817f 0x2003c0070001 0x8c00040c583ee) (w 0x6e00d80008047 0x201bc0370001 0x734000407f80fe 0x124048814e8003)) (q (w 0x22a048c0a90093 0x69405c80170772 0xcc04c8195024a 0x1e0c0ea4035806a) (w 0x75c02440c783ae 0x134054803102ce 0x13626180548093 0xff4026805100a9))) (q (q (w 0xa8c38f808080a3 0x25b4476805581ee 0x15446e40819176 0x5246574055926a) (w 0xfc02f40cb817a 0x13bc04d400d801a 0x17e0a68d70807f 0xda066c0c307c1)) (q (w 0x2760af809d1102 0x644106822f0695 0x18ac045801701e6 0x1240ef8035004a) (w 0x6404e85330022 0x15fc0214017819a 0x201ac91311b2 0x30c24f8cd30322)))) (q (q (q (w 0x59405940018032 0x12c03183dd1102 0xd6427380c909c2 0x64033800104c2) (w 0x6404e80c300a6 0x274a000c017019a 0x1e400080c30156 0x2540bb8409002a)) (q (w 0x1a8200bc15f04ae 0x341c2ea863b0852 0x214015800f06ae 0x26bc2ac8956801f) (w 0xd1c149849f08ee 0x29402a8081050e 0x1f40c0800f034e 0x14a40b4888100b2))) (q (q (w 0xa40758017009a 0x57c04e80fb0042 0x30c029828b002a 0x1a7a007c001019a) (w 0x85457b83d907de 0x5e12b8ce10186 0x338400b87670469 0x30c12b8003018e)) (q (w 0x2d428f8214802f 0x9842048759036e 0x69c061833701d2 0x5c01080fb00a6) (w 0xc01381df008e 0x6bc06e80c304ae 0x3e000800f013e 0x8f446c83b7005d))))) (w 0x6440a1822f035a 0x2b9102 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16644882651),(1,579425459663930110096941596806),(2,16107331696),(3,136354945400947),(4,129208053096655),(5,8634062628075571724403),(6,139100301885587),(7,16644882639),(8,14698537099),(9,16980091061),(10,1925291),(11,76473192202799566326038666),(12,1794203),(13,2072769),(14,1269899),(15,114363102060679),(16,1286299),(17,127007955714163),(18,14161666199),(20,1269907),(21,9150512907646628061239),(22,12617859226),(24,11946770586),(25,1417387),(26,1139547058992578647),(27,15771844750),(28,9187428918740993122419),(29,12953559213),(31,517963990765379610),(32,753744),(34,12684992669),(35,12684976283),(39,11476983951),(40,1058472370900680819),(41,1753174),(43,11879669903),(45,139100369076378),(46,12953460909),(47,12987642871351694966977),(48,132504104665261),(50,9298023803246062305434),(52,103366173999219),(53,15772123290),(54,15772041370),(55,1187983),(56,8043708220888427716633),(57,129207784284314),(58,1053962723153600659),(59,139103053766856),(61,15839617250),(62,15771967630),(63,131957167800513),(65,15906218126),(67,15772024974),(68,14698381490),(69,8338914725095779025010),(71,139099832139891),(72,11409768590),(73,1035945572240769113),(74,129205972091018),(75,623992510040880872324557127818),(76,106115020046450),(77,517964540790104090),(78,129208052564082),(79,15436734603),(80,138554573152482),(83,16644391032),(84,12148097178),(86,614082941629129016219057700893),(91,132506923622573),(92,11476811910),(93,65288783476244755810246792),(94,16175120557),(95,103364428873842),(96,132502762373262),(97,215),(98,1138803),(101,9298244509318107234474),(102,16644882547),(110,1053962173465280650),(113,986402131404865678),(116,428),(153,1441218405574606903),(155,98968060395688),(168,4612231017211802509372),(182,113809252499590),(183,95117554827398),(187,13960339654),(193,126455246864518),(200,10336018567),(202,98967590625448),(211,138553096110173),(213,1892466),(215,1053968771273318570),(216,1121498023584948377),(237,16644169848),(239,13892796566),(244,10335994001),(247,15503540359),(255,127006546411689),(258,11812552870),(266,13960339658),(271,413),(283,8670987648570161209459),(299,1695887),(300,136905372598441),(306,2039922),(309,68723839205405),(322,623994323982949520452337795132),(325,54),(326,420),(329,424),(342,75264635254997320633229446),(356,131955220938833),(383,517972787932512298),(412,1135026965750415424),(423,9150454358654194155688),(428,986372986695770134),(429,138552290803800),(431,119860593131608),(432,4362567736),(439,96723216019005593306497079),(465,981902380739747955),(467,12684992654),(472,8892123369431062618246),(488,563016481593057340),(500,914293953456300074),(509,9187532511430510329991),(510,15436898419),(527,916146359718113035518802288690),(614,116010557792371),(650,12987642871350889250903),(657,23623073872),(665,15705358563),(751,9298240006267967209642),(854,120406792102030),(933,3514711),(966,120960977551507),(1301,13355960682153647882282),(1337,1171595),(1362,113259496685702),(1377,3449203),(1388,117112015798416),(1391,8634062630277010899082),(1398,1116998822876577960),(1430,3481963),(1482,98416425255046),(1508,1540278906819895321),(1556,981870490338172944),(1643,1053959970750283865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2457737 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3c061803500a5 0x4cc19c402f8036 0x35405c4035893e 0x29c1b781430087) (w 0x2fc17a803503b6 0x17c38a80cd0056 0xbc10f875f00a6 0x6000800f0186)) (q (w 0xa2c00080210a29 0xbc10f875f00a6 0x20ca000c0c3001e 0x24a007c905007e) (w 0xd645968cd71456 0x1ab404580530526 0x60c0b68b950376 0x2429980110186))) (q (q (w 0x95c07183bb0192 0x2600c81df004a 0x2400f84090081 0x77c01284e109ce) (w 0x2b6412c40098032 0x1a5c09c85110bbe 0x1cc03d84e1026e 0xff411b806f099a)) (q (w 0xdc036806b0152 0x40618015013a 0xbfc48540118032 0x243403b878d0776) (w 0x4009800d0072 0x25a006c0af0112 0x125c07c803d06d2 0x34032835b02ea)))) (q (q (q (w 0x203c0a681450362 0x28c0f4828b1792 0x2b7c03a8427015e 0x3140dd80330172) (w 0x6402980010016 0x4406180e90e96 0x3600082650012 0x44006801907f5)) (q (w 0xa004c0010012 0x77c01b80dd004e 0xe0618257013e 0x3600180510139) (w 0xe8c23382ad01f1 0x86c61440118146 0xb242f8852311b2 0x6e42b7858d000a))) (q (q (w 0x16c0ca80b101e2 0x107a002c1b1028a 0x440028013847a 0x2e402780570362) (w 0x400d80c30066 0xc2002c14300de 0xd7c24b80050026 0x87c3ca875f028a)) (q (w 0xc006828d1586 0x1c2002c0c30012 0x1440740118942 0x14c00480030022) (w 0x10c01840058186 0x3140028b95101e 0x14c00480030022 0xec405d40058186))))) (q (q (q (q (w 0x2e402b81b1032a 0x83413588d88027 0x2f412c80130196 0x10420482c91066) (w 0x5141ad81a7092e 0x1bc48a880f029a 0x3400880010286 0x30c02980090006)) (q (w 0x29cc5524005800a 0x203c06a80b90306 0x30c0298011000a 0x413280090006) (w 0x994008880e800b 0x400180050322 0xe00480c300a6 0x20c2fb807f0475))) (q (q (w 0x1f400a83fd0b5a 0x5dc0468265010e 0x1612b8095010e 0x852006c01d002d) (w 0x1024496892f07d2 0x30c02980410136 0x69c13281af0376 0x140d78047001a)) (q (w 0x8407d80090002 0x14a002c003003a 0x8407d8009001e 0x99406180050006) (w 0x54445a40018002 0xe45c88b31176 0x160f985670409 0x76c14281330005)))) (q (q (q (w 0xe016809105ea 0x22e445d80ad1055 0x23b41e888dc8013 0x341518360801b) (w 0x3e0d58000801b 0x6aa008c6550001 0x40198013800e 0x17401d834e802b)) (q (w 0x540ff800f0046 0x262007c0c30002 0x40078179000e 0x95c1d3802c800f) (w 0x2840028068801f 0x540618023011e 0x1c5400140058002 0x23c0038005043e))) (q (q (w 0x400a80c30046 0x4a001c0010356 0xe000800302f2 0x401981ef02dd) (w 0x4c002c029003a 0x432a80010006 0x5cc57680608007 0x1e00181790022)) (q (w 0x4e06180b70045 0xbd4022800d0011 0x4c005808f005a 0xcc06081db001e) (w 0x4400380c30046 0x30c0008023000a 0x81ab0006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h39 h48 h55 h59 h61 h64 h79 h80 h91 h95 h97 h111 h112 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457737 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3920,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u79 Z346 79),Z4016,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1344,(R Z2193 u59 59),Z3194⟩,⟨⟨Z627,Z4101,Z627,Z627⟩,Z1507,Z2361,Z3582⟩,⟨Z917,(R Z1769 u39 39),Z2671,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,(R Z2059 u112 112),(R u123 Z2953 123)⟩,⟨⟨(R u65 Z440 65),(R Z4034 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1400,(R u48 Z2230 48),(R Z3228 u125 125)⟩,⟨⟨(R u79 Z660 79),Z4120,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1530,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3620⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨Z194,Z3957,Z194,Z194⟩,Z1239,Z2097,Z2998⟩,⟨⟨Z498,(R Z4053 u39 39),Z498,Z498⟩,Z1438,(R Z2274 u112 112),Z3341⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4145,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R u63 Z1560 63),(R u34 (R u18 Z2561 18) 34),Z3704⟩,⟨(R Z1044 u23 23),Z1872,Z2767,Z3866⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3996,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3071⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1473 u61 61),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4161,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),(R u123 Z2629 123),Z3759⟩,⟨(R u18 Z1081 18),(R u34 Z1912 34),Z2859,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1180 u95 95) u119 119),Z2011,Z2922⟩,⟨⟨(R Z379 u16 16),(R Z4020 u23 23),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1355,(R u123 Z2204 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z640 u15 15),(R Z4107 u39 39),(R Z640 u15 15),(R Z640 u15 15)⟩,Z1512,Z2365,Z3594⟩,⟨Z949,Z1781,Z2680,Z3806⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3943 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,Z2065,Z2966⟩,⟨⟨(R u65 Z447 65),(R Z4039 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,(R u48 Z2236 48),Z3318⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1535,Z2488,Z3637⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),Z2745,Z3841⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3981 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1256,Z2109,Z3010⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R Z1442 u91 91),Z2294,Z3397⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4149,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,(R (R Z1629 u16 16) u64 64),(R u98 (R u82 Z2587 82) 98),Z3721⟩,⟨Z1053,Z1881,Z2778,Z3875⟩⟩,⟨⟨⟨Z330,Z4004,Z330,Z330⟩,(R u82 Z1316 82),(R u98 Z2152 98),Z3091⟩,⟨⟨(R Z588 u16 16),Z4076,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1490,(R u48 Z2330 48),Z3517⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4165,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1735 98),Z2636,Z3763⟩,⟨(R u18 Z1089 18),Z1929,Z2878,Z3903⟩⟩⟩,⟨⟨⟨⟨Z88,Z3929,Z88,Z88⟩,Z1197,(R u48 Z2029 48),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,(R Z4026 u23 23),Z406,Z406⟩,(R Z1365 u59 59),(R u123 Z2212 123),Z3220⟩,⟨⟨(R u79 Z648 79),(R Z4111 u39 39),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1516,(R Z2381 u112 112),Z3604⟩,⟨(R Z965 u91 91),(R Z1794 u97 97),Z2695,Z3817⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,Z1223,Z2076,Z2972⟩,⟨⟨Z455,(R Z4044 u91 91),Z455,Z455⟩,Z1412,Z2247,Z3325⟩,⟨⟨(R Z695 u16 16),Z4129,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1541,Z2513,Z3644⟩,⟨(R u82 Z1008 82),(R u98 Z1838 98),(R (R Z2752 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3985,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1280,(R Z2115 u97 97),Z3017⟩,⟨⟨Z532,Z4062,Z532,Z532⟩,Z1447,(R Z2300 u61 61),Z3451⟩,⟨⟨(R u80 Z814 80),Z4153,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1643,Z2604,Z3733⟩,⟨Z1065,Z1894,Z2783,Z3881⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4008,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1325 82),(R u98 Z2163 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u80 Z602 80),Z4081,(R u80 Z602 80),(R u80 Z602 80)⟩,(R (R Z1497 u95 95) u125 125),Z2336,Z3553⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),Z2652,Z3774⟩,⟨(R u82 Z1109 82),(R u98 Z1938 98),(R (R Z2884 u55 55) u64 64),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1201,Z2041,Z2946⟩,⟨⟨(R u1 Z424 1),(R Z4030 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,(R u48 Z2224 48),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z656 79),Z4116,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1525,(R u48 Z2436 48),Z3616⟩,⟨(R u18 Z971 18),(R u34 Z1800 34),Z2710,Z3828⟩⟩,⟨⟨⟨Z187,Z3953,Z187,Z187⟩,Z1231,Z2089,Z2990⟩,⟨⟨Z472,(R Z4048 u91 91),Z472,Z472⟩,Z1432,Z2269,Z3333⟩,⟨⟨(R u80 Z713 80),Z4141,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1547,Z2541,Z3670⟩,⟨Z1021,Z1850,Z2757,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3991,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,(R u34 Z2122 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u79 Z543 79),(R Z4067 u39 39),(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1469 u61 61),Z2311,Z3489⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z4157,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,(R (R Z1654 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨Z1072,(R Z1903 u97 97),Z2794,Z3885⟩⟩,⟨⟨⟨Z342,Z4012,Z342,Z342⟩,(R u82 Z1334 82),Z2174,(R u123 Z3106 123)⟩,⟨⟨Z615,Z4093,Z615,Z615⟩,Z1502,(R u48 Z2342 48),Z3575⟩,⟨(R u82 Z910 82),Z1754,Z2656,Z3789⟩,⟨Z1126,Z1985,Z2904,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3921,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),(R (R Z2008 u111 111) u119 119),Z2912⟩,⟨⟨Z349,(R (R Z4017 u23 23) u91 91),Z349,Z349⟩,Z1346,(R Z2195 u59 59),Z3195⟩,⟨⟨Z628,(R Z4103 u39 39),Z628,Z628⟩,Z1508,Z2362,Z3589⟩,⟨Z926,Z1777,Z2673,Z3801⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,(R Z2061 u112 112),(R u123 Z2954 123)⟩,⟨⟨(R u65 Z441 65),(R Z4035 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1401,Z2231,(R u63 Z3246 63)⟩,⟨⟨Z663,Z4121,Z663,Z663⟩,Z1532,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3632⟩,⟨(R u18 Z985 18),(R u34 Z1813 34),Z2732,Z3835⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3958,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1247,Z2100,Z3001⟩,⟨⟨(R Z507 u66 66),Z4054,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1439,(R Z2275 u112 112),Z3359⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z4146,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,(R u63 Z1566 63),(R u98 (R u82 Z2577 82) 98),Z3716⟩,⟨(R Z1046 u23 23),(R Z1874 u39 39),Z2768,Z3868⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3997,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1303 18),(R u98 Z2145 98),Z3085⟩,⟨⟨(R Z562 u91 91),Z4073,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1478,(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4162,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u34 Z1719 34),Z2630,Z3760⟩,⟨(R u18 Z1082 18),(R u34 Z1916 34),Z2871,(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2025 48),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u80 Z388 80),(R (R Z4022 u23 23) u39 39),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1358,Z2205,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u79 Z645 79),(R Z4108 u39 39),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1513,Z2374,Z3595⟩,⟨Z950,Z1789,Z2690,Z3808⟩⟩,⟨⟨⟨Z139,(R Z3944 u91 91),Z139,Z139⟩,Z1217,Z2067,Z2968⟩,⟨⟨(R u65 Z449 65),(R Z4040 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1406,(R u48 Z2240 48),Z3319⟩,⟨⟨Z677,Z4126,Z677,Z677⟩,Z1536,Z2499,Z3639⟩,⟨(R u82 Z999 82),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3982 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1260,(R Z2111 u97 97),Z3013⟩,⟨⟨Z520,Z4059,Z520,Z520⟩,(R Z1443 u91 91),(R Z2297 u61 61),Z3424⟩,⟨⟨(R u80 (R u79 Z808 79) 80),Z4150,(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,(R (R Z1630 u16 16) u64 64),Z2594,Z3722⟩,⟨Z1058,Z1886,Z2779,Z3876⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4005,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1319 82),(R u98 Z2154 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4077,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1494 u95 95),(R u48 Z2331 48),Z3521⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4166,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1736 98),(R u123 Z2640 123),Z3764⟩,⟨(R u18 Z1094 18),(R u98 Z1932 98),(R (R Z2880 u55 55) u64 64),(R Z3906 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3930,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1198,(R u48 Z2031 48),(R u123 Z2940 123)⟩,⟨⟨(R u1 Z414 1),(R Z4027 u23 23),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1366 u59 59),(R u123 Z2216 123),Z3221⟩,⟨⟨Z651,(R Z4112 u39 39),Z651,Z651⟩,Z1519,(R u63 (R u48 Z2385 48) 63),Z3613⟩,⟨(R Z967 u91 91),(R Z1795 u97 97),Z2697,Z3823⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3949 u39 39),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1225,Z2077,Z2977⟩,⟨⟨Z459,(R Z4045 u91 91),Z459,Z459⟩,Z1413,Z2253,Z3327⟩,⟨⟨(R u80 Z700 80),Z4130,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1542,(R Z2537 u97 97),Z3647⟩,⟨(R u82 Z1009 82),(R u98 Z1839 98),Z2753,Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1282 u91 91),(R Z2116 u97 97),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z534 u15 15),Z4063,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1452,(R Z2302 u61 61),Z3452⟩,⟨⟨(R u80 Z815 80),Z4154,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u80 Z1644 80),(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨Z1069,Z1898,Z2787,Z3882⟩⟩,⟨⟨⟨Z336,Z4009,Z336,Z336⟩,(R u82 Z1329 82),Z2166,(R u123 Z3099 123)⟩,⟨⟨(R u80 Z603 80),Z4083,(R u80 Z603 80),(R u80 Z603 80)⟩,(R (R Z1499 u95 95) u125 125),Z2338,Z3559⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),Z2653,Z3784⟩,⟨(R u82 Z1113 82),(R u98 Z1942 98),Z2897,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,Z2043,Z2947⟩,⟨⟨(R u1 Z426 1),(R Z4031 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1397,Z2226,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z657 79),Z4117,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1527,(R u48 Z2437 48),Z3617⟩,⟨(R u18 Z972 18),(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3954,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1234,Z2091,Z2991⟩,⟨⟨Z488,(R Z4049 u91 91),Z488,Z488⟩,Z1433,(R Z2270 u112 112),Z3335⟩,⟨⟨Z722,Z4142,Z722,Z722⟩,Z1551,(R u34 (R u18 Z2551 18) 34),Z3675⟩,⟨Z1023,Z1852,Z2761,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3993 u39 39),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1290 18),(R u34 Z2125 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u79 Z545 79),Z4068,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1470 u61 61),Z2320,Z3491⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4158,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1663 1) 34),(R u123 Z2622 123),Z3741⟩,⟨Z1074,(R u34 Z1906 34),Z2802,Z3886⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4013,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1337,Z2179,(R u123 Z3107 123)⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,Z1503,(R u48 Z2343 48),Z3577⟩,⟨(R u82 Z912 82),Z1756,Z2664,Z3791⟩,⟨Z1156,Z1988,(R (R Z2906 u119 119) u128 128),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3922 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),Z2920⟩,⟨⟨(R Z374 u16 16),(R Z4018 u23 23),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1347,(R Z2196 u59 59),Z3196⟩,⟨⟨Z637,(R Z4104 u39 39),Z637,Z637⟩,Z1509,Z2363,Z3591⟩,⟨Z937,Z1778,Z2678,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R Z2063 u112 112),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4036 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,Z2233,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z664,Z4122,Z664,Z664⟩,Z1533,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3633⟩,⟨Z995,(R u98 Z1826 98),Z2733,Z3837⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3959,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,Z2102,Z3003⟩,⟨⟨(R Z509 u66 66),Z4055,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1440,Z2276,Z3392⟩,⟨⟨(R u80 (R u79 Z804 79) 80),Z4147,(R u80 (R u79 Z804 79) 80),(R u80 (R u79 Z804 79) 80)⟩,Z1617,(R u98 (R u82 Z2583 82) 98),Z3718⟩,⟨Z1051,(R Z1875 u39 39),Z2773,Z3873⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3998,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1306 18),(R u98 Z2148 98),Z3086⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,Z1479,(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4163,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u34 Z1723 34),(R u123 Z2634 123),Z3761⟩,⟨(R u18 Z1083 18),(R u34 Z1917 34),Z2872,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R u48 Z2026 48),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u80 Z399 80),(R Z4023 u23 23),(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1363 u59 59),(R u123 Z2210 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u79 Z646 79),(R Z4109 u39 39),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1514,Z2375,Z3596⟩,⟨Z962,Z1790,Z2691,Z3813⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,Z1218,Z2070,Z2969⟩,⟨⟨(R u65 Z450 65),(R Z4042 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1407,(R u48 Z2241 48),Z3320⟩,⟨⟨Z691,Z4127,Z691,Z691⟩,Z1538,Z2511,Z3641⟩,⟨(R u82 Z1000 82),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3983 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1267,(R Z2112 u97 97),Z3015⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,(R Z1444 u91 91),Z2298,Z3439⟩,⟨⟨(R u80 (R u79 Z809 79) 80),Z4151,(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,(R (R Z1631 u16 16) u64 64),Z2597,Z3724⟩,⟨Z1063,Z1892,Z2781,Z3878⟩⟩,⟨⟨⟨Z333,Z4006,Z333,Z333⟩,(R u82 Z1322 82),(R u98 Z2157 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z597 80),Z4078,(R u80 Z597 80),(R u80 Z597 80)⟩,(R (R Z1495 u95 95) u125 125),(R u48 Z2332 48),Z3524⟩,⟨⟨(R u82 Z901 82),Z4167,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1737 98),(R Z2643 u119 119),Z3765⟩,⟨(R u82 Z1103 82),(R u98 Z1936 98),(R (R Z2881 u55 55) u64 64),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1199,(R Z2034 u39 39),(R u123 Z2941 123)⟩,⟨⟨(R u1 Z417 1),(R Z4028 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1367 u59 59),(R Z2218 u111 111),Z3222⟩,⟨⟨Z653,(R Z4113 u39 39),Z653,Z653⟩,Z1520,(R u63 (R u48 Z2388 48) 63),Z3614⟩,⟨(R Z969 u91 91),(R Z1796 u97 97),Z2699,Z3826⟩⟩,⟨⟨⟨Z176,Z3950,Z176,Z176⟩,Z1226,Z2083,Z2978⟩,⟨⟨Z460,(R Z4046 u91 91),Z460,Z460⟩,Z1414,Z2258,Z3328⟩,⟨⟨(R u80 Z701 80),Z4131,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1545,(R Z2538 u97 97),Z3651⟩,⟨(R u82 Z1011 82),(R u98 Z1840 98),Z2755,Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3987,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1283 u91 91),Z2117,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u79 Z539 79),Z4064,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1455,Z2307,Z3458⟩,⟨⟨(R u80 Z817 80),Z4155,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u80 Z1646 80),(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨Z1070,(R Z1900 u97 97),Z2788,Z3883⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4010,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1331 82),Z2170,(R u123 Z3101 123)⟩,⟨⟨(R u80 Z608 80),Z4088,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1500,Z2339,Z3572⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2654,Z3786⟩,⟨(R u82 Z1115 82),(R u98 Z1943 98),Z2898,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1210,Z2044,Z2948⟩,⟨⟨(R u65 Z434 65),(R Z4032 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1398,(R u48 Z2228 48),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u79 Z658 79),Z4118,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1528,(R u48 Z2446 48),Z3618⟩,⟨(R u18 Z974 18),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3955,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1235,Z2094,Z2992⟩,⟨⟨Z492,Z4050,Z492,Z492⟩,Z1436,(R Z2271 u112 112),Z3337⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z4143,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,Z1552,(R u34 (R u18 Z2557 18) 34),Z3690⟩,⟨Z1032,Z1860,Z2762,Z3863⟩⟩,⟨⟨⟨Z261,(R Z3994 u39 39),Z261,Z261⟩,(R u18 Z1293 18),(R u34 Z2128 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z547,Z4069,Z547,Z547⟩,(R Z1471 u61 61),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4159,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1666 1) 34),Z2624,Z3756⟩,⟨Z1076,(R u34 Z1910 34),Z2804,Z3895⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4014,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1342,Z2185,(R Z3123 u128 128)⟩,⟨⟨Z624,Z4097,Z624,Z624⟩,Z1504,(R u48 Z2344 48),Z3578⟩,⟨(R u82 Z914 82),Z1766,Z2665,Z3794⟩,⟨Z1158,Z1991,(R (R Z2907 u119 119) u128 128),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3923 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),Z2921⟩,⟨⟨Z376,(R Z4019 u23 23),Z376,Z376⟩,Z1349,(R u123 Z2199 123),Z3197⟩,⟨⟨Z638,(R Z4106 u39 39),Z638,Z638⟩,Z1510,Z2364,Z3593⟩,⟨(R Z940 u23 23),Z1779,Z2679,Z3805⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2064,Z2965⟩,⟨⟨(R u65 Z446 65),(R (R Z4038 u39 39) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,(R u48 Z2235 48),Z3317⟩,⟨⟨Z669,Z4123,Z669,Z669⟩,Z1534,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3635⟩,⟨(R u82 Z997 82),(R u98 Z1827 98),Z2736,Z3840⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3960,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,Z2103,Z3004⟩,⟨⟨(R Z510 u66 66),Z4057,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1441 u91 91),Z2281,Z3395⟩,⟨⟨(R u80 (R u79 Z805 79) 80),Z4148,(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,(R Z1628 u64 64),(R u98 (R u82 Z2586 82) 98),Z3719⟩,⟨Z1052,Z1880,Z2776,Z3874⟩⟩,⟨⟨⟨Z300,Z4002,Z300,Z300⟩,(R u18 Z1308 18),(R u98 Z2151 98),Z3087⟩,⟨⟨Z574,Z4075,Z574,Z574⟩,Z1481,Z2329,Z3510⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4164,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u34 (R Z1729 u2 2) 34),(R u123 Z2635 123),Z3762⟩,⟨(R u18 Z1087 18),(R u34 Z1922 34),Z2875,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3928 u39 39),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1196,(R u48 Z2028 48),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z402,(R Z4024 u23 23),Z402,Z402⟩,(R Z1364 u59 59),Z2211,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u79 Z647 79),(R Z4110 u39 39),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1515,(R Z2377 u112 112),Z3602⟩,⟨(R Z964 u91 91),Z1791,Z2692,Z3816⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,Z1222,Z2074,Z2971⟩,⟨⟨(R u65 Z452 65),(R Z4043 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1410,(R u48 Z2242 48),Z3324⟩,⟨⟨(R Z694 u16 16),Z4128,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1539,Z2512,Z3642⟩,⟨(R u82 Z1007 82),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3984 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,(R Z2114 u97 97),Z3016⟩,⟨⟨Z528,Z4061,Z528,Z528⟩,(R Z1445 u91 91),(R Z2299 u61 61),Z3441⟩,⟨⟨(R u80 (R u79 Z811 79) 80),Z4152,(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,(R (R Z1632 u16 16) u64 64),Z2598,Z3726⟩,⟨Z1064,Z1893,Z2782,Z3880⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4007,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1323 82),(R u98 Z2160 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u80 Z598 80),(R Z4079 u39 39),(R u80 Z598 80),(R u80 Z598 80)⟩,(R (R Z1496 u95 95) u125 125),(R u48 Z2333 48),Z3525⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2647,Z3773⟩,⟨(R u82 Z1107 82),(R u98 Z1937 98),(R (R Z2883 u55 55) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3933,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1200,Z2040,(R u123 Z2942 123)⟩,⟨⟨(R u1 Z420 1),(R Z4029 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1394,Z2223,Z3223⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,Z1521,(R u63 Z2394 63),Z3615⟩,⟨Z970,Z1799,Z2700,Z3827⟩⟩,⟨⟨⟨Z186,Z3951,Z186,Z186⟩,Z1229,Z2086,Z2989⟩,⟨⟨Z471,(R Z4047 u91 91),Z471,Z471⟩,Z1420,Z2265,Z3331⟩,⟨⟨(R u80 Z710 80),Z4132,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1546,(R Z2539 u97 97),Z3661⟩,⟨(R u82 Z1012 82),(R u98 Z1841 98),Z2756,Z3859⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3988,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1285 u91 91),(R u34 Z2119 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z542,Z4065,Z542,Z542⟩,Z1464,Z2309,Z3488⟩,⟨⟨(R u80 Z820 80),Z4156,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u80 Z1649 80),(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨Z1071,(R Z1901 u97 97),Z2793,Z3884⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4011,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1332 82),Z2172,(R u123 Z3105 123)⟩,⟨⟨(R u80 Z610 80),Z4091,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1501,(R u48 Z2341 48),Z3574⟩,⟨(R u82 Z909 82),Z1746,Z2655,Z3787⟩,⟨(R u82 Z1120 82),(R u98 Z1948 98),Z2901,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,Z2047,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z437 65),(R Z4033 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1399,(R u48 Z2229 48),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z659 79),Z4119,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1529,(R (R u48 Z2456 48) u64 64),Z3619⟩,⟨(R u18 Z981 18),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3956,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1236,Z2096,Z2997⟩,⟨⟨Z495,Z4051,Z495,Z495⟩,Z1437,(R Z2272 u112 112),Z3339⟩,⟨⟨(R u80 (R u79 Z752 79) 80),Z4144,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,(R u63 Z1557 63),(R u34 (R u18 Z2560 18) 34),Z3697⟩,⟨Z1043,Z1861,Z2763,Z3864⟩⟩,⟨⟨⟨Z262,Z3995,Z262,Z262⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R u123 (R Z3068 u91 91) 123)⟩,⟨⟨(R u79 Z551 79),Z4071,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1472 u61 61),(R Z2324 u111 111),Z3495⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4160,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),(R u123 Z2628 123),Z3758⟩,⟨(R u18 Z1077 18),(R u34 Z1911 34),Z2805,Z3896⟩⟩,⟨⟨⟨Z345,Z4015,Z345,Z345⟩,Z1343,(R Z2191 u59 59),Z3177⟩,⟨⟨Z626,Z4099,Z626,Z626⟩,Z1506,(R u48 Z2345 48),Z3579⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1768 u39 39),Z2670,Z3799⟩,⟨Z1161,Z1997,(R (R Z2909 u119 119) u128 128),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
