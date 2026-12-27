import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2526260 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469696) (lf 155655) (lf 155655)) (lf 792729753094504590) (lf 14564368595) (lf 3162371)) (node (lf 3154239495) (lf 1396146674501828630) (lf 120960776274080) (lf 3350935)) (node (lf 837755303000948874) (lf 68723839311901) (lf 1630362445917274154) (lf 3375481)) (node (lf 1384489) (lf 119860459298954) (lf 134156727894194) (lf 138548935098396))) (node (node (node (lf 4764852231) (lf 16912449603) (lf 4764852231) (lf 4764852231)) (lf 132503030833297) (lf 1777877) (lf 3211543)) (node (lf 5570256915) (lf 66524816023607) (lf 893029) (lf 3490127)) (node (lf 1812127759) (lf 1441222253865271344) (lf 68727060930605) (lf 3539327)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 136905641320661) (lf 15436374118))) (node (node (node (lf 109962438189190) (lf 16242221170) (lf 109962438189190) (lf 109962438189190)) (lf 100617462112403) (lf 120410684874907) (lf 3309861)) (node (lf 3691192343) (lf 136351858475176) (lf 128108608643239) (lf 3162467)) (node (lf 1859747) (lf 6912811079) (lf 1974447) (lf 136349106503696)) (node (lf 129205167022219) (lf 12396716465226405969936) (lf 13872528070709319761976) (lf 11677769774))) (node (node (node (lf 86321394720907) (lf 138554572243056) (lf 86321394720907) (lf 86321394720907)) (lf 4094107701) (lf 121510733455517) (lf 3211569)) (node (lf 50031738724379) (lf 103366643826842) (lf 108807751488355205353373736) (lf 3178861)) (node (lf 56628540203047) (lf 14564335817) (lf 16175145169) (lf 16643981336)) (node (lf 12684992653) (lf 16309199059) (lf 139104664527069) (lf 131953610063926)))) (node (node (node (node (lf 9518817198302440800262) (lf 15704342592) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622121) (lf 16443449557) (lf 3260675)) (node (lf 1187857) (lf 101717107957911) (lf 120960776274080) (lf 3473729)) (node (lf 10478020865789331144716) (lf 103916399599773) (lf 130307900334251) (lf 3187075)) (node (lf 3825606697) (lf 6241755211) (lf 2007157) (lf 12215148598))) (node (node (node (lf 11208302727) (lf 128657491050586) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 16711885013) (lf 3391773)) (node (lf 12013723795) (lf 66524816023605) (lf 1941733) (lf 3293523)) (node (lf 19193315342) (lf 811075) (lf 139104396091627) (lf 10939924496)) (node (lf 32438747488267) (lf 5436432399) (lf 139104933028053) (lf 16107462768))) (node (node (node (lf 5033287691) (lf 16913309820) (lf 5033287691) (lf 5033287691)) (lf 102816619585683) (lf 990912328639266970) (lf 3309863)) (node (lf 12282159251) (lf 33539064487963) (lf 15504007335) (lf 3408231)) (node (lf 1417385) (lf 15503777927) (lf 131957100691630) (lf 11677319192)) (node (lf 3288703019) (lf 16174948553) (lf 136905641107641) (lf 131953073193006))) (node (node (lf 1171471) (lf 12416622771) (lf 14832803997) (lf 3277107)) (node (lf 6107127819) (lf 1548349) (lf 128108608430249) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 1990771) (lf 95667980976156)) (node (lf 1433647) (lf 14698569875) (lf 139104597409980) (lf 12482773050)))) (node (node (node (node (lf 1204363) (lf 16912449600) (lf 1204363) (lf 1204363)) (lf 62125695688721) (lf 14564352151) (lf 3350935)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 106994141352965631956762658) (lf 3178821)) (node (lf 121506840682651) (lf 139100905906333) (lf 1062978719843958954) (lf 3416479)) (node (lf 11879653543) (lf 7315628109) (lf 68727329415253) (lf 1335360))) (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 1558296054712647754) (lf 3440927)) (node (lf 14161436819) (lf 66524816023577) (lf 57731273252903) (lf 3440987)) (node (lf 1335331) (lf 1679561) (lf 139104396091565) (lf 9664200720)) (node (lf 90067113590792198824411146) (lf 183623811153934) (lf 9298262528114529304756) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 136354877866086) (lf 10403029131) (lf 10403029131)) (lf 6863008549520194945170) (lf 68725718605853) (lf 3309867)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 62129454243913) (lf 3178857)) (node (lf 1876141) (lf 5973286983) (lf 62129722499121) (lf 548888)) (node (lf 4094042157) (lf 1080978823225868432) (lf 136904768684216) (lf 102266795671606))) (node (node (lf 3154255887) (lf 16443187381) (lf 139103053717661) (lf 3506487)) (node (lf 85232590957988797898440714) (lf 68723839311931) (lf 9150666052579048063176) (lf 3539313)) (node (lf 100616656707719) (lf 7181393995) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 25841409253391) (lf 1744981) (lf 1139544861982818492) (lf 15369453626)))) (node (node (node (node (lf 1105927) (lf 15704342595) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 14094483606) (lf 3547567)) (node (lf 1812127763) (lf 35737953558581) (lf 1089997568963535010) (lf 3293515)) (node (lf 121508719730829) (lf 1441187618913452080) (lf 62129722712109) (lf 3408255)) (node (lf 15637815465) (lf 15906480331) (lf 112434528969722038816768052) (lf 14631067738))) (node (node (node (lf 13745036271623) (lf 15705350250) (lf 13745036271623) (lf 13745036271623)) (lf 92484965266054652776169490) (lf 1558295504352788506) (lf 3178789)) (node (lf 116560313360530) (lf 136901614297269) (lf 1612345848116068390) (lf 3244381)) (node (lf 811043) (lf 1876173) (lf 9298226494919463764140) (lf 126453501706256)) (node (lf 102815948431499) (lf 7583965261) (lf 13872528070710125199448) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 136355146301546) (lf 11476885643) (lf 11476885643)) (lf 3825639475) (lf 14832853197) (lf 3457327)) (node (lf 1946378251) (lf 103916399648923) (lf 66528037642313) (lf 3359083)) (node (lf 30239724216359) (lf 14027399367) (lf 13577380161132188991536) (lf 15435874328)) (node (lf 12684992683) (lf 63228026183699) (lf 14020102025498824900700) (lf 12214640694))) (node (node (lf 122891) (lf 31339772796951) (lf 14832836769) (lf 3391803)) (node (lf 120407060603019) (lf 35738221977629) (lf 59930564976683) (lf 3277173)) (node (lf 127005875298439) (lf 129207314784459) (lf 134706483716307) (lf 128653330300956)) (node (lf 1360112928808026126) (lf 7852466261) (lf 8658067521) (lf 133053390143546))))) (node (node (node (node (node (lf 548871) (lf 827456) (lf 548871) (lf 548871)) (lf 1450033) (lf 14832804051) (lf 3187075)) (node (lf 385039) (lf 1396146674501730326) (lf 14765719712) (lf 3375425)) (node (lf 981870491076804746) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 3424633)) (node (lf 3288670247) (lf 128656552321162) (lf 134156727763122) (lf 11677319203))) (node (node (node (lf 2617434119) (lf 14630559834) (lf 2617434119) (lf 2617434119)) (lf 132503030800529) (lf 1777865) (lf 3490073)) (node (lf 5570453523) (lf 66524279136297) (lf 958565) (lf 3539279)) (node (lf 157231907782670) (lf 581699) (lf 110016382146554406048989228) (lf 9663873040)) (node (lf 1400875) (lf 14832738445) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 1138699) (lf 16643981413) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 120960977617098) (lf 3326245)) (node (lf 3691175955) (lf 136351858458792) (lf 15638257863) (lf 3309923)) (node (lf 10773348927599370633250) (lf 6912794631) (lf 1925351) (lf 138548129792016)) (node (lf 8633859947400709554314) (lf 16174948557) (lf 113643749955257345633878072) (lf 15369355310))) (node (node (node (lf 95118293049483) (lf 136355683172466) (lf 95118293049483) (lf 95118293049483)) (lf 7852204085) (lf 139103053766861) (lf 3309873)) (node (lf 3959644179) (lf 103366643761306) (lf 136905372803303) (lf 3244397)) (node (lf 56628003266567) (lf 15638077641) (lf 16174948529) (lf 16912449560)) (node (lf 15906349229) (lf 14295916691) (lf 139104664527037) (lf 133053121708086)))) (node (node (node (node (lf 1138823) (lf 16107044928) (lf 1138823) (lf 1138823)) (lf 62125695688745) (lf 14564368533) (lf 3285391)) (node (lf 10035389090457605750792) (lf 101717107859607) (lf 1859683) (lf 3506497)) (node (lf 10478164998020038606868) (lf 139100906021037) (lf 130307900137643) (lf 3219847)) (node (lf 3288670217) (lf 7315497035) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 10134610055) (lf 131956025983066) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 16711885001) (lf 3522845)) (node (lf 14161207443) (lf 66524279119897) (lf 2007269) (lf 3342675)) (node (lf 157231907782670) (lf 630857) (lf 139104127639757) (lf 95667175669776)) (node (lf 58827831894059) (lf 5436399631) (lf 139104933028021) (lf 16241279011))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 133603213631667) (lf 120410617757850) (lf 3326247)) (node (lf 12282159239) (lf 33539064422427) (lf 1044962122311188646) (lf 3424615)) (node (lf 1482921) (lf 126457260597382) (lf 1974385) (lf 12214255640)) (node (lf 4094009387) (lf 14027399313) (lf 136905574121688) (lf 133052584837166))) (node (node (lf 1140973579) (lf 12685058227) (lf 16980353229) (lf 3309875)) (node (lf 6107389979) (lf 35738222026805) (lf 136905372803273) (lf 3408241)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 64329148555347) (lf 100066027552796)) (node (lf 26941189349415) (lf 16309182611) (lf 139104597278908) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 14630469699) (lf 1335435) (lf 1335435)) (lf 62126769446957) (lf 14497235142) (lf 3449251)) (node (lf 1204243) (lf 101167352037526) (lf 106994141370980030466244642) (lf 3227973)) (node (lf 121506572230797) (lf 851282596235411612) (lf 1941613) (lf 3539325)) (node (lf 12416524455) (lf 7315496973) (lf 68727329415221) (lf 548899))) (node (node (node (lf 13355901063) (lf 15435874405) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 12765561280206010400794) (lf 3473695)) (node (lf 15944596496403) (lf 66524279021593) (lf 56631493189671) (lf 3473755)) (node (lf 319523) (lf 1745097) (lf 139104127393965) (lf 119856431841296)) (node (lf 90068884478223274941366282) (lf 183623811121166) (lf 9298276040562678857908) (lf 16912449571))) (node (node (node (lf 11476770955) (lf 138553901154406) (lf 11476770955) (lf 11476770955)) (lf 8929043885775664726162) (lf 68725718491165) (lf 3359023)) (node (lf 10330573028832560988180) (lf 1414163272302936090) (lf 62129454243881) (lf 3228009)) (node (lf 1876149) (lf 7047028807) (lf 62129454063665) (lf 14630469656)) (node (lf 7315267629) (lf 1728595) (lf 1121530463204868280) (lf 12214337590))) (node (node (lf 139279) (lf 16443220149) (lf 139103053652125) (lf 3522871)) (node (lf 102814874558611) (lf 68723570860085) (lf 8855486620552901755048) (lf 3391859)) (node (lf 127005875314855) (lf 6107521035) (lf 1666395641519816754) (lf 10469810204)) (node (lf 1360113478899417126) (lf 5973385299) (lf 3129472) (lf 126456320278586)))) (node (node (node (node (lf 1006706695) (lf 16107044931) (lf 1006706695) (lf 1006706695)) (lf 91882494582086001678942224) (lf 1777753) (lf 3383707)) (node (lf 3422740499) (lf 66524279136309) (lf 1089999767986790562) (lf 3359055)) (node (lf 8117414157133615939724) (lf 11806492703664571351088) (lf 68726792478797) (lf 3441023)) (node (lf 12416524425) (lf 14832771277) (lf 112434676543674628493180980) (lf 1335397))) (node (node (node (lf 92918464454791) (lf 16107044965) (lf 92918464454791) (lf 92918464454791)) (lf 92487031301390908245950482) (lf 121510733439179) (lf 3195173)) (node (lf 1237015) (lf 136901614297257) (lf 1612345298024710182) (lf 3342685)) (node (lf 1368227) (lf 1876181) (lf 9298240007367613317292) (lf 128652524994576)) (node (lf 129205167038635) (lf 5436448785) (lf 13872528070710125199416) (lf 11677466670))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 4094074931) (lf 16980353243) (lf 3506479)) (node (lf 3959660571) (lf 103916399583387) (lf 66528037642281) (lf 3391851)) (node (lf 56628003282983) (lf 14564270279) (lf 13577380161132188794928) (lf 15704342552)) (node (lf 15906218155) (lf 12470404363979179180050) (lf 14020102025498824900668) (lf 15369420854))) (node (node (lf 3154239499) (lf 31339772698647) (lf 14832771233) (lf 3506491)) (node (lf 120409073885339) (lf 68723839311925) (lf 58830516477995) (lf 3309941)) (node (lf 6715398561535624495238) (lf 120410282221707) (lf 134706483585203) (lf 131951865233436)) (node (lf 11879702699) (lf 7852499029) (lf 8658034801) (lf 136351925076026))))) (node (node (node (node (node (lf 155659) (lf 1876032) (lf 155659) (lf 155659)) (lf 35737416622125) (lf 16443416787) (lf 3195139)) (node (lf 96216999387275) (lf 1396146124410372118) (lf 14765654176) (lf 3408193)) (node (lf 1286173) (lf 103916399665309) (lf 15906726115) (lf 3449251)) (node (lf 3825541159) (lf 1679437) (lf 1099011914909499570) (lf 11678277678))) (node (node (node (lf 4764917767) (lf 15369715802) (lf 4764917767) (lf 4764917767)) (lf 1080961229026328744) (lf 2040025) (lf 3244315)) (node (lf 14161191059) (lf 66524279136281) (lf 1876195) (lf 3244369)) (node (lf 19193348118) (lf 614467) (lf 110016824868412175078228012) (lf 85771570872336)) (node (lf 58827026571307) (lf 15906480269) (lf 139104664576213) (lf 15704809578))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 102816485367955) (lf 120960977617050) (lf 3162407)) (node (lf 3691175943) (lf 1531963) (lf 15638257831) (lf 3342691)) (node (lf 1384611) (lf 15503794375) (lf 1925295) (lf 10469212184)) (node (lf 8633913990596238000266) (lf 14027432081) (lf 136905641238745) (lf 126455514972206))) (node (node (node (lf 95118293082253) (lf 138554706460786) (lf 95118293082253) (lf 95118293082253)) (lf 4094074901) (lf 139103053766813) (lf 3162419)) (node (lf 6107127827) (lf 846779546229620890) (lf 136904835915977) (lf 3342701)) (node (lf 56628540137479) (lf 15638143177) (lf 132507057856721) (lf 10469269532)) (node (lf 15906218125) (lf 133605361361107) (lf 139104664395965) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 16241279040) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 16443482325) (lf 3293443)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 63229100089443) (lf 3522881)) (node (lf 10478164998020038606860) (lf 139100906021021) (lf 15772442827) (lf 3375485)) (node (lf 7046832169) (lf 6241787981) (lf 66528306159701) (lf 12483584058))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 1794139) (lf 3359007)) (node (lf 12013756563) (lf 35737953443865) (lf 1892455) (lf 3359067)) (node (lf 10805813393) (lf 696397) (lf 139104127639725) (lf 100065222246416)) (node (lf 58827026554891) (lf 5033746447) (lf 9298276040563618513076) (lf 16241680498))) (node (node (node (lf 5033385995) (lf 131956831289446) (lf 5033385995) (lf 5033385995)) (lf 133602945163411) (lf 1810525) (lf 3162411)) (node (lf 100065692762246) (lf 32439015923739) (lf 1908841) (lf 3457383)) (node (lf 1876137) (lf 1646665) (lf 62129722695761) (lf 12482723864)) (node (lf 3020251149) (lf 132505178546321) (lf 136905574121656) (lf 136351119769646))) (node (node (lf 1140973575) (lf 16443154611) (lf 14832738461) (lf 3359031)) (node (lf 50031738707987) (lf 35738222026797) (lf 136905372803241) (lf 3457393)) (node (lf 100617059377319) (lf 6107537483) (lf 64329148555315) (lf 102265050841116)) (node (lf 26941189349391) (lf 133605361344659) (lf 139104060407996) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 827459) (lf 1335443) (lf 1335443)) (lf 35737416572945) (lf 14497235094) (lf 3482023)) (node (lf 1812111379) (lf 100617260679318) (lf 133606435250403) (lf 3293509)) (node (lf 121508719730843) (lf 1135011022027194524) (lf 68727060930667) (lf 3359103)) (node (lf 15637749927) (lf 14027432139) (lf 68727597867093) (lf 1335363))) (node (node (node (lf 13356032135) (lf 15436914790) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 1558296054712647706) (lf 3490079)) (node (lf 46731190542357) (lf 94298575369917379513745432) (lf 1612345848116297798) (lf 3490139)) (node (lf 352291) (lf 1876169) (lf 9298240007368016167116) (lf 9664503824)) (node (lf 90068884532266470469812234) (lf 183623408467982) (lf 2039929) (lf 16912769148))) (node (node (node (lf 10403045515) (lf 131957099724906) (lf 10403045515) (lf 10403045515)) (lf 8929061900174174208146) (lf 12839352759550854397980) (lf 3408175)) (node (lf 10330573028832560988168) (lf 1414162721943142426) (lf 66527500755017) (lf 3309929)) (node (lf 1026919682631073954) (lf 7047094345) (lf 70926083956785) (lf 827416)) (node (lf 7315365933) (lf 63228026200147) (lf 2072701) (lf 12214362166))) (node (node (lf 3154255887) (lf 1499191) (lf 9298154428528259072156) (lf 3211577)) (node (lf 120407060603027) (lf 68723570860077) (lf 9150634525732254580904) (lf 3424627)) (node (lf 100617059360903) (lf 7181262859) (lf 1666395641519685682) (lf 15369207836)) (node (lf 1360113478899417102) (lf 6241820755) (lf 8658067577) (lf 128655343566906)))) (node (node (node (node (lf 1543626759) (lf 16241279043) (lf 1543626759) (lf 1543626759)) (lf 97318524526737) (lf 66526426865689) (lf 3457297)) (node (lf 5570224147) (lf 35737953558569) (lf 827491) (lf 3408207)) (node (lf 8117414155484147122316) (lf 1441222253865304120) (lf 68726792478765) (lf 3473791)) (node (lf 15637881001) (lf 15906513101) (lf 112434676557187076642734132) (lf 1876131))) (node (node (node (lf 110510650499207) (lf 16108003440) (lf 110510650499207) (lf 110510650499207)) (lf 92487031319405306755432466) (lf 121510733439131) (lf 3227941)) (node (lf 1677910035) (lf 101717040857256) (lf 15638257891) (lf 3318163)) (node (lf 1400995) (lf 125358554317000) (lf 1974507) (lf 131951059927056)) (node (lf 102816082649227) (lf 7583965257) (lf 13872528070710125068344) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 3557187605) (lf 14832853149) (lf 3522863)) (node (lf 6107144219) (lf 102816351084699) (lf 108807456308923179341512744) (lf 3457387)) (node (lf 56628540153895) (lf 15638012103) (lf 13577380161131920359472) (lf 16107044888)) (node (lf 12685025453) (lf 12470512450370236071954) (lf 14020102025498824769596) (lf 126456051843126))) (node (node (lf 3154239495) (lf 30239992635415) (lf 14564335777) (lf 3522875)) (node (lf 120409073868947) (lf 35738221912093) (lf 1630362445917470794) (lf 3342709)) (node (lf 8486285992611741450374) (lf 129207314768011) (lf 133605898215603) (lf 133051376877596)) (node (lf 11745452199) (lf 6241820693) (lf 8658034753) (lf 138550948364346))))) (node (node (node (node (node (lf 548883) (lf 15435874368) (lf 548883) (lf 548883)) (lf 62125695688749) (lf 14832836821) (lf 3227907)) (node (lf 96216999387271) (lf 101717107957927) (lf 14497218720) (lf 3440961)) (node (lf 51131384569883) (lf 139100906021045) (lf 130307900334283) (lf 3506553)) (node (lf 7046766631) (lf 5436448843) (lf 133605831098546) (lf 12214255651))) (node (node (node (lf 4765048839) (lf 126458467762266) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 16711885001) (lf 3375389)) (node (lf 10403111059) (lf 35737953542169) (lf 1908965) (lf 3162451)) (node (lf 19193348110) (lf 680003) (lf 110016824881924623227781164) (lf 9663963152)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 139104664576181) (lf 16107044899))) (node (node (node (lf 2885804043) (lf 16912449637) (lf 2885804043) (lf 2885804043)) (lf 133603213615283) (lf 120960977551514) (lf 3211559)) (node (lf 10256632912558071889926) (lf 33539064487979) (lf 15504007367) (lf 3359079)) (node (lf 1417379) (lf 13490512007) (lf 1892527) (lf 286744)) (node (lf 1417261) (lf 132505178579089) (lf 136905641238713) (lf 128654538260526))) (node (node (node (lf 918828892453707914) (lf 138555109113976) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852236853) (lf 16980353237) (lf 3195187)) (node (lf 3959644171) (lf 102816283967642) (lf 136904835915945) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 1085497268139327664) (lf 10940022812)) (node (lf 8707709976289488486540) (lf 16309248211) (lf 139104597410012) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 16643981376) (lf 1335431) (lf 1335431)) (lf 62126769446959) (lf 16443416725) (lf 3326211)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 103914654638235) (lf 139100905971869) (lf 15772442795) (lf 3391869)) (node (lf 7046897705) (lf 7315529805) (lf 66528306159669) (lf 524323))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 63225475784723) (lf 51133398278219) (lf 3408159)) (node (lf 14161240211) (lf 66524816023593) (lf 57731273482311) (lf 3391835)) (node (lf 10805805200) (lf 11953940565911115726914) (lf 139104396091597) (lf 102264245534736)) (node (lf 58827831861259) (lf 183623811153990) (lf 9150688575524852891828) (lf 16643981347))) (node (node (node (lf 5033517067) (lf 133056342933606) (lf 5033517067) (lf 5033517067)) (lf 133603213598867) (lf 68725718605909) (lf 3244331)) (node (lf 31337759301653) (lf 1414163272303001642) (lf 66528037642343) (lf 3506535)) (node (lf 1482925) (lf 5436416071) (lf 62129722695729) (lf 524312)) (node (lf 7315234859) (lf 16174948497) (lf 136905573990584) (lf 138550143057966))) (node (node (lf 1140973575) (lf 12685090997) (lf 16980353181) (lf 3424567)) (node (lf 50031738707979) (lf 35738222026781) (lf 136904835670185) (lf 3482023)) (node (lf 96218610196615) (lf 7181279307) (lf 64329148424243) (lf 10469507100)) (node (lf 26941189316623) (lf 1089990970819895442) (lf 1139544861982818492) (lf 12483076154)))) (node (node (node (node (lf 89070240874630) (lf 15435874371) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446953) (lf 14497136790) (lf 3514795)) (node (lf 3422724115) (lf 1515577) (lf 1053968771944571042) (lf 3342661)) (node (lf 121508719763613) (lf 35738222010417) (lf 62129722712141) (lf 3383707)) (node (lf 12416589993) (lf 14832738507) (lf 68727597867061) (lf 14630469667))) (node (node (node (lf 7305658333200028598407) (lf 15704342629) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878437907) (lf 1558296054712582170) (lf 3522847)) (node (lf 10182981059645284720658) (lf 94300641436780481642561560) (lf 1612345848116297766) (lf 3539291)) (node (lf 417827) (lf 1745101) (lf 8855504637150434525356) (lf 15369109520)) (node (lf 102816082665643) (lf 1712209) (lf 66528306077753) (lf 100067235512366))) (node (node (node (lf 13624270987) (lf 133056611369066) (lf 13624270987) (lf 13624270987)) (lf 1482805) (lf 14832853205) (lf 3440943)) (node (lf 1269787) (lf 103916399648939) (lf 66527500754985) (lf 3342697)) (node (lf 1368103) (lf 7047159881) (lf 13577380161132188991568) (lf 1875992)) (node (lf 11879686315) (lf 63227623530515) (lf 68727329366077) (lf 119858981978166))) (node (node (lf 3154239499) (lf 31339772796967) (lf 14832836817) (lf 3359035)) (node (lf 102814874558603) (lf 68723570860061) (lf 1925227) (lf 3506547)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 126454307012636)) (node (lf 1360113478899384334) (lf 7852433491) (lf 8658067569) (lf 131953878499386)))) (node (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (lf 132503030849709) (lf 66526426767385) (lf 3178773)) (node (lf 3422773267) (lf 35737953558553) (lf 860261) (lf 3457359)) (node (lf 8117414157133615890572) (lf 1441222253865304112) (lf 68727060930637) (lf 3506559)) (node (lf 15637749897) (lf 14027432077) (lf 139104933028083) (lf 15435874339))) (node (node (node (lf 110512261177481) (lf 16241279077) (lf 110512261177481) (lf 110512261177481)) (lf 102816619602099) (lf 121510733373595) (lf 3260709)) (node (lf 1677910023) (lf 136351858475188) (lf 128108608643271) (lf 3514795)) (node (lf 1466531) (lf 1630279) (lf 1974503) (lf 133050571571216)) (node (lf 129205167055019) (lf 7583965201) (lf 13872496542763149099064) (lf 119858445107246))) (node (node (node (lf 7453250302387237781643) (lf 136355548954736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852171315) (lf 139103053766869) (lf 3178801)) (node (lf 50029725442067) (lf 103366643826858) (lf 108807751456828358694338600) (lf 3506539)) (node (lf 30239724199943) (lf 13490512009) (lf 16175177937) (lf 16241279000)) (node (lf 15906250925) (lf 14698586323) (lf 14020102025498287898684) (lf 128655075131446))) (node (node (lf 122887) (lf 1396146674501828646) (lf 14765719760) (lf 3277117)) (node (lf 120409073868939) (lf 68723839311917) (lf 1630362445917470762) (lf 3252619)) (node (lf 8486322021408760414342) (lf 128657491853515) (lf 134156727894226) (lf 136349911810076)) (node (lf 11745452175) (lf 7852433429) (lf 8657969217) (lf 548928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eea434c3e70825 0x1cc2435c2110432 0x21ae435872b041e 0x21b619183290969) (w 0xcf2437c2b10eb9 0x8643a0487186c2 0x21d6435855c90e7 0x18b2363c7170d8d)) (q (w 0x21e634188778e2e 0x1c5c341487b824a 0x21fe43c831e90fb 0x1a32440c0eb0249) (w 0x220e190868d8c32 0x18d419086170d15 0x221e06b82e0910b 0x1a1c381c7050e05))) (q (q (w 0x222e38b86529113 0x1fca446c4cf0b71 0x17ca447c82701d6 0x1c52448c61b0e2a) (w 0x1b1c38048938e2e 0x19de38b8676912b 0x12ec44bc6150d99 0x224e44987009133)) (q (w 0x2276446889b8be6 0xa42329c87d0ca5 0x1c5c374489f852e 0x17cc2ae87151143) (w 0x229630c86369147 0x17cc39080eb024e 0x18f437f86e2914f 0x7ca292c1430a4a)))) (q (q (q (w 0x92c16f48a982c2 0x22b610783209157 0x185c457c71f0be5 0x1bbc31948b18c6a) (w 0xbbc3bd48b38cb2 0x22de05d8290916b 0x21d245cc0eb024d 0x6ac0fa4875899e)) (q (w 0x4fc12780169177 0x19963848664917b 0x8ee0a1823b0c72 0xc6a45fc2a104fd) (w 0x9c42d948c185e2 0xd641b084169187 0x231e4598126918b 0x942443c2e9110d))) (q (q (w 0x76c2f448c984d2 0x19dc34148cb83b2 0x200422d8810919b 0x1ae437f8692919f) (w 0x1fa235cc455065e 0x172a468c811061a 0x186c38648d389d6 0x235e377869e91ab)) (q (w 0x23662f983b30e3a 0x1a8246dc3c9090d 0x184c33746a18d7e 0x18b646a862c8c27) (w 0x19be38787110d09 0x235607a80f9002d 0x19ea46ec7170d59 0x1c4433c48df8c2e))))) (q (q (q (q (w 0x1ad2471c62f11c3 0x23543f648df91be 0x1e6400b48d58f1a 0x3ec07980f70f33) (w 0x237438648d591aa 0x239e3da801691cb 0x5a3c8c791002d 0x184434b478d8f1a)) (q (w 0x23ae321832f11d3 0xcf2476c71b0be5 0x1962477c46b08ce 0x1a240fb88f18c2a) (w 0x12ac18985e891e7 0x23d60a881530952 0x1e7619e879d002d 0x16f2336c7170cd9))) (q (q (w 0x89c16848f79112 0xa0c30b867091f3 0x12ac2f348fb8c6a 0x1e2400b48fd8952) (w 0x1964377871c8f13 0x24060fb88ff8be6 0xcf232ec6190cb9 0x1c44387490388c6)) (q (w 0x241e30b8634920b 0x50c33a870b0c75 0x7dc30b865a9213 0x182c33446178c6a) (w 0xcba305c63f047a 0x12ac2f4465b8d22 0x1ed40aa490b8952 0x184432147b59092)))) (q (q (q (w 0x167c2e746118286 0x243625585808c87 0x1052487c05905bd 0x4fc14a491187d2) (w 0x167c2c049138276 0x245e38b869a922b 0x203a48cc7110d5d 0x11fa48dc5f90bea)) (q (w 0x13ac477833d0786 0x24762e785d10b52 0x203a48fc59f0b95 0x18ca490c5fb0bfe) (w 0x24961d9892391ae 0x196430a86330251 0xbc417787808cb3 0xc7c43e8714924f))) (q (q (w 0x24a6180887d8be6 0x24ae3f982ef0eed 0x24b63be82ef0ff1 0x24be3b483010f9d) (w 0x24c63bc830110b5 0x4a2499c4cf0971 0x1e1400b4885910a 0x244e4898016926b)) (q (w 0x24de25284ab0afd 0x105232cc65903ed 0x4ec0be493987c6 0x1fcc06d877682fb) (w 0x18d435f871e9277 0x24f645881288c6b 0x24fe25384ab0b99 0x1b624a0c6150dd9)))))) (q (q (q (q (q (w 0x6ac16946d98e2e 0x52c15f494385ee 0x83419042bf8582 0x1bd638286f48583) (w 0x111422583970705 0x1774337831c928b 0x1f5c0b08826928f 0x252e33785dc9293)) (q (w 0xb824a6c7010b81 0x70a4a7c26904de 0x254617082e703b2 0x18e44a9c7090c01) (w 0x6b44aac1430012 0x16342de4957834a 0x1bce38886f292b3 0x20224adc1ab03f1))) (q (q (w 0xc7a4aec8590542 0x224afc1f50ca6 0x1baa300c6030c02 0x162c2ba4603920a) (w 0x19e438886548dd7 0xa7c15087608cab 0x233646682d292c3 0x258e3fd81ab0f99)) (q (w 0x25963db82a10f75 0x177230cc6190cf9 0x58425d467d8b16 0x504252849892cf) (w 0x2536267894c8933 0x1a2234dc8a10d35 0xc8430ac6ed0c2a 0xba42f548a18ab6)))) (q (q (q (w 0x179a4b5c58912d3 0x117c481496d8a52 0x16ba4b7c4431207 0x16242f549718812) (w 0x25d637786dc92e7 0x25de2f682730bcd 0x1b6a4bcc23305a1 0x144c2f646db8e22)) (q (w 0x25f630c82ce92f7 0x17b24bfc16104fd 0x1c243534981881a 0x260e2c485bc8d4f) (w 0x2546173813d12a1 0x26163e4820d0e79 0x26124c3c1e9041e 0x14542ef498590d6))) (q (q (w 0x262e0d182e69313 0xd2a4c6c2a5101d 0x263e20c841506b6 0x156a4c8c3e70895) (w 0x1c1436549938a2a 0x265e22c833c932b 0x120a4ccc4590885 0xbdc3b7499b825e)) (q (w 0x267e203833c933b 0xcf24d0c3970889 0x108c19e49a38812 0xd6419e49a58842) (w 0x269e23f8417072a 0xb0a4d4c42b0679 0x6ac3f449ab8292 0x14442a18498935b))))) (q (q (q (q (w 0x26c6201833c935f 0x172c2e882710b61 0x26d622b89969367 0x26de403848d1011) (w 0x17424dcc1970579 0x26f614b89bb899a 0x13ca4dfc2690579 0x27062e585cf033a)) (q (w 0x7d24e1c9750a01 0x64c0be49c591e2 0x272614a89c78522 0x186e30d870d0bbd) (w 0xcbc00489530d21 0x151c2a284968d23 0x8a4118895492a7 0x179413985b29397))) (q (q (w 0x5160a28016939b 0x26ca4e7c3c90679 0x16024e8c5cb0956 0xe6c24149d38916) (w 0x92c17349d5890e 0x23ae475814293af 0x276624283610905 0x179a4edc2e90bd9)) (q (w 0x157c19e89dd8812 0x167c2f349df8786 0x125e252849693c3 0x10524f1c24b0529) (w 0x10342bf49e587ce 0x27a61f2844513cf 0x172a4f5c45b0bd5 0x173a4f6c4ef084e)))) (q (q (q (w 0x10524f7c5cb033a 0x50a4f8c41906b6 0xe8c047460b8c16 0x268422549f38736) (w 0x2b416c81009343 0x27de125858693eb 0x16f24fcc7110c5d 0x162c449c5f31126)) (q (w 0x27f648c871893f7 0x1a424ffc5f30862 0x10521b9c36d06e6 0x16c1c14a01884a) (w 0xc72501c4450886 0x16ba502c5f90602 0xc72503c26d0af6 0xf4247bc5fd11ee))) (q (q (w 0xccc23f8483025a 0xe8429c4a09866e 0x140c16685768a73 0x10c430d86ac9417) (w 0x1ab628a84fc8c37 0x17ca4fcc9f90d5d 0x283e3778a0d8e3a 0x10a44d446cd8d9a)) (q (w 0x273e1e189ce9353 0x28461b880dd086d 0x10c436e86ef0d65 0xb7a36ec3710a06) (w 0x492509c26d04e6 0x18d40934a1581b6 0x285e04186358be6 0x1ad42b886bf0ded))))))) (q (q (q (q (q (q (w 0x286643583208def 0x286e3a482b10b81 0x160250ec2170ab1 0x136c50e4a1f8496) (w 0x288629487ce943b 0x1f22511c2970501 0x28862fd85f51442 0x275a512c8b10249)) (q (w 0x1c642f94a278382 0x1c3c515c7111453 0x2892517c5db145b 0x28ce05d8a3181d6) (w 0x1caa51ac30d0ed1 0x1c4438c4a37811e 0x28b42ec470f8e1e 0x1a5e34b832e9473))) (q (q (w 0x1f2426786cd0969 0x28ee1db847e8d9b 0x15fa51ec5650b95 0x29062048a3f8a0a) (w 0x1c3c2ef4a438826 0xd2c521470f8be6 0x29161db83ae9487 0x17cc16a86190e41)) (q (w 0x29263468a04948f 0x1c84339c68f0ce5 0x1da2525c5f30502 0xcc20a4a4d85ee) (w 0x290652080338826 0x290a282c5050b0d 0x283c3764a419482 0x23a521c5570ddb)))) (q (q (q (w 0xb7c3dc4a4f8076 0x2902528c2e905ee 0xd2c2094a418a86 0xaec2e84a538066) (w 0x295e21289c094ab 0x16cc52cc42508fd 0xe7451f87c304da 0x1f0c19e852b0742)) (q (w 0xc40be4a3f9482 0x296e14782911483 0x2902282ca3f0a09 0x28fe14782910296) (w 0x11fa520c4051381 0xcf452ec3a1073a 0x17ca52fc3e1084a 0x290238fc71f0bee))) (q (q (w 0x1412520c33d1352 0x11fa530c7c314be 0x226c2e04a63947a 0x1eea533c2a514cb) (w 0x1c5c38085c10562 0x29a63a485f30e2a 0x11fc20d87cd099e 0xe741d087cd1442)) (q (w 0x29ae15887489443 0x286e3dd87011435 0x1f145308a210f91 0x29861f0833c9443) (w 0x14f428287c31442 0x288626784b48a0b 0x65c1494a6d8916 0x29c62fc87ba94df))))) (q (q (q (q (w 0xcba539c0ab0521 0x28ac33c46938d26 0xb82515c2d30cf3 0x150c2824a7584e6) (w 0x29de27185ca8a0b 0x294a53cc4050b95 0x3ac16a4a7b884a 0x1f3c47789e085ab)) (q (w 0x1eea53ec7c30bee 0x266253fc5dd125e 0x654279499986f2 0x2a0e096872a9503) (w 0x2a161db83bf090a 0x10da543c0730e55 0x2a0c2444a8981d6 0xcba244c3b7077e))) (q (q (w 0x122c2bf4a838d2a 0x223425a85891517 0x1c5c38287010d96 0x133c2fd87150e36) (w 0x161c13685b2951b 0x2a342f94a8f8afe 0x1f143e487cd0bf6 0xcbc474864a951b)) (q (w 0x12dc2ca82b302ce 0x1c04365888d0b82 0x1c5438d87170e0a 0x1e0c3de8a670be6) (w 0x1f3426785fb0f82 0x1f0c2ea8a8f0916 0x1f2454683410686 0x294c20d87490f8a)))) (q (q (q (w 0x29ec3e1833d070a 0x23a6158831c8c97 0x294c20d889b0b71 0x141447785e70b12) (w 0x1f3426785fb0f86 0x1f3c3e287c914f6 0x61c270464b8c96 0x1ee244dc4b50976)) (q (w 0x28d607580dd146a 0x49a325c53d0c95 0x299e34f86ef0c66 0x35c546c0730766) (w 0x2a4e18f87ba9523 0x112a35ac6bf0d69 0x22743e44a9581fe 0x1b3636687c4952f))) (q (q (w 0x294a54bca970f89 0x10843254a998812 0x1084529464b94a6 0x2a7653587ba9537) (w 0x179a33cc67905a1 0x2a862d28a9f88ce 0xebc507ca0f0d3d 0x17cc4fe84349547)) (q (w 0x179a552c0e113fb 0x150c3254aa791de 0x10d2554c3e10c97 0x1c6438886af01ba) (w 0x37c1b94aab8be6 0x177421884350b2a 0x1c5c388870d0d5e 0xd041a187150e32)))))) (q (q (q (q (q (w 0x1e0c3de86cd0be6 0x1f143e485f70f82 0x11b43df876914a2 0x122c1e9844d08b2) (w 0x2a9c3e7850f0afa 0x14f4282864b0af2 0x1abe3e18aa9067a 0xb7c173810f0205)) (q (w 0x2ec31b88808e33 0xcfc39084170d1e 0x1c643dc86cd0be6 0x1efc3e485f70906) (w 0xa9432481668c6f 0x170425b86bd0566 0xcbc38086cb0d2a 0x1c6c2ca87170e0a))) (q (q (w 0x17cc54b83410e2a 0x18dc20d87490d9a 0x1e0c3de80170032 0x1f1426787c10f0a) (w 0xfac357833d070a 0x2a9c3e785f71552 0x1f243e185050af2 0x122c2be850f0a7a)) (q (w 0x1cc49e432f8c96 0xf1405d872b0c6f 0x1a562fb847f082e 0xa5c15282910f6d) (w 0x1c5438b87010b82 0x106c20887490be6 0xcbc005834b0d2a 0x2a9c3e785f70afa)))) (q (q (q (w 0x133c282864b0af2 0xcf43e2853d0f92 0xf9c35787c31552 0x295c3e6432f8c96) (w 0x192c3e18579065e 0x106c54b432f8a7a 0x1abe3868a7e8d2b 0x1da422683d31555)) (q (w 0x1f0c1f0833d08da 0x49a365c64b0f7e 0x1ba443a46cd80e6 0xf142f987150e2e) (w 0x29a2382c47f076e 0x1f3426787050836 0x1f243e2857b14ae 0x1c563e183e1067a))) (q (q (w 0x105c34f833f0765 0x24f438e80bb0dde 0xa7c190469f8be6 0x1a7e039869e8e2f) (w 0xedc1e287198e56 0x1f3238ec47f0e37 0x1c7420d8425152e 0x1b2c38a85810b12)) (q (w 0x192c3e183e1067a 0x192c1f3832f0a7a 0x29f42fd87cc865f 0x141429e87c9065e) (w 0xf3c54383b2865f 0x50424b4505876e 0x95609f8254892f 0x16ba0bdc13b02f5))))) (q (q (q (q (w 0x12ac2d845af8956 0x126e0a0849a8b63 0x712129c13f04a5 0x4f40e141c5827a) (w 0x5fe09d817e8387 0x9422d6c4ab0b59 0x12ac4614251827e 0x16ce25585b28d97)) (q (w 0x13c229bc4a90a6d 0x129c27944f1894e 0x14ee254853a89e7 0x13d229ac4a90a69) (w 0x4fc46444f5894e 0x1e1625589708e2b 0x281a461c14112a5 0x10344e648c98956))) (q (q (w 0x6ce09a81b292a7 0x1372446c5fb1119 0x128c2cd44dd893e 0xdde19283768b37) (w 0x137a0dac1350369 0x127c27044df893e 0x1676251859c89c3 0x8f22ccc4a30b31)) (q (w 0x4dc11c423d826e 0x59e09981668473 0x148a293c4a10a4d 0xc9c1ed45238942) (w 0xf7619383dc87b7 0x5aa0d8c1350361 0x4cc0b4416b8266 0x124609c849082d3)))) (q (q (q (w 0x124a247c139091d 0x4dc11d44938272 0x25c62348a088477 0xdca4abc13512ad) (w 0x11dc4ef4373864a 0x247649f891c939b 0x22494c5f91251 0x183c004460d8c1a)) (q (w 0x181630280088c1f 0x22303c6070011 0x18e40a140098c12 0x18e631d81428c13) (w 0x50a31dc63d0285 0x19040a1463d8c7e 0x17ce39085f28287 0x1872314c7110c51))) (q (q (w 0x1afc311461d8dde 0x18ae347862a8c47 0x191231fc7090d81 0x1c2432646418e12) (w 0x193638586668c8b 0x18e2302c70b0c09 0x1bfc36946398e16 0x181e37f86068ccf)) (q (w 0x1a4a31dc6ff0c75 0x1b9c004468f8dfe 0x18f6373863c8013 0x1aa2349c6bd0d31) (w 0x1af430646998d7a 0x1aa635e8a828c1b 0x5a307c6810c1d 0x50400b413b8276)))))))) (q (q (q (q (q (q (q (w 0x4c609880168283 0x5a09ec13d002d 0x51c00b413f827e 0x1a063ca8016828f) (w 0x5a35ec79b002d 0x1eb400b46bf8f42 0x1b4e3d480168d83 0x5a373c767002d)) (q (w 0x1e9400b46ef8f62 0x5e39480168dff 0x552007c00f02a9 0x540aa40138026) (w 0x5561948490802b 0x124a247c329091d 0x12740aa44918652 0x123e24e848e82ab))) (q (q (w 0x126a248c49d0921 0x12944614493894a 0x1c2620288c88937 0x2302385c4ab12a5) (w 0x17ec43a47118bf2 0x1ca61e489cc8e43 0x15fa197c543065d 0x1d9e19784971532)) (q (w 0xcf43b387c314c1 0x246434e47678f86 0xcbc24b857e8d3b 0x1e6e18b85ba8f2b) (w 0x241438085590bb6 0x283451488911282 0x4c007813e8f43 0x1ea60608a4a8f4b)))) (q (q (q (w 0x10e23d6c7b7054a 0x21d607587b186e2 0xac4460c2ef0639 0x92c43a87b89187) (w 0x89c45786b50f5a 0x1f1c24b85810e92 0x1e541e987bf065e 0x10d407087688f5b)) (q (w 0x2812464c44d08da 0x1eb43e649538562 0x273648c8a288f5b 0x11344efc37113fd) (w 0x27041e983c308fe 0xcbc3e387670f86 0x1efc3d68795084a 0x1f242978aa68f2b))) (q (q (w 0x1f0c2fa85fb0f9e 0x27fe53887ce8f5b 0x1f343e18a5f154e 0xcbc24b857f0f5a) (w 0x1f223cac7670f2a 0x11ac23f83c30e0a 0x1f3419b87c3151e 0xcbc3b387c5092e)) (q (w 0x1eb61e185488e0b 0x2a4a503c3c3152d 0x16e426685670406 0x17cc448868d0e02) (w 0x1a5429785ed05d2 0x1f0c547846b140e 0xcbc3b38337092e 0x1c1420d87cd0b12))))) (q (q (q (q (w 0x135c47546958f2a 0x29ec34a470589aa 0x11b452685dc8d2b 0x1640e14a07889a) (w 0xb8416f814f1413 0x2936477870b0b66 0x294600680ab1391 0x297e00880af12a1)) (q (w 0x2932530c8910d05 0x28b45034a4d8f86 0x23bc3e78a4d0f72 0x162419783370f86) (w 0x1eb423f4a4d8af6 0x1a541978a4d0f5b 0x10d2526c7670f2a 0x1c3448c85dd110e))) (q (q (w 0xf4c3df88911452 0x2322534c44d0f9e 0x1ee4503870d11ba 0x1f3c1e987bf14d2) (w 0x1bb6376855a9193 0x29342cf88c90f59 0x15ec2c4832f0ece 0xa423d6c7950d2a)) (q (w 0xa5c4b288c98822 0x106c44887010b7a 0x1a542bd85890f9a 0x1eb421287ad0f2a) (w 0x1f342fe87ba8b7b 0x1a542cf89fe8d2b 0x25964fc81268f5b 0x16f24ffc60d0cd5)))) (q (q (q (w 0x4022dec7950f5a 0x2a3c2f682d9021e 0x29642c380ad0f86 0xdec1cc8395090a) (w 0xcdc24b89a10886 0x16f419783e708b2 0x1cc09445bd8ece 0x1e5610b81428ecf)) (q (w 0x161a3d6c40313cd 0xed24f3c581080a 0x1ad45084a0794ce 0x14fc3e44a4d915e) (w 0x25d453ec6ad14d3 0x122c3e78371141a 0x104a53fc7c70f7e 0x29fc3d64a83898e))) (q (q (w 0x1f3a53fc45708ce 0x13f42898a9f14fa 0xdc42458a0d12ea 0x29f42048a8294fb) (w 0x29fc3e38a030f7e 0xcbc2de87c3067a 0x1ab44ba8a0c94fb 0x2a8a541c7c70f92)) (q (w 0x1efc1b88413067e 0x102423f83b71406 0x16f453e857f14fe 0xcbc3e387c3067a) (w 0x29fe4fc843894fb 0x17ac543c1e30a6d 0x29f254bca9f1527 0x29f63e1833d07c2)))))) (q (q (q (q (q (w 0x10da54cc2ff0c21 0x114407085df11ca 0x168453b4aa385ee 0x2aae2288a109553) (w 0x13f4545c3d31515 0xefc4504aad8872 0x1d24395886b0562 0xc82450c7bb025a)) (q (w 0x12243b44aaf94c2 0x2ac62288a4c8913 0x1b12559c48b0b0d 0x1e405e81550c1e) (w 0x49c09286ad00fe 0x1adc35988a512ea 0xdc422880dd1422 0x1cc50783b0956b))) (q (q (w 0x2ae60968484956f 0x1caa55dc46d078a 0x11b45428abb156e 0x1ef43a48ab50ed2) (w 0xdc43e485690f06 0x29f42de84ad0f8e 0x62411d4a85865e 0xc8444485c0956b)) (q (w 0x5400789349113 0xf4c2c14ab78026 0x2a1255fc227157b 0x2822542c5bd0a7e) (w 0x17b417082df0a66 0x299c1d84ac188d6 0x28d4561c07314cf 0xa961528892958b)))) (q (q (q (w 0x1cac2f683711589 0xedc1e2839d158b 0x1f3c235832f0f8e 0x299a563ca7d150a) (w 0x1a42564c073077e 0x7405e83f509b2 0x10dc21c85c300f2 0x23743818127024a)) (q (w 0xc74341868710ee 0x17b42c482e9146a 0x1ef43e087c3154e 0x1f3c23583850f06) (w 0x170e1588a7d150a 0x1a0c46e86d91559 0x144c17485e3063a 0x28d61258ac08bc7))) (q (q (w 0x13f411383d31565 0x237436c82d10872 0xbbc18e86830cee 0xa943db8a350f72) (w 0x3742f185eb0b12 0x170c28988a10ed2 0xac4242841b06e2 0x1d243e687c70f76)) (q (w 0x29f42358ac708fe 0xcbc3e48a850f9e 0x29622e1c5bd0a7e 0x11ac2e189e1073a) (w 0x170e53e8a850f9e 0x274a2f1c1a711d5 0x145438748a1844e 0x28d6113889e93a7))))) (q (q (q (q (w 0x110a542c5150dd9 0x2ace1ca8aad87ce 0x29f42e187bf08b2 0x122c29f8a829583) (w 0x2b1e3e187cf151e 0x17b42c482e911ed 0xdac1cc8ac7154e 0xf9c3a484430562)) (q (w 0x1f0c23f841b0f76 0x116419b85bd065e 0x1f3453e85c30f7e 0x644147432f9582) (w 0x2b061e9844491ef 0x2acc52c4ac781ae 0x1efc1978ab388b2 0x1062197ca7d0b86))) (q (q (w 0x10a455445c38692 0x2b2e2ff87ba94fb 0xcbe2de8a69065e 0xdca2dec9050bb9) (w 0xcfc1d74a6987b2 0x2b3e52687c6959b 0xc72568ca2d0bb9 0x1774389868d153a)) (q (w 0x162c3dd8ad3925e 0x1f2c3e6844d0f9e 0xcf42338469065e 0x101c4e04ad58f86) (w 0x2b543e1833d081a 0x14541b8861a95af 0x172c26184128c37 0x1034201840715ae)))) (q (q (q (w 0x2b5e56a87c3067a 0x29ea56cca611409 0x101c56b8a770806 0x2b543e1833d081a) (w 0x2b56530831c94ef 0xc7256bc8d70769 0x29ac1904adb90f2 0x24bc20285ea95bb)) (q (w 0x2ec18e841505d2 0x22441588a250d06 0x1da43dd874901ba 0x29dc3e1833d12e2) (w 0x2b8605d8a2495bf 0x104a56fcadf0f99 0x4b44354ae3959a 0x1a344a9874895cb))) (q (q (w 0x114418085dd0e26 0x120a4a9c58b0f76 0x2ec20b4ae794ee 0x22de11388b695d3) (w 0x1eec575c2b113f5 0x1f0c210833c95db 0xba456a4adf95be 0x16242b84aef8bd6)) (q (w 0x2bbe57787ce95e3 0xf4c579c53f14a5 0x2bde039863495eb 0x16ec2b884af0a09) (w 0x12343e344af8b16 0x17b42c485290ae2 0xba425787cf0bd6 0x1c0437986a1063a))))))) (q (q (q (q (q (q (w 0x224451488af0d06 0x12bc29f87c4895f 0x1eec57a87490562 0xcbc3e58a7708fe) (w 0xac45758aee895f 0x106c20487490f76 0x1f0c19e8adf095e 0xcbc3e587cd14ee)) (q (w 0xcc0538934895f 0x111402d8505882a 0x2b7e1ef89358886 0x1efc53b87c3067a) (w 0x1f0c19e8421095e 0x148428f88ea895f 0x12bc2148ae695d7 0x29ea573c7c3067a))) (q (q (w 0x14fc2b085cb080a 0xcf4214847f07a2 0x158453c4aef8f86 0x150c5208a7a8ac3) (w 0x290625787c30a7a 0x29e62e782971409 0x4b435a8aab0ed1 0x12bc53b8aef115e)) (q (w 0x28f45434ae795ce 0x1f3c2d485e70bd6 0x10a453b847f15ce 0x1f1c3e1833d095e) (w 0x492520c7bf1482 0x2a4c2f34a8781ae 0x2902573c5a91527 0x29dc257842915be)))) (q (q (q (w 0x179a520c7c3067a 0xf4c20a4a778b52 0xa5c2c485ce95df 0xbc443e4af58bba) (w 0x374228843495f3 0x29460588a5095f7 0x23bc3b489530f9d 0x1efc52087c308da)) (q (w 0x2b724a9c32f0f96 0x1a3456ec7bb10d6 0xf141e187c90be6 0x16ba57ec7cd1482) (w 0x2bf423f4aff84e6 0x2b724a9c7cd12a6 0x1bdc2184add825a 0x2bf601784188def))) (q (q (w 0x1f2c20d8aed0e91 0x17b2576c7cd065e 0x121257fc5e715fe 0x2bfc520846b073a) (w 0x2904235832f066e 0x254e4a98aed0f9e 0x1eea55bc7c3156d 0x11cc19e4aed863a)) (q (w 0x18443724b0188e2 0x2bfc20389dc9607 0x2c1628a85d893bb 0x2c1e19f83d30825) (w 0x105c20980ab07dd 0x148e37185229613 0xc82585c3210f75 0xf842bf4b0d8406))))) (q (q (q (q (w 0x169c2c04b0f8b4a 0x2c461cc83828b4f 0xdda589c2790471 0xdde1d983af0092) (w 0x105a2e1c0cb0b85 0xe2427e4b15867e 0xf9c49a43898722 0x199e33386e2926b)) (q (w 0x104a58bc6110dad 0x162c5824b19868a 0x3fc1be8446960b 0xb9c18581c29637) (w 0x16cc3658a3e963b 0x2c7e07d82e0947f 0x105a590c2730b65 0x9ac1294b238692))) (q (q (w 0x2c9e17382e3164b 0xb8a594c2270501 0x2cb60e08b2b81ee 0x1eea597c9cf0909) (w 0x3ac21c4b3185e2 0x160c06b88f89667 0xabc38848f9888a 0x144c2b34b35842e)) (q (w 0x297e0588a5e966f 0x29ae20d8a6b13f5 0x1d243dd892f11d1 0x17cc34687cd11d3) (w 0x14543e34b3988ba 0x21ac3e2855b0a86 0xcbc1db83cb0e42 0x2cf610981429677)))) (q (q (q (w 0x2bac15782170635 0x177c2ee85970b2a 0x23a656e88e8967f 0x2b761dc851f0aad) (w 0x2d0659784210905 0x11fc1e483c31481 0x1f2447484829687 0x17cc3468a6b1686)) (q (w 0x1f343e787cb0f76 0x113422e8ad2968b 0x1f2c2c587bb168a 0x2c22569c7cd0f9e) (w 0x236a5a3c33306b2 0x2c224a9c9530846 0x2cda5a4c333068a 0x16ec2ec8203099a))) (q (q (w 0x1a3438189050642 0xac42f988ed1452 0x162c4a9847b0e92 0x11343e687cf0f96) (w 0x12bc5a3848692a7 0x23a42ee892f08da 0x28a4535868d120a 0x11344a987c90be6)) (q (w 0x1f2c2c58ad3168a 0x12be3dd87cf0f9a 0x1bc44358a9d1105 0xcbc3dd8b3b0796) (w 0x220e53088e88de3 0x2d0c3e486f10902 0xcbc21187cf0f9a 0x1bc42434481895e)))))) (q (q (q (q (q (w 0x108c3e688db0f92 0x1bc63e784af065e 0x2bba474cb390901 0x24f44ef892f8176) (w 0x1cac039853d0f8e 0x23a43df8475025a 0xcbc21183330662 0x1204378844d095e)) (q (w 0x120444187c88903 0x15d2240c7cd0de2 0xdac22344af87a6 0x1aa42c78b3c8de3) (w 0x13644ac88930642 0x1eec50d82b109b6 0x22443c187bd0f82 0x17cc34688ed0e06))) (q (q (w 0x1f2423f841b0e92 0x120457f852f073a 0xe1419b87cd0f96 0x136e2978afe89b3) (w 0x1a7a26cc4d91481 0x11fc1e5872b076e 0x136626c84231107 0xf541ec80bf06e5)) (q (w 0x37421a8437024a 0x23a63c187c10e92 0x1efc45789070d6a 0x11bc22d834d0ed2) (w 0x1f0c26c844d11de 0x2b3a26cc7cb0902 0x11bc3b4844d0a7a 0xcbc4ec845b0f7e)))) (q (q (q (w 0x1f124a9c48109b2 0x29343e385430e42 0x1f3424383b70796 0x1efc2378769089a) (w 0x136419789d908b6 0x1f2450689410902 0x1364197842312a6 0x254e125828e8e43)) (q (w 0x2566449896b0639 0x17cc34687bb0562 0x1364441832e92d7 0x220e49183b089b3) (w 0x136420d896b0e91 0x10d226cc4810f9a 0x246406e8a25125e 0x1da423c844d1452))) (q (q (w 0x136422d87bf08de 0x2552240c4810e42 0x85c05e80bf00f2 0x49409381d105f2) (w 0x1a34452831d0642 0x18ec32781b289b3 0x1c861a384168367 0x952497c52f0bcd)) (q (w 0x25ae14a829304d2 0x26ca50dc0cb1645 0xe6c4384a6b881a 0x13ac4d94871880e) (w 0x13944d94a9d8666 0xdac21d8ae2959f 0x2b4e178831c8877 0x5ea571c2f1063d))))) (q (q (q (q (w 0x132c01881930516 0xae42e64aef882e 0x2bbc2e84b238b56 0xc2c2f64b37868a) (w 0xc1c2f54b398a5a 0x2b41294b3b8b56 0x1f2259ec2df05c6 0x2d1626684eb0aae)) (q (w 0x1a40398067146d 0x80c09481bb0382 0x144c2ae80bb0a22 0xd8c5a287c9082e) (w 0x1334275835d06ce 0xd8c4d94a378902 0xf145204b4b8666 0x1f0c34f8b4b0e56))) (q (q (w 0x1a7e240847f076e 0xc0449485510bbd 0x24a6448870d0f76 0x2ec51b8a150f71) (w 0x1f2449484170876 0x1f3c4d98a9d06ba 0x126422e8769089a 0x1a8448388910dd2)) (q (w 0x11645208acf115e 0x12043df869f08ae 0x19140d84a378f86 0x14545a24acf8c12) (w 0x26cc54e87c91252 0x1da422687cf0f8e 0x290444886e908ba 0x1efc34f845708b2)))) (q (q (q (w 0x1a7e51b87c30902 0x1efc34f845b0e39 0x29041e587188e3b 0x116c23f83b70e3a) (w 0x15c234fc7bf0d3e 0x221238ec8ed0dea 0x109434f492980e6 0x92414a469f8902)) (q (w 0xae42e74a378192 0x2d3613985b0968b 0x2902273c4e714a9 0x16c25a7c333066e) (w 0x295c5a8c4f30296 0x2c241ae853d0a86 0x1a7c21687c31366 0x29625a9cb4f0902))) (q (q (w 0xd7452088ef0e36 0x10b45848b530f86 0x1c6e2408b4f0d3e 0x14ac2f682e915d9) (w 0xa5c3e18a4111de 0x286650c87ba9483 0x113423788e90ed1 0x29041a68b4714b2)) (q (w 0x22bc34189070d6a 0x1f2c34f842d1122 0x2d4c38d84810ba2 0x23a61db8acc8e37) (w 0x122622684510911 0x12244ef856b0bb1 0x2a0c374870d0aae 0x1a7c1b887cb1122))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c3e387c90a2a 0x1f0c4d984cd09c6 0x12263e78b4f0902 0x2742271c33f1611) (w 0x138c25a856b899a 0x1f1424688ed132a 0x1f1c3e5842d0912 0x2d3c240869f0e36)) (q (w 0x29644748b088913 0x10b424088af0d42 0x1a7c38d87c706e2 0x1f0c24488ef169e) (w 0x2962474c48109ca 0x2bbc477833f148a 0x1f0c45786a11692 0x1f1c1b88493085a))) (q (q (w 0x1744244869f0e36 0x149a474c48111d2 0x15340e7889b0cce 0x13f42818355071e) (w 0x265436d83af096a 0x22bc4768a290d42 0x23a43e2848d09c6 0xdc45a784890baa)) (q (w 0x16d43e0871b0f8e 0x1f2c34f842d0902 0x138e1ea8a688913 0x122624484250901) (w 0x104a333c6f511d9 0x2d12325c64b06ba 0x6ec16f469f8b46 0xfb42c3471b8496)))) (q (q (q (w 0x226e11085668f8b 0x492474c1e30bd5 0xe642214a418182 0x92c1704a458742) (w 0x2a0e29885e894d3 0x29642438ae508e9 0x10b444886e90aba 0xd8c2668331169e)) (q (w 0x1204244832f0856 0x1a0c50287ba959b 0x1174572c7691122 0x1f3c56687bf08fe) (w 0x10ac2e7829706c6 0x2bb62408489065e 0x2964243812d08e9 0x121c0968ae4968b))) (q (q (w 0xa5c57683bf0e56 0xd8c3e7842b0b9e 0x2bb62408489065e 0x2b341df8b450e55) (w 0x10ac1988b4f085a 0x1204244832f06c6 0x117444886ae8e57 0x162439587bf08fe)) (q (w 0xd8c3e7842b15da 0x1abe2408489065e 0x1ee2395c24b14b5 0x10d406b82e11662) (w 0x10ac20983d30af6 0x1ad43df8481065e 0x1c342ee82e9115e 0x2b3624485891122))))) (q (q (q (q (w 0x2b341ac8b450e31 0x1abc2e58331169e 0x1204244832f0856 0xbdc3dc47198f9e) (w 0x117428280ff0ed2 0xf9c49a843b0896 0x22bc38686a10bba 0x16243e787191122)) (q (w 0xcbc21586af0b96 0x2c2a21dc4810912 0x1a0c38685d90aa2 0x172c2c487cf1122) (w 0x10ac35785d1052e 0x10ec2408489065e 0x92c3d487b68877 0xbc43dc82e1044e))) (q (q (w 0x45c3a487bb128e 0x236c57284890222 0x17442c482971686 0x10ec3e484eb0b96) (w 0x1204244832f0856 0xd8c52c443b8f9e 0x14162408489065e 0x1a0c23f83cb1431)) (q (w 0x14142e882971122 0xcbc215843b089a 0x2d0a282c4810912 0x1f222a8c32f0856) (w 0x10ec22685510a0a 0x1ada21dc4810912 0x1eec06e843509b2 0xa5c3c187bd0f82)))) (q (q (q (w 0x11bc3b484eb0f92 0x1d2423f845b0f7e 0x167c2e785cb06c6 0x1224197842b0876) (w 0x172c32583d30902 0x1224197842b0b3e 0x13ac2a4843b0902 0x10ec2cf85cb09ca)) (q (w 0x1204244832f0856 0x172c1b1847f089a 0xcbc215843b0b3e 0x198221dc4810912) (w 0x2702240c21b0c72 0xcf2244c3330b52 0xd8c2e544d995ce 0x240c53b833c8a0b))) (q (q (w 0xcf42958afe8aa3 0x198638485ee8c97 0x1842357c3d30831 0x12da384c213042e) (w 0x8ea38cc4d702ba 0x1bec2cc478384b2 0xe5c4cf46a98d52 0xfac06484148df7)) (q (w 0x1ee62d0857e8f53 0x26c23e0c24f05cd 0x19a411c4935872e 0x28661aa84b49363) (w 0xfba53bc1af0a05 0x16242ba4acd8802 0x136e19b84da95cb 0xb82573c3370a6d)))))) (q (q (q (q (q (w 0x22444a64aed917a 0x237e46f82d2929b 0x136a325c8ef0c95 0x16ac2e74b0b91de) (w 0x29c6538843a9663 0x10ea5a1c0dd1591 0x10ac4774b459596 0x172a5a7c487090a)) (q (w 0x15942f34b538bc2 0x273c2d4846716ab 0x1a8436f4b578f86 0x16a45ab85ca8dbf) (w 0x2aaa5abc7c3139e 0x2d6e06e8b5992ca 0x2d7621d84250d29 0x2adc5afc221025d))) (q (q (w 0x16ac2f08567032e 0x1f2448e84eb0b96 0x1f0c4778487168a 0x1f3c5ae847f08de) (w 0x25945084ab794e2 0x2adc34a496581ba 0x2b2c3e446958876 0x10ec3e18729156f)) (q (w 0xa0a565ca710f9e 0x2d5c55b4b458ce6 0x1a545658a710f9e 0x119c5624ab78876) (w 0x273c1e7855f0f8e 0x1f342fd87c90a7a 0xedc53887cf156e 0x1efc21d87c30d2a)))) (q (q (q (w 0x29c62e285e68f8f 0xf242d48a3d0aa1 0x2b7c4e743c38786 0x17ec3e787c908b6) (w 0x1a5455b87cd0bea 0x2d743e3843b0f86 0x154620485b08877 0x1a562cb859515d5)) (q (w 0x4ea3e3c0e10869 0xb8a3e4c0310156 0xac43f247cd837a 0x28f60df82e68f9f) (w 0x1f9a55bc0590279 0xbdc2ef4ac58602 0x185630a89929597 0x2b7e07180e70c1d))) (q (q (w 0x2bae15482fb0639 0xbec18e82630bb9 0x814104860896af 0xbc44668ae296c3) (w 0x394074860c919b 0x11b4234833c96c7 0xbac153831c96cb 0x814104814296cf)) (q (w 0xb8c13582e696d3 0x54009878896d7 0x2b143b54b6d8fb6 0xb8a562c46d08d6) (w 0x3c5b64b6f81f6 0x1024200857e96db 0x2dce18685ec96e3 0x17aa5bac1bf05c5))))) (q (q (q (q (w 0x28c11d4b7784d6 0x265e203899696f3 0x2dee22380af0885 0xb825b6c7db16d9) (w 0x133c4444b7d849e 0x225425c4889841e 0x77c2f644b98b82 0x22f43e2489583ba)) (q (w 0x168c2c04b7f8f12 0x2a2c3564b81848e 0xb8c05682de9517 0x2e1606e81269707) (w 0x7da5c3c9030889 0x29ac2e54b8982ae 0x26cc5a889c094d7 0x2d4632e8b889367))) (q (q (w 0x105a5c4c26d04a5 0x11123e4c4130f92 0x2e2e4d0833d080e 0x2e3620c841506b6) (w 0x7745c7c26b0629 0x2e4e14682e69723 0x4fa566cacd082d 0x9b41284b958152)) (q (w 0x176a5cbc5870afe 0xf9c2c34b998a3a 0x15fc13685869737 0x72c4aa4b9d87ce) (w 0x2e741288586973f 0x6f45934ba187ce 0x86430a8ae29747 0x2e960bb82928c2b)))) (q (q (q (w 0xb4a5d3c29f0ea5 0xe8429d4ba98caa 0x2eae1a2833c8a77 0x2eb60b1815b12a9) (w 0x18225d7c93f1089 0x1bcc2ba4bb18c8a 0x2ed632e81f29767 0x1c5a5dbc23304fd)) (q (w 0x12744aa4717841e 0xd7420b4bb98652 0x9bc15e4bbb86ca 0x2d325dec5cf13de) (w 0x106c58a4b4d8bca 0x10541a28b8a962b 0x2c741704b8b8832 0x8a417982ce963b))) (q (q (w 0x14ce29985ec85e7 0x42a5dfc48d1051 0x15ca059c0df0166 0x167c50f40df891a) (w 0x144416b82509783 0x179c2f4839704d6 0x15fc05889a90a56 0x2eba5e1c59f0b02)) (q (w 0x2f0c0a9814d057a 0xc2c2f44baf8b6a 0x9a425387a50a5a 0x173c4f785cb0e2a) (w 0x16042bf80b1175e 0x116422347158b3e 0x2f0e1df855c975f 0x24f247fc8ff03f1))))))) (q (q (q (q (q (q (w 0x5844804bc58106 0x2f1e10788849203 0x2eba38bc5ff0e2d 0xf9c2bf4baf86f2) (w 0x25fe4bf8b5c9793 0x2d763fb80db0ef5 0x155a5e5c5ff10c1 0x44423a4bcd8bee)) (q (w 0x173a5e7c47f090e 0x26fe2c089ef137e 0x25f42f94bd1884a 0x19425e9c2f112fb) (w 0x1b025eac1b10c1a 0x2f5e4208013001e 0x1fc4009800f0f19 0x8042a3817e97b3))) (q (q (w 0x1a7634e83b082ff 0xec25ecc01517b1 0x10342d7469b8d36 0x1e425edc5ed0bd2) (w 0x20140078013002a 0x16044f386ca97bb 0x2f7e1b888008d97 0x2cf25f0c26f05bd)) (q (w 0x26042d74be38616 0xe842a085369303 0x232c2f585e90386 0x23a647485e69197) (w 0x8025f0c26917c1 0x16b25f2c1970326 0x126c2c045ad9302 0x2a8e1b88aa29303)))) (q (q (q (w 0x172620a85c90afd 0x5525f3c547131d 0xeba5f4c6110d8a 0xdc41d84beb86e2) (w 0x2fbe1f5898e97db 0x10c419f8ad70d65 0x2fc60ba829495af 0x125a5f9cb9505cd)) (q (w 0x11d25fac53d0a7e 0x17a24eac48313aa 0x12343ee4bf78b3e 0x2fee1d0853697f3) (w 0x11d255ec5891579 0x27645fec3310666 0x2df4057858297ff 0x17a45fd85ea9803))) (q (q (w 0x332601c27117f7 0x802602c4150066 0xf2c19e4c07810e 0xd945404c09878a) (w 0x1742605c5cd0b9e 0x16c420483331502 0x133c2ac4c0d9816 0x2dba608c20f181f)) (q (w 0x26c5894b6f861a 0x13ac2b34b1384b2 0x305647785ec9827 0x13d2080c05b0201) (w 0x17a260bc5670a7e 0x11fa60cc5ab060e 0x30762d48c1b939e 0xcf260fc371086d))))) (q (q (q (q (w 0x16245684c21879a 0x308e07d844495a3 0xfbc584800d0695 0x17dc28a8a42984b) (w 0x309e0d584fe9487 0x1822614c6cb0521 0x139419e4c2b8cca 0x2c0418885f0985b)) (q (w 0x123444c8a0c985f 0xccc19b83d09133 0x30ce1e985869863 0x294a61ac37110b5) (w 0x95261bc41306ba 0x30e6149828f0152 0xcdc23385370be1 0x1bb610c86ec9877))) (q (q (w 0x30f6209835d0ba1 0xb8417181bd1729 0x31064d28486987f 0x2d324cbc423132d) (w 0x12a429c4b4d881a 0x2a062538a808a73 0x264a571c5f915c5 0x543d249938bee)) (q (w 0x19f62fa867c8f4b 0x2fc24c4c5f71311 0xd845a34bf18196 0x2a7619a8a9c968f) (w 0x2ee2575c5f515d5 0x17ec6084bb98272 0x30f62138c3c9823 0x1222547c937151d)))) (q (q (q (w 0x128c35444898676 0x18562ff86148d53 0x302a5eac13517a9 0x5446174c0b927e) (w 0x22762fd889c985f 0x251a4fdc5f513f5 0x17e45ab49478bf2 0x1a56250869496af)) (q (w 0x1c125d6c1331759 0x17d43d04705893e 0x2b762fb8adc8f43 0x2c12600c24f1801) (w 0x17e44664b058bf6 0x2e8e0088ba2919b 0x2f4a57cc5f915f1 0x17fc4444bd38bf2))) (q (q (w 0x310e0ed85369113 0x16025ecc7f117b1 0x2bf2622c9e70b66 0x5d44b54afd8056) (w 0x251e1808946988f 0x5f2624c48d096d 0x105a12ac255001a 0x19d415a4c4b8696)) (q (w 0x133c43342b58c72 0xf4423f467590a6 0x313619983370806 0x22a627c64702cd) (w 0x2c5c26f406f80de 0x103e20780b88117 0x137e2e6826d0521 0x2c5e42784cf10c5)))))) (q (q (q (q (q (w 0x314642584cf10b1 0x1bba629c3130bd5 0x21140078013002a 0x315e1b8850298ab) (w 0x177262cc4050829 0x10262dcafb11ca 0xe940334c5d86ce 0x318614382de98bf)) (q (w 0xb82631c0a705c1 0xacc4754a099412 0x1b2e12586ca8567 0x125a475c5310bd9) (w 0x92c4a98c4502e6 0x262e06b898a98cb 0x16b629885ad1505 0x2692541c45b0bd9))) (q (q (w 0x6444a94c6788da 0x162c4244c698e56 0x2f5a635c8451082 0x5437788e70b16) (w 0x239e635800f0026 0x802635cb830ddd 0x540a04c6198c2 0x31b6252800f0026)) (q (w 0x4ea637c23f0f49 0x162c42e4c71802a 0x72c5674c7390c2 0x19fe31e867e98eb) (w 0x13ca63bc58b0fc9 0x16c0814c7986c6 0x301263dcb8305c6 0x133c2dd4c7d8af6)))) (q (q (q (w 0x32062a287de98ff 0xf9c0194c838a2a 0x321e07d8446990b 0x264a54ac37d1529) (w 0xb9a301c9890c06 0xc41484c89814e 0xa42645c24b12a6 0x3236018817118de)) (q (w 0x267a601c14f1805 0x267e20a841906b6 0x264a647c4cd1785 0x2b9c2d74c91877e) (w 0x31ea573cbfb17b6 0xd842e8443f887e 0x77c5ed4c7b86c6 0x18e46274c9395ce))) (q (q (w 0x325e1b5844a992b 0x31ba64cc0c90521 0x326e148829302e6 0x32762fa8a2d0cf9) (w 0x2af621a8abd0bb9 0x22bc44886b50e1a 0x17342a885d0993f 0x328e11982809943)) (q (w 0x329615c82bb18d9 0x15442d884050065 0x16c618382e08aa3 0x264253aca75143d) (w 0xc6a653c05900ba 0x3c37f4ca991e6 0x1bfe41c80150026 0x2e0a655c073114d))))) (q (q (q (q (w 0x3c09e4cad836e 0x9bc0c98caf802a 0x1dc2658c2950522 0x49c45c8cb381b6) (w 0x6ac06d8778996b 0x18bc47082cf05a2 0x167c2e64cb7996a 0x32ee24688269973)) (q (w 0x10ea659c0eb1965 0x3743b64cbd8a82 0x33060608758997f 0x2fb43ef4cc382c2) (w 0x7d445988b8998b 0x5e0098016998f 0x4c00a800f0d7d 0x545eb46bf906a))) (q (q (w 0x185e30b8b8497af 0x21425dacbb50be5 0x2e32664c7e502c2 0xd944344b8d87ce) (w 0xd844344ccb86ba 0x12fc61b4ccd86b2 0xcf437d87ad10d2 0x11144d089911996)) (q (w 0x17dc50646fb87ce 0x334604183b4999f 0x7dc0f98047173d 0x335606d8a4099a7) (w 0x22fc25b85891141 0x1c0c30989950b76 0x335e107831e9143 0x33266cc29f0639)))) (q (q (q (w 0x336e008800b0572 0x4a232cc0830cb1 0x20c0934cdd8106 0x338603b860c99bf) (w 0x338e10680711109 0x339625584a70b95 0x339e4c3886b1015 0x33a63888bcb0635)) (q (w 0x217a112c1970449 0x309a675c5ff0bfa 0xa845574ced8a2a 0x11442fc8c5a99df) (w 0x92c2c14c5b8602 0x126c28781c299e3 0x26ae0a789aa99e7 0x33d62fb83bf1509))) (q (q (w 0x49a46fc8df086d 0x2a6267bc0eb00e2 0x1c2437e4a9985f6 0x2fa267cc2630b32) (w 0x5a25f4c58b0b2e 0x175c2ac4cfb8046 0x58425b4cfd8b76 0x7164d581c499ff)) (q (w 0x1802680c97509fd 0x17e456a4d0381ce 0x18ec2914d0585e2 0x18ee05d893c8a47) (w 0x341e28a8d01199d 0x3022684c2f115a9 0x342e243848308d2 0x10da5e1c2191785)))))))) (q (q (q (q (q (q (q (w 0x2af2686c5df09f2 0x180255ec9051232 0x27e45084d0f818a 0x1a0c43b8a409a23) (w 0x34561648a4a9a27 0x167268bc52f1351 0x19043044d1987ee 0x2de1fe80b69a37)) (q (w 0x120a1fec589095d 0x47a257cb2f0852 0x167c2f5411f8816 0x2cbe11986788817) (w 0x31fa68ec203155d 0x3140944d1f8bf6 0x348e1078af89a43 0x12dc25d835309c1))) (q (q (w 0x7e409082849a4b 0x57c0ac8bb89a4f 0x340e0718d029773 0x57c0ac8d298c12) (w 0xb3c1798d2705ea 0x1864339865d148e 0x30c6874d2b8be6 0x25f60d5897c9a1f)) (q (w 0x26a2511c0bb1445 0x34b6242848708da 0x34662b98d190aed 0x184431f86fd091e) (w 0x1f4670448f8c12 0x946058825099c3 0x34be0aa8ce10d85 0x15ca698c6730be5)))) (q (q (q (w 0xf3c55c46678cce 0x34d623785ec9a67 0x120a095c8b10255 0x124c26548b191de) (w 0x22cc0fa4d378a86 0xf1e1e38c209a73 0x1e0a610c1ab059d 0x1e0e16982cf013e)) (q (w 0x303269dc48d1a0d 0xb42606cc0b04da 0x21dc33b8881116e 0x22de075831f0d06) (w 0x34f6138826f0bd1 0x173a69fc2e910f9 0x2c8c2d584f306ca 0x16ac1358bfa9a83))) (q (q (w 0x29844564d43829e 0x169e12185a69a8b 0x16ec2e083f90b35 0x2c0e58185268b37) (w 0x21f26a3c38b0a4d 0x1b942934d49841e 0x309c28186110716 0x35362d58bfa9a97)) (q (w 0x353e51486db0a05 0x18446a8c6d71a49 0x9ac137828e9aa7 0x2ae622e8ab884d7) (w 0x2de26aac0831171 0x33845b44b7984b2 0x133c3cd8c0e9aaf 0x5b461c479b8bfa))))) (q (q (q (q (w 0xb4c47188b89ab3 0x356e0d580eb0106 0xa4a6aec9a90905 0xf144d44d5f8176) (w 0x25ce23789729ac3 0x34b26b1c8a51aa9 0x22ea6b2c469139e 0x1daa5d4c1ab1752)) (q (w 0x27fc11e4d678542 0x2cae0de8b2a93ff 0xb8417381d90629 0x181c31280f09ad3) (w 0x4a445981f881e3 0x189655e862e8c0f 0x22ce5b684ed0fc1 0x27fe09b809f13fd))) (q (q (w 0x35ae14e82150641 0x1822181c67f0605 0x1fc078467f8532 0x16242de40f180f2) (w 0x15ec2be8bd08b7b 0x35be5e2843a9adb 0x1d2a6b8c08303e9 0x1d3a3e7c9610f9e)) (q (w 0x32ba4b0c961131a 0x4c081498d8026 0x1c439e4caf802a 0x35d603887409ae7) (w 0x2f5a504ca0905bd 0x1d44af4bd79082 0xc2c4754d77841a 0x1742858b1091d7)))) (q (q (q (w 0x2c4609d828e8a17 0x21826bcc0750e61 0x20aa6bdc77b0602 0x1b826bec77b01ba) (w 0xbe418e4d7f8c02 0x204c4ef88189b03 0x2d441494d83864e 0x36164528b8496a3)) (q (w 0x21e45024d878be6 0x17cc05d8b509b13 0x89c33c4b51927a 0x36360d58a2a9b17) (w 0xa4a538c52f14e1 0x7d26c7c157052e 0x363c1904d918596 0xdc439d4d8f83ee))) (q (q (w 0x2c00681029b27 0xc744568d7a9b2b 0x3c00a80169b2f 0x1dfc1808866802f) (w 0x366e07587d09b33 0x2162588c13f1621 0x1884063496392c6 0x14b41888bf6818f)) (q (w 0xc8c1928a068c43 0x1aa61aa86a89b3b 0x367e2fe820f19dd 0x5aa586c6831619) (w 0x35226d0cb610c82 0x1a941e04d498bfe 0x10dc27184348783 0x1a96023860c89c7)))))) (q (q (q (q (q (w 0x31526b3cd670efd 0x1b9a5b6cb6d0542 0x1b9e009800f002a 0xc3e188830f17b1) (w 0x1b4a6d1c4650bd9 0x3696009800f002a 0x1832048c0690121 0x1dba076c0ed01de)) (q (w 0x242415b40ef91a2 0xdac2268448856f 0xb560d582d48893 0x3122468c6df0d59) (w 0x36c093490982c2 0x36166c286b69b4f 0x1fea5a1c3711685 0x36a63f987f718fe))) (q (q (w 0x2152139c2730b01 0x1c926d5c7f70356 0x2d426d6c72f01b6 0x3c3cc4b5180e2) (w 0x369200ac0150026 0x209400a4da5907a 0x5e39b8016802b 0xa440ab80bb0cb1)) (q (w 0x22940924659851e 0x20c5c24daf8d6e 0x1cca6d9c7811b63 0x8440fb4db580ea) (w 0x36d641587331b6a 0x49c6dbc9f9183d 0x36ee3d289149b73 0x263a6dec02b13c5)))) (q (q (q (w 0x36fe1498419006a 0x33726e0cb71151d 0x3ac4184dc3914a 0x18c08e4dc58ffa) (w 0x371e05d8bc480c7 0x372643089fb10b9 0x372e3fe81ab10b5 0x217a66fc0d719bd)) (q (w 0x3c6384dc99b92 0x167c6054c718026 0x1e1462c85ae9817 0x1db406e87ec8f0b) (w 0x373601a817c98b3 0x30e26e7c6e90ab9 0x37a12aca5b04aa 0x30e642e885518e6))) (q (q (w 0x374650a88810ee1 0x7d26e9c5151471 0x1dd437348c7918e 0x375604188c68dcf) (w 0x20aa66fc90719bd 0x162c44e4dd79312 0x376e03a873e9bb3 0x317a0cfc19f18b9)) (q (w 0x7a467341e583ca 0x1bee25386fa98bb 0x300a187c30d061d 0x17fc5e14c0384de) (w 0x137e15c84de9787 0x29d262fc0a918c5 0x17fc4564a75847e 0x303e2fd8c0e915b))))) (q (q (q (q (w 0x2d2a54bc467152d 0x127c0454b4b866a 0x16b60a785ac8117 0x2b3a626c4011899) (w 0x4d463a4acf826a 0x2fa609c8be898c7 0x148a63ac1d91961 0x128458145238942)) (q (w 0x272e09b89ca9607 0x319221fc43f05c5 0x24fc6064c658296 0x2cfe2ff8b3e981b) (w 0x2d2a54bc5a5152d 0x128c5f4436186c2 0x2fa62fe8cee9697 0x2132542c5f71509))) (q (q (w 0x2b3261cc85f1872 0x11fa566cafd005e 0xe044d74afd88b6 0x32c607087808703) (w 0x339e53289fb0ce9 0x47e234811f0905 0x303a677ca150f01 0x7a42a44ddd8a2a)) (q (w 0x1ddc07088269bbf 0x378e124813e9bc3 0x2c5a4d8c0091361 0x10ea673ca6519ce) (w 0x151c21d4de58a8a 0x339e6738dc89bcf 0x8026f4c5950d2d 0xcfc5744deb810a)))) (q (q (q (w 0x37b6246885a95d3 0x1d0a6f7c04f159d 0x2afc3e34df180e6 0x19de33b88dd05a2) (w 0x108c5ff8ccd090d 0x26644d28a52957f 0x52c6ac4bff87ce 0x356606b86cc999b)) (q (w 0xbdc6f9c0db05a1 0x2c6658c833c9beb 0x296a6fbc1ab148d 0x1cc3a048f791ee) (w 0x37e61248c9894b7 0x284a488c0c91221 0x1b2c622895303fa 0x2606125849b1302))) (q (q (w 0x289c24b8a751889 0x271c4f14a758496 0x3244e449c78496 0x1b2c5884dfb8492) (w 0x2c44b54b118282 0x2f944a9496b852a 0x3fc02a8caf02da 0x22ac17383070616)) (q (w 0x2ed26fec24b037a 0x257a6ffc2e30346 0xb9c17081a305d2 0xb84124813c92bf) (w 0xac43af4e0185c6 0x381615882c09c07 0x1112703c3e10b05 0xc347004e0988ca))))))) (q (q (q (q (q (q (w 0x20243d888009c17 0x18ee034863a8f63 0x1a960a1801d0d49 0x1f12706c4650efd) (w 0x298416047c5849a 0xccc2008c4a9c1f 0xa5c5a8440187de 0x1d4a5a8c20d1c1e)) (q (w 0x22644044c4b8562 0x1fa2708c807101a 0x10044c74e139462 0x38561b88cd08803) (w 0x2562528ca51131d 0x38024acc8910d06 0x2c453947cd8f9a 0x9b61368b7694e7))) (q (q (w 0xc4a53aca751621 0x2bc2c34b1184de 0x123462b4b77815a 0x30ce1138c329c03) (w 0xb4270bc0c91719 0x1a2c33d831d146a 0x28d64748c528d17 0x105a629c6cb1915)) (q (w 0x345664e19806a 0xcc42958aa6959b 0x386e0de82e6954f 0x295a2d2c5a51c0d) (w 0xfac2c345a18b42 0x2f94161424d849a 0x2c761248b1c97cb 0x4c07c831100c5)))) (q (q (q (w 0x2c8c52a812f0172 0x109467240138022 0x2e61bd844280c7 0x111a591c28b0ba1) (w 0x7da1bdc37b01fe 0x2e45014e07841e 0x3876604812e8173 0x301270fc0c10505)) (q (w 0x58445f4e21814e 0x26941f389989c47 0x389621088fd0c96 0x21a2713c3011311) (w 0xaf449f4bab9756 0x1f82714c153029a 0x1ff2715c72d1786 0x1fd43fb8e2d9c4e))) (q (q (w 0xf8453d4e2f8eda 0x102a554c4251552 0x104a718c59f177a 0xe541c14e3386b2) (w 0x38de41e833c9c6b 0x2f42560cac10dd5 0x25843e94bd18af6 0x17ec2fa88609c73)) (q (w 0x216c60f88309c77 0x32c665888309c7b 0x20a21bfc39706fd 0xac20b43979bae) (w 0x3554414402f805e 0x233434181ab10ee 0x2a8a466c5f9063e 0x202440885150bee))))) (q (q (q (q (w 0x2a8e405876f1002 0x1d8a6ebc0830875 0x17dc42f4e3f8182 0x3043ab4e418bea) (w 0x3ac21a4e438fb6 0x30414f89289c8b 0x1fa43a6872f0432 0xf4c4ef4929825a)) (q (w 0x22044fc8e449c8f 0x1cc34e8c1e9c93 0x20e439b80eb06e2 0xedc4e783cf104a) (w 0x1a6e34d89928e6f 0x22144004993877e 0x393604189009c97 0x237a727c7df1096))) (q (q (w 0x237a728c37101d6 0x394e1b880e105ee 0xe5a72ac0c11461 0x2aaa72bc80105e2) (w 0x1fd43b68e2f11ca 0xf4c5524e598ffa 0x362c64f4aa594a6 0x39460d58e50993f)) (q (w 0x32dc6aa82270c49 0x17e417880eb0106 0x32de7288cbc8c4b 0x20c4a188e31969) (w 0x358c35b48e39966 0x14fc52983d3086a 0x10ec2268bfd01d6 0x238c3b849438a82)))) (q (q (q (w 0x150421d89431052 0x216c4938cb691c7 0x238c4188811089a 0x27e454448e38a7a) (w 0x23324a1c3711172 0x1cec07582f1041a 0x233604189431012 0x6ac17885f91aed)) (q (w 0x233441488010e66 0x1d0c1068cc6919b 0x233441888111b96 0x121c21d812d0106) (w 0xb1422687370a82 0x344c66c473788d2 0x238c29e8736919b 0x238e4ef873a8e6f))) (q (q (w 0x294a46fc37111bd 0xbc464f49439c8e 0x3ac64f49f981d6 0x23fe0b088fe996f) (w 0x52663c44d196d 0x38f2689c2230442 0x13b452a4d63939a 0x307c17888089ca3)) (q (w 0x396e5148919193e 0x396a58cc9371631 0x1cdc720844d01d6 0x396c5168e569cb7) (w 0x396e39b8e41089a 0x327e17b80e1193d 0x390422689f91015 0x27e43b74e5d8e6e)))))) (q (q (q (q (q (w 0x1cdc720844d193e 0x2a3c19f8a6c9cbf 0x391440383d30826 0x11a466382f10a86) (w 0x396c2268e5d1cbe 0x23b44ca8a291232 0x121a536c7371c82 0x27e44074cc78796)) (q (w 0x1cdc720844d14da 0x54c2528c4494db 0xa8c0ae82829cbb 0x39861a183729cbf) (w 0x209c349834106ed 0x14842cb85430286 0x177c2ee832b077a 0x24143508b35167e))) (q (q (w 0x17cc51488af0d1a 0x208c40984f7089a 0x20ac72082f10f2e 0x1cdc72d8801105e) (w 0x30b42e5437794da 0x1a4e234846d19ca 0xf4c20a80bb1c25 0x113465b82f11c8a)) (q (w 0x29b61628a291232 0x2bba312c6251bcd 0x2702577c5d10a8e 0x239460f49c199ca) (w 0x17e440548e59312 0x1cdc5368c2d8bee 0x172c25f857e94db 0x32de060876a897f)))) (q (q (q (w 0x384e571820f1bcd 0x103425fc4bf0825 0x1a347094e5b8806 0x11342a18e570e26) (w 0x29b439b88011056 0x2ff456889c09c27 0x1cdc41585f7089a 0x29b4709880105e2)) (q (w 0x86457c4e1386ee 0x399609687331cc7 0x8642c4894b19d1 0x31ec39985cb052e) (w 0x39942438c0906c6 0x1134709846916ca 0x20ac2fb882506ee 0x29b440082f10e6e))) (q (q (w 0x150c6588d6286ef 0xddc43085ff089a 0x150c42d494b8e6e 0x2c641e98a6d93be) (w 0x11344a5846908da 0xddc43085ff1062 0x252e1bb88110e6e 0x11345fe8aa50f01)) (q (w 0x218440885ff1062 0x252e1bb894b0e6e 0x1d0a552c12d198d 0x17fc0968cab9956) (w 0x121c6048caa998f 0x21244a58469198e 0x218440885ff1062 0x219a1bbc3770e6e))))) (q (q (q (q (w 0x189455147379c76 0x18962a1844d0a7e 0x1a14482853f1cad 0x20043b882b1140a) (w 0x150c312882f0ea6 0x18961bb8425089a 0x20e430d853f1079 0x20142a183d305e2)) (q (w 0x18946338825126e 0xddc212891b089a 0x246c64f876e8c4b 0x252e212891b13f2) (w 0x1d4c40082b11a11 0x246c226894b105e 0x20f24a5c377084a 0x277c4a688390a7a))) (q (q (w 0x20d43ab83d30562 0x209449b8845100a 0x246c312894b18ce 0xddc212841b089a) (w 0x252e6a4843a8c4b 0x260a4fcc3710d59 0x1a0c34386770e06 0x249c2fe82b1063a)) (q (w 0x32c43c08831089a 0x319c43387631022 0x21241bb841b084a 0x391c54743778c4a) (w 0x19de42d8625892e 0x24644ef87c70ef1 0x2ec6e847c79452 0x241c3e383d3082a)))) (q (q (q (w 0x230c3b847c7915e 0x1f1c41787531002 0x11bc22685f30d1a 0xbbc46f47c786ee) (w 0x1dfc42c896301c2 0x2002461c2c50bfa 0x202a46fc82f0bfa 0x2022490c92119d6)) (q (w 0x10ec4618d551b6e 0x237c49080eb0a82 0xddc226846f0f8e 0x38e452587d28f8f) (w 0x260e15887569187 0x10545cb80a90b0d 0x327e47d81249547 0x10d41e98a330829))) (q (q (w 0x11340758a291232 0x28cc29e89209467 0x1bf42cd4a338f8e 0x15144a5882a8b37) (w 0x11bc3b882ef0a7a 0x1f1c519880106ee 0x1c8606587208f8f 0x26fa4a5c20f0635)) (q (w 0x2eec24b85810512 0x339432188ef09ca 0x1f1c519c59f0b96 0x2b6c50a4cab86ee) (w 0x1dc441582ef0bfe 0x2eec05d8e491002 0x339422688ef09d6 0x190c14b859f0b96)))))))))) (q (q (q (q (q (q (w 0x150c61b846f07a6 0x1f1c2cf85cb1956 0x2c6424b47c786ee 0x3043a94aa39546) (w 0x32c621188ee9957 0xddc3e388f591ea 0x391c41c47c7858a 0x11bc3e34937926e)) (q (w 0x22d4405437786ee 0x22d63e783208f8f 0x331e3e980c11add 0x3745e28cb70e89) (w 0x10ec5148919086a 0x219c2fe8810996f 0x14fc4a1491b9236 0x250e48d844d0fea))) (q (q (w 0x28fa663ccc70e9d 0x32dc674ca1f0496 0x294c24b83d30a82 0x250c48d844d0a7e) (w 0x212a4a1c37717fa 0x2b1413f816113be 0x202265bc44d0f9e 0xb841138cb713be)) (q (w 0x2464339843501ae 0xba42268a290be6 0x33ae526876e996f 0x100c5794d099012) (w 0x18924a1cbfd1286 0x246c22687f50a7e 0x2bce3e7831c8c4b 0x32dc2f9868d1a12)))) (q (q (q (w 0x15041e9832f19d2 0x189429f8497151e 0x11344a1840708ea 0x101e48d8bfd06ee) (w 0x1b64547848b13f1 0x38bc30d870d07a6 0x1db43f487f70602 0x189648d87f50ffa)) (q (w 0x202236cc7cf15a9 0x250e408880b13a6 0x36624e9c91b0db2 0x2b166bd8ac51b3e) (w 0x246c22689d31a12 0x281455e868493a7 0x1dec3ae8d7d0562 0x20c4af4cb790be))) (q (q (w 0xc7c3428abd01ae 0x36ca4afccb7041e 0x2af63c0885b1a22 0x20243b780dd11c9) (w 0x2af448d895f1016 0x70c4d58df891cb 0xb846ca8059027a 0x92c47282e91156)) (q (w 0x151c197847513a6 0x2ff422683770c4a 0x246c4a14407880e 0x3744ef87788c4b) (w 0x23965148919086a 0x23924a1c98119d1 0x101c24b8a8f07a6 0x2a2a203c44d1236))))) (q (q (q (q (w 0x374c4ef86db0b12 0x294a4afc3711452 0x1eb42108413098e 0x101e5fe84070806) (w 0x294c1e989cd15f5 0x1ff42a18bfd08f2 0x29224c0c3770eda 0x49a4e6c5f30542)) (q (w 0x2294101872f0122 0x3742f9887d15ee 0xe8c3f4876d0602 0xddc3fe84750736) (w 0xe6e2018a9a8123 0xe6c48d89810121 0x2465fe84070a86 0xe8e4f18e19138d))) (q (q (w 0x331c4c0cac515e5 0x246c2f9868d1236 0x35c4fe49d38a8a 0x33a428789d71493) (w 0xcbc48d844d13a6 0xf4c5fe84750a8a 0x24429e847914a6 0x2ff420385430736)) (q (w 0x201c71c894c93a7 0x1a344c0880f1016 0x27524c0c91b0be6 0x2ff42a1839b13a6) (w 0x36544e449d3880e 0x143c2c189d70822 0x26041258ce9147e 0xcbc29e89d30836)))) (q (q (q (w 0xe6c23a80910a8a 0x2465fe84070a86 0xe6c4a189cd0fad 0x246c5fe853f092e) (w 0x20bc1bb87ed1062 0x101e04888010ee2 0x101c4c0ca2d072d 0x1dc4180891b089a)) (q (w 0x101e04888011062 0x20ac2a28d49065d 0x200418084070a7a 0x2ff404888310ee2) (w 0x101e6c28afa8123 0x290239bce410e6d 0x1d843bf87e501ba 0xefc1088dce939b))) (q (q (w 0x20ac6da87331116 0x17742c48a788423 0x1adc46e868d0e1a 0xdc42fc83010862) (w 0x1fd43fe876d0fd2 0x29246b449d38fda 0xf4c21289bf0af6 0x28b653d84971702)) (q (w 0x22443418ba71409 0x20c43b888010fae 0x36bc21a4a2d945a 0x67c2b34a3f81ae) (w 0x15451f8d1313e6 0x2ec065812f0206 0x28b41258d690746 0x15045c084750742)))))) (q (q (q (w 0x29ec1e983eb13a6 0x33944e7853f092e 0xddc2128aa913aa 0x67e5fe8091089a) (w 0x1cc41b880750769 0x20c20349d39012 0xf4c55e85f90ede 0x20c42fc8800880f)) (q (w 0xcbc0cf8407145b 0x14fc53d844d0a82 0x1de20cfc09117fa 0x101e218837115f6) (w 0x172a51fce590fd1 0x162439d8855191e 0x250421885dd06e2 0x1a1434488dd120a))) (q (w 0x2926180831f0d06 0xc7c25f85bd0d09 0x16f6524830107a6 0x1dec39283711325) (w 0x2d0c39847258ef2 0x1c942de88091016 0x2af46168c5d0106 0xb7b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,2821383227403813894025884721805609975646650507),(10,981883686357368922),(11,810742502202146832),(23,14496686215),(25,14497235079),(49,2040037),(55,10035389090457605701639),(69,297137347494716228791800496162),(72,9298276039462697517212),(89,85837127803408787347546131),(91,10183021592041931055122),(92,1053963273782313099),(99,14462490561363849658374),(111,13651113095330943262770),(118,122407096840672632358789126),(119,851248503589388316),(120,222849156487367541195838472207),(128,914332989407846546),(143,959370085461631116),(149,70370489188366),(152,80273610948643),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(161,14905419600110310195234),(162,92918531571846),(163,95117554827398),(170,194621209362531),(179,10846928735012546469894),(180,10847144907794660253702),(181,10847144912192706764806),(189,819750800968704134),(190,1035923583082487942),(191,55012618834602977764950150),(207,76171292838837628738158748),(216,10994520702001000833034),(217,2150183021712667094620374800023562),(218,10994736881380184383498),(225,1053937981860438154),(226,9150639005139740221578),(242,130302598029450),(264,594277110627390340402900230182),(274,1080965627274182828),(284,11289668611578937106450),(285,282280554095039643588122443794),(286,11289920815357093109778),(294,133605830877331),(296,950361788171845811),(297,1089971177462849682),(298,599232499111769452597506064552),(309,103916131229862),(310,139102986346675),(313,1094498966950027442),(338,4722911482202137485337),(345,164713282643592123120496281013406914592793),(346,2028399433919380983149711151349784),(347,2434136759790973803798492227059736),(351,16644513974),(352,11806492703664302841873),(362,11585037213481465954351),(377,11585118260682304167978),(385,2515266397298923014271456770277404),(391,1139514620849135674),(407,133604085973038),(432,1135044011537080521),(441,247615514018863101733507317766),(443,133605495619643),(445,990912328303599755),(447,128657693294795),(448,73148720008353628869181578),(452,1630361895557636173),(459,940906974040123966614305194044),(461,126458669998280),(465,73450730016742964888715414),(480,14610325754071552163856),(481,626472924403031014419147170001),(483,1085492868750647441),(493,1522266157712302098),(494,1522279351851835410),(510,1666466566462398514),(512,8929260079446553149574),(515,104580717175522187203534930),(517,1139547611231649980),(519,134702255218834),(541,1425454),(543,8154375214670621786268),(548,986403777450582091),(576,2271877479334687806636249575604240),(580,9335174029561080512725),(583,4125806661722910743014263376384913609589063714),(584,194621209395299),(585,16242262243),(587,15705358563),(588,16242229475),(589,1859759),(599,1121528813669023904),(604,316949223900487379383126261798),(607,9187577560622601797842),(620,626472924366164552817562976456),(621,9335169527061703000269),(622,13282160193960348811304),(623,1121523862846480534),(624,13282196226605859799080),(625,7017998479299053705291418459914246),(627,1121523315305275561),(632,1117024664621465800),(633,1080992019110232232),(634,1117020816129196200),(642,1121530462131069129),(645,15906463915),(657,277331515939561726010775109666),(658,2515288693821595256373964144181282),(659,13429788193594314162220),(665,1139531665762648237),(666,1135039063399416012),(667,1080994218401956012),(668,1135037413930541228),(669,1135039063399309484),(680,1135041812513587335),(688,9187564034979104710865),(693,9298280542512233480297),(716,13724918087124272185396),(717,8276154087889625704133850279903284),(718,13724936103172250435636),(720,75264598469620858676224200),(722,139104530112690),(723,1139544311555612853),(726,9335169527061702738093),(727,1117027414004367540),(728,1139513522210095258),(729,1135043461982617780),(734,2810232856632480500240567885154376430253727791),(737,127007687368839),(740,9187573047675716051094),(753,145657470096019569166547312004427082432546),(761,3539072),(768,14351864145614343323654),(769,37783101309053563100954672),(770,14499438098204019736582),(771,211692274780913678),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,37783101309046965024546833),(779,3357523620038325805070),(780,3547451),(781,316950433158366403938015133756),(782,3481873),(784,9335174031210683146397),(785,3514649),(786,76171477301774757547999292),(788,3416349),(789,3547421),(790,3121439),(794,8590147598),(795,8590114833),(796,14499591230488700059682),(797,10134610048),(798,14794739135668052885538),(799,3187043),(800,3186983),(801,1139547611231617208),(802,3186987),(805,76473708765686172980248776),(806,3219763),(809,2629935),(810,2580783),(812,828762948695883823),(813,14315123807345938333762),(814,3547439),(816,76473708738656327737770163),(818,3186995),(819,576524531696156722),(822,3383607),(823,3121473),(825,3547447),(826,9298276032309361516649),(827,41875712506516145350334438129307189339),(828,576493741612089370),(830,14020088512500852293692),(831,960671696029278924051612762146),(832,80273610948675),(837,1059731987519132603201716969498),(838,3547457),(839,14647165200672710262850),(840,2028448957264014187361744988487686),(841,9187577554024860942493),(842,2535600817311215543840439949131810),(843,15052993570294320398402),(844,3318099),(845,37783101309046965628436494),(846,190770636734478),(847,1121529912375042229),(848,3514703),(850,16616688715104353277841031299877453839),(851,3187027),(852,2434178864865653283477311055216692),(854,13356005721448725102666),(855,13288783955),(858,3514715),(860,247616118703174372530829410332),(862,80273610948709),(863,1035926881885814886),(864,1089951383434608754),(867,3383655),(869,76171477315281164759933111),(870,19193348113),(873,1080944184179867760),(876,1116992771736477756),(877,3416427),(878,3948044635120968810538),(879,2974031),(883,810742502202245148),(885,13651153631026661179442),(886,4722875449006535221265),(887,1116972981198831736),(888,120960977158219),(889,3416435),(890,3449203),(891,35063091961364546388115530),(893,133606300934298),(895,1053941280395296874),(897,3449209),(898,2454431560583041301546289728946210),(900,123616834470152191827386402),(901,136355885326525),(903,576529479028670524),(904,11806479192865622130736),(906,9335174031210683580598),(907,11806425149669825175577),(908,13208413748962376736809),(909,8966176069101918019757),(910,576524531696156754),(911,28723617905),(912,118760746180743),(916,1139543212178481361),(917,73450729886136926427529384),(923,138555110064257),(947,19193315345),(961,52174511276858908223245567086349860904),(962,1117027414004105366),(964,819735405792378934),(966,837749804301860922),(968,80273610948672),(970,1000289707586632952700958244898),(972,981864992377716826),(973,7627097171416228316220263823319101),(974,7822338331537795268742),(976,37783396497502685851615297),(978,1026919683100868776),(980,133605159788691),(982,133605831188693),(984,12766200861172085293082),(986,1135006073687965820),(988,1121529913046376658),(992,1094477525197996179),(994,1094498968963309715),(995,1080949679992578107),(996,118760544723082),(998,6936818045462168944774),(999,136351656190009),(1076,133605361385670),(1077,95667176218673),(1078,196819561537603),(1079,1080930438539124793),(1080,125359158403281),(1081,9150233644884560453681),(1082,1558304301049856059),(1083,3383583),(1084,2629919),(1085,21542158358),(1086,70373106745392),(1087,1292603466162077744),(1088,157236270161942),(1089,157785287901198),(1090,4722659247634971279374),(1091,102816283074587),(1092,36574175471422335386845231),(1093,3383599),(1094,13872496542763753201752),(1095,1035947773545725979),(1096,3383424),(1097,576527280542253112),(1098,139102986313901),(1099,3481959),(1100,4722884455657577693222),(1101,8892393620597372199057),(1102,544999334170386520),(1103,100617260548153),(1104,69955552220664109067963232467118645286),(1105,576522881690370096),(1106,3547423),(1107,70374851567630),(1108,11142297321521979711530),(1109,1094478076094898346),(1110,1441214007528063023),(1111,3506304),(1112,1139536064547455136),(1113,75264229273503114548084790),(1114,11807033199945849511984),(1115,455617247536043656621511368752),(1116,157236270161934),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,11437526296992653131814),(1120,11806492703664504242205),(1121,9150404786065158586390),(1122,14027399318),(1123,216198623455821838),(1124,977397129965658290),(1125,9335151508261589835914),(1126,4722659249834464329753),(1127,121504357105728),(1128,12359881541468409315402),(1129,1121530463808848073),(1130,707150362641645626),(1131,3481935),(1132,70374113460238),(1133,132505648308384),(1134,3383643),(1135,136354072633434),(1136,3416379),(1137,70727473686260371017056272),(1138,8633778858412858892370),(1139,76171477310752275358351477),(1140,139104597278893),(1141,1139543211641364653),(1142,3440768),(1143,139103523545288),(1144,3481903),(1145,1445681871819423758),(1146,1139532216323752092),(1147,8486331036855090684078),(1148,777500098112323837167787278395),(1149,1292563883072208918),(1150,16980418780),(1151,4722830383870988599310),(1152,4722830383871055749134),(1153,1139536064883155144),(1154,3416445),(1155,3514655),(1156,108203104088588605979025455),(1157,16980418748),(1158,133606032556210),(1159,846779546229497995),(1160,120411020255379),(1161,824241204979908742),(1162,1139547611231699122),(1163,3383631),(1164,3416411),(1165,16913465473),(1166,1139547611097399480),(1167,1139547611231748312),(1168,16644964481),(1169,2744607),(1170,157785287868430),(1171,1134992872366907451),(1172,56220991170807508924579895),(1173,8486340029205837258813),(1174,8929061886975671803965),(1175,1139544862318362829),(1176,9298212941231439749181),(1177,13208413754460270542886),(1178,1026942225236975816),(1179,8966171588038318850139),(1180,118761551216787),(1181,1035930179346415643),(1182,8590114830),(1183,16711983288),(1184,3481969),(1185,623996742166801337554170241207),(1186,1053962723422060682),(1187,4612208486566060294173),(1188,8486484158686758821927),(1189,96718788444595699669467183),(1190,4722911480553876947000),(1191,102816753819802),(1192,8633918497494601515146),(1193,1094477526137757862),(1194,2028404384168011861222355525255174),(1195,2170465435547780508135207559380998),(1196,76472675234545006165893176),(1197,11142315338119445266446),(1198,1117021357562339383),(1199,73446966471083675018297435),(1200,16643465271),(1201,9150639005139001606187),(1202,481935743770664974),(1203,13208332681418425950255),(1204,139104597278781),(1205,8929174493463661822102),(1206,1139544862318485724),(1207,9335079442422691348680),(1208,131955892592797),(1209,139100838666357),(1210,3481963),(1211,139104060407989),(1212,11585073225236054728730),(1213,139102986403949),(1214,4722848401019082522671),(1215,93699757690744714754973746),(1216,594281949060786933373619355708),(1217,125902202085433),(1218,1080959577744744497),(1219,1080943079768596527),(1220,14020088508102268911676),(1221,102816282927131),(1222,1026919682631098536),(1223,126457931284614),(1224,133605361270938),(1226,3449191),(1227,125359158419673),(1228,129207314825421),(1229,120960775848080),(1230,702630265642000443),(1231,1026942225169875094),(1232,120410617782426),(1233,1103507267595632840),(1234,15302598860),(1235,8412706208291061588118),(1236,136904500256972),(1237,16644513965),(1238,837728358858350635),(1239,1090000867967975594),(1240,1338782651207984607975840436797446),(1241,5111783787408652626005325860470984),(1242,125359158419656),(1243,1053968764360220736),(1244,101717040857265),(1245,136903694680169),(1246,136903694032953),(1247,9187577560622266253494),(1248,9187577558973267247304),(1249,1914089222441615402),(1250,1914056233065988110),(1251,73450729886136376067539078),(1252,8486326530506415587462),(1253,2028404386284037923462673126735878),(1254,10552654602935479500891),(1255,132506453704913),(1256,9298280542513307254996),(1257,100953939662616410976682031),(1258,9298140916629864972444),(1259,1094477526070542490),(1260,14765596832),(1261,139104060407869),(1262,9335169527061367455961),(1263,576519582350270546),(1264,1139547611231781084),(1265,1094477526070509718),(1266,133605361385622),(1267,133605831123122),(1268,1094498968963555482),(1269,139104597270716),(1270,136905573867689),(1271,136905573990569),(1272,14094508182),(1273,8154384215269987958920),(1274,851278746333962378),(1275,1094498968359362743),(1276,13356005721448725102683),(1277,563016481593032760),(1278,576511335945879578),(1279,282270278373146871828672757766),(1280,16711827606),(1281,1053963273782313164),(1282,1441220604597829661),(1283,40686628061198),(1284,8633923006042299809964),(1285,7505387856700126030729720984199195),(1286,3473536),(1287,2744448),(1288,1558304301117038621),(1289,134702725243050),(1290,157234122432534),(1291,8590319642),(1292,13208332681419164295238),(1293,127008090022023),(1294,111225898316026438285271081),(1295,1099011914909311159),(1296,13208413754460270772294),(1297,1396217599444312114),(1298,8590147606),(1299,8966176068551893532811),(1300,3408000),(1301,576493741612023834),(1302,138553095888986),(1303,576529479565672508),(1304,70374851567638),(1305,9335174031210616430808),(1306,9335151500564874297500),(1307,102816619479187),(1308,576529479565672540),(1309,14765719633),(1310,1058448728716075162),(1311,623994323982922518094483775546),(1312,157233853972505),(1313,563012083009781840),(1314,130306826453197),(1315,576493191252230170),(1317,576491542320398358),(1318,576519582350270493),(1319,62870636635062723996123271),(1320,8486326528305781694598),(1321,126458334429384),(1322,1121523865061089449),(1323,9187577558973267345608),(1324,16711909584),(1325,136349106503695),(1326,15906570445),(1327,1053958323832209555),(1328,2629760),(1329,9187577559523492856024),(1330,576527279736946744),(1331,43985431379982),(1332,1094478076094898330),(1333,76171514204269013838307544),(1334,76170849608012620018442322),(1335,824256049930616982),(1336,76473745654669620723523789),(1337,116010826260627),(1338,5111781311830436381587432015020166),(1339,13355924648406880313355),(1341,136904634417352),(1342,1121529914053157077),(1343,1292583126337929242),(1344,1080992019110232231),(1345,139104060399804),(1346,563012083009585200),(1347,19194404886),(1348,1558296054712582203),(1350,43985162944529),(1351,9298276039463033012434),(1352,85217520435217),(1353,9335151511563212128460),(1354,1058466323049701515),(1355,9335147007963584700620),(1356,123617277192009961460531234),(1358,9298280542513911234761),(1359,139104597410005),(1360,139104530301141),(1361,601709589223090587833636176054),(1362,118760745967761),(1363,1139544861915775181),(1364,1121529914053009608),(1365,1558314197728321565),(1366,133605428519114),(1367,70373106712624),(1368,576529478961553437),(1369,136905506906317),(1370,2312442300053332916468614301057042),(1371,94018647244934),(1372,120410483171473),(1373,13758603409),(1374,76170960414577851842125871),(1375,1135040710250332316),(1376,916142128071627735384957280306),(1377,43985431379985),(1379,120960976576539),(1380,62127373238289),(1381,114852675792881974466011165),(1382,1089990966658588807),(1383,247605539200129040543652315146),(1384,1103452285839310908),(1385,11806492736650255753272),(1386,70373106745400),(1387,7342218522535402225678),(1388,576529476142694429),(1389,1292603466162077752),(1390,1657393389933232205),(1391,15089733922307694616582),(1392,10134487066),(1393,1441220604597854256),(1394,1666466560019677234),(1395,626472622208523650349258932396),(1396,14496096279),(1397,1441220608355999797),(1398,8965964399367460831366),(1399,9187523510829668040902),(1400,1666466560019808338),(1402,940909693458729988909940834361),(1403,8590147601),(1404,68723839295536),(1406,139102919524560),(1407,9335169527061367455956),(1408,1139536064882999453),(1409,307042983687456028022492430370),(1410,114852565094406983399596124),(1411,14496194631),(1412,1089990971088339142),(1413,76473708765689471515074760),(1414,1855580361846169656),(1415,139104530219221),(1416,851282596570955932),(1417,1378133375638200343),(1418,10067058759),(1419,9150675058121249792105),(1420,8966158070098249269452),(1421,1058466873409495179),(1422,626468388938756412872705859722),(1423,986391685037965469),(1424,1135043461982617789),(1425,9187523502580444749975),(1426,1089975025887764626),(1427,8929066404872709161106),(1428,1396214294534086678),(1429,846779546028187787),(1430,1058449279075721355),(1431,4722884429816101527578),(1432,1139547609419415733),(1433,1558295504352788539),(1434,96718677800186443045756969),(1435,75264192600716640591093934),(1436,1139539913106481325),(1437,1139547609687875765),(1438,8929070911221921120426),(1439,4237577169922119083631047376055497164277121058),(1440,132506453770400),(1442,1950089428668301334),(1443,133055538405577),(1444,1089998118048170185),(1445,37783396502000237560561704),(1446,134706416558269),(1447,1139547610224918688),(1448,824229104915439633),(1449,9335174027911947329752),(1450,9335151512112900833489),(1451,14020966716625669070901),(1452,4612167953617241980942),(1453,563008783400542222),(1454,1080966175620202523),(1455,1085464828586500252),(1456,117269494144196338226946082),(1457,14942272563556993163270),(1458,125359158263965),(1459,11806492703664504217625),(1460,122105197422654854925770786),(1461,102816485294234),(1462,74960116241692341310070841),(1463,1139531114798727325),(1464,133605831155925),(1465,1139540462862295197),(1466,1058449279075868826),(1467,133605830647955),(1468,282280555164973319511150526504),(1469,120960977551507),(1470,1094478076094660755),(1471,601707171482019217629267410998),(1472,1121529913046163637),(1473,103366643761299),(1474,157236269916174),(1475,9335079442422691332250),(1476,1103514961828012178),(1477,8523422703179470684310),(1478,1094500068474699926),(1479,1135011021960085660),(1480,1135011021960126620),(1481,6899906535768877908119),(1482,98416425255046),(1483,8966135548799832473746),(1484,114852675792886373519163437),(1485,133605831172274),(1486,133605831172277),(1487,16616688737389691836617105506075492358),(1488,8966135553747634798738),(1489,8929066404873044705419),(1490,1040432681274695830),(1492,32340979549718945017839630),(1493,73450766964291902237212876),(1494,2089335797133173826439968242941962),(1495,129207314784410),(1496,11031603344631304355874),(1497,1878064824006098994),(1498,576487143736950822),(1499,11437499272096421175334),(1500,245128752427198072621331791882),(1501,15638012054),(1502,1121530462130905270),(1503,8634058074443668545626),(1504,9335174031210079281335),(1505,1657386792259166225),(1506,8590319638),(1507,38689795484593557208219662),(1508,134156727894235),(1509,1135039056150757441),(1510,13577366650333306880080),(1511,76170370389031857075880091),(1512,9187573047675783135411),(1513,562985691509047338),(1514,163425616307353245215308726278),(1515,1089970077414260850),(1516,837768498281513018),(1517,9335169527061367193780),(1518,98967590600768),(1519,119853948690496),(1520,102816753819818),(1521,76473487157030168680571050),(1522,9150418325458793087118),(1523,115460466196614),(1524,66524816007216),(1525,1504261105521393734),(1526,1504261105521393678),(1527,1094501163355758726),(1528,100617260753031),(1529,6899847980176555196550),(1530,1974499),(1531,1139547611231781052),(1532,8486321992267675230262),(1533,9335151511563211866284),(1534,1135028616763613340),(1535,8966176092194413961416),(1536,1099011912359174291),(1537,1139542662825058485),(1538,118761350152338),(1539,6494042137350181625991),(1540,125358554357905),(1541,76473745663680668939780263),(1542,623997044361407791257462661287),(1543,13577348635934797389872),(1544,111225640025577860217970735),(1545,9187564045973885362352),(1546,1139540463399272636),(1547,74962293209714411527602344),(1548,1139547610761617589),(1549,1085492869287575764),(1550,76473745672688417816412376),(1551,1558304301117038618),(1552,11585037196439035723823),(1553,990912328639144093),(1554,73148498570862451714842824),(1555,13355929156955920621615),(1556,76171477315281164491440278),(1557,11326751249810657181730),(1558,16107184253),(1559,9335151509361906786461),(1560,131955691233424),(1561,133605830058035),(1562,1135035757280059467),(1563,128108541444306),(1564,7505115550093248009750285254524978),(1565,76473561182725833286451372),(1566,136903292166328),(1567,6936818041062713122950),(1568,125358285881504),(1569,1080994218401956011),(1570,9298276039463032750258),(1571,73146875099735434166681735),(1572,13208386729564038815782),(1573,981851245260578873),(1574,131955691249808),(1575,14462490573459618586630),(1576,9150639029324163661929),(1577,76171477315281164759916679),(1578,1116991675178483832),(1579,1630361895557619754),(1580,981886983817609243),(1581,4612208486017445404701),(1582,131951059410991),(1583,103366643605651),(1584,465521978879489530049099808910),(1585,247606446115881703097323814922),(1586,623996742166819330510323900585),(1587,125359158403229),(1588,73450729886136926427553966),(1589,74960337634145321691955320),(1590,124806650757288),(1591,8412557571359201657000),(1592,1026919682631073959),(1593,9298249016208954138736),(1594,68915745411550324989280394),(1595,9150404784419448447030),(1596,1080992019110305960),(1597,136903225057464),(1598,9039999089586602401938),(1599,113643749955257346237980728),(1600,100067303047222),(1601,6715403041492127555638),(1602,133605361385607),(1603,990912328102273181),(1604,842270998262898835),(1605,1094477526137757831),(1606,68915671629080378624761991),(1608,13577366650333239312401),(1609,626472622208523650349258932401),(1610,2028374673607142817089751238328326),(1611,120410617364555),(1612,101167352135827),(1613,69823878640316744065187990),(1614,563016481593065532),(1615,252231818252861462),(1616,9298280542513306992820),(1617,11437499272096421175318),(1618,1121521114201645228),(1619,133605361016971),(1620,316932297315487604913977212942),(1621,119852807675927),(1622,846779546028318867),(1623,68916815309192502525001883),(1624,139103523545305),(1625,119857236893723),(1626,1288149350664855566),(1628,1139547611231748280),(1629,8486484121854260568154),(1630,1974318),(1631,837755298705260571),(1632,126450682748951),(1633,1035858154019414039),(1634,100953939833753197487767566),(1636,9150620988537844391975),(1637,133606300934345),(1638,8929061902373466005673),(1639,28455182449),(1640,183623408468015),(1641,3367548648892260790728930442054176270729756678),(1642,1288061932712206361),(1643,11806492730053185994799),(1644,11806492703664571342873),(1645,1121498024188764299),(1646,19193520150),(1647,28790972463),(1648,14942159963120948363279),(1649,4722659247634904170513),(1650,16711983320),(1651,5111781311528574055189794104475704),(1652,5111781311830436557243762615967918),(1653,5755960670579730374720),(1654,109412398870107956040917039),(1655,10552672603038189838358),(1656,1099011913835569335),(1657,124806113878154),(1658,563012083009323025),(1659,1288079525166833681),(1660,19940793260981850140194676532354359330),(1661,10847144907794660253719),(1662,62481180045575623294736281731837919280),(1663,13208337187768711438383),(1664,1914089222441812010),(1665,14351864159359312551942),(1666,68723839295544),(1667,563012083009732650),(1668,8633778858412858892352),(1669,1026939473034977425),(1670,63145347830456800377835441619514777626),(1671,14351864157160289263626),(1674,38687876996188294187540502),(1675,9335174030111306186969),(1676,921139219441970303187357696050),(1677,10884029392041627942946),(1678,97315369525304),(1679,13872496542763753201720),(1680,157233853874183),(1681,563012080190840879),(1682,891425031574052344718489354278),(1683,767614100285683728870908674075),(1684,2028404386283927211470834052063238),(1685,21270183481367067735327128900281384994),(1686,1121521665500774557),(1687,282281160218219465731658104847),(1688,2547840),(1689,132505916383377),(1690,139104060145821),(1691,1089998668676251814),(1692,1292559484488859662),(1693,4612203994514123972650),(1694,139104060121269),(1695,103912439291952),(1696,626472924366146514227314466984),(1697,9335174029561348661427),(1698,576522879072927791),(1699,13429788193594314154028),(1700,62126769537071),(1701,33067857343278268256500813882572209388418291269666),(1702,76473745650166568704188588),(1703,576519582752784426),(1704,1010267275345448851108805279782),(1705,487304290122605574901487157182466651111458),(1706,157236270161967),(1707,2028404388097315963414624241598479),(1708,19194404881),(1709,481935191934722095),(1710,1121521666306441376),(1711,101167352037399),(1712,1121521666105155729),(1714,9187564041576710930589),(1715,9150404801458388541468),(1716,9298001285247925452954),(1717,11806492703664235683857),(1718,1121529912039489715),(1719,11677990934),(1720,166029477404714),(1721,1080943082922696719),(1722,1116971880478531599),(1723,4722659249833927589905),(1724,79169132552207),(1725,9298239962829606625341),(1726,1080983767806246939),(1727,13466420430076284846086),(1728,11806492703664302891037),(1729,1053962168162811971),(1731,70374851321870),(1732,1292601816894603293),(1733,806214706070511642),(1734,4722848401019082498074),(1735,6491118844266153752437046743785486),(1736,91276150149420264703877134),(1737,1053921483749416976),(1738,119857237680263),(1739,792357796324418884869007278127),(1741,837769592356388891),(1742,4496506894),(1743,544997681681326127),(1744,138851822372180542020913183647253517320198),(1745,1139540462795194525),(1746,1080962878159519856),(1747,157234122432526),(1748,7626800101776549144912080545464376),(1749,8855491099955487432747),(1750,837755302261776400),(1752,157236270063645),(1756,481935743770640398),(1757,626472924476817994559859818664),(1758,8965959893569615552647),(1759,1035943375365660822),(1760,9298276039463033053394),(1761,29058523158),(1762,1135026965348057115),(1763,10134487087),(1764,76171477310785256679997496),(1765,9298212957725321977899),(1766,1035937327380496551),(1768,1288149350664855574),(1769,4722929496602325114972),(1770,26391433527322),(1771,1425423),(1772,4612231017211802476632),(1773,1089950282311655439),(1774,111225787635561995961163824),(1775,131957100691503),(1776,8486484144393913065499),(1777,842273747645841542),(1778,1925166),(1779,1892398),(1780,1010196855453372303454191026242),(1781,6494042137350181625995),(1782,9298212923639857995875),(1783,247610677356250354299502420008),(1784,138548129792015),(1785,1414163272303001629),(1786,1414199006430904349),(1787,4722848400468722704410),(1788,102816686727315),(1789,8486344547653704114310),(1790,626471110534501579180253347979),(1791,56826413297795853164339238),(1792,13355960682153648021546),(1793,1089937637928083513),(1794,96718788480624495815761937),(1795,11142342363015744372750),(1796,1139531116342124698),(1797,76471457997153916479946886),(1798,9335169515515353694236),(1799,576496490189807633),(1800,73148646198809848877416486),(1802,1504261105521311791),(1803,8966144560946687983763),(1805,842270998598467723),(1806,1026937277300088988),(1807,1396146674501730329),(1808,972892980448026775),(1809,93696215596106098189680687),(1810,76473708734152728647508168),(1811,114852565058373786924490781),(1812,16711983286),(1813,111230030661435568656228406),(1814,7707939627386654650935161655869469),(1816,9335174031209676865718),(1817,118761350373577),(1818,128656887865482),(1819,1080980472493310064),(1820,136351656181817),(1821,138554572284025),(1822,104581381609640741120475162),(1823,138546787049495),(1824,136355549028477),(1825,15369420823),(1826,1558296054712647739),(1829,65891179940834915677028366),(1830,576517380843634735),(1831,70730646769455221153595439),(1832,1121528812863414441),(1833,37782879880570133010530333),(1834,576510784042360857),(1837,9187573050425233572053),(1838,1135043461848539314),(1839,11437526317883373985814),(1840,2089335804690140916768302872936466),(1841,563012080190840849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526260,get4 s2526260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28143ae829f0fc1 0x12fa392c30119ae 0x101c2ee83d30b12 0x1a0c34288dd120a) (w 0x2f1a203c3010e4a 0x1d1404180c1053e 0x101e203876b0ef6 0x1dbc404808316b5)) (q (w 0x101e55e8c2d080e 0x1644f981dd1155 0x1040818caf00aa 0x92c3d48a1b1ad2) (w 0x16f420384e70d3e 0x11342a3832f147e 0x67c6728bfd06ee 0x2442128e5b08ea))) (q (q (w 0xcbc3378cd68083 0x28b42a383011c4e 0x1dc440088291056 0x2ff422680411062) (w 0x30b45144041833e 0x13cc591817e865f 0xc540ee81490402 0x15402c841705be)) (q (w 0x35a46ca81030696 0x168c2a48425147e 0xfac21289c10af6 0x33c4a3440794f6) (w 0x35c0858753024a 0x1c4c452862b1ad2 0x20a44158e270602 0x20c43f687711002)))) (q (q (q (w 0x16242d1857b080e 0x113402089c114f6 0x2442128bfd06ee 0x35f45ac4041833e) (w 0x20c4b240cf90aa 0x101e04188fe833f 0x1f4a25fc53d0081 0x139e041880711fe)) (q (w 0x16f60e081031ad1 0x1db43f48c5b0ff9 0x14441bb85bd0fda 0x16242d1857b0af2) (w 0x11d41d084bf1382 0xe6c1e983eb126a 0x3394020854314f6 0x1065fe8091084a))) (q (q (w 0x24612381b70f49 0x22d21d0cb2b15d9 0x244170447594c2 0x1940e1409185c6) (w 0xf4c56b406180c2 0x278a0e1c415082e 0x4f225fc1790196 0x22ac534805901e6)) (q (w 0x19be4ef87f48b7b 0x274c3e78e0f11c5 0x24f405d8417067e 0x246c50688d70876) (w 0x319c46d812d0106 0x250c49b843b16ca 0xf4c2a0866f0082 0x246c24b87ad151e))))) (q (q (q (q (w 0x1c4e22683770a7e 0x70c14b80bb19c5 0x4b404185d10e5e 0x2d944e78d2d09d6) (w 0x17e43f8844d084a 0x1ff43f4843b06e2 0x1eb402083770fea 0x1504389853f092e)) (q (w 0x2df463e82e08387 0x2f3c2e5811714d2 0x2d944e784eb11b6 0x1c96236842519ca) (w 0x1eb402087130386 0x30aa0e1c53f092e 0x177411e84d703aa 0x162412b85bb1472))) (q (q (w 0x89c04d8581188a 0x1c0430988bf0506 0x23b41508161120a 0x33a43eb8a291122) (w 0x113441785410f7e 0x1e5c41187ad0ad2 0x209c40087ed1062 0x70c3f68725145a)) (q (w 0xddc29f84970f5a 0x28745a541c38082 0x25d438689f90bb2 0xbfc35988dd1282) (w 0x14541b8861b0862 0x11b46338b188bb3 0x17641e9861b88d2 0x1ff43f487f70ff6)))) (q (q (q (w 0x12b422687f10fea 0x221c59f47139236 0x24644828683086a 0x202442a8a291122) (w 0x20643d1883710b2 0x2d941a68a6d13be 0x246c22684a50afa 0x1764422472587a6)) (q (w 0x176641c8805107a 0x186e25287250c35 0x230c0fa86531169 0x317404182270346) (w 0x44409682e105c6 0x1f3c6544653822e 0xb5c02f80690c4a 0x31146ff82e90232))) (q (q (w 0xc407b817b0296 0x317426581570f92 0x194c2438c0906c6 0x151c21d891b089a) (w 0x105c05d861b08d2 0x17646338b65068a 0x246c256844d14da 0x11a430d8a8f07a6)) (q (w 0x287c38585bc8063 0xc630d8031097e 0x202a02fc0f30281 0x246c408880912be) (w 0xddc01887128233 0xc60e1837f0082 0x2d94272834515dd 0x1a4c58c8ce50af2)))))) (q (q (q (q (q (w 0x5ee234846d084a 0x22f4079813d05bd 0x17a1bfcb2b0742 0x31746ea405f81ee) (w 0x32940b9828e8743 0x30466e45d98496 0xc230dc7e10eba 0x1f5a018c04102f6)) (q (w 0x194e39086259b3e 0x189641785bd0c49 0x13a4399803f06d1 0x180c00a83b7077e) (w 0x189417483050612 0x151c3df820f0ca6 0x11346338b65068a 0x20a44008831104a))) (q (q (w 0x5ec3f6882f1056 0x70c02083770062 0x1cdc226866e8063 0xbfc17d8794807f) (w 0x10d459f8cfd16c6 0x1c0426782a1069a 0x246448286830dd2 0x212c3ef885516ca)) (q (w 0x360c3d1883710b2 0x24dc51488910cee 0x6462989df0232 0xfc39b844d06fe) (w 0x125c3d68a8f07a6 0xddc02081c30062 0x216434a885489d3 0x6042ef85dd0f46)))) (q (q (q (w 0x1e9448289df069a 0x28a433b8d8316ca 0xc141848c45126e 0xf4c39b844d05d2) (w 0x180e24b87ad151e 0x464727820f10a9 0x13a4674843b13be 0xfc3018737089a)) (q (w 0x125c3d68a8f07a6 0x1041bb81c30062 0x1a5c72f8a98807f 0x16541dc80bb072e) (w 0x1f5c20b89050c26 0x28a44768a391486 0x1cdc1bf8c53068e 0x14543cb88231026))) (q (q (w 0x20ac26788291062 0x260208cc34d105e 0x1f5a274c44d05d2 0x33a4041820f1202) (w 0x200427481190f7e 0x1eb42268c6716ca 0x20c44128737092e 0xfc3f688271056)) (q (w 0xc40e1804106ee 0x1fd4226895e807f 0x4663fe87f70bee 0x35c21a8919065d) (w 0xf4c4df857b05c2 0xcbe24b837f0066 0x34b41b18ad10b95 0x113419782e9022e))))) (q (q (q (q (w 0xcbe2128ce516ca 0x105461e82271445 0x23b41e986130b0e 0xcbc42d87e713be) (w 0x33945b28497089a 0xddc08c8549084a 0x1040e18031007e 0x30b45e58810865f)) (q (w 0x13a60de813c86ff 0x16f42a4811513ae 0x180e24b8721049a 0x2d94301837f065d) (w 0xfc08c842519ca 0x1040e1803106ee 0x2441b18bce8233 0xe5c4f685cb05d2))) (q (q (w 0x28a46e989050b12 0x1134236842516ca 0x20ac2fb88290f5a 0x125c41288310386) (w 0xddc08c87ed0062 0xc42a48041007e 0x2b7434b40318386 0x175c2678c0f0e12)) (q (w 0x36a43f982670b2a 0x1ba43808543167e 0x28a444889050d06 0x1fbc3c587d10542) (w 0x1ff43fd85f50fd6 0x1514018403f8fee 0x113429e803e8123 0x1fc45b2834d0fd2)))) (q (q (q (w 0x1cbc3418e04807f 0x236c09688910e9a 0x150c01841198ff6 0x6d40ad8bb08387) (w 0x7d40fb82ff05f6 0x241434188f1167e 0x28a44488a0d0106 0x1fdc10781c30fe6)) (q (w 0x1ea43c680430232 0x2d941a6803f0e42 0x13dc020844d18ce 0x1fbc3c587f10062) (w 0x1ff43fd85f50fd6 0x2441bb87e90876 0x46629e8030807f 0xa0c0e1c0c10eb9))) (q (q (w 0x21343f082a102c2 0xe5e34188b4865f 0x184c197820f08e9 0x381a197c73711da) (w 0xcbc42f8cc90106 0xcbe39b8a0d11e2 0x10d223ac2a11141 0x104c36183d316c6)) (q (w 0x12dc19f83430922 0x1f4c26781611266 0x1ffc4058807101e 0x24644ca832f0f1e) (w 0x15a42268a2911da 0x10ec633873709ee 0xc404881190a86 0x11d4402432f8082))))))) (q (q (q (q (q (q (w 0x2114267816111da 0x20f441a87db0f86 0x2440188543065e 0x29d208cc1190e6e) (w 0x2d943d4872100be 0x150c72e8ce918ce 0x10423481190496 0xfe048803f0062)) (q (w 0x184c5258cc304fd 0x1034678405f91da 0x83c72641198806 0x151421d853d0fee) (w 0x1fcc3e887e90bf2 0x5ec01883770ffa 0x2f44602432f8082 0xb8c5be82e10a1e))) (q (q (w 0x100e21281170222 0x24640fa898b0869 0x15ec2f98a290cba 0x20c2e5841307a6) (w 0x30241b1835918ba 0x11a422684031a5a 0x10ec2128ce516ca 0xcbc048853d06fe)) (q (w 0xcbe0208031007e 0x1cba201c7170ec5 0x2212206c12d16a2 0x31ec46282970176) (w 0x180c2068d2c8c07 0x17e429e87f7041e 0x20c5b287fd0fd2 0x339401885450876)))) (q (q (q (w 0xfc212832f0082 0x289c09e440d86ee 0x10342de811513ae 0x2d9419787a90e42) (w 0xc4020842519ca 0x5843f0403f807e 0x101c3f04115909a 0x83c6b8432f909a)) (q (w 0x1ccc0608ce2880f 0x2d9446d812d0ea6 0x2a94108440d904a 0x584206882b099e) (w 0x2442a187bf104e 0xc40208c6716ca 0xa8441885f5104a 0x20bc01f87d71002))) (q (q (w 0x1c5c3a94211807e 0x20c0fb888b0d06 0x14f40b0882b041e 0x5ec04888270f7e) (w 0x8443eb80310082 0x1e62048c03f1002 0x1ea439088d5144e 0x1fb44128c6716ca)) (q (w 0x104018803f0122 0x17f44ef403186ee 0x11343f48a330ff6 0x2a8c1e987f50fda) (w 0x1fc4658846b08ce 0x574308859a8083 0x327c17e82f90e06 0x290406088cd0c62))))) (q (q (q (q (w 0xc82048c2a10bfa 0x133c10784750d0e 0x58429e87f702f7 0x151421d85430fe6) (w 0x1f443fd85fd0542 0x21dc58642118fd2 0x37452081e5011e 0x4bc5fb8cdb005e)) (q (w 0x1d345de82bd019a 0x1fdc5a783eb0bfe 0x2eec1b38363186e 0x27b42e5829709d6) (w 0x8442cf85430c86 0x23bc3e887ed0fd2 0x11bc3b687f11962 0xbe1bb80310082))) (q (q (w 0x211440285fd126d 0x30cc02f4041904a 0x10ec226849711ca 0x337202fc2a10a82) (w 0x58465581e591f6 0x10ec150805f104e 0x3424400405f8a82 0x1dfc0cf88588423)) (q (w 0x10ec108805f105e 0x17e22685410a7e 0x67e3b789651011 0x17f43bf896510b1) (w 0x17c46f8083033e 0x17e22685410876 0x1f4c17ec5fd1499 0x1f5c3f2876b0fbe)))) (q (q (q (w 0x215202fc44d00be 0x2f1c4154367978e 0xa84041836713be 0x151c21d89210422) (w 0x8461a284170176 0x84441789df10b1 0x23bc6588b1907a6 0x119c235844d0082)) (q (w 0x846018805f1242 0x2ec2188dc30d6d 0xd1458c841707a6 0x1f7c1b888ef1962) (w 0x10ec10887d70fb6 0x119c235844d0a8e 0x2ec59442118062 0x17cc4cf85870ce6))) (q (q (w 0x103622689df07a6 0x37426780910eb5 0x20dc3bc884b10aa 0x15a4150840d0f46) (w 0x293442c440d892e 0x1034684459b8efe 0x113402089210b36 0x1fc6c089fe8083)) (q (w 0x17cc49e8a4b0d1a 0x1d4c060809101b2 0x133c15087971046 0x2004413882b105e) (w 0xddc2b480410ee2 0x24846c1846b0baa 0xc4226821100be 0x1dac52687de8083)))))) (q (q (q (q (q (w 0x248422680410fae 0x133c23a404180be 0x5840e181e480bf 0x10ec42f884d0542) (w 0x8466d887768123 0x21dc108816100bd 0xa8445686830d0e 0x3324041861680bf)) (q (w 0x244107805f0efe 0x5ea02fc43b1242 0x209c41582a102c2 0x10ec490805f105e) (w 0x1042a1853d0a8a 0x1d3c06081e480bf 0x17c403816112c2 0x1042a185450876))) (q (q (w 0x2e1443b839680bf 0x1f4c3f0820f0106 0x248402f87d70ed6 0x10429e85450876) (w 0x17e43b81268083 0x106018846f0081 0x104048c4251465 0x31b46dd417b8062)) (q (w 0x14246ca82e483cb 0x35b45de8bf7019a 0x172c61b8bbb07d6 0x167c017842511de) (w 0x5ec38a84a50a86 0xc423780310082 0x1fd417e87fa805f 0x1fb422687e90eda)))) (q (q (q (w 0x106018846f06ee 0x29a44558721156d 0x12ac38588ef1962 0x10c2066c24d143e) (w 0x20220bdc3710d3a 0x5ec725421186ce 0x30240418c5d0422 0x31b40cd8369076e)) (q (w 0xa5c4d58bfb060e 0x15e44a9843b0176 0x12f4490841707a6 0x32c41a28b190992) (w 0x125c24d8bf511de 0x113423580cd094a 0x10401781190062 0x4664d58c8a8083))) (q (q (w 0x16653480591155 0x1a0c19082b10e99 0x20c06e812710ee 0x1fb429e87f7041e) (w 0x1db43fd87e90bfa 0xddc02085450876 0x2b6a0bdc03108de 0x217c3ae8cdd0562)) (q (w 0x1a0c43b8cdc8423 0x3982108c21119ae 0x2cc2198a21016a 0x18a448c89950216) (w 0x1d3c66e862f0c62 0x203c3b7880b100e 0x844401878f1002 0x2ec678843b07a6))))) (q (q (q (q (w 0xe8c17485e501ae 0x32c445589d7069a 0x122c252850f11de 0x113406685430a8a) (w 0x104018853d1242 0x1c6a059c02f02f6 0x2341d040b58616 0x278c1128029005a)) (q (w 0x32c64581a30876 0x22ac06b81110226 0xc342a28a690b7a 0x5ec05a853d0166) (w 0xa6018802f0082 0x2212020c0310122 0x2ec2ff820f0106 0xa5c2758bbb0fee))) (q (q (w 0x23d447786430b96 0xddc3f487f10b3e 0xa402085450876 0x1a7c5ec408d8062) (w 0x188458089a913da 0x2343f8859f08e6 0xa401783770082 0x176463640418062)) (q (w 0x50402c83070616 0x33c41f58bc1097e 0x2324321408d8b3e 0x23424b80b5194a) (w 0x167c5e0824b19e2 0xc401780290082 0x294c1cd8c248053 0x319c5a4402f8052)))) (q (q (q (w 0x32409e403196ca 0x2ac2020c29517e2 0x9bc5eb408d8bf2 0x16a44f785cf0bd6) (w 0x21042978531067a 0xbe4da802e8123 0x2462d480910bcd 0x2d3c39483c91161)) (q (w 0x24b40708ba88167 0x13f205ac77d0ff2 0x12cc0ad83bb1606 0x7dc1da83b105f2) (w 0x197446b89750632 0x307c35b86b30d1a 0x376c05a82e301ae 0x71c0eb82210e7e))) (q (q (w 0x159c101819717ae 0xa5c1388b4d0bc2 0x1df448e85cb06e2 0x11e423d84eb105a) (w 0x1134477845b08de 0x14f442b87ab0a96 0x15043e5853f109e 0x20342fc88650166)) (q (w 0x158c52c40b39082 0x345c2b340b58166 0x242066c9cf1836 0x26a2048c3330852) (w 0x24460d80cd14e2 0x17e443280b3016a 0x1612048c841101a 0x17e440240b39192)))))))) (q (q (q (q (q (q (q (w 0x195461040b59092 0x33944e740cd9176 0x2aa2089ca59084a 0x5ee04881130666) (w 0x28b2108c9b90acd 0xfe048817b007e 0x2fd45cd857b0829 0x65c29c8566844b)) (q (w 0x8942e5424d8292 0xaf41448b9a844b 0x172c2d185d1044a 0x174429e8bf5049a) (w 0x26d421583c909d6 0x5ec04880b5007e 0x172c27588ee807f 0x167c2128ce5044b))) (q (q (w 0x2440bd803f049b 0x4944408cbe8123 0xae0158acc82f7 0xeca172c8a50ecd) (w 0x117401842fd95d2 0xd9e22d8a588063 0x32621b4ccd71bcd 0x32449c42418482)) (q (w 0xe5e4dd855886ef 0x6f407f8b930401 0x2194180877c8747 0x10365dd84f28777) (w 0x4a2215c2190e7d 0x28434844339a72 0x6145cf447387ea 0x7d404c804b0046)))) (q (q (q (w 0x1974094812703ee 0x2f5a0fac261114a 0x3452844758576 0x11ee0c7808a88f3) (w 0x1a3419081f5063d 0x34c04a812483eb 0x19746c74095817a 0x35c09144b38d1a)) (q (w 0x12f62fe89588247 0xc0466b44f38562 0x10fe21f89ae8a13 0x1cc2287c2491911) (w 0x2ac4a24539877e 0x92409d456381fa 0x15e6149829102ea 0x5fa2c2c58b1021))) (q (q (w 0x5fe5c78b910292 0x3ba219c1ab0865 0x17aa077c0eb01ba 0x123442c459b84de) (w 0x1766039873c8b7b 0x246a2f2cd7f0a4d 0x7dc21d4603884a 0x306c2b0847e8c2f)) (q (w 0x158629f8a53005e 0x188603989250ecd 0xfc2b48a9d0ac1 0xdfc05a891b0c06) (w 0x1fec2fe87e8807f 0x21742ff880c816b 0x36942ff8bdc86ff 0x189616f87f68c07))))) (q (q (q (q (w 0x18c642c85fd1011 0x194e62a85fd17b9 0x38dc2ff88050679 0x1fdc2ff87e88cab) (w 0x1dec2ff876e8cdf 0x20042ff882a8cef 0x1a5637085268d27 0x6be0d781a70bc9)) (q (w 0x11dc39488fd007d 0x1f3c71c4477807e 0x5340a886528bcb 0x11ac26d469d82a6) (w 0x1f942fe87d28d87 0x1a7436189a48e17 0x23cc18c4713807e 0x1c4a18cc29f02c2))) (q (q (w 0x356c05a4713884a 0x16fc4e6471b85d2 0x106c4bf866d0e02 0x179401f85e70b12) (w 0x1c4c2b480910e16 0x14c02e83a68cdb 0x10e406b895105ce 0x19b4113858707a6)) (q (w 0xcf426689070d6a 0x6744a98371092e 0x10ec38d830d032a 0x13d434e84210a82) (w 0x2443188365095a 0x1c4c2f684770ad2 0x3043b04053807e 0x19c42df828300bb)))) (q (q (q (w 0x1c2c0b080530e0e 0x106c38d89530bca 0x17b42f385890c62 0x13d40ca819d099a) (w 0xd9425685410876 0xfc38985690122 0xb64087831280a7 0x14c46f8b9b0df6)) (q (w 0x17b44bb8477090a 0x13d40a48497007e 0x1c4c2b48091095a 0x17f4403405386ca) (w 0x14c29f819590a2 0x14e38985690122 0x7dc32b86131c3d 0x6542f2870b02c2))) (q (q (w 0x194c3a782231af2 0xfc4bb85ed03ba 0x159c10185410876 0x24423b80530a7e) (w 0x10ca1d3c7130ad2 0x31a414980b50176 0x80c29f8631074e 0x88c6bc81970322)) (q (w 0x2442f681dd0ca6 0xfc38989770ad2 0x14c2a0843b0ace 0x33405a43a788ee) (w 0x80c47b8c69044e 0xc643b040cd8876 0x17f46ba80cd0e16 0x194c1118197074e)))))) (q (q (q (q (q (w 0x80c0ee81950876 0x14c2b3853f0a82 0xfc4bb85ed05d2 0x15a4048863108ee) (w 0x14bc4d240538e26 0x24434e803f00a6 0x32c429e87130ad2 0x1c4c2b480910d3a)) (q (w 0x17fc4264053807e 0x109449040cd900e 0x4b4241405380a6 0x1514404419588de) (w 0x15c4041848d0876 0x1ac445286f5024e 0x88e06e84350d6e 0x15142aa88c70875))) (q (q (w 0x1fc28883b30346 0x10dc271880906d6 0x18cc48c88d7183e 0x105405d81250c5e) (w 0x16242f0822307a6 0xcfc1ae80dd0b96 0x19dc1bf8499019a 0xa41a68b491612)) (q (w 0x1134477846708de 0x200c4028053007e 0x2484216880b0f1e 0x2fac2a188088447) (w 0xd2c092863311ae 0xcc05d833f06b2 0x11fc1db84150826 0xc6606e80530446)))) (q (q (q (w 0x120c23f88051c39 0xe9e08280530446 0x10ce21685430f61 0x49405d84c3082d) (w 0x172c21986b7114a 0xf4c1d385a90912 0x248401f80dd0632 0x67463c431980a6)) (q (w 0x2c24321891f0a86 0x2a341b8833f1012 0x10b4405803f1592 0x25c423f83b71242) (w 0xc6433b812d0e62 0xe9e02982230906 0x2d1c2f68a5d0ca9 0x25c41d380ef0816))) (q (q (w 0x88c23f83190cee 0x14c01f85d5085a 0x220c3b342239242 0x269c39880bb00e6) (w 0xedc40283df1812 0xdac222805308fe 0x1a4c2ea88cf088e 0x1e4218cc03f0446)) (q (w 0xe9e065812f01f2 0x19bc2f5823315c9 0x14c2418c87021e 0x10ce01f844307a6) (w 0x105c1d387d3025e 0x2a34317833f0de6 0xdfc60487310d9a 0x110c5bd8aad07be))))) (q (q (q (q (w 0x11fc1db8693100a 0x175411188cf0906 0xc6406b8053007e 0xcc0538790874f) (w 0xe9c02d8441082a 0x14c11186930632 0xc6616c85ec8447 0x474075830d0cdd)) (q (w 0x294057812f151a 0x29741cf89e107de 0xfc462841507a2 0x1a4c24183b71242) (w 0x30c411185ff0e7a 0x1882052c05308fe 0xedc39e80a50176 0x88c2ff805308fe))) (q (q (w 0x17ac1858602814b 0xe7e490803f1676 0x1364137852d0c05 0x248401f85eb0bce) (w 0x30242d485cf13de 0x248401f83cb078a 0xe9e029847f107a 0x1a7c15d81e30c05)) (q (w 0x190c4f0840b1c62 0x30c4052833f1612 0x17fc490803f074e 0x296029847f0446) (w 0x1b4c47485c70025 0xfc15c80cb0c06 0x11fc41e8c091242 0x27aa009c0530906)))) (q (q (q (w 0x111a1d3c5ab04de 0x105c4d3833f1522 0x1cf41db89110026 0x14c23f883d1812) (w 0xaf405282230bfe 0xfc49080a5074e 0xaf6188812e8027 0xf443018a5d0bda)) (q (w 0x4c2e78c7b0b56 0x302401f84831242 0x17fc029847f107a 0x30244cd40138446) (w 0xe9e029847f107a 0xec405d82e50d45 0xb96039836b134e 0x1bcc06584330fc1))) (q (q (w 0x51419f862f082e 0x35c07c8a8d0d9a 0xe9c172844716f6 0x302439e80a5076e) (w 0x88c2ff847f107a 0x4c4f7859f06fe 0x4e490803f00a6 0x173c4f7839f1621)) (q (w 0x25c42d489eb11d2 0x2484029803f0026 0xf041d94013814a 0x138c1b6807f0d1e) (w 0x22448c88d7086e 0x494097862f0c66 0xf4c1ea899f0176 0x113441d881b0f4e))))))) (q (q (q (q (q (q (w 0xdfc349834d08d6 0x14c2338b09067e 0x23bc0148b47169e 0x116c6be8921107a) (w 0x4c23782230bfe 0x151442a4089807e 0x15c4041848d0876 0x1ac445286f5170a)) (q (w 0x35f404484350d6e 0x11bc33b8693089a 0x16245a480cd06fe 0xa4584835d0b96) (w 0x20f4477846708b6 0x14c49082230bfe 0x842009c03f0026 0x30dc2e540898bc2))) (q (q (w 0x33646d88b0814b 0x273c60d85c70111 0x16ac0298ce5123a 0x280a044c03f0b52) (w 0x309207cc52f0a52 0x16a454f42118b52 0x179c2558c1a8447 0x14f40cf42238446)) (q (w 0x4c2ea844d119e 0x3743bf419f807e 0x20c0cf8db90bfa 0x14f431885410876) (w 0x113422d846f11be 0x17b20cfc03f0026 0x25b2172c30d0abe 0xcfc3188413080a)))) (q (q (q (w 0x235c1d883b306e2 0xedc60d88b90c66 0xf3c09782e5016a 0x14c23f869d019a) (w 0x2d601f8013033e 0xb963a085fd0e61 0x382407c810f0bd9 0x1cc05a88df07be)) (q (w 0x306c1e7812f05ca 0x1a74066819f08fe 0x2d601f80530026 0x2e1c1b580d714cd) (w 0x20c65e40f98886 0x159a0cfc013021f 0x116c01f42e596a6 0x11fc1e18c1a86db))) (q (q (w 0x14c01f836d11fa 0x27ba1b6c0b50026 0x4c05a8e510112 0x11bc5af408980a6) (w 0xf2446d8c1b05ca 0x2d4029833309d6 0xdfe009803f02a2 0xf3c24182bd007d)) (q (w 0xaf6029847f0026 0x14c15e8c1d0be1 0x4c2988151016a 0xfc1bf88ef007e) (w 0x2d7c17242bd82a2 0x11bc47789cf09d6 0x54406680b508ce 0xb9601f80530026))))) (q (q (q (q (w 0x16a41e78c2f025d 0xb9460d847f0666 0x16ac2cd85d285cb 0x88c29485650dfe) (w 0x34f448e422388fe 0xcf21bfc53d0dfe 0x12a41cfc5e111a6 0x88c233846b06fe)) (q (w 0x12a41cf8c1a8447 0x119c531437f8a5e 0x14c00980b50b52 0x4c05a837f007e) (w 0x22e21bfc03f00a6 0x281a1cfc0eb14fe 0xdc4075839f160e 0x4c04482bd0446))) (q (q (w 0xfc02980b5033e 0x11fc1db83b0873f 0x36e4319844d11ae 0x29ea1d3c371024e) (w 0x4c29f847f0792 0x1db21e0c053016a 0x8421e1c6e71832 0x11fc1e085f10792)) (q (w 0x3741e1846f061e 0xdfc29f839f074e 0x14c01f82bd0446 0x15a4044836d033e) (w 0x24600980b50122 0x17ac1378b550ba5 0x16ac11285ab08fe 0xdb40488825016a)))) (q (q (q (w 0x67e01f80530026 0x67c00a853105c9 0x2240488825019a 0xfc00980b506da) (w 0x56557801380a6 0x1fb201fc0131279 0xc72029cdd102f6 0x1a4093408985d2)) (q (w 0x2d610c855a8123 0x14ca066c9070249 0x4c457419f8616 0x8960098a288447) (w 0x28a215ec013142d 0x2e9421d42e59766 0xdc434d430f8176 0xdfe4e18a0c86db))) (q (q (w 0x28ba1cfc1f50be5 0x13fa1e0c5150bee 0x94a1e1c6ad1bde 0x17fc6a244338162) (w 0x584698827e886b 0x11de04d860a8883 0xc7413f828304b6 0x85c109868d0ce6)) (q (w 0x353224ccaaf0be6 0x144c3cd44c3829e 0x9dc69244f58b12 0xdfe1b8837e8a23) (w 0x17ca294c3c70acd 0x9cc50445338026 0x91c0a7853d17ea 0x155671587d284e7)))))) (q (q (q (q (q (w 0x25522afca21100d 0xb4c023801d034e 0x22bc4838a25024e 0x1a5a2b2ca2911c2) (w 0x28aa1dcc3bd0772 0x25522cdc0e105de 0x62c00d81d104ca 0x354190809501a6)) (q (w 0xbc4387401b8252 0x34e2c58a38812b 0x111206ac4231c49 0xba080c4430202) (w 0x2f9a0c5ca59084a 0x123437a857707a6 0x1514009885511da 0xb7c455822710ba))) (q (q (w 0x9960ba8177109a 0x2fec36982711bf1 0x6fc0db898d037a 0x5d40b6883d04ca) (w 0xc1c1858da484cb 0x9960b682650887 0x31bc6d2826f0521 0x2b622d5c16d107a)) (q (w 0x218416c8291052e 0x1dec405801304ca 0x30e22dfc5ab0612 0xa5c1488227181a) (w 0x17cc37a868d063a 0x275c2a282e911da 0x764009880b0b7e 0x16ae13281770b56)))) (q (q (q (w 0x16fe2d581750f99 0x22644fe833f0d5d 0x171c60687368b8f 0x15143bd885508a2) (w 0x1b4c07f80f71056 0x21340ab80ad050e 0x5d42df80d710c2 0x16ac455817710ba)) (q (w 0x3dc369417784ca 0x6dc0bb45c781e6 0x5de2d581b705be 0x300442f8c73128d) (w 0xa5c13882b91016 0x11442bc877b10c2 0x243c36980fd1056 0x20f40bb8c6f1b4a))) (q (q (w 0x16ac132886102da 0x5d42df85c70ef6 0xc72132c29302ef 0x1a0c40585ab8026) (w 0x4c17482971122 0x3fc20045bf84ca 0x2c4f185470f9a 0x16fe2df81770022)) (q (w 0x324c47686f51871 0x174e1c58b028b8f 0x202c11f808915cd 0x22443418265052e) (w 0x4c47686f51872 0x5dc4f185450a8e 0x2441004089844e 0xc2c17185c701ae))))) (q (q (q (q (w 0x1bd461c8089036e 0x151445788ed120e 0x89c0bb89e30a8e 0x1cf2044c013047e) (w 0xba404382e31ab2 0x2abc101831d0402 0x17cc34688af120e 0x6dc14b880b0026)) (q (w 0x99404482bb1b4a 0x16fc12486d3047e 0x300c573408982ee 0x5dc044829484cb) (w 0x6e00d831c8113 0x1a410081bd0081 0xa2414580bb127a 0x369400981970112))) (q (q (w 0x65e0de8be082ef 0x5dc0cb804117c1 0x5de04482890516 0xba406b887b0639) (w 0xa5c05d82df05ce 0x5dc0db80890512 0x28920bbc80b0026 0x16fe06b81978026)) (q (w 0x171e04480bb05ce 0x251410180690745 0x65c6be887d127a 0x15dc61c83d3061a) (w 0x22405d88ed0dea 0x2154426848d05d2 0x202c009885d0a8a 0x92c16c82270a8e)))) (q (q (q (w 0x16fc17145e18b8e 0x178604480bb0bc2 0x6f414780cb1729 0x17de2f0808902ee) (w 0x17dc0ba8df90da5 0x17862f08177037a 0x17de06480cb0da5 0x1bcc11245fd8112)) (q (w 0x215424685730c07 0x89c42e884d0a8a 0x5dc4a98589051e 0x17341b28a568c17) (w 0x20f42a3860b0b9e 0x171a0bbc1770bc2 0x22414685fd037a 0xa843f4408982ee))) (q (q (w 0x3ac3fb41778ff6 0x8cc52345c79056 0x7ce10781f28bc3 0xc9419484fd1031) (w 0x182e14f875e8bfb 0x176c2ccc3fb0b31 0x224438682f1012a 0x182e3058aae8c43)) (q (w 0xa741768d29024d 0x21f445280c50532 0x4c2f9893d155e 0xb4417586088c63) (w 0x19fa329c1211a1e 0x194c5128a4b1a06 0x4c2f986191396 0xa7403c807f0ca7))))))))) (q (q (q (q (q (q (q (q (w 0xc7c190863105da 0x18c600988910d06 0x4407e8a5f1289 0x86443f86cc8cab) (w 0x18ee009863a8caf 0x18da333c48d0ccd 0x4c6b7466d8026 0x31746b8466f8176)) (q (w 0x19de0098dc68ce3 0x20aa33fc0131789 0x3bc40040cf819e 0x2aec0968d5c8d27) (w 0x11ac0cf469b96ca 0x1a760658de2833f 0xdea06fc0df0ef1 0x17442e689a9169a))) (q (q (w 0xe8c0ee87a50332 0x92c07f87cd0c76 0x24fc34e800b047e 0x10141f741998512) (w 0xdec2a38c3686f7 0x66421285cf0ba2 0x10ec12482890496 0xe8e0e0843e8333)) (q (w 0xc7a0dcc1b903cd 0x20420f3c80b1af6 0x66221fc861041e 0x33420ccc0bb0cfe) (w 0x299a2e6ccdd1246 0x362c148463b86e2 0x20c06746a38176 0xeca067c8610ef6)))) (q (q (q (w 0xd5423d46af877e 0x64c4a7898c88f7 0x1b9e1b586ac8d6f 0x90c2d180b30d3d) (w 0xd4c2ab40b38572 0x26a42e84243869e 0x1a7e3518a248b47 0x36f2351c1990525)) (q (w 0x76462f402d805a 0x31b448646fb8a1e 0x92c4eb81d90d6e 0x4f20ecc26f0326) (w 0x27da35bc8ab18be 0x143c05586fb19e6 0x76453440ab8022 0x7661258291052a))) (q (q (w 0x2ddc24d84c9138d 0x34055829503b2 0x4c57040ab8496 0x201c333880c8a1f) (w 0x23a333c0131012 0x53c5f146fb807a 0x116c4d28c1a8dff 0x310c37f85368e0f)) (q (w 0x1a8e351828e8a6f 0x83442a85290e75 0xf7c5c34529841e 0xaec351470b8666) (w 0x280a389c1710e1f 0x1c96604871b87be 0x2c7a39bc20f1b55 0x167c2bf4771861a))))) (q (q (q (q (w 0x9ce2a082728f1b 0x37ea3cac337152d 0x118c26d4799801a 0x136e2fc8ad288c7) (w 0x1ada3cdc5ff19ad 0xce455346b780b2 0x1f0e2288e528f7f 0x158a284c5ff0a11)) (q (w 0x4458e45638022 0x1c2e19d870a8f93 0x30523e6cce514d5 0xccc2d048059216) (w 0xe6e199839a8b43 0x14d20d9c1350365 0x17fc1b445358a6e 0x11ce193847286d3))) (q (q (w 0x26ca0f3c01303cd 0x4c461453799ca 0x6be09a81ae90f7 0x14a21d1cb2d0745) (w 0x171410845298406 0x220e71d8ce68423 0xc7a07cc90301f1 0x21dc34188858026)) (q (w 0x17ec4a648878252 0x22860098e109117 0x34a2d0c33b0b41 0x17e404a40d38bea) (w 0x17e615c8d40812b 0x11e206ac42501a9 0x4c27344798192 0x14a641c852889cf)))) (q (q (q (w 0x220a108c59f0421 0x21fc09348838b6a 0x386a43fc071041a 0x7c4ff48b181fe) (w 0x127c25b4045808a 0xbd617a8b989173 0x10ea383c3df0e0d 0x8042a448c382da)) (q (w 0x231e0a889a8918b 0x88a464c0bb007d 0x3043f348cd920e 0x371471e48d38ec6) (w 0x1d3415887fa91ab 0x23761b885cc91b7 0x237e65a8c59024d 0xfae1f5824f0b0d))) (q (q (w 0x20c20c8c19114dd 0x78c3d248e3986a 0x239648a840b13c2 0x217a0bbc1770fa1) (w 0x23ce3f0880b0542 0x11063ac84410e95 0x23d620581e313c1 0xec247dc2a109b5)) (q (w 0x1d3a36fc4fd0dbe 0xc043fe490d8182 0x2692487c9270eda 0x246e47e8c1b125e) (w 0x107420f82ab0565 0x1ffc28f85210e9e 0x29c0a085868557 0xdf420a8445172a)))))) (q (q (q (q (q (w 0xace55683e70066 0xb3c02581c90365 0x140d9441d85a2 0x322c4e340058476) (w 0x147e1c886b8883f 0x148669683cb0d35 0x1a6e60483cf12e1 0x11bc0ca89d91345)) (q (w 0x31044d2869a8d73 0x4c506469b9576 0x23bc1ae8b089243 0x77c5fb846702a2) (w 0x248e44a845b03ba 0x33aa492caaf1001 0x2022493c013155e 0x1002497c013155e))) (q (q (w 0xe042a280110cde 0x2492337c45b08d6 0x249c49749258026 0x2494237844d0cde) (w 0xa5c1a2834708b6 0x248c58485d111de 0x77c0a8820317ee 0x116c23381d703ba)) (q (w 0x14545e641d7912a 0x11bc3ba88ee8cdf 0x248e6598c58912b 0x27ba492c4e511dd) (w 0x380c40649278b3e 0x24d66cd87d6925f 0x203442e8bc30e7d 0x24e666f8222926f)))) (q (q (q (w 0x206c0098c5d03e9 0x250e40587a71076 0x4c18e879b11e5 0x28344ba84fc928f) (w 0x4c400880906e2 0xcbe009832e929b 0x231205ac3bf0169 0x49c14384cb00d2)) (q (w 0x11fc63d835906c6 0x241c24984d91352 0x67c0a88013115e 0x35c29881df1672) (w 0x17b40ed82df05c6 0x143c3c248c58616 0x35c474814f118a 0xc2c2f681db05c6))) (q (q (w 0x6ec1d183808f0b 0x116c185819f0a5a 0x75c0dc41bb8f0a 0x67c0a880511352) (w 0x6dc17181030616 0x53c5ed8549195a 0x1e1422d846f0616 0x2e0c08140518376)) (q (w 0xa346df41b985c6 0xb7c2a4820118c2 0xfbc0dc82e300aa 0x77c0ed84671706) (w 0x11bc22d81bb00a2 0x2d22028c30b0f0a 0x54402888ef134a 0x1463c2845b033e))))) (q (q (q (q (w 0x119c47789cf1825 0x16b429888c703ae 0x67c0a8878500a2 0x2fdc08c40518616) (w 0x16405581db027a 0x14618580511156 0x324202ac2b10edd 0x466405873118ba)) (q (w 0x73404b825d1569 0x434085831d063e 0xa204bc62b0d1a 0x345f7413d9322) (w 0x15602a87448373 0x13f20ddc5691539 0x12da0ebc387071e 0x7920c2c18f030a))) (q (q (w 0x190c4938ce504de 0x12343f941db8816 0x2fe43ef41df8fea 0x9760d588a883cb) (w 0x6d2137c6d709c1 0x22f451e43818ca2 0x76e47a81da870f 0x315c02583430d21)) (q (w 0x75c1a783d907aa 0x277c2468c1f076a 0x25d446b837117da 0xd3e45786b5141a) (w 0x214a1d1c4cf1211 0x1c40fa44e18a2a 0xac44454071841a 0x152654382e28a5b)))) (q (q (q (w 0x18ae42983010eed 0x218c4328ddd10ad 0x241c2a44651909e 0x15266a4822305d2) (w 0x2202348c0710be5 0x311a3c2c4db10f2 0x370401948c5801a 0x365c2a38768918f)) (q (w 0x15463f87770ede 0x152c44886830e02 0x1dfc2c585d50bf6 0x22ec4548d2e8ed3) (w 0x23fc0aa49278356 0x18240a1863f19c2 0x33b449382070416 0xedc52c42078356))) (q (q (w 0x1cec10c88088417 0x249e21284868c7f 0x1c8a4a7ce3314a5 0xe403746158c2a) (w 0x1be37e86208073 0x13fc5e987090ada 0x333c4ba851505e6 0xbc41e085f30c32)) (q (w 0x1be384806e8c43 0x17cc346829909b5 0x37d4075845492a3 0x1bc35d823312f2) (w 0xbc42f986190e12 0x11564a88095071a 0x18842b686a90ab1 0x250417984ff17a6))))))) (q (q (q (q (q (q (w 0x17cc30c8ccf12ea 0xe3417883c107f6 0x178a179c515012a 0xa741c682f306aa) (w 0x25043888a850ab2 0xfec2f9868d199e 0x145404a82f10782 0x1a8427d83ae85e7)) (q (w 0x10bc05083da86ab 0xd4c1aa85770d5a 0x22bc421881f0d2e 0x28a43798ccf12ea) (w 0xf041fd854b1c82 0x1fec28a809505e2 0x123404543558d56 0x154c1aa832b0712))) (q (q (w 0x1c2404a8ccf12ea 0x152c720851500de 0x85c3d782130ff6 0x1154521408b9086) (w 0x1bc11989790116 0x207c3d782f30c42 0x39042f986191086 0xbc41e083fb0a96)) (q (w 0x1fec42c8515012a 0x1fec2a58e4112a2 0x4940368d0280df 0xc34455406d8252) (w 0x256096869a8117 0x278c0e2826917c9 0x5d40658bf10526 0x21d441741c58016)))) (q (q (q (w 0x8ec5cd80a304d3 0x69c11382590312 0xb4c168831f063a 0x21dc47089190d06) (w 0x9d443188430c5e 0x216424b880f0026 0xf4c1f382688477 0x714345898f0d6a)) (q (w 0x203c00980830876 0x49405d806910b2 0x7162b4823b024e 0x8b411b81890ac9) (w 0x218c33c887d15aa 0x210c40f87af038a 0x71642c880f0026 0xbbc3bf809514b5))) (q (q (w 0x2a3a11dc80f108a 0x20bc1f389e91c12 0x35c06d80eb0efe 0x1d0428980b484d3) (w 0x250423780950bda 0x49c2a0863310be 0xba400988450476 0xbc443382ef0efe)) (q (w 0x125c13481c5101e 0x47c0328c3a838b 0x121455d8c090d72 0x10ac406406588de) (w 0x2d9c694411f825a 0x9a62328c868477 0xbce10482ad155d 0x2b5218ec0131121))))) (q (q (q (q (w 0x18045b082a705f2 0x2fc04a877d01b2 0x2f140fa8127017a 0x1cfc45288410106) (w 0x1eac40e883f00e2 0x20343af80130be6 0x27421c40d98f96 0x22bc35a80e5144a)) (q (w 0xcae20d84bc81cb 0x14921aac54501b1 0xb24140438d871e 0x17cc33980c1144a) (w 0x10ae05d85be871f 0x1ba41018deb126d 0x203458b889110fa 0x66414682e90026))) (q (q (w 0x2e8c17382e310ba 0x3640de85410a8e 0x29c5f9428d8856 0x86a215c28d0d82) (w 0x145428e887d0302 0xc14432880d17ae 0x374331877d061a 0x18dc092807f16c6)) (q (w 0x7a440e87ab127a 0x22bc48382e901b2 0x2ec2b1882d06fe 0x6dc0d1835510ae) (w 0x4c06c8c3f0856 0xa3614686c1014e 0x207409480450249 0x232c34e8b88808b)))) (q (q (q (w 0x218a215c2e105c6 0x2f5c15887e30e26 0xc1c1858ad519b2 0x2c3af842b05d2) (w 0x35c4488683001a 0x4c40680bb144a 0x15aa215c355051a 0x2514212866f07be)) (q (w 0xdfc280882d0752 0x219428a88910dd2 0x1a7417343a990ae 0x2c1d481a3164e) (w 0x89436d893d001a 0x2ec0098a2501ae 0x21742158355051a 0xee2146c0d90a82))) (q (q (w 0x290c3d0870907f2 0x2c5c5758e031106 0x145414688630ca2 0x21942a0854710ba) (w 0x224434186e90856 0xd5442b8013101a 0x36441f881d0f56 0xea62a380d8851b)) (q (w 0x152c420811f00c9 0x6dc02886fe8857 0x2b9c0b6870e885f 0x2fec16f8a1318de) (w 0x14062bc80d888ab 0x1404138847515cd 0x3644208455037a 0xa02138c54b17f6)))))) (q (q (q (q (q (w 0x1f8c24c80c1008a 0xbe4146842f04e2 0x1d7c3be892d05de 0x184c483873f0856) (w 0x2abc47688af0432 0x36441f87ab06aa 0x802022c2e90bfe 0x98c56a42718346)) (q (w 0x10ae3848a990782 0x217422ac54101b1 0x14062a0885c88eb 0x174459884ef17ad) (w 0x289468a8ad48a4b 0x2d941dd45538026 0x1cfa1ddc84111de 0x19bc10c8b171ac2))) (q (q (w 0xedc1d48841150a 0x281404a877c8ac7 0xa7c56a804510ca 0x224434188410ebe) (w 0x1cfc10c860a8ad7 0x4c40684750ad6 0x218c296875e88eb 0xea442788411352)) (q (w 0xb42296c41b101a 0x24b4070859b012e 0x1864406883f0ff2 0x1df423a80130be6) (w 0x144c63d8804812f 0x21f42ad829705d2 0x1ba41db880d155e 0x12222b5c0131122)))) (q (q (q (w 0x86439f8c090852 0x20341d488410ad6 0x11456a44298a96 0x218c3af82b1008b) (w 0x1404009880d0852 0x4c022442981b2 0x284442b4045901a 0x1df422686b50a7a)) (q (w 0x15ae22d882d08de 0xa5c497852510c5 0x1442b5885d008a 0x11bc22d882d012e) (w 0x210423f844d11de 0x1f8c00988af0852 0x62c431409788ea 0x114296892f0662))) (q (q (w 0x25c1d484291082 0x220a022c0d90a02 0x11440688631c06 0xf0204bc3a90836) (w 0xc5c37e89890b32 0x203441f87ab0856 0x2244386804510ca 0x137c65044298026)) (q (w 0x15643fc84cd051a 0xa9c156842915f2 0x2244374880d052e 0x145423a87e30026) (w 0xa362da804510ca 0xc84502811f0ef9 0x215c04b875f051a 0x217444883550d06))))) (q (q (q (q (w 0x114432880d0026 0x215a04bc48508aa 0xeec4c4811f8a8a 0x14b444883310e1a) (w 0x25c226845510ba 0x2194406801301b2 0x158c08f4097808a 0x36442e88910dd2)) (q (w 0x114432880d0026 0x11f44388b41012e 0xe5a04bc841012e 0x151442b86510a2a) (w 0x203406c8aaf052e 0x1ba404b804510ca 0xea422a885d1122 0x389c3be411f8026))) (q (q (w 0x11fc243844d025a 0x1c3404b804510ca 0x86439f80131122 0x203422a885d023e) (w 0xa3606c854510ae 0x1df434b84531c4d 0x290c1f8897109a2 0x10ac14683b71812)) (q (w 0x85c2a2873f10ae 0x2244386811f0432 0x219404b845510ba 0x213c009880d008a) (w 0x20fc42080d90752 0x2992022c7ab103a 0x151c3dd40978026 0x32c064879081b3)))) (q (q (q (w 0xa361b58a0a823f 0x1a3c11783d70aed 0x2c0c37086e30c02 0x74c0c6854f0a4e) (w 0x2ed41a980490042 0x17cc32e8c4903f2 0x28a43798a0d112e 0x8be2468d4f0716)) (q (w 0x1ba42a28c110875 0x1d842fd85131122 0x228c2ca83b886ab 0x17b43b18a99113a) (w 0x1d543a8874705d2 0xc7c10784cf0bf6 0x222415785f30d1a 0xd542a2843b041e))) (q (q (w 0x10943b085fb0836 0x108c5ff874f0052 0x1d8a1aac7590eae 0x1d5c022864b1bb2) (w 0x108c20d83550ec2 0xd5621287590842 0x150c1aa853d0eb9 0x1d1c041839e86ab)) (q (w 0x83c2fd87550ea2 0x1d743a487610e9e 0xe5e21285470a7e 0xe7e02283e711f1) (w 0x1d141d4c0950e45 0x1d5c0d587c31aee 0x1d842fa83550eb6 0xf021ddc2f1084a)))))))) (q (q (q (q (q (w 0x1c243a743d78b16 0x98c2ca8697181e 0x299444e83bd0dd2 0x1d1c28a8a431122) (w 0xe1420d87550ea2 0xd543ad8757134a 0x10943b084cf0bf6 0x28d2214c3970eb2)) (q (w 0x287c2d387231576 0x1ba42f285891786 0x1d3c4488a65113a 0x106c214876311de) (w 0x125c3ab89a50846 0x1d7426785fb06aa 0xe5c3ac84250ec2 0x1d3c384887c8853))) (q (q (w 0x67c5fd869705d2 0x163451087630682 0x265413185890b16 0x1d1c4768a65113a) (w 0xe1420d87550ea2 0x133c2fd8757134a 0x123421287610eba 0xe5c3ac8429008a)) (q (w 0x13fa0cfc3550eb6 0x1a5c3088519034e 0x16344ba8a210682 0x28344ca8263030a) (w 0x1d344768a65113a 0x10a4022848d033e 0x1d1c3ae85fb099e 0xe1420d87550ea2)))) (q (q (q (w 0xd543ad8757134a 0x10943b083970eb2 0xbc41fa85dc833f 0x8cc11682b50e0a) (w 0x16e417a81850ae6 0x1c0438689950dea 0x162c44888ed0e3a 0x2c2c3b185f513f6)) (q (w 0x1d443a38045091a 0x1d641c287570eaa 0x6ac65e44298ec2 0xbd415082f10f06) (w 0x16e40c7874f0bea 0x10a42b487551126 0x108c3ab89a5033e 0x1c042f986190836))) (q (q (w 0x1d342fa88910e1a 0x1d841cb83550eb6 0xeec65e418f884a 0x16245e487530e9e) (w 0x10a424b8763031e 0x1d6c1cb819f0e9a 0x108c3ab89a506aa 0x17920c7c41b084a)) (q (w 0xa5c2c384110522 0x106c4be8893044e 0x1d242c4801305d2 0x14bc2a0891b0bda) (w 0x1d34214818f11de 0x1d6c4d284230836 0x1d841cb8355092e 0x1d5c210819f084a))))) (q (q (q (q (w 0x27dc208841e831f 0x1d3c44987cf052e 0x150448d85890026 0x108c20d88ef1616) (w 0xe5c1aa8497134a 0x10840cf84250ec2 0x1caa17ac18f0eae 0x371c6df43bb98ca)) (q (w 0x114246871d07a6 0x1d2444982970776 0x1d8c2fa875b0eb2 0x224a1ddc5410ec2) (w 0x1d8c2fa83bb0bca 0x67c1cb841b0ec2 0x109417a8355031e 0x1d242f284408777))) (q (q (w 0x287c2c08541044e 0xeec2c4858b008a 0x63c17a87630bea 0xd541cb8497033e) (w 0x306a0c7c4250ec2 0x2f242bf83e10052 0x1d5c2c4858b008a 0x67e24b8761031e)) (q (w 0xc7c17ac20d0e45 0x1774226847f079e 0x1d1c3484355831e 0x25439187550ea2) (w 0x1c341aa83010e8a 0x1d5c3a488910d06 0x17d40cf85410e9e 0x67e29e87630ec2)))) (q (q (q (w 0x253a1aac5e509b5 0xe5e23f8c1b07c2 0x1d5c52c83c90ac1 0x33721ddc19f031e) (w 0x15043a4874f1b12 0x1d140c789e50176 0x168c14b802908ba 0xbc19884eb153a)) (q (w 0x1d8c0c787570776 0x283c5f5419f833e 0x67e29f819e8777 0xe5c210c45b0051) (w 0x63c3ab819f0a7e 0x150446e87488847 0x2c2419f87530176 0x116c211853d0eb6))) (w 0x67c3ab818f1836 0x853 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,18943649122957368540276134029824450600),(4,14794586003383372562438),(7,1026919682631073927),(9,129),(10,4362534960),(11,810742502202146832),(13,29233222134318968871025431756740292259702395551754),(20,16309264602),(21,133055537864839),(22,1094477526070321287),(23,1035953273453609160),(24,1089998118719299741),(25,14497235079),(28,10035389090458142646279),(31,180238),(32,6752310067930112245898),(34,1982578),(40,139100771770541),(41,1288149352678916118),(42,85770027606044),(44,1094478076094898315),(46,136347495358487),(47,27716173838),(48,8633859946850014077069),(49,2040037),(50,626470204061682447425381572753),(54,117578587792402862385053713),(55,614088988508747883508341940279),(56,1072094763337013074250831249425),(68,1080966727188471920),(69,9335146978823103660189),(70,563008783400837149),(72,19194306586),(74,15302107281),(75,66527433523256),(82,1121530463070650578),(85,133603213631635),(89,1121529913046130869),(90,13577380161132188672017),(91,10183021592041931055122),(92,1053963273782313099),(99,14462490561363849658374),(102,28789915670),(103,76171182126839188633288751),(105,563016481593196636),(106,1139539913106743513),(108,15502671918),(111,916146356987535491015058538524),(114,70374851690515),(118,122407096840672632358789126),(119,851248505401376795),(120,222849156487367541195838472207),(124,76472970792326687393185806),(128,8117553796211801292946),(135,1974287),(137,136905372696788),(138,8855473083357954695207),(140,111230030490288337657004079),(143,100615448510528),(145,157240564826126),(149,70370489188366),(152,80273610948643),(157,91819019944070),(158,133605495488666),(159,98416089710726),(160,124804368777350),(161,14905419600110310195234),(162,92918531571846),(163,95117554827398),(170,194621209362531),(179,10846928735012546469894),(180,10847144907794660253702),(181,10847144912192706764806),(187,1116994974383554617),(189,1288131758479073302),(190,1035923583082487942),(191,5111635216467800335646038409986182),(194,1612345298024603689),(197,1121522766354972872),(199,1777688),(200,100617193595030),(202,139102717714577),(203,213014),(204,1121499123834839191),(207,16913408024),(215,20605305834445075151186452002658992134),(216,10994520702001000833034),(217,262473513392659557448776220682),(218,10994736881380184383498),(220,133606099042451),(221,9298280541962477576307),(225,131948911976471),(226,614091710363202360099753361467),(235,1630361895557537869),(236,1094477526070411414),(237,1139547611231650008),(239,8634112156672665083962),(242,8634112154473641828406),(243,11807051246232075632688),(249,11142342363015744405542),(250,8782600301256811104263360223657998),(259,2219279538096384770845379163306883088590256057274513768466),(261,16711909457),(264,626472924550627491054408589512),(273,428),(274,416),(279,11693395901397533929811390012770551132068507861026),(284,11289668611578937106450),(285,3568293472953451970434335979400704360628559878),(286,11289920815357093109778),(288,101167352160403),(289,13577380161132188737607),(294,1139547611231822045),(296,950361788171845811),(297,1089971177462849682),(298,599232499111769452597506064552),(302,91277847448039477437923375),(306,626472622208523650349258973356),(308,1139531115805499549),(309,103916131229862),(310,139102986346675),(311,15053083657681976754216),(312,792729752825872427),(313,133606837543093),(326,7505387883296789250697935456788507),(338,4722911482202137485337),(341,2535600816102142109750170166435874),(345,1094503916833038552),(346,2028399433919380983149711151349784),(347,2434136759790973803798492227059736),(350,385050),(351,16644513974),(352,11806492703664302841873),(362,11585037213481465954351),(370,576524531696025650),(377,576496489585778713),(378,648554083757973528),(382,1504321028166443022),(385,2515266397298923014271456770277404),(391,1040432681273638935),(396,9335115471767922434203),(398,413),(405,9335043412520186945592),(407,8855473083357954695210),(423,21269980674613375845249318367881609230),(426,11807033199945648185403),(432,1135044011537080521),(435,139104932815056),(436,1441278881935401020),(438,37783101309053013345042446),(441,247615514018863101733507317766),(443,118761551487123),(445,1103514964244193426),(447,576520133112717354),(448,14905446625006609326090),(451,73450914353572713774268550),(452,1630361895557636173),(454,2515288693821595278891962281033762),(455,4722641234886266380313),(459,8966203113792178192600),(461,15436849365),(463,94909679841768682671276091),(464,1080943078560579610),(465,886401642377635721902182293551),(467,972836349491232782),(468,125354861854736),(476,15053052125886106181698),(477,576519582283071558),(480,563013732679901244),(481,4036605040895039463498222948209950719916474408),(483,1085492868750647441),(491,4612231017211802509372),(493,1522266157712302098),(494,1522279351851835410),(501,133605830910099),(510,1666466566462398514),(512,8929260079446553149574),(513,96723363286691964153946159),(515,1360149214235320362),(517,1139547611231649980),(518,1080992019109970070),(519,134702255218834),(526,52174349017582079009859655311515041832),(527,73450729886136926427529366),(528,16980533469),(529,16309428248),(532,132505379463192),(533,67959377742452257339824210677961392162),(535,1139543759182487725),(537,1089987120515678387),(538,62126769504303),(541,1425454),(543,1135039055814598703),(545,9335133469124001595504),(548,986403777450582091),(561,9335169527061702992077),(569,2028471242300489109506482273075206),(571,2312442300355490579888528234397719),(572,126456119541907),(573,297137347494756763937762803746),(576,2271877479334687806636249575604240),(580,9335174029561080512725),(583,4125806661722910743014263376384913609589063714),(584,194621209395299),(585,16242262243),(587,15705358563),(588,21269960407058144679213519958347923490),(589,1859759),(599,1121528813669023904),(601,1072111387911986405949902807054),(604,316949223900487379383126261798),(606,9335043359741414219832),(607,1094501715594895495),(609,9335174029561348718773),(620,626472924366164552817562976456),(621,1441220604597854264),(622,13282160193960348811304),(624,9298194903193631940710),(625,7017998479299053705291418459914246),(627,1035927974148694058),(628,842269349062525062),(632,1117024664621465800),(633,9335043359741414219801),(634,7627097208897392872371151748735037),(642,1121530462131069129),(644,11806479219254303776797),(645,15906463915),(647,1237018),(648,59822521210098784730594229708680224808),(655,269901155141203033518137425948),(656,1121521662279524497),(657,277331515939561726010775109666),(660,584378429263391017159820189743),(665,432),(666,73148867591322213893497014),(667,623997044361407791259610415304),(668,79172421165120),(669,1135039063399309484),(676,6899847957630794719254),(680,1135041812513587335),(681,292766415130648598),(682,13577884602226021564470),(687,108207346902780901425987648),(690,174242352316368503129464844244816872292370),(700,6899911046515867697290),(706,1134973634403524672),(718,13724936103172250435636),(720,1121529913986040021),(721,1121523865866567864),(722,139104530112690),(723,1139544311555612853),(725,175926223011896),(726,9335169527061702738093),(727,1117027414004367540),(728,1139513522210095258),(729,1135043461982617780),(734,9150638968851158327395),(735,1269782),(737,127007687368839),(739,1080983769819512859),(740,9187573047675716051094),(742,40686628233238),(745,307042983687451524422865059874),(748,131951059927055),(752,4722884429266077171738),(754,16644489273),(761,3539072),(763,1080964526017429616),(764,76473745650164369345388712),(766,199027308986435),(768,14351864145614343323654),(769,371),(770,14499438098204019736582),(771,211692274780913678),(772,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,356564514415498566135972323352),(779,1360182748199043086),(780,3547451),(781,1288161447038025775),(782,3481873),(785,3514649),(786,8855283929978474725434),(788,3416349),(789,9298194926832661831741),(790,3121439),(792,30225580753349874091950114),(794,8590147598),(796,14499591230488700059682),(797,481935193276629006),(798,14794739135668052885538),(799,1053921485226065969),(800,3186983),(801,1139547611231617208),(802,3186987),(806,3219763),(809,136123914217843328727649065152279419633670),(810,1053962721878720659),(811,4722875425365692727313),(812,828762948695883823),(813,14315123807345938333762),(814,3547439),(816,76473708738656327737770163),(818,3186995),(819,8929278100439850025010),(822,180241),(823,13577366650333239771216),(824,1360219038525284394),(825,3547447),(826,9298276032309361516649),(827,1237039),(828,576493741612089370),(830,14020088512500852293692),(831,385046),(832,80273610948675),(837,1059731987519132603201716969498),(838,3547457),(839,14647165200672710262850),(840,38689315873756188189671441),(841,981888630937616411),(842,14315231909132372639788),(843,15052993570294320398402),(844,3318099),(847,6789226048229694988314),(848,3514703),(849,1121499123901980838),(850,16616688715104353277841031299877453839),(851,3187027),(854,13356005721448725102666),(855,1504264402646474766),(858,3514715),(859,8965964399369407094918),(862,80273610948709),(863,1035926881885814886),(865,1139547061408899277),(867,3383655),(869,76171477315281164759933111),(870,19193348113),(873,1080944184179867760),(876,1116992771736477756),(877,3416427),(878,3948044635120968810538),(879,3984978658962830868494),(883,13356357008817132494946),(885,13651153631026661179442),(886,4722875449006535221265),(887,1116972981198831736),(888,120960977158219),(889,3416435),(890,3449203),(891,35063091961364546388115530),(893,62871559003791606865297543),(895,9335142475223409205418),(897,3449209),(898,2454431560583041301546289728946210),(899,9335137994166253543628),(900,123616834470152191827386402),(901,139102919499930),(904,11806479192865622130736),(905,1121499123834757255),(906,9335174031210683580598),(907,11806425149669825175577),(908,13208413748962376736809),(909,1053963273782337740),(910,576524531696156754),(911,28723617905),(912,118760746180743),(914,70730573153665746848022673),(916,1139543212178481361),(917,73450729886136926427529384),(923,72544183090809514660061227),(947,19193315345),(948,9150287690829002579996),(952,1139531114798792861),(962,4612095881731566403606),(964,819735405792378934),(966,1139547611231699154),(968,80273610948672),(970,1139544312495554773),(972,1035930730914758803),(973,1441214007528095791),(974,7822338331537795268742),(978,1026919683100868776),(980,133605159788691),(982,133605831188693),(984,12766200861172085293082),(986,1135006073687965820),(988,1121529913046376658),(991,139104597401805),(992,1094477525197996179),(994,1094498968963309715),(995,1080949679992578107),(996,76473192009125538680750227),(998,9298280542513307295960),(999,136351656190009),(1076,133605361385670),(1077,95667176218673),(1078,196819561537603),(1079,1080930438539124793),(1081,9150233644884560453681),(1082,1558304301049856059),(1083,3383583),(1084,2629919),(1085,1116992767441387542),(1086,70373106745392),(1087,4722659249833927458833),(1088,157236270161942),(1089,76171255940843675956478008),(1090,175926223011888),(1091,292766964349321230),(1093,544997684231733304),(1094,13872496542763753201752),(1095,1035947773545725979),(1096,3383424),(1097,576527280542253112),(1098,139103053611036),(1099,3481959),(1100,4722884455657577693222),(1101,8892393620597372199057),(1102,544999334170386520),(1103,100617260548153),(1104,8929278100436763017254),(1105,576522881690370096),(1106,3547423),(1107,70374851567630),(1108,11142297321521979711530),(1109,1094478076094898346),(1110,1441214007528063023),(1111,3506304),(1112,986391134678147211),(1113,75264229273503114548084790),(1114,11807033199945849511984),(1115,455617247536043656621511368752),(1116,1612345298226266150),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,11437526296992653131814),(1120,11806492703664504242205),(1121,100616656707630),(1122,8929061901823173116039),(1123,9298276039463032995975),(1124,1237006),(1125,9335151508261589835914),(1126,287),(1127,121504357105728),(1128,12359881541468409315402),(1129,138550679928855),(1130,104581381609640745281486940),(1131,3481935),(1132,70374113460238),(1133,1116994966531817529),(1135,1288149352678916110),(1136,3416379),(1137,1135035763588563019),(1138,626472924476817994562544238760),(1139,76171477310752275358351477),(1140,139104597278893),(1141,1139543211641364653),(1142,3440768),(1143,139103523545288),(1144,3481903),(1145,1117024661197946937),(1146,1139547611231649965),(1147,8486331036855090684078),(1149,11806479223652350386231),(1150,16980418780),(1151,4722830383870988599310),(1152,4722830383871055749134),(1153,1139536064883155144),(1154,3416445),(1155,3514655),(1156,108203104088588605979025455),(1157,16980418748),(1158,4295417879),(1159,1135009371148263485),(1160,120411020255379),(1161,824241204979908742),(1162,1139547611231699122),(1163,3383631),(1166,1139547611097399480),(1167,1139547611231748312),(1168,424),(1169,119859250954267),(1170,9335174025712857022685),(1171,16711811232),(1172,56220991170807508924579895),(1173,8486340029205837258813),(1176,9298212941231439749181),(1177,13208413754460270542886),(1178,981886985562406939),(1180,1269807),(1181,1035930179346415643),(1183,16711983288),(1184,3481969),(1185,15975961310915394396174),(1186,1053962723422060682),(1187,96723216235194864403709999),(1188,8486484158686758821927),(1189,96718788444595699669467183),(1190,1053962166820683840),(1191,126458334429393),(1193,1094477526137757862),(1195,2170465435547780508135207559380998),(1197,11142315338119445266446),(1198,1117021357562339383),(1201,9150639005139001606187),(1203,13208332681418425950255),(1204,139104597278781),(1205,8929174493463661822102),(1207,9335079442422691348680),(1208,131955892592797),(1209,139100838666357),(1210,3481963),(1212,11585073225236054728730),(1213,139102986403949),(1214,4722848401019082522671),(1217,125902202085433),(1218,1080959577744744497),(1219,1080943079768596527),(1220,14020088508102268911676),(1222,1026919682631098536),(1223,126457931284614),(1224,133605361270938),(1226,3449191),(1227,125359158419673),(1228,129207314825421),(1230,702630265642000443),(1231,1026942225169875094),(1232,120410617782426),(1234,15302598860),(1236,136904500256972),(1238,837728358858350635),(1239,1090000867967975594),(1240,1338782651207984607975840436797446),(1242,125359158419656),(1243,1053968764360220736),(1246,136903694032953),(1248,9187577558973267247304),(1250,1914056233065988110),(1252,8486326530506415587462),(1255,132506453704913),(1256,9298280542513307254996),(1258,9298140916629864972444),(1259,1094477526070542490),(1261,139104060407869),(1262,9335169527061367455961),(1264,1139547611231781084),(1265,1094477526070509718),(1266,133605361385622),(1267,133605831123122),(1269,139104597270716),(1272,14094508182),(1274,851278746333962378),(1275,1094498968359362743),(1276,13356005721448725102683),(1277,563016481593032760),(1278,576511335945879578),(1280,16711827606),(1281,1053963273782313164),(1282,1441220604597829661),(1284,8633923006042299809964),(1285,7505387856700126030729720984199195),(1286,3473536),(1290,157234122432534),(1292,13208332681419164295238),(1293,127008090022023),(1295,1099011914909311159),(1296,13208413754460270772294),(1298,8590147606),(1301,576493741612023834),(1304,70374851567638),(1307,102816619479187),(1309,14765719633),(1310,1058448728716075162),(1312,157233853972505),(1313,563012083009781840),(1314,130306826453197),(1317,576491542320398358),(1319,62870636635062723996123271),(1321,126458334429384),(1322,1121523865061089449),(1323,9187577558973267345608),(1324,16711909584),(1326,15906570445),(1332,1094478076094898330),(1337,116010826260627),(1339,13355924648406880313355),(1342,1121529914053157077),(1343,1292583126337929242),(1344,1080992019110232231),(1345,139104060399804),(1346,563012083009585200),(1348,1558296054712582203),(1351,9298276039463033012434),(1353,9335151511563212128460),(1354,1058466323049701515),(1356,123617277192009961460531234),(1360,139104530301141),(1365,1558314197728321565),(1366,133605428519114),(1367,70373106712624),(1369,136905506906317),(1372,120410483171473),(1375,1135040710250332316),(1376,916142128071627735384957280306),(1377,43985431379985),(1379,120960976576539),(1381,114852675792881974466011165),(1383,247605539200129040543652315146),(1386,70373106745400),(1390,1657393389933232205),(1391,15089733922307694616582),(1393,1441220604597854256),(1395,626472622208523650349258932396),(1397,1441220608355999797),(1400,1666466560019808338),(1402,940909693458729988909940834361),(1403,8590147601),(1404,68723839295536),(1406,139102919524560),(1407,9335169527061367455956),(1409,307042983687456028022492430370),(1410,114852565094406983399596124),(1412,1089990971088339142),(1415,139104530219221),(1417,1378133375638200343),(1418,10067058759),(1421,1058466873409495179),(1424,1135043461982617789),(1426,1089975025887764626),(1427,8929066404872709161106),(1431,4722884429816101527578),(1433,1558295504352788539),(1434,96718677800186443045756969),(1435,75264192600716640591093934),(1438,8929070911221921120426),(1439,4237577169922119083631047376055497164277121058),(1442,1950089428668301334),(1443,133055538405577),(1451,14020966716625669070901),(1453,563008783400542222),(1454,1080966175620202523),(1456,117269494144196338226946082),(1457,14942272563556993163270),(1458,125359158263965),(1459,11806492703664504217625),(1460,122105197422654854925770786),(1461,102816485294234),(1462,74960116241692341310070841),(1463,1139531114798727325),(1464,133605831155925),(1465,1139540462862295197),(1466,1058449279075868826),(1467,133605830647955),(1468,282280555164973319511150526504),(1470,1094478076094660755),(1471,601707171482019217629267410998),(1472,1121529913046163637),(1473,103366643761299),(1475,9335079442422691332250),(1476,1103514961828012178),(1477,8523422703179470684310),(1478,1094500068474699926),(1480,1135011021960126620),(1482,98416425255046),(1483,8966135548799832473746),(1485,133605831172274),(1486,133605831172277),(1488,8966135553747634798738),(1489,8929066404873044705419),(1490,1040432681274695830),(1493,73450766964291902237212876),(1494,2089335797133173826439968242941962),(1495,129207314784410),(1498,576487143736950822),(1499,11437499272096421175334),(1500,245128752427198072621331791882),(1503,8634058074443668545626),(1505,1657386792259166225),(1508,134156727894235),(1513,562985691509047338),(1514,163425616307353245215308726278),(1517,9335169527061367193780),(1518,98967590600768),(1519,119853948690496),(1523,115460466196614),(1524,66524816007216),(1525,1504261105521393734),(1528,100617260753031),(1530,1974499),(1533,9335151511563211866284),(1535,8966176092194413961416),(1538,118761350152338),(1539,6494042137350181625991),(1540,125358554357905),(1541,76473745663680668939780263),(1542,623997044361407791257462661287),(1543,13577348635934797389872),(1547,74962293209714411527602344),(1549,1085492869287575764),(1551,1558304301117038618),(1553,990912328639144093),(1554,73148498570862451714842824),(1555,13355929156955920621615),(1556,76171477315281164491440278),(1563,128108541444306),(1568,125358285881504),(1569,1080994218401956011),(1570,9298276039463032750258),(1572,13208386729564038815782),(1573,981851245260578873),(1574,131955691249808),(1575,14462490573459618586630),(1576,9150639029324163661929),(1579,1630361895557619754),(1582,131951059410991),(1585,247606446115881703097323814922),(1589,74960337634145321691955320),(1591,8412557571359201657000),(1592,1026919682631073959),(1594,68915745411550324989280394),(1595,9150404784419448447030),(1599,113643749955257346237980728),(1600,100067303047222),(1601,6715403041492127555638),(1602,133605361385607),(1605,1094477526137757831),(1606,68915671629080378624761991),(1609,626472622208523650349258932401),(1610,2028374673607142817089751238328326),(1611,120410617364555),(1612,101167352135827),(1613,69823878640316744065187990),(1614,563016481593065532),(1616,9298280542513306992820),(1617,11437499272096421175318),(1619,133605361016971),(1623,68916815309192502525001883),(1624,139103523545305),(1628,1139547611231748280),(1629,8486484121854260568154),(1630,1974318),(1632,126450682748951),(1634,100953939833753197487767566),(1636,9150620988537844391975),(1637,133606300934345),(1638,8929061902373466005673),(1639,28455182449),(1640,183623408468015),(1641,3367548648892260790728930442054176270729756678),(1642,1288061932712206361),(1644,11806492703664571342873),(1646,19193520150),(1648,14942159963120948363279),(1655,10552672603038189838358),(1658,563012083009323025),(1659,1288079525166833681),(1660,19940793260981850140194676532354359330),(1661,10847144907794660253719),(1663,13208337187768711438383),(1664,1914089222441812010),(1665,14351864159359312551942),(1666,68723839295544),(1667,563012083009732650),(1669,1026939473034977425),(1670,63145347830456800377835441619514777626),(1671,14351864157160289263626),(1676,921139219441970303187357696050),(1677,10884029392041627942946),(1678,97315369525304),(1679,13872496542763753201720),(1680,157233853874183),(1681,563012080190840879),(1682,891425031574052344718489354278),(1683,767614100285683728870908674075),(1685,21270183481367067735327128900281384994),(1689,132505916383377),(1690,139104060145821),(1691,1089998668676251814),(1693,4612203994514123972650),(1695,103912439291952),(1697,9335174029561348661427),(1699,13429788193594314154028),(1700,62126769537071),(1701,33067857343278268256500813882572209388418291269666),(1703,576519582752784426),(1704,1010267275345448851108805279782),(1705,487304290122605574901487157182466651111458),(1706,157236270161967),(1707,2028404388097315963414624241598479),(1711,101167352037399),(1714,9187564041576710930589),(1715,9150404801458388541468),(1716,9298001285247925452954),(1717,11806492703664235683857),(1721,1080943082922696719),(1725,9298239962829606625341),(1726,1080983767806246939),(1731,70374851321870),(1734,4722848401019082498074),(1736,91276150149420264703877134),(1737,1053921483749416976),(1738,119857237680263),(1739,792357796324418884869007278127),(1742,4496506894),(1743,544997681681326127),(1744,138851822372180542020913183647253517320198),(1745,1139540462795194525),(1746,1080962878159519856),(1747,157234122432526),(1748,7626800101776549144912080545464376),(1749,8855491099955487432747),(1750,837755302261776400),(1759,1035943375365660822),(1762,1135026965348057115),(1764,76171477310785256679997496),(1765,9298212957725321977899),(1766,1035937327380496551),(1771,1425423),(1775,131957100691503),(1776,8486484144393913065499),(1777,842273747645841542),(1778,1925166),(1779,1892398),(1780,1010196855453372303454191026242),(1782,9298212923639857995875),(1784,138548129792015),(1785,1414163272303001629),(1787,4722848400468722704410),(1788,102816686727315),(1790,626471110534501579180253347979),(1792,13355960682153648021546),(1796,1139531116342124698),(1797,76471457997153916479946886),(1798,9335169515515353694236),(1799,576496490189807633),(1802,1504261105521311791),(1803,8966144560946687983763),(1808,972892980448026775),(1809,93696215596106098189680687),(1812,16711983286),(1814,7707939627386654650935161655869469),(1818,128656887865482),(1823,138546787049495),(1825,15369420823),(1826,1558296054712647739),(1832,1121528812863414441),(1834,576510784042360857),(1841,563012080190840849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c12f858d0e09 0x13f42bb876103ae 0x1bd42e58beb096a 0x162446b889712ea) (w 0x1bdc36e86b30d62 0x10a420a83d30862 0x14f43ad848d06e2 0x1d1c584833f06ba)) (q (w 0x11343ac80450ea2 0x306c22d875311de 0x108c0cf8757031e 0x1d145b9874c8853) (w 0x1b7c06e80eb0a26 0x1d6c2468371074e 0x108c02287530a7a 0x1c8c0398759076e))) (q (q (w 0x10a4233847f079e 0x3e2211c18f033e 0x1cc21180f987be 0x1c8c1db83330eae) (w 0x10a4233847f079e 0x67e29f818f033e 0x108e0ed8925123d 0x31fc3a282e912e5)) (q (w 0x67c3ae88c115aa 0x1d12214c74f0026 0x1a7c220c09501b6 0x1d5c18f82190e46) (w 0x1d3c009819f0eba 0x15742378a3a88a7 0x115617783170e8a 0x10a414b85e508a6)))) (q (q (q (w 0x1d740c78761099e 0x10a63a78013033e 0x67c3ae818f08a9 0x2cba22ac74f0026) (w 0x8643a587230882 0x133422a831f08a6 0x63c3ab82970ba2 0x1a0c3a7819f0eba)) (q (w 0xc7e00988910dd2 0x2abc3a282190751 0x67c3ae87571182 0xc3a1d4c74f0026) (w 0x254391806d00e2 0x133c3a286090eb2 0x114c22a82ef05da 0x1d842f282a9055e))) (q (q (w 0x1d1c1d48297063e 0x1d743ab87550ea2 0x1ba4341874f033e 0x4c2f988a51122) (w 0x114c3a54071808a 0x230406d8297165e 0x398c39180950e8a 0x1d8c17888910d06)) (q (w 0x67c3ae875700e2 0x1d34022874f0026 0xc3e00986d880e3 0xc7e3ca8495161d) (w 0x11fc60486910e45 0x1d443a3831f0842 0x4c03887570eaa 0x1d3c2a38749031e))))) (q (q (q (q (w 0x2ec4f2431f833e 0x21dc6aa8cdd0ea6 0xc7c3b18ae30d06 0x1d3c2a38749041e) (w 0x67c3ae80710e9a 0x10a43a6431f831e 0x1d6438086e90d06 0x2bd426d43a9863e)) (q (w 0x302430a442185e2 0x76c52c8763076e 0x1d740c787570b42 0x1c43a6874f033e) (w 0x1c246f44429863e 0xbc457583bd0782 0x1d8c57c866f15ba 0x10a43b083a9099e))) (q (q (w 0x1d3c3aa87510e8e 0x1d640cf875d0e9a 0xc743748683063e 0x1e40d982d2877b) (w 0x2bac59a88e10426 0x89457c88a705e2 0x1d841d487631a46 0x1d743a780130eaa)) (q (w 0x3ac18e8683033e 0xef43ad82b30ea6 0xea63a6818f00e2 0x302417886570e45) (w 0x16840ed8a590ec6 0xacc3a980eb0752 0x63c3ab83bd0eb6 0x1d3c009819f0eba)))) (q (q (q (w 0xea618f80710e9a 0x42c59f83ff19f1 0x2b8c26d85dd01b6 0x11743b18745121e) (w 0xbc014834d08b6 0x189c38683a9089a 0x15a418f831d0d06 0x1d443a3874d00e2)) (q (w 0x1d740c787570eaa 0xbe3a78013033e 0x1d6a038cde50eb5 0x241421d89890a8a) (w 0x67c3ae82251a92 0x42e3b1844d0e9e 0xc043a2845d0051 0xc7e3b1874f0216))) (q (q (w 0x138a1d4c48d13f1 0x56c0b1814316c6 0x1d24107808303ee 0x1b6c1d4875b0a8a) (w 0x17cc11286b50cba 0x11401887590e3e 0x2d943a9834d063e 0xbfc17d874508ba)) (q (w 0x1d1c3b1810b0602 0x1d743ab87550ea2 0x11343a78013033e 0x7435a84e28217) (w 0x1146c388af144a 0x113400987550e8e 0x3743ab88ef069a 0x11bc3a2845b0ea6)))))) (q (q (q (q (q (w 0x42c22d80290216 0x361c07c87528217 0x101454940f98eae 0x10ec2a38545129e) (w 0xf143a280f90106 0x1d5c0ca8c090796 0x11fc1db8013033e 0x25ea07cc18f0216)) (q (w 0x4bc1db86ed061a 0x3e423f84830e46 0xbc085874f0026 0xbe0c7819f0eba) (w 0x8643488a8500e1 0x1c63aa87510e8e 0x1d6c046871b0ea5 0x1d14284843b0a8a))) (q (q (w 0x1c8c04a8c09078a 0x1d5c2f9868d00e2 0x67c3ae874f0026 0x11fc1db802f0ec6) (w 0x1d9a017c10b031e 0x112038c07305fa 0x7ac167408d8e2a 0x34aa07cc233176e)) (q (w 0x8c4103410b8356 0x19744ba82330452 0x56e2f98a0d0216 0xb920c7cb9b0089) (w 0x67e11985e1158e 0x3342103c0730e59 0xba114c323064a 0x116c22242fd8182)))) (q (q (q (w 0xd362c38044863f 0x26d21dec56917b5 0x19ea1e2c0291996 0x112066c2d3019a) (w 0x160402243ff988a 0x110636c880e8853 0x217a229c01305d2 0x8042a0808710e6)) (q (w 0x114c17144558406 0x115469f445393ae 0x2c94009880f02ea 0x1156171800d08a6) (w 0x924220446798d6 0x119c17484550dde 0x150442f44418026 0x28344ba83a908ab))) (q (q (w 0x151442c44678026 0x119e417886708ce 0xf645ea807f1b0d 0x315c2bb84fd039e) (w 0x151442c848d06e2 0x25d4233830d0efe 0x20bc4768a0d0dea 0x10c0f482c5103e)) (q (w 0x2144022822705c6 0xf66009844108a6 0x11544c484490d59 0x15dc1e9831f10ce) (w 0x283437a870d12ea 0x216424688ed1122 0xb8c17483d90a8a 0x114c0228851044e))))) (q (q (q (q (w 0x28641dd43d98026 0x2f5432783430d1e 0x26541b88d4f0362 0xb9a0d8c01311da) (w 0x4c57b43bb87b2 0x35c009863487b3 0x11261b883b48883 0x112229c7c10089)) (q (w 0x1743f241b98372 0x20241eb880a80bb 0x1f1c43e44559022 0x119e00987f71016) (w 0x228a23ac0131295 0x4c46c447d8026 0x138e628885489bf 0xb4226fc08309bd))) (q (q (w 0x202a280c0eb05e2 0x28843f945098abe 0xa6420e45258fee 0x112293c1890466) (w 0x91c02243e787ce 0x14b62c18044848f 0x16ba24ac4950089 0x22f4022455f8ad2)) (q (w 0x124e2b484928ac3 0xc822b1c57d0089 0x4c18d43218026 0x94e2b482528637) (w 0x1121f7c56907dd 0x4c2e0456b8b3e 0x15f600985b88adb 0x1122bfc0130b75)))) (q (q (q (w 0xf9402243e187c2 0xfb61f6804487cb 0x156a2bdc57b0089 0x4c2ab455b8026) (w 0x160600985de8aaf 0x176a2acc0130ab1 0x4c2ee45838026 0x92e12580448b0f)) (q (w 0x1572127c24f0089 0x2644022455d8026 0x166e2b489d08b33 0x1122cfc9f70089) (w 0x4c52545af951e 0x16ee4f080448b73 0x1122e0c9e30089 0x1e5402245db9542))) (q (q (w 0x177e55980448bbb 0x2c222f0c56915fd 0x29f402245e38ad2 0x17d658780448be7) (w 0x23b22fdc0131125 0x1eb402245ff8026 0x18564f380448c17 0xd82310c8690089)) (q (w 0x15a45a343618ad2 0x18de3d480448c6b 0x2772325c72b0089 0x2dc4022464f8ad2) (w 0x198e0098b668ca3 0x112337cba10089 0x15a429b467b973a 0x1a3e5c080448a6f))))))) (q (q (q (q (q (q (w 0x11234dc5691745 0x15a43e6469d96fe 0x17262e480448d53 0x112358c0131131) (w 0x4c38e46b996fa 0x1b0648a80448d77 0x112365c6cb0089 0x2f2402246d9990a)) (q (w 0x16b62b485ac8dbb 0x239a36fcc8b0089 0x287c02246e18ad2 0x1bb645580448dc7) (w 0x154237bc9530089 0x15a457345518ad2 0x1c562b48c928e1f 0x11238dccb90089))) (q (q (w 0x329c022471d972e 0x19e600986788e57 0x11239fc01319b1 0x15a44d74745971a) (w 0x1d5e0098d0c8e93 0x22da3afc01312f9 0x4c43e477d8026 0x102e20580448f07)) (q (w 0x112321c6430089 0x15a460645a78b4e 0x1e8661480448f2b 0xb023d4c0131769) (w 0x4c48042c18026 0x1eb60098a2a8f57 0x2cf23e0c0131ad5 0x4c6d447c38ad2)))) (q (q (q (w 0x12e600984b88f97 0x220a3e6c013165d 0x15a46e447e38ad2 0x9562b482548ff3) (w 0x112402cbff0089 0x302c022480d957e 0x20b60098aca903b 0x383a41fc5691999)) (q (w 0x15a445048418026 0x16862d08044909f 0x1123e2c7c50089 0x4c34545a58b4a) (w 0x215e0098a308d17 0xaa231c56908c5 0x15a44b5402b8ad2 0x10062b4840090bb))) (q (q (w 0x112431cdfd0089 0x2ddc02248659c2e 0xa6014804490d3 0x23fa25fc4bf0089) (w 0x4c45a48718026 0x21f6556804490e7 0x2c9202cc0590089 0x2eac02248838ad2)) (q (w 0x224600989fc9113 0x1b0a449c0131251 0x4c0fa46c38ad2 0x22662b48d3683eb) (w 0x12ca450c9d70089 0x15a461244b38026 0x1e363c680449147 0x112455c91f0089))))) (q (q (q (q (w 0x15a45c4424d849a 0x22d600988c0915f 0x12622b2c0130ac9 0x4c72a44998026) (w 0x6e009801a916f 0x353a45ec0131b0d 0x29a402248c18026 0xdfe009837e91b3)) (q (w 0x14d2139c2730089 0x4c09545358ad2 0x23762b48ca08257 0x199a34fc0130d3d) (w 0x4c12146678ad2 0x7660ec80448487 0x2c9a35bc6b70089 0x2ac02248e78ad2))) (q (q (w 0xb9600982e48157 0x21fa32bc0130cad 0x4c6cb487f8026 0xb6016804491db) (w 0x1121bdc56906f5 0x15a437f40b38166 0x1ee63dc80448dff 0x11247ac8f50089)) (q (w 0x4f402242b38566 0x23964728044827b 0x2d247cc01315a9 0x4c6fb40b58026) (w 0xa9600982a491ff 0x112453c013114d 0x107c02243eb87d6 0x24060098d1c883f)))) (q (q (q (w 0x1a42179c01305e5 0x22c02246918026 0x24560098d8c8117 0x1121a7c013069d) (w 0x15a446241c5838a 0x76e0ed8044918b 0x1121c3c3870089 0x4c11d491993ca)) (q (w 0x10ce2b484328477 0xe3a463c8c70089 0x4c072438f8026 0x10be2b4842e81cb) (w 0xc2215c0130855 0x4c11740318ad2 0xe5e1cb8044845f 0x1082211c4230089))) (q (q (w 0x4c08544218026 0x56e009815a8217 0x992009c013033d 0xf14022419f8ad2) (w 0x9964358616808b 0x20221e2c7c70fed 0xb5640087e905aa 0x6822b4cc4d07dd)) (q (w 0x3804400403b8076 0x13a417141a1900e 0xc7438646178d72 0x21ae2c5857e8d73) (w 0xb4a48dc29f11f1 0x38422882f70eae 0xbde14f874c85a7 0x34023abc2330b71)))))) (q (q (q (q (q (w 0x13fa48fc921091a 0x24844ba837f1976 0x24a61bf87de924b 0x24b63fa86b10fe5) (w 0x3122497c9751241 0x11ec2ac4937899e 0x52c2fc447b8ab6 0x1fcc48487d08bf3)) (q (w 0x8cc333493d8fea 0x24243e9494b8fa6 0x254e37c8d1892a3 0x254640389511011) (w 0x1d743f0829f0ead 0x8cc47f49559016 0x25663ed8cb091ff 0x1f9c64e83010fa5))) (q (q (w 0x113421287e512b2 0x1f3c4fd49598ed6 0x12f24afc7e50836 0x257c3f389618f9e) (w 0x256420d87e50fa6 0x17944fd4959884a 0x19f428f858292bf 0x16d44af451f8b16)) (q (w 0x10943f2467d8836 0x25843e9467d8cfa 0x10943f2846f0836 0x19f64ac867d0fce) (w 0x2524acc12d1a15 0x1794420495f8fb6 0x1cb42a287b70fa6 0x11044d0496192be)))) (q (q (q (w 0x19f43ed89a507ce 0x1f4c34887b68883 0x33141df87e10a82 0x1f644b082230d42) (w 0x257c39687d50f0e 0x1cb403984410fae 0xcfc2f1444192be 0x11a410383bf0766)) (q (w 0x257c241872d08ba 0x1c7c35087e10cfa 0x14541e144698fc2 0xbfc2a287df03ca) (w 0xab415387b7110a 0x1a4410c8e630642 0x4b43e9874b0e5a 0x2484341897508d2))) (q (q (w 0x1e1c3ec87e7063a 0x156a1e1c7e10faa 0x1e0c37482e912f6 0x1f4c1db8219063a) (w 0x11bc0ca847f0e5a 0xf0e33e87e10786 0xd0438583730fad 0x1b341d883b301ae)) (q (w 0x2fc05e89070d42 0x81c1f8803f0446 0x11bc23f8c1b076e 0x1cb43ed87870fb2) (w 0x1c21b9c74b12be 0x1a841d8c47f076e 0xece3968223120e 0x1a8403985451989))))) (q (q (q (q (w 0x14740d843f18446 0x1f7c0f281d709fa 0x1f4407483d516ea 0x2a2407284370862) (w 0x1ad43ee87d50fb2 0x1edc49089750446 0x6c41b88c808363 0x1f6434887b707e2)) (q (w 0x1f5c39687d50f0e 0x113422e8111022e 0x1f4c1b987e70766 0xf0c4af87dd0cfa) (w 0x11b41e48c408223 0xf0c088848316ca 0xec2088c67d0fb6 0x1f6c4af872d0062))) (q (q (w 0x1a8448381110cfa 0x245c03840318446 0x1174014411190ee 0x306c2f98396822f) (w 0x6c63ed8425022e 0x1a0a1b9c031022d 0xedc16083b18222 0xe5c2a3847f0f6e)) (q (w 0x11042f283730fb6 0x1f4c4af872d0062 0x21ca0d8c0310362 0x1f4c10c84410762) (w 0x1cb40d887e1077e 0x26f42aa42c192be 0x44434186e90642 0x1f4c10c82c1084a)))) (q (q (q (w 0x1cb40d887e1077e 0x21a422241b192be 0x23ac5fa83e70e3a 0x1eaa160c45b04ea) (w 0x80c10f843b00ea 0x87e1e6889a80eb 0x15d406b83d3170d 0x10ec49e82330f9a)) (q (w 0x9d426684eb0a82 0x1bd44ca858902a2 0x23a429f853d0bfe 0x23ac29885ed05d2) (w 0x14a21b9c2c108b6 0x8cc4a588850ebe 0x8343c143b384ea 0x10ec1d987e90e5e))) (q (q (w 0xdcc2b383c70a82 0x16a429e85330d1a 0xba429f81dd0b12 0x116c2f688eb11d2) (w 0xdce160853102a2 0xece3f4817711f1 0x258c4048e231095 0xecc11982cf0ebe)) (q (w 0x10ec29986730c32 0xba413a85410a7a 0xb041b985ad0616 0xc2c1de42c18a7e) (w 0x22542f84373829e 0x87e275821e8767 0x24821e1ccff100d 0xc4469a43c9912e)))))))) (q (q (q (q (q (q (q (w 0x144468c43118a62 0x18f430886f90dae 0xd3a1e6c299053a 0x150421d8c5703da) (w 0x23e417485ed089a 0x1fd43f683cd002a 0x152c3f787eb0f16 0x265429881c70baa)) (q (w 0x24844ba85ff0dea 0x8246a9434f8582 0x58445c816107ab 0x152c00a85410876) (w 0xfc62ff8995038e 0xfc41e682771171 0x16242b981370456 0x152c1a7830b0bd2))) (q (q (w 0x265429881c70baa 0x30da1a7c5ff0dea 0x13ac108c5c50422 0x1bfc0d187a90a52) (w 0x15042d4843b02c2 0x12340ef830b0bd2 0x16d42988275069e 0x1f0a1a7c2c10a7a)) (q (w 0x12344048c570346 0x20043f488090616 0x53c13a853d069e 0xd3e160892112ea) (w 0xba41f8c8f90fd1 0x14c42d6837302ee 0xf1c108856686e7 0x24044208739043e)))) (q (q (q (w 0x14c42f485a902a2 0xa7c3ac42118616 0x201c2a0843b0422 0x9d41b9834f0fe6) (w 0xbbc3e642118582 0x87e6f08777100e 0x208c29e8bbf0799 0xb3c15080e1026a)) (q (w 0x152c17788b512f2 0x1a3411981c70baa 0x1bd44ca85330c32 0xc44108821f0bfe) (w 0x16244a5434f8582 0x1f34174853d0bd2 0x9d41a7880101c2 0x38610882c10a62))) (q (q (w 0x37a1a7c48d0ef1 0x14c42f485890a7a 0xa841a783cc81bf 0x37c17488f90a7a) (w 0x3843b2876f0ee6 0x17fc4ca86f5043e 0x17542a582110466 0x14fc1608311038e)) (q (w 0x38612688f481bf 0x5444e780450acd 0x11606f85310bb6 0x1e0c40380750e61) (w 0x14fc02282210406 0x305c1b28566808b 0x17b40ee89cf1836 0x176c0a88149008a))))) (q (q (q (q (w 0x11606f80e10a62 0xba42f682c10051 0x11606f8531008a 0x9fa03ac0dd0579) (w 0x201a06ec28119f6 0x99435784b11132 0x11f432e86a1099a 0x152c62e85330446)) (q (w 0x37e39883bf0f76 0x63c43480a90e89 0x1f6c4d240e18cde 0xf9c60283e71342) (w 0x125c070818f049e 0xc644d042118fb6 0x26942d78459148a 0x19440c783e7084a))) (q (q (w 0x1e2454a8210843f 0x26844d486d91112 0x3840c7824f07ce 0x87c36c42118fb6) (w 0x384110c0ff0d3a 0x116c2d7424f8fb6 0x93c1f3860b0422 0x84411084448423)) (q (w 0x8461f387db01c2 0xd1c1a48805092d 0x8441f387db0832 0xf9c22280d70a1e) (w 0xd6c263834a8443 0x1e2405384191232 0x21f4222805b0442 0x265a110c21107ce)))) (q (q (q (w 0x4f2127c2210fb6 0x131c24b850d1c42 0x88412786211232 0x1aba09ec3e70422) (w 0x2ec2594211867e 0x93e15085aa8443 0x203a132c3d70f69 0x267440842c188aa)) (q (w 0x1ae44c44311921e 0xd1e22d88fc8633 0xbc417783b31091 0x12a4255833505d2) (w 0x23f42378312869f 0x54425581530bd2 0xa5c23a43138952 0x10ec12a883d0d06))) (q (q (w 0x151429e8543063a 0x5440a9814d17ba 0x159c1e7801684ab 0x5340a98203041a) (w 0x20f425484a702a2 0xedc2ab435b841e 0xdce113842886cb 0x3ac25584a50cf2)) (q (w 0x23dc14b831a8767 0xf3c60b85410406 0x12a419a86cd002e 0x5440a9814d17ba) (w 0xc4c1328838802f 0x2f743f8834f04aa 0x20f40a88153029a 0x241c18e8683002e)))))) (q (q (q (q (q (w 0xecc33c82270446 0x5345ee834f108a 0x1fc4075815102a6 0x9561eb8838802f) (w 0x5e03180171049 0x10646e682c30525 0x1522132c14d02a6 0x2ec065879d0382)) (q (w 0x10ec3cc83ef04ca 0xcec19c83350a8a 0x5340a8806317ba 0x12ac00b86e302a6) (w 0x260c2b64265894a 0x288419f85e30836 0x133c1328839091a 0x18c4228bdd0676))) (q (q (w 0x1b8c2ff89950e06 0x1afc25284ab002e 0x5e0a9814d02a2 0x5345ee835b1979) (w 0xc82132c15102a6 0x5c41e82651306 0x18c42285330d1a 0x5440a9814d17ba)) (q (w 0xcfc70a8838802f 0x7dc0ab84cb0a86 0x235c25384a50106 0x10ec1ad892111e2) (w 0x5345ee80170a8e 0x5e412815102a6 0x2db2189c5471bad 0x5340a98297127e)))) (q (q (q (w 0xc4c224431b82a2 0x2fa219ac825106a 0x54c0a68bdd04ca 0x38a442287db02a2) (w 0xece00b8e428673 0x12941d983730501 0x5345ee831b0956 0x5c3ed815102a6)) (q (w 0xcd42a1883886e7 0x347c2f18835067e 0xdcc4fd86e10836 0x2f7418d833b0f6a) (w 0x1c0c0a88153029a 0x211449088d70bfe 0x5c19c883d1c52 0xce617488f8866b))) (q (q (w 0x5345ee831b1216 0xcd400b815102a6 0x23e200bc5ff0c26 0xd3c03188451306) (w 0x5440a68bdd0fe2 0xa5c34f431b82a6 0x20f42a28254866b 0x1e0c1ad82650876)) (q (w 0x1ed4031884517ba 0x5c25586dd068e 0x5440a68153094a 0xf4c11382e484ab) (w 0x117407d8c2305c2 0x95417483010eea 0xc6c1a387b50dc2 0x5440a9814d17ba))))) (q (q (q (q (w 0x5c25586dd00c6 0x11746114017894a 0x53614b88f880c7 0x48a0a8c0cb1189) (w 0x29fa091c0690176 0xac447c415381d6 0x54e0a9888084ab 0x9963fb84350fd1)) (q (w 0xc06188890f0fd1 0xa3a0f0c1e1011d 0xfbc0144311852e 0x4ae041812a8637) (w 0xcf204ac0170129 0x5c477433b802e 0xd1e00b8902867b 0x26921a7c0170e51))) (q (q (w 0x5c4e7435b802e 0xece00b8a5686e7 0x3a1e3c0171351 0x5c26c400f802e) (w 0x10c600b87a4879f 0x2e2a21bc01712dd 0x5c6044441802e 0x11a600b8c1a8893)) (q (w 0x323223ac01718dd 0x5c4cf447d802e 0x129e00b8c74894b 0x1d12254c0171935) (w 0x5c65744ab802e 0x12ce00b898c8963 0x2192263c0171009 0x5c65844cb802e)))) (q (q (q (w 0x143600b89b489b3 0x62a288c0171881 0x5c392418b802e 0x14c600b8c708a53) (w 0x23922a4c0170e0d 0x5c2d14555802e 0x148600b85208aeb 0x12ba032c01700c9)) (q (w 0x5c21144af802e 0xe5e00b83968847 0x35922d1c01710c5 0x5c4ac45a9802e) (w 0x38600b80e08b5b 0x265a10fc017043d 0xfec67c4017802e 0xf0418c88f90f06))) (q (q (w 0xae423e86a28b8b 0x9ec00a45db829e 0x88c35082288be7 0x10ec0d588c08453) (w 0x19463f58329064a 0xbc426d852715c5 0x19be29e88188a4f 0x1a7619383251665)) (q (w 0x1ef40b083c90975 0xc8c29f88170a82 0x8a43de469f8652 0x88c35a869c8453) (w 0x15342a285fc8d3b 0x235c4ba84b5075e 0xc8c2ff8921132a 0x205c1148329064a))))))) (q (q (q (q (q (q (w 0x2bf22a6c69f1036 0xc9419183af076e 0x180e30185768d3f 0x153611485470a99) (w 0x268406b80831b39 0x1ae63de83e706b6 0x1a0428682b30171 0x1ae43108911068a)) (q (w 0x1f541f385c30a8e 0xac43a846218a9a 0x208434f841b0ada 0x1a8436d87010d5a) (w 0x133c36786c90d8e 0xca419283231442 0x1a7e2a0881b0ffe 0x116c2dd85130bf9))) (q (q (w 0xca419286ad1042 0x1a7c40f892f1032 0x205c2a0881b1032 0x16ee11485450c42) (w 0x1b2a1e7c45f079d 0x1a743f5445f8936 0x1504328866e8bfb 0x12f414b841e8c43)) (q (w 0x11fc40f84110836 0xdcc01486c10b3e 0x1ffc12585a517ea 0x15343ea85410b76) (w 0xffa2cfc6210a7e 0x9cc30a80290226 0x1884125853d092e 0x15343ea853f0b3e)))) (q (q (q (w 0x23441d741138b76 0x29640ed83b71042 0xca41928323084a 0x16ec01481131036) (w 0x92c32c42739032 0x9cc2a287bd041e 0x206c2a687d50ffe 0x109420b459f8226)) (q (w 0x150c0be80350516 0x167c15d82730a8a 0x173201ac54d0faa 0x1ef401a82950176) (w 0xc9419182730a8a 0xd62a687d50496 0x1ab440b84951031 0x1acc44b89751442))) (q (q (w 0x7643d080d70872 0xc9c19483250646 0x1f5412581131036 0x208401a881f0a9a) (w 0x952139c5bb1026 0x32c35b875105d2 0x15343ea87ff04e6 0x1ef212ac035103e)) (q (w 0x1a0418685a30b9a 0xc8c06580c90d6e 0x9542a687d5064a 0x13242e042738176) (w 0x14c418580588517 0xa2c1f585a70d02 0xa440c9825502f2 0x1f5413985c10496))))) (q (q (q (q (w 0x28ec1d741798a9a 0x1b3c25c86a10836 0x5e440b8a21099e 0xca419283230052) (w 0x55c01a881f0b76 0x9cc14882970b82 0x206c2a687d50496 0x16ec40985fd0226)) (q (w 0xc9c1948602806b 0xbbc6f94113806a 0x8e417688f882f3 0x16dc323864d0c72) (w 0x12ec436818702ce 0x1aec2ff825f132a 0x205419483230226 0xc9c00380030f26))) (q (q (w 0x8a40f4854d0ffe 0xe40f8817006a 0xc003c5470451 0x44e13582c28007) (w 0x21b426684250b95 0x1aec2ff8589132a 0xc9c1948007102e 0x12ca001c003006a)) (q (w 0x472003c5db0e26 0x3a40934035881e 0x112452c411d80f2 0x102423885ee830f) (w 0x8a6389800e8327 0x10ec2e080bb0255 0x8a4007845f02e2 0x21e42d5400f8dbe)))) (q (q (q (w 0xc4405d81250257 0x35c3c8813b1226 0x3c12580f701e6 0x22c17483050612) (w 0x301a007c0d70dda 0x1b3439c408b843a 0x87610c801481ef 0x95609388790641)) (q (w 0x1d8a12fc0890fed 0x32422042738562 0x1112145c47907d2 0x1122161c3df0736) (w 0x9b4129430587be 0xc26224847e84a7 0x2c0a185c29f1a09 0xc8e0e9820f0412))) (q (q (w 0xf9c159899906b5 0x217c47d87f68567 0xc96430880b0fc2 0xc9e18e8683128d) (w 0x4cc2f987d903e9 0x14cc33f808303ee 0xca6001892111e2 0x18021cdc5e50869)) (q (w 0x1ee001808100f6 0x7e40d182c70c49 0x26c12d8b6100f6 0xa0c13f8be9044e) (w 0x1f8408a885f11e6 0x184c1cd883b0f4e 0xba449088f10bfe 0x70c01f407b864e)))))) (q (q (q (q (q (w 0x96c30440818fc2 0x1dc141827f1a1e 0x814104808103de 0x17fc1938be90c26) (w 0x217c3f087a71076 0x15f2040c00311e6 0x70e26a84b506a2 0x1782114c5db0451)) (q (w 0xcd447c439b8a16 0x151c30d843a875f 0x186a204c8cd097e 0x1602207c43b119a) (w 0x21846bd81270c5a 0x2d5c1c9852288bf 0x35ec3d3845f021a 0x62431789050c52))) (q (q (w 0x79c3bd8861140a 0xe4e09388770d06 0x11c607e80ff0da5 0x79c22f81d30725) (w 0x79e09388770d06 0x79c1c9c5451bad 0x1dec27b886108a2 0x198c2b241e79056)) (q (w 0xf1423388b50312 0x1e9c299868d1016 0xc3bd87f71076 0x202c1e288f888a3) (w 0x241c0f68da688bf 0x1fdc11184670f5a 0x272223cc3c50ef6 0x29c006849583d2)))) (q (q (q (w 0x1f1424d843b015a 0x6243528da6815b 0x119c483822d0392 0x65c33c87ad08be) (w 0x1fdc41d87a70446 0x119e00183c50ef6 0x3f406b8093015a 0x29043ae40ad81ea)) (q (w 0x1f8406b8223120e 0x29c0dc40ad815a 0x241c1898da6814f 0x1dec07e87f70446) (w 0x3792056c0ad01ea 0x104c4a2833f0b9a 0x4425580bb002e 0x2b4222844b06d6))) (q (q (w 0x129422240f587da 0x340088b951342 0x119a0dcc0b1015a 0x355c3d4431396ba) (w 0xc49088f112b6 0x1146228885488cf 0xa2c17381a3065d 0x2ec0f480ad0882)) (q (w 0x28f44a2428b8cfe 0x2b4008828b0876 0x2152145c1b907d2 0xa5c26d432f891a) (w 0xc4c7048c9910c2 0x6e405680931016 0x3d418e868307d2 0x2552056c28b0fee))))) (q (q (q (q (w 0x2b43f0875d0182 0x2b607a828b0fee 0x3d639e8073114d 0xeba0dcc50f0521) (w 0x2b43fb85c705e2 0x2324253428b9016 0x10ec17382e10106 0xa2c07982490112)) (q (w 0x3cc705428b8022 0x952079c011001a 0x95621d89851ae6 0x171c40582970a8e) (w 0x82c01c4441815a 0x217c30e81a90c02 0x18cc17683a10c12 0x21fc13082ad0562))) (q (q (w 0x10ec4c2825519ee 0x1e9c0498441174a 0x1fdc405882b1076 0x1cf43ae80ad0b8e) (w 0xe600180110bee 0x6a600186910875 0x442fb8a731b7d 0xbb410a860884ab)) (q (w 0x198c2d583210c02 0x1a0c00e806b052e 0xc7442b88a704aa 0x20ec3d380930072) (w 0x11bc40580ad1056 0xa2c43080f30fee 0x254001873d0eba 0x1f8417e866c8073)))) (q (q (q (w 0xe604a873d0072 0x2b401c8d7d032d 0x33c21d40f385fa 0x2b46be808903ce) (w 0x24c18940cf9016 0xe407987e1019e 0x14442358484819f 0x1364279885e84ab)) (q (w 0x33c405841b084a 0x113444840cf8eba 0x2b401c8d7d1056 0x442fb841507a6) (w 0xc24008c0f30fc2 0x3cc3f080cf06ee 0x4bc008848281e7 0x460798039019e))) (q (q (w 0x1f84067c2fd032d 0x10ec2a2845081e7 0x1d7404980ab08f2 0xe400880ad1afa) (w 0xe40568d7d01e6 0x1b04260871a8023 0xc4ab4039903a 0x2600180088157)) (q (w 0x183a079c0030c19 0xc32d428b8006 0xc260018696855b 0x1812189c0030c01) (w 0xc5b143778006 0x11060018ade8743 0x2eb2228c00317a9 0xc38244a58006))))))))) (q (q (q (q (q (q (q (q (w 0x12e60018cd2894f 0x343a25fc00319c1 0xc68144c18006 0x3c600180f08993) (w 0x7d2076c00301d9 0xc0d741f58006 0x13560018564835f 0x6a26cc0030ca5)) (q (w 0xc318401b8006 0xee600183b889e7 0x8ea288c0030d21 0xc4d8423b8006) (w 0x1b6001806c8a9b 0x8ba0adc00302b5 0xc085422f8006 0xe001851e8217))) (q (q (w 0x10ec08a8b450a65 0x744240451f8fc2 0x1d9c39f801504b6 0xa0c140816102ba) (w 0x241c42687a71076 0x19cc18e86830446 0x3043f0829f0a66 0x22820aec80b0fc2)) (q (w 0xc540d1800f801e 0x52405d86b70c0e 0x217c0ab80390296 0x1b7c37b864b083e) (w 0x10ec12582970562 0x4aa01cc80b0112 0x32c35b8cdd05d2 0x5c46e6412b8176)))) (q (q (q (w 0x4ac14a84171392 0x202c21d80830072 0xe60ae80890496 0x76434180d700bd) (w 0xa4202fc12b0b56 0xba402f82970cee 0x10ec369808300b2 0x92c31b8a1b1016)) (q (w 0x11c4255405f8112 0x131c24b821e8257 0x5264f884190692 0x2284458817f0c2d) (w 0x173439580570876 0x104c36c833f0da6 0x111418f836b002e 0xf9c03180ad0896))) (q (q (w 0x2462031c0bb0b7e 0xf9c031812b0292 0x89c060828080c7 0x162437184290fc2) (w 0x125c2ff85fb0c26 0x4ae40582b10836 0x129a0a4cd7d03cd 0x23e42cb859505fe)) (q (w 0x12f443080970bf6 0x106c3d38543109a 0x217c158835b070a 0x25e405875d084a) (w 0x1f82095c12b10bd 0xba400d80590182 0x23e431189070d1a 0x1e9c41d82230a66))))) (q (q (q (q (w 0x4ac20486d30086 0x217c158841b0022 0x46405875d084a 0x25c235846d0291) (w 0x18c405835b0022 0x103a00dc0390023 0x1d7400d805f0a8e 0x5c06a40118022)) (q (w 0xe62d484ae8037 0x117a021c2970641 0x23346d3405990de 0x221202fc7e90ede) (w 0x197409380639b22 0x88c29989070d1a 0x35606d87ac812f 0x20243fa88fb10b1))) (q (q (w 0xa12095c85b0fbe 0xf9c2224149846a 0x5761f580e08297 0x5c64458b151265) (w 0x315c27e81cf08a1 0x158c2e141cf86e2 0xf2462441e7892e 0xa0605d8886843f)) (q (w 0x5417f82af0c11 0xc743418aeb0f06 0xe165ae84788693 0xb421bac37514ed) (w 0x65a1e4c2cf0096 0x6ca204c67904f2 0x26b440441b3808e 0x104e117891e881f)))) (q (q (q (w 0x6760b9819d1131 0x8e4153825b0b55 0xa9c13385aa883f 0x2f407942678b3a) (w 0x1fc1a183b488d7 0x200407587e888db 0x31e1bb80c688e3 0x19fa1bbc1f50a65)) (q (w 0x1da43bd44798182 0x4fc1ff44af8f02 0x125c2d7413f8282 0xffe4f8833a8283) (w 0xfba037c06f10cd 0x80421d40af815e 0x1abc6c983b48403 0x158e3088308876b))) (q (q (w 0xa7c48d838f04c9 0x15f610783768acb 0x1ac2220c07f0881 0x230200fc01f0042) (w 0x1a2a010c04b009a 0x6dc21d404d8176 0x16060108126836f 0x19222cac3e50f71)) (q (w 0x2b4369459781e6 0x167618986d0815b 0x3d641580f504bd 0x7d4398821101bd) (w 0x55c11186a11286 0x197421d8c5d03ee 0x1a0c29340df8a66 0x84611288e1063a)))))) (q (q (q (q (q (w 0x97e09a813303f1 0x372293c2f10b89 0xa2c362459f9a36 0x1cdc0fb44918922) (w 0xc0447c45a383f2 0x16a6158802e8b4b 0xab41b880e50625 0x241c08e87d90fbe)) (q (w 0x1f3c45a42ad8446 0xaf46f345b78ed6 0x18222dfc0eb0b77 0x19fc6f345c38982) (w 0x4842be8de68b9b 0x1e2c3fb85bb0b9a 0x16fe2df853f0fde 0x5ee17e809502f5))) (q (q (w 0x144c05a80950e65 0x248c418846f0bda 0xda42dd82e905e2 0x14cc346882b0fda) (w 0x14fc2df831d0dd2 0xda423885ba86d3 0x16fe17e87e086d3 0xf7614586ab07b9)) (q (w 0x17be07285cd87ea 0x156624f84a10ab1 0x177423784490909 0x17de04180968be7) (w 0x167a2fdc4c100d9 0x17f617682eb042e 0x85c03c807f09b1 0x13ce279803f0426)))) (q (q (q (w 0xc3a300c33f09bd 0x3c2301c76b05de 0x165c0b540f1846a 0x5e22cbc1830046) (w 0x1fec3f2877f0466 0x181e041857c8c0b 0x256a2fec5fd049d 0x39c07188bb0b2e)) (q (w 0x3642dd80830cfe 0x19743c784ad04ea 0x69c16740d98a66 0x12e4324816a859f) (w 0x25c3c1807d097e 0x25c6d08466812f 0x25e0d582af0552 0x36c17784091169))) (q (q (w 0x12aa25cc31d0d06 0x19fc15e80bb01ae 0x6a60d4872e8b2f 0x16ee09981f30f4d) (w 0x110601f8441032d 0x110406280c30515 0x1ebc303885e8c1b 0x181c3fb460f9086)) (q (w 0x105a30dc7ef0f16 0x11fc300c3b70c02 0x16a425e461d88b6 0x19fc05d861d0836) (w 0x151c21d860f08b6 0x256a30ec3690a7e 0x215426d80970046 0x38c107843f1076))))) (q (q (q (q (w 0x20c093806304be 0x183c30d861d0cfe 0x197429f85470876 0x88c2998683120e) (w 0x150c13a84ad063a 0x1fa406c880880c7 0xc3c031c54300c6 0x65c3c580f0812f)) (q (w 0x4143ab85b9007e 0xc42f280d985fa 0x11fc52e852881e3 0x2d425e872f0836) (w 0x181418e86e902ee 0xf1403185330c32 0x25c17485ed0a26 0xda422d85430a7e))) (q (q (w 0x41617e84f2816b 0xbbc30187650ee6 0x14fc04b83c5016a 0xda421680f100c6) (w 0xf5c3f3409780c6 0x2d61808605049e 0xc403782a101b1 0x25c192812b016a)) (q (w 0xc7429986830c32 0x150c1b4842d0a7e 0xbf42a9403180c6 0x5a4000823c812f) (w 0x1824320866501ba 0x126457582ff042e 0x165c3fe8be9049e 0x1e2c3fd87d102ee)))) (q (q (q (w 0xc41b484ad0fde 0x1a0c19285ff0c26 0x1874031853f063a 0x96404d84d48003) (w 0x5e450a87d90f0e 0x359c0c480db0972 0x241c18088f90f06 0xc629986190446)) (q (w 0x6c403782a1012d 0xc9409580010062 0x14fc30e831d0d06 0x21ea000c0630a86) (w 0x1fa4119803185fa 0x1d3a037c0630fa6 0xc43e9409799aa 0x1be000806e8063))) (q (q (w 0x52a05ac12d0be5 0x2d439883d901ae 0x1fa422d80970ede 0x16241cf40978fa6) (w 0xc0441683c1089a 0x204428a87e90ede 0x1b140aa8d06816b 0xc40cb8441059a)) (q (w 0x3663e9878f05fa 0x1b1422381550dcd 0x3760cb844101ae 0x1bc04b80d91021) (w 0x88c483853f1016 0x12b400087e91012 0x6031854306d2 0x6ba031ca150edd))))))) (q (q (q (q (q (q (w 0x315c07284fd00fe 0xbbc06a406f914e 0x2a241c8806e812f 0x9c421d406f89fa) (w 0x36c706844681ab 0xf4c14640d981ae 0x55c14b817081e3 0x263c200885d14e6)) (q (w 0xee42ab412b82a2 0x367c2fe41558a26 0x1f741198be90542 0x1a0c42688330f3e) (w 0x5a62ff8613063a 0x5de0d3851d09fd 0x38c11684a508cd 0x258c48a875f01ce))) (q (q (w 0x21643d788430876 0x18242fd8480835f 0x13fc6a388c0847b 0x1b9437e8d19058e) (w 0x1bd417582ed0c22 0xc7c41742718bfe 0x8b426a80d701d6 0x1aec2b983d3046e)) (q (w 0x17fc37a87af1086 0x69c0e984fe851b 0x74c2a081ae83a7 0x210c0c282710f06) (w 0x2164246854b0f5e 0x14f42ff899510a2 0x60c10f42cd8ff6 0x23e400a8271031a)))) (q (q (q (w 0x1b6c1668325891a 0x152c29e8859044a 0x442887af1086 0xd6c23f42cd8ff6) (w 0x144c295855b076e 0xc5c3bf846f0bda 0xda63fd82e905de 0x1ba41b48d491bc9)) (q (w 0x2543bf4369863a 0xda410e88b50e82 0xda618e86830ff6 0x230400e804901e5) (w 0xb241638197024e 0x50c37e8d19046e 0x241c17582ed0c22 0x1262ff86f50446))) (q (q (w 0x39141b580d9105d 0x15bc1fd84d51416 0x1d8468c8267046e 0xa3413187090dfa) (w 0x210c0c280490f06 0xc7434188670f5e 0x1bd44ca82230d6a 0x12206cc48d0bfe)) (q (w 0x36447c8015042e 0x1b6c1b48859091a 0x219c166885f044a 0x210c3d788510ff6) (w 0x1ac09340498002 0x2fc05e823b01e6 0x50c304848100da 0x1d0c20d85ac80db))))) (q (q (q (q (w 0x36613988f8817b 0x280a11dc2fd1945 0x98e231845b0a92 0x1cbc04a808311be) (w 0x241c2a0843b0a22 0x99e3c587ef0446 0x99a139c8db11f1 0x6ac6a542678a7a)) (q (w 0x1d943b9828d891a 0xa32166c7790eee 0x1cec39c87270e6a 0x824166846f1a66) (w 0x542a0843b041a 0xbbc17582ed0b52 0x1b6c29e854b0092 0x8361338001044a))) (q (q (w 0x36c0bc823709a9 0x1543ad87550e8e 0xac415485330c32 0x10ea0bcc8f9055e) (w 0x11bc699854105ea 0x23e43c182b102f2 0x14f40248267041a 0x309c2e9850282f3)) (q (w 0x1d8c21d8dcb05e6 0x152c17582ed0a82 0x1b6c42d87b30ffa 0x216c24680d9044a) (w 0x429e817910a6 0x7541c641798092 0xabc18b8c0f0aba 0x17a20eac4cf0552)))) (q (q (q (w 0x163c2c6861102aa 0x1f2c10982170b12 0x1ba417481d5002a 0x1e2c3f7831d0e02) (w 0x1240bc87f7099e 0x55627b80010fe6 0x191c3f6817b02cd 0x163c397863913d6)) (q (w 0x87410982170b12 0x236c13280150f96 0x77c49b8525004e 0x9cc17481550fea) (w 0x1fbc3c587f30fee 0xc7438081790092 0x17fc4ca8223120e 0x7543ac41558002))) (q (q (w 0xac43ae87550e8e 0x25439c417b89ee 0x21343bb821d041b 0xf144568de4846f) (w 0x135c4c3806c84cf 0x6543d3883b0eba 0x162420d8d1f0afe 0x99c23785eb097a)) (q (w 0xc743808683046e 0xbbc1748223120e 0x5ec00a82ed05d6 0x369a0bdc31d0dd2) (w 0x88c48380970366 0x8de28983648367 0x654096864f090a 0x1c8c0d9805508de)))))) (q (q (q (q (q (w 0x133c10c820f0426 0x1ba43ae87550eb2 0xabc15882a9063a 0x13dc0bd88f90f06) (w 0x55400081790092 0x5ee0138c4e80ab 0x24dc2468639096a 0x1dcc26788ad042e)) (q (w 0xf1449587790eca 0x1960968064832b 0x261c39e821500d9 0x1e9c41d875d00ca) (w 0x1960328738842b 0x162423f82370be1 0x133c4458d1f0836 0x11bc10a821d00ca))) (q (q (w 0x1ba4341823b032a 0x88c483831d0e02 0xba42ff89950c26 0x5417682eb05de) (w 0x5ec51040658b52 0x24dc0e9820f0c72 0x1d543a38759091a 0xac4157875b0eba)) (q (w 0x23e43c1824f0552 0x1240aa805500ca 0x265418e868302f2 0x411286db0bfe) (w 0x1f8c10e80bc80ab 0xc74374830103aa 0x21843d9884710a6 0x402480d909ee)))) (q (q (q (w 0x59a032c17900aa 0x182432384c9057a 0x211c15082af0c72 0xbb417580270f66) (w 0x145c2ab40bd8ffa 0xd4418440d983ae 0x1f8c68f870907f2 0x1c0417580bd002a)) (q (w 0x1ecc42387fd063a 0x216c2468a21126e 0x21842ff899510a6 0xabc1098c94817b) (w 0x1e0c1278d490552 0x9c06c80bd11f2 0x216c24689371442 0x1ecc430867500ca))) (q (q (w 0x1b6c02a8853108e 0x89434186e9132a 0x124000831d0bfe 0x8dc23f404982f2) (w 0x15b42c4841b0bce 0x1a2438189411a3e 0x15626785ab0d0e 0x1d840c482a700d9)) (q (w 0x1b6c0e981af03d2 0x89447c89070d06 0x2be4111831d091a 0x21443fd885905e2) (w 0x12400088430f5e 0x34a032c53d0a96 0xfcc253851b0712 0x23e44fd857f05fe))))) (q (q (q (q (w 0x1c0436d8aeb11b6 0xc7411286bb0d06 0x1e2c3f987f503be 0x16a447c406d8b16) (w 0x1b40aac2f1017b 0x124000853d00ca 0x1fec6918de480cb 0x90c25a406d90be)) (q (w 0xe242c8830909a2 0x123418c83c10856 0x62403688590a2a 0x23e44a0889712ea) (w 0x217c1788ccf15f2 0x210c3d788510ff6 0x1c0446d857e80db 0x1fcc3fb831d099e))) (q (q (w 0x19403681550b16 0xad2024c0490002 0xb2c0e581970b86 0x61427e891f009e) (w 0x19613085ff132a 0x1b606b844708e1 0x65c0a180bf08d5 0x19402782cb0396)) (q (w 0x26540c284fd123e 0x17b2032c2610bfe 0x116c03640bf919e 0x8b426a406d88e2) (w 0x5560cb86790136 0x11c403680f1063d 0x27ac4a6406d81ae 0x247c16386670b12)))) (q (q (q (w 0xba440489b7100e 0x2fe05f881081e3 0x10b403784f90341 0xba40788513017e) (w 0x88c35a854b0fd2 0x44db82250db6 0x124408853d1012 0x1bd403687e880df)) (q (w 0x1b611286db0bfe 0x1bc03689151979 0x1fa429e89b71012 0x1be02488110002) (w 0x954398812d00bd 0x202c40883bf0756 0x17e1db804900de 0x241c09381ef1bc9))) (q (q (w 0x2ae429c40f18446 0x3c423880db0ede 0x155c1db805f1266 0x202c26787e9181e) (w 0xc743748807101e 0x403785ff132a 0x10142f0405f8092 0x11c418f845b0bce)) (q (w 0xe4c09340f181ae 0x17c28980f102cf 0x12411189071022 0x247c10180d480bf) (w 0xab206acc0f184e 0x10ec1fa812b05fa 0x20c3d88341183e 0x1b6c06c86b50f1e)))))))) (q (q (q (q (q (q (w 0x9c18e86e9044a 0x265440384cf096e 0x88c48381270bfe 0x202403681970176) (w 0x15fa013c801136e 0xba42c48155030a 0x10b422d80bf0bce 0x1a406a8513004e)) (q (w 0x12dc0ab806d024e 0x17c4db88090a12 0x1c0448389950db6 0x17fc11284cf0dd2) (w 0x1bc405831d0446 0x1fa4401878f1022 0x40248807101e 0x11341648ac0804f))) (q (q (w 0x35c2c580d30b06 0x200c3c784710556 0x1bd418e870d0fd2 0x3443a7405f8bfe) (w 0x227468f805f032e 0x162c403853d1016 0xc74380880f004e 0xa02fc0010092)) (q (w 0x36c1648c9d07ea 0x43c093400381d6 0x1c040e1800300db 0x1aec40385ff132a) (w 0x162c02f8667136e 0x203c013831d0e1a 0x88c48388030fd2 0x192001c0010092)))) (q (q (q (w 0x202c1608d1f0a2a 0x17c4db88090006 0xc7411287010db6 0x201c3f488030f1e) (w 0x9c2c585d50002 0xe5a001c049101e 0x1fec46d84bd0836 0x13d42f5402788de)) (q (w 0x9cc024c2e90bda 0x11bc01385c700bf 0x1fcc18e86e90e02 0x371449180010ff6) (w 0x144439940278006 0x1e5c2a08d330876 0x2f0c39940659046 0x19441584cf012a))) (q (q (w 0x209c18e86e908de 0x248c01380eb105e 0xc7a013c0011b8a 0x1ff4032c00307ce) (w 0x19606b806480df 0x1943c0845d0295 0x9c06b806f01b6 0xe6454940278006)) (q (w 0x1be15e8cbc80cb 0x1ff43f9802900bd 0x1fdc18e87010dd2 0x9c00187fb00de) (w 0x15140e2405f8002 0x2fe037860f0876 0x2fc3f288b70ec1 0x9c0018001105e))))) (q (q (q (q (w 0x23340b340bf80be 0x3d404a805881ab 0x12419a805480b3 0xc7438086e901ee) (w 0xcaa02ac223120e 0x1124017847f0562 0x17d4014805900aa 0xaf421d806f092e)) (q (w 0x2fc06a80010006 0x16da02ac02700be 0x1243ac40598362 0x30438086e90b7e) (w 0xc74341824f032e 0xc74341802900b2 0x1bc001800100aa 0x126013805f017e))) (q (q (w 0x235447185ef10e9 0x10ec03c854510b6 0x229c00e87b3057a 0x65c11186b51062) (w 0x124001802700be 0x106c14b888a8093 0x1561f389191b7e 0x1fdc05d87f30ff6)) (q (w 0x88c0cb890700da 0xc02480270002 0x89c4ed867880b3 0x125c1c1818f148a) (w 0x10dc02d834701aa 0x2ec25583e713e2 0x154429405b832e 0x241c03688610176)))) (q (q (q (w 0x16c4338223032e 0x9c001800100b2 0x64c1ff40598092 0xba408083790a0e) (w 0x93c24b8347086e 0x12ac48c89f1014e 0x1741f3813d01c2 0xc7434180030092)) (q (w 0x402c81970176 0x1640cb88d3004e 0x85c0024027804e 0x2b8c3cd82590426) (w 0x21dc47086830a02 0x1e1444080cd0c5e 0x1a2a002c0eb05e2 0x35546f24049920e))) (q (q (w 0x217c00280bb0092 0x210c27b82750a7a 0x20bc075802705e2 0x23e2002c0030ff6) (w 0x3ac00287e50812 0x9c3fd82f1105e 0x34cc2a081a8800b 0x3792024c78b0fde)) (q (w 0xa449180490c36 0x16e62588f880b3 0x16602c82f101d6 0x35202fc0870875) (w 0xc013800500b2 0x84c10b8ace800b 0x186c28a8c0f06fe 0x1fbc01480490b8e)))))) (q (q (q (q (q (w 0x2bac37487f50fe6 0x248c3fd831d0d06 0xf72024c7ed01d2 0x307c0728439089e) (w 0x7435a807906e2 0x65c1118907024e 0x1e2c3f687f50092 0xc00280270002)) (q (w 0x3ac02d882e800b 0x1417883af05e2 0xd540024049804e 0x124013831d0d06) (w 0x236c22e85a4800b 0x9c2ea80d70296 0x125a024c003000a 0x20c463843b0a8a))) (q (q (w 0xf9c4f884190696 0xc4c5b4834880b3 0x1a0c5758077097e 0x2ec02c405b863a) (w 0x241c0248197024e 0xc01385d50446 0x502024c001000a 0x1dfc377846106fa)) (q (w 0x16640a580cb017a 0x35c1f384cb0956 0x128c250858280b3 0x1be22e80dc80db) (w 0x175400080db00b1 0x12417880050006 0x11342c34059804e 0x14b424b85890566)))) (q (q (q (w 0x24141688227031e 0x36fa03bc3e711c2 0x136c09282970176 0xbc403b86850c5e) (w 0x4024805907ce 0x1600280270006 0x1402482f1061d 0x11c406a4005804e)) (q (w 0x2742e64027800a 0x1e3c3d88c1f00f2 0x229c00e880908e2 0x1ad43f4880110ae) (w 0xc01380498446 0x11741594027800a 0x1663f480db0ede 0x1de1f389f1098d))) (q (q (w 0x9c001805901a9 0x11743b74079800a 0x21e06b80db088a 0x10ec2a080551015) (w 0x21c0cb82bd0176 0x201c3f483e701c2 0x203c0138079092e 0xe0008003000a)) (q (w 0x7d2002c0eb0ea5 0xca2013c65d04be 0x85c1904055841e 0x1fc6904079853a) (w 0x29e71f8856810f 0xa4a05fc2b90481 0x1e3415d816d0822 0x2de206ac1db0aaa))))) (q (q (q (q (w 0x23843be8501042e 0x54c3178297034e 0x9d44408785019a 0x109c59b40cd85e2) (w 0x37621381ba81b3 0x197a078c2bb107d 0xebc0c4821b0992 0xbc457c84db02ee)) (q (w 0x1e9c42a8861091a 0xa42080c31d0d06 0x15dc11382c9029a 0x49c05d898f07a6) (w 0x1bd41118907007e 0x84442d410f8bfe 0x2f4c4294125906e 0x1f417684d88257))) (q (q (w 0x23fc2be8d4901ce 0x50618e868300f2 0x27040a6c3d315e1 0x29142f3415394a6) (w 0x15dc2c483d31526 0x341c3d941678ae6 0x5b609a81390f46 0xd1466883470de1)) (q (w 0xfdc1ed4179867e 0x12420bdc5770ae6 0x8ac05541938272 0xfc142807d046a) (w 0xe020cac5ff0c26 0x1eac02581c901e6 0x30c062812110e2 0x1de05d80768097)))) (q (q (q (w 0x241c0cb87671b59 0x8bc4b341218446 0x9443c641a7984e 0x325c46041a98d82) (w 0x17fc37a857707a6 0x131c22e880c835f 0x6fc21d41bb8566 0x5d60ba843a837f)) (q (w 0x10ea0b7c16f0875 0x7fc21d41bd837a 0x216042843a838b 0x10ea0e9c1fd0875) (w 0x7a40be41d583f6 0x75e24d843a82fb 0x10ea0fdc69b0875 0x2fc421d41fd97ce))) (w 0x3ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644890810),(1,2031802),(2,119850727071768),(3,9187320822454533054599),(4,1805962143481282566),(7,842273747042017394),(8,131953945624688),(9,66499000275189672045895722),(10,4362534960),(11,14832853209),(13,139103993290969),(15,517972787932028935),(16,58830448975883),(19,15975330763532558262286),(20,14832844914),(21,119856365101171),(22,842273745229897842),(23,24),(24,136351656181810),(25,14497235079),(26,606657117106701645274896547980),(28,136905372205213),(29,70124486732194071538966663),(31,180238),(32,6752310067930112245898),(33,175934276116528),(34,139104395567159),(36,1053962172055306304),(37,262474420308425731350481559575),(38,129361814499863264477003799),(40,139100771770541),(41,1288149352678916118),(42,100063141961775),(44,8670956105224115716123),(45,2535600812171509643803119000346630),(46,136351656640535),(47,79724190687278),(48,8633859946850014077069),(49,1288115259630379030),(50,76473561182727483963441355),(54,208915598712892),(55,492765258102551334408676080026747796733974),(56,1504359520200687633),(58,6107291677),(59,1058472370967035927),(60,1441214007528054825),(61,9150666050926558060591),(64,9150666024533581373487),(66,79724190720046),(67,19193585671),(68,1080966727188471920),(69,6457139642003507781767),(70,9335174026812032729202),(72,19194306586),(74,1286289),(75,35738087669789),(82,1121530463070650578),(83,1134975281925677111),(85,264949393471234821048244518918),(86,1080984316354281584),(87,981901281160552563),(89,1121520564311597170),(90,63144699100387025938790933938263908416),(91,10183021592041931055122),(92,1053963273782313099),(94,8120705084),(95,136901480063123),(99,16321753051493542756696070),(102,2040688345792803603851908647090665693724753942),(103,450586),(105,563016481593196636),(106,626472923849592643617216127090),(108,9187523510829667917998),(110,1135044011469906035),(111,72541969292396976377446414),(112,1017933924792713330),(114,6107512851),(118,14942272559708702466054),(119,851248505401376795),(120,9187316318855106994291),(121,1823976541990764550),(122,8855419040716410716272),(123,1288155946929668122),(124,6369444173129812637842476311650351),(128,33069284765216649257817554085844912805065212952582),(130,4169414556359183491106),(133,309517352276634317415055220770),(135,569507731371767675330079711246),(136,227063647305745),(137,9150436342606618493094),(138,8855473083357954695207),(139,14832345202),(140,111230030490288337657004079),(142,19193880587),(143,100615448510528),(144,102265051545622),(145,157240565883023),(146,623992506203507668607664840750),(149,76170812597398444479758378),(152,80273610948643),(157,91819019944070),(158,120408737988662),(159,76171477031510404481728626),(160,2332756911211275910968548497154082),(161,14905419600110310195234),(162,92918531571846),(163,95117554827398),(164,11437499269896189689875),(165,120960977158258),(166,1666466566462398562),(168,837770147750010995),(169,916150893558925516147035889762),(170,284758551490931217715052167194),(173,309519165923802806174831992866),(174,1017933924523991154),(179,7505118023555179703296150748282930),(180,594280738806770214743078084667),(181,10847144912192706764806),(182,138554169499683),(183,92919940833326),(184,108204395423729108233158694),(186,100616522227758),(187,13356005718149585920045),(188,100954641030774756922834991),(189,111838108831314865574789138),(190,1035920284480225327),(191,5111635216467800335646038409986182),(194,1612345298024603689),(195,136903963345041),(197,136904634400968),(199,124259512238194),(200,100617193595030),(201,4206335084793312657414),(202,2332742053813524014039424399884310),(203,213014),(204,1121499123834839191),(206,8523287576497140080755),(207,626472622134709627167687671923),(208,109416273159245794571190314),(211,270913261951396899402534614981561110813514900795867170),(212,76473745587089785239273586),(215,66194370739048437453832234),(216,12215099446),(217,2150183025642155659744282621050909),(218,10994736881380184383498),(219,102815948431406),(220,101167352135706),(221,9298217485520581427314),(222,102815813951534),(223,129205167022126),(225,113652235457531251960594505),(226,11476787246),(231,7342497225312351914061631659786246),(233,11476983854),(234,11879669806),(235,1859630),(236,842273745968218226),(237,1139547609688113266),(239,8634112156672665083962),(240,62871116281949231200190600),(242,8634112154473641828406),(243,8634098644228810793074),(249,11142342363015744405542),(250,130869909614858717284810766),(253,6899902023371278147630),(254,115458788343854),(255,100617260425262),(256,792727004046802990),(259,100065222246415),(261,16711909457),(262,126454374121488),(270,62126769504273),(271,517972787999858726),(272,130872971774374953070288910),(273,428),(274,416),(276,1121499123834781831),(284,11289668611578937106450),(285,1396179110363332663),(286,3189159026506806435338425329700375685354504202),(291,102816485367922),(293,102816619585650),(294,1139547611097440370),(295,1441218405574606903),(297,9335043393282626437235),(298,16980246688),(302,91277847448039477437923375),(303,166029410197518),(305,9335169526511477416051),(306,1080966169043075119),(308,1139531115805499549),(309,103916131229862),(310,139102986346675),(311,15053083657681976754216),(312,33067857354168633469377840186987115144480955891746),(320,680079281887772686),(325,1841990940500246534),(338,544999332492271641),(347,2434136759790973803798492227059736),(350,385050),(351,16644513974),(352,76171477301774759091503164),(353,126458535780506),(359,11585037196439035723821),(361,940939013525403961419945697309),(362,94909310897861863928119343),(370,63779392602162),(379,837705268711596087),(382,450583),(384,138550948626493),(385,2515266397298923014271456770277404),(386,120410684924049),(388,1837523629186318408),(389,562985691509088281),(391,136351656190012),(392,100617260679225),(393,1751918947952836614),(397,995415378645115026),(398,413),(399,139102919475354),(400,175926222979120),(401,307042075775556668590215520290),(402,4036603680928788265304912242890047220538081314),(403,9150666024530427215919),(404,100059920597039),(407,8855491060922825105507),(412,12684107832),(413,14228750536),(414,16980353224),(422,124258908258418),(423,139104395927761),(429,1777868),(432,1135044009322422387),(435,139104932815056),(438,37783101309053013345042446),(441,16174973137),(442,1630361895557357579),(443,3689641575109122867214),(445,1103501769634365555),(450,1080966175620202543),(451,71031291772857637833588850),(455,274752016621166617),(461,76473708666594335116320883),(464,1824007879146037254),(465,886401642377635721902182293551),(467,972836349491232782),(468,109412398879118454434881627),(471,824194469963718682),(472,176486112428049),(473,1121530463741853896),(474,100953939662628507013922830),(476,1837530777085706321),(477,74961887160650264221007992),(478,9335169523759611019379),(481,108207346826211459141656623),(483,16711885004),(484,1414163272303001611),(486,276899572657911084732245871725231149004965029429477410),(487,626472924366164547869290889416),(490,32702437332454480851705718958408879864043574444066),(491,4612231017211802509372),(492,213009),(493,1522266157712302098),(496,14295916658),(498,120410819158130),(499,14698569842),(501,124257364500594),(502,120410684416114),(503,981901281160478835),(504,102258608390200),(510,1666466566462398514),(512,8486484141098331586675),(513,96723363286691964153946159),(515,1360149214235320362),(516,270248417060904986),(517,1139547609687883890),(518,1080992019109970070),(519,1053944571681431595),(521,20605366676720917908702815054700265506),(526,52174349017582079009859655311515041832),(527,792374110366181863118170431506),(528,940931153109909574209830920251),(529,1139547610426310770),(532,134155586650226),(535,1139513521807401075),(536,98968060395688),(537,950359589014364275),(538,62126769504303),(541,1425454),(544,224854087581718),(545,9335133469124001595504),(548,14228791441),(552,17531121683048928624328710),(553,842266599142613106),(554,76171182126785859567484988),(559,1080966175620202552),(564,132505916866772),(566,183625354657799),(568,119859250200603),(569,2028471242300489109506482273075206),(570,842273747646120104),(571,2312442300355490579888528234397719),(572,3691372569),(573,61146921975065661993044060364001869858),(574,6899911046515666509959),(580,9335174029561080512725),(583,4125806661722910743014263376384913609589063714),(585,15705333875),(586,8486326530504804843567),(587,15705358563),(594,255045873156951779398740230154),(596,8523238036351483216022),(599,9298276037809067155484),(600,8043591158639566749851),(601,98967590625448),(607,1823983689890152463),(608,1751930493898776586),(609,9335174029561348718773),(621,1441220604597854264),(622,13282160193960348811304),(623,5369282607),(624,9298194903193631940710),(625,9150666053128802877545),(627,1035927974148694058),(628,842269349062525062),(632,1117024664621465800),(633,34155844045694431159140374),(642,1121530462131069129),(645,15906463915),(646,14832853192),(647,1237018),(655,72544035498902454085812246),(656,136899936362641),(657,277331515939561726010775109666),(659,2535598340524442599377112110948386),(664,98967590600871),(665,432),(666,72544293987523164351414387),(667,623997044287575771271648575603),(669,1135039063399309484),(678,143617366974359995321851920390),(680,1135041808352469107),(684,202317723639856),(687,1117027411990839411),(688,842271545871089778),(689,247613398103517349159771635746),(690,8855274860649094963225),(692,8855419056107627348083),(693,139104933027954),(698,136904768585912),(700,6899911046515867697290),(701,134704335839346),(702,4169414556358378012686),(703,1693419988130267192),(704,1288088323876831243),(705,1711436585663037500),(706,1134973634403524672),(714,1121520566727778418),(717,9298280537014675341427),(718,1625818158386462726),(719,421967084667289578646179748031015021772834),(720,1121528264047370354),(721,747788327911460495553596801038),(723,1139534962821079154),(724,8120705081),(725,175926223011896),(727,9298276030116244635762),(728,1139513522210095258),(729,1135043461982617780),(732,30790016974870),(733,11142914320168420458531),(734,9150638968851158327395),(735,131953610063895),(736,842273746773524594),(737,247604632505755320172889169930),(738,2535598340524442599377112110956578),(739,1080983769819512859),(740,9187496477684279722098),(748,131951059927055),(749,1121499123834855559),(750,1139542662825287794),(751,136903896178802),(753,981903480251269235),(754,16644489273),(763,35738087718959),(764,9335174029561080242357),(767,420),(768,118761282781231),(771,508961737836716066),(772,14315123789751604543522),(773,124259646742642),(774,1842004686878818314),(777,3449143),(778,124259109585010),(779,6936818041062712983666),(780,3547451),(781,1080966169512853551),(789,9298194926832661831741),(794,119860794826867),(797,481935193276629006),(798,14794739135668052885538),(799,1053921485226065969),(800,3186983),(801,1139547609419415666),(802,3186987),(810,1053962721878720659),(811,508942496047513617),(814,3547439),(816,76473708738656327737770163),(818,3186995),(819,8634112118189757825074),(822,180241),(824,1360219038525284394),(825,3547447),(828,32989308665882),(829,124259512262770),(830,119309226369078),(831,385046),(838,3547457),(839,1121520564580032626),(841,981888630937616411),(842,14315231909132372639788),(844,3318099),(848,3514703),(849,1121499123901980838),(851,3187027),(852,9298280537015010918515),(854,13356005721448725102666),(856,517972787932479526),(858,3514715),(861,63779392733266),(862,80273610948709),(863,1035926881885814886),(864,1139547610090455154),(865,1139547061341495411),(873,1080944184179867760),(876,120411019862130),(877,3416427),(878,134155586986098),(885,13651153631026661179442),(886,846779546565165170),(889,3416435),(890,3449203),(893,62871559003791606865297543),(903,626472622134709627167352127603),(904,11806479192865622130736),(906,626472622134709627167352168563),(907,11806425149669825175577),(908,13208413748962376736809),(912,118760746180743),(927,1441187618913443865),(932,1062978718233084019),(943,481918149437308975),(947,19193315345),(948,9150287690829002579996),(952,1139531114798792861),(961,4362567728),(966,1139547610090717298),(968,80273610948672),(970,623997044287575753677247668339),(972,1035930730914758803),(973,1441214007528095791),(981,463901001410535438),(984,12766200861172085293082),(991,139104597401805),(992,1441187618577784849),(993,6936818044912748806259),(995,1080949679992578107),(996,76473192009125538680750227),(1020,76171477301709337948520504),(1063,8634112117636982112294),(1070,7785363769252576936051),(1076,124255217016946),(1077,13872514559911175979064),(1079,1080930438539124793),(1080,463901001343385614),(1082,1558304301049856059),(1086,120960977551474),(1089,851280397144834163),(1090,175926223011888),(1094,13872496542763753201752),(1095,1035947773545725979),(1097,6862913961279206408247),(1099,3481959),(1103,100617260548153),(1104,842273747041992818),(1105,69521278381151396816289907),(1106,3547423),(1108,11142297321521979711530),(1109,1139547610493419634),(1110,1441214007528063023),(1111,1103481976277581939),(1112,986391134678147211),(1113,75264229273503114548084790),(1114,1441187618846343197),(1115,50031738937369),(1118,6107144206),(1119,11437526296992653131814),(1120,58830449360938),(1121,100616656707630),(1123,9298276030116109803634),(1125,9335151508261589835914),(1126,287),(1131,3481935),(1132,846779546565034098),(1134,9298280537012527595635),(1135,1288149352678916110),(1137,1135035763588563019),(1139,6899902032168378056819),(1142,96723363809133160428929071),(1144,3481903),(1148,4362567736),(1151,4243233054552609906714),(1155,3514655),(1156,108203104088588605979025455),(1158,4295417879),(1165,35738154885145),(1166,1139547611097399480),(1167,517973337956999210),(1168,424),(1170,8486484121854327742506),(1171,16711811232),(1172,8633895941007986835498),(1173,8486340029205837258813),(1174,70730646787462470421659686),(1176,9298212941231439749181),(1178,981886985562406939),(1180,1269807),(1181,1035930179346415643),(1182,7261682063565781206096727329161263),(1184,3481969),(1185,15975961310915394396174),(1186,1053962723422060682),(1188,8486484158686758821927),(1189,70730646769448624687939643),(1190,1053962166820683840),(1191,126458334429393),(1192,886435798775101724901966872623),(1193,990463861641951598581708652594),(1198,1117021357562339383),(1203,13208332681418425950255),(1204,139104597278781),(1208,131955892592797),(1210,3481963),(1223,126457931284614),(1226,3449191),(1243,1053968764360220736),(1250,1914056233065988110),(1258,9298140916629864972444),(1274,851278746333962378),(1277,563016481593032760),(1280,16711827606),(1281,1053963273782313164),(1282,1441220604597829661),(1284,8633923006042299809964),(1293,127008090022023),(1296,13208413754460270772294),(1307,102816619479187),(1312,157233853972505),(1313,563012083009781840),(1314,130306826453197),(1319,62870636635062723996123271),(1322,1121523865061089449),(1324,16711909584),(1326,15906570445),(1344,1080992019110232231),(1345,139104060399804),(1353,9335151511563212128460),(1354,1058466323049701515),(1356,123617277192009961460531234),(1365,1558314197728321565),(1377,43985431379985),(1383,247605539200129040543652315146),(1393,1441220604597854256),(1397,1441220608355999797),(1404,68723839295536),(1410,114852565094406983399596124),(1417,1378133375638200343),(1421,1058466873409495179),(1424,1135043461982617789),(1453,563008783400542222),(1456,117269494144196338226946082),(1460,122105197422654854925770786),(1461,102816485294234),(1463,1139531114798727325),(1473,103366643761299),(1480,1135011021960126620),(1495,129207314784410),(1499,11437499272096421175334),(1500,245128752427198072621331791882),(1513,562985691509047338),(1518,98967590600768),(1519,119853948690496),(1524,66524816007216),(1533,9335151511563211866284),(1555,13355929156955920621615),(1563,128108541444306),(1569,1080994218401956011),(1572,13208386729564038815782),(1582,131951059410991),(1585,247606446115881703097323814922),(1595,9150404784419448447030),(1601,6715403041492127555638),(1614,563016481593065532),(1617,11437499272096421175318),(1630,1974318),(1632,126450682748951),(1636,9150620988537844391975),(1640,183623408468015),(1646,19193520150),(1655,10552672603038189838358),(1658,563012083009323025),(1679,13872496542763753201720),(1681,563012080190840879),(1682,891425031574052344718489354278),(1683,767614100285683728870908674075),(1693,4612203994514123972650),(1697,9335174029561348661427),(1700,62126769537071),(1704,1010267275345448851108805279782),(1705,487304290122605574901487157182466651111458),(1711,101167352037399),(1716,9298001285247925452954),(1726,1080983767806246939),(1738,119857237680263),(1745,1139540462795194525),(1746,1080962878159519856),(1747,157234122432526),(1749,8855491099955487432747),(1759,1035943375365660822),(1762,1135026965348057115),(1775,131957100691503),(1777,842273747645841542),(1778,1925166),(1779,1892398),(1782,9298212923639857995875),(1784,138548129792015),(1788,102816686727315),(1792,13355960682153648021546),(1796,1139531116342124698),(1814,7707939627386654650935161655869469),(1818,128656887865482),(1832,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e62108cc830875 0x7a4030421583d2 0x106020843a80c3 0x10ea10dc5790875) (w 0x7a43e4417f82fe 0x8be0f48a08845b 0x1952044c0890875 0x22c421d423783d2)) (q (w 0x90e1c3843a8483 0x10ea128c42f0875 0x13a421d42678776 0xa3630b843a84e7) (w 0x147a045c08b0875 0x7a406f42a783d2 0x3d607a843a81bf 0x10ea06cc1e901b1))) (q (q (w 0x35421d40f181e2 0x5460a8843a81ab 0x1d3a0f4c90d1945 0x30da155c801116e) (w 0xab62e885cf07fa 0xabe251849d0ae5 0x254224836700a5 0xac63a6872f0182)) (q (w 0xac4038c3bf00e1 0x1d32158c4250fee 0xad63f482b38aca 0x201c0b082fd0509) (w 0xab215cc5330ce6 0x10d4156c297084a 0xb1e00185ff0dea 0xb1c08a85bf0509)))) (q (q (q (w 0x9d415a82330572 0xa166f285330ce6 0x133422f84350785 0x76c455829708de) (w 0x1efc24583c70c86 0x2654142856b011a 0xc13a8de50bfe 0x1a0c6918402811b)) (q (w 0x1c439842b5863a 0x1482038c425012a 0xa7c10e42b9825a 0x1d32163c72f0e9a) (w 0xb2644983011236 0x19fa165c5210e5d 0x29c41842cd85fa 0x1b427940a7811a))) (q (q (w 0xb46178831d0e1a 0x21c22081931aa1 0x102407382d1109a 0x4dc2ff8995114a) (w 0x1074118827904ee 0x62429986190532 0x1b434184db15f2 0x21e178831d0e1a)) (q (w 0xa1404682c90375 0xb2a09bc7f70fd2 0xb2417e80530ece 0x2343f487f7026e) (w 0x4de0018533114a 0x1ecc42384f310c1 0x1dc0cb8059010e 0x23400185b509ee))))) (q (q (q (q (w 0x102202cc137050a 0xbc418584db000a 0xaac18e8683014e 0x14f41668059026e) (w 0xa7c1c7873e800b 0x16618e86830ec6 0x167a002c5430009 0xbb417581830266)) (q (w 0x19cc47c8015176e 0x17fc37a82af0a66 0x3e438840778466 0xbc434686730c32) (w 0x23619983ce810f 0xac2053c16910a1 0x229400184250912 0x3e611186a10a66))) (q (q (w 0x2b3a099c2fb18c5 0xfc43c182990426 0x34ec356804f0266 0x1fdc03c80f90ffa) (w 0x1fcc0ef87f50fd2 0x1b6c18e86830fde 0x412027c005044a 0x17fc37a8233055e)) (q (w 0x3e600289b70272 0x3e4099c32f1099 0x17fc37a845b02ce 0x3e60278233000a) (w 0x4de02c830b005d 0xc241dc84d11485 0xdd42c8836f0c1a 0x20244db894b0d5a)))) (q (q (q (w 0x1e3c40388111016 0xabc11286db04ea 0x4e62ff86f50466 0x123403b82ad014d) (w 0x17fc37a823304ea 0x1409b8138814f 0x29207cc0f9009e 0xd042b140a5884a)) (q (w 0x203c51087190b1e 0x145c1e983f7014a 0x25342bb85890a32 0x202c40489b71296) (w 0x265413a878f100e 0x17fc37a8233055e 0x1e8c0828854826f 0x16240528002820b))) (q (q (w 0x29c2bb857307a6 0x1bd411982af020a 0x3e402781370bfe 0xea4404404f800a) (w 0x201c408880b1002 0x18f411a8952814b 0x7cc0e5801f0156 0x134c3cd82990b46)) (q (w 0x1fdc1328161099e 0x77c49e87f50fd2 0x9d43c587ef0fe6 0x14cc32e831d0d06) (w 0x142ff86f5132a 0x153c613401f809e 0x20244db895104ba 0x29e13a88071016)))))) (q (q (q (q (q (w 0x215438b80050eb5 0x7c053831d0d06 0x265411286db009e 0x14299865d0bfe) (w 0x97418b8bb681f3 0x416119875f02c2 0x144c0768da31291 0x7cc23d814302be)) (q (w 0x24ac107843500f2 0xbb4082884d02d2 0x1d7c2dd82e905d6 0x29c07c81ab11fe) (w 0x9d400f8233055e 0x197418e86e90d06 0x1bd44ca85330ce6 0x1411286db0bfe))) (q (q (w 0x1fa200fc5d5009e 0x2654299865d014e 0x1411286db0bfe 0xeb42d140a7809e) (w 0x1ff40b089670d5a 0x1fcc0ef87f50fee 0x17fc4ca85330cba 0x13c00282250db6)) (q (w 0x2152076c01f014e 0x29c0278005056a 0x4aa07cc0ed003e 0x4ae11981ab020a) (w 0x29c00f80ed01f2 0x14cc32e8673009e 0x4a027cde7003f 0x1dbc23285eb0b12)))) (q (q (q (w 0x36c16a881105d2 0x56c0d588ff0ebe 0x200c40588090466 0x14cc30c87e90f1e) (w 0x216a009c005009e 0xabc0b68d230282 0x29e2ff86f50466 0x3b6430810b10a9)) (q (w 0x3e600982b3009d 0x123a085c1350b75 0x352414c82ed0282 0xc743418079115a) (w 0x8cc15785d50b6a 0x59a03cc5ff0dea 0x171c17582ed1772 0x11bc69380e701c6))) (q (q (w 0xe146d588ff0ebe 0x3e4119807910aa 0x17fc37a8673095a 0x4c085801f0002) (w 0x13c00285330cba 0xabc05380ec8003 0x42c00080f90466 0x1bd4299865d0026)) (q (w 0x6002804f0bfe 0x4e28a82ff08f5 0x9d43608d430351 0x75c00fc001000a) (w 0x125c2128422809f 0x140008003003e 0x1fa404a82c6803f 0x16d42e283010fee))))) (q (q (q (q (w 0x1fdc3f7878b0006 0x1ff400287f50002 0xa03cc7e9003e 0xb4c400404f809e) (w 0x1e4000876f016a 0x1c3440888091016 0x1ad42998619063a 0x2002053c0050446)) (q (w 0x413a88b701c2 0x1d3c002849700f2 0x22dc0378800816b 0x1e3c03c80a705fa) (w 0x440888091016 0x1d3c00282250db6 0x1be02780b5095a 0x1d6c3ae87470a4d))) (q (q (w 0x164178830b00da 0x16d4036c31d0e1a 0x1e4037804f0006 0x2b0a027c0050002) (w 0x1be6e2874311c6 0x202c404815b1021 0x7c036878f1006 0x1402780790002)) (q (w 0xc0a000c0030b6a 0x32f4000401f8456 0x744104801e809f 0x19cc47c801504fe) (w 0x814454401f8a66 0xbe41ea406d834a 0xf3447c8015003e 0x1754000854b03be)))) (q (q (q (w 0x5843f7878b0b6a 0x1b42ff86f5132a 0x1fcc00185330cba 0x1e600287f50fd2) (w 0x123413882cf0799 0x1b6c4ca85330c32 0x1bd411982af044a 0x69a053c29d0bfe)) (q (w 0x201c4db81ab02c2 0x1b6c4ca878f1012 0x1bd411982af044a 0x4143ad40b58bfe) (w 0xa7c29986730cba 0x1e603c804e81cf 0x1e429986730475 0x4212891c80f3))) (q (q (w 0x1e60018079052e 0x934360826d0351 0x1413a849700f2 0x429f80030002) (w 0x203c2c2866680f3 0x2294035858081db 0x8d42dc406b8a66 0x34940b280f30982)) (q (w 0x2a640a186090dae 0x1a0c2d582fb05fe 0x3e62ff8995063a 0x1a640cb80e307b5) (w 0xadc0a180c1116e 0x5dc2bb81e9030a 0x26dc40885910b26 0x1e3c4048667100e))))))) (q (q (q (q (q (q (w 0x1b6c4ca85330ce6 0x8cc15785b5044a 0x214a060c5ff0dea 0xc92053c7b3014e) (w 0x1a0c26d80770f66 0xabc11286db063a 0x1de2ff86f50466 0x16ac00a82fb07a9)) (q (w 0x17fc4ca831d0d06 0x41614e8d5281c7 0x2d43af85d7184d 0x1b6c4048667136e) (w 0x21a05ac233044a 0x4ac42d884b01ce 0x3040764087816a 0x1403c87e90466))) (q (q (w 0x1f0403580f8816b 0xc0401c812d0e5e 0x1a0c000854b0b56 0x1fd43f7878b063a) (w 0x16d403c87fd000a 0x77c05a82f70006 0x8f201cc7f3000a 0x2be41e481350392)) (q (w 0xa7405382f117a6 0xc2da80770532 0x14cc30c88a50a96 0xabc05a81250002) (w 0x17fc37a80390466 0xe2035c00500f2 0x14cc339865d010e 0xe6035800500f2)))) (q (q (q (w 0xa0c17d820908ed 0x1a0c2d5801504fe 0xbdc2998673063a 0x1ff4027816100da) (w 0x1fbc3fa87e90fe6 0x14cc32e80390f16 0x122027c00500f2 0x1424b827501c2)) (q (w 0x9d407040498072 0x1d4c0028039092e 0xc2c26d840901d6 0xc74341805905e2) (w 0x14fc027804900f2 0x6140aa40018002 0xe619b808c800b 0x72410b82590365))) (q (q (w 0x25c3c1867911f2 0x4a024c0db05de 0x139406c401384c2 0x11c431d8800809f) (w 0x37940f381fe80b3 0xf9c6df898f0b92 0x225c246800480d7 0x12406d88b505de)) (q (w 0xc743b589210d06 0x1e1c3ec81b10fba 0x1600087d30fa2 0xd2c1ac83670b35) (w 0x2804206841707be 0x1c40314077884a 0x229449088d70fd2 0x116c71640638a66))))) (q (q (q (q (w 0x1db41e58a59089a 0x1fd40ef809502a6 0x10943b38de50e5e 0xc743868533114a) (w 0x2ec03185ff0dea 0x14078815100ee 0x1243bc40798006 0x10846774049906e)) (q (w 0xf2c52c844d08b6 0x254024848d02a6 0x14cc452868d084a 0x17fc37a831d0e1a) (w 0x2363b3873a810f 0xd844a7814d1525 0x10940a9833108fe 0x48204bc5ff0dea))) (q (q (w 0x234246809708ba 0x22940318079010e 0x54403b80bb0a66 0xc0028de501e2) (w 0x19b4106893a80c7 0x1dc05d8063032e 0xc002815101e2 0x1ac4237804880c7)) (q (w 0x379452c884f125a 0x166c19f835902ae 0x105c42e83e31146 0x3c4500840d0802) (w 0xc0028151084a 0x30dc2cd404980c6 0x14c04a89710ad2 0x11bc0294077884a)))) (q (q (q (w 0x12241f7894f14b2 0x12405d80c900ee 0x10940028533114a 0x24aa024c0630006) (w 0xf641d78739012a 0x12444787f3100e 0x402002c00500c6 0x25c03f807308b6)) (q (w 0x1fdc4058151021e 0x4cc4908975109a 0xc00087e11bca 0xae43e34049800a) (w 0x1242e380f5075e 0x143f0880b0fee 0x4f2002c0030002 0xa242ba40498002))) (q (q (w 0xf9c2ef818f186e 0xc0eb842500d6 0x61a024c0050092 0x1cb4029c5a10052) (w 0x24d43b582ef0cae 0x1f443f081b10006 0x12400280010fa6 0x202403980588003)) (q (w 0x1cc1b640598e62 0x1fb439787f50432 0x1ad402680cc80c7 0x1cec075887506e2) (w 0x13617887330e6a 0x13410c83b115c5 0x253c1e9805900c6 0x35452c820b00de)))))) (q (q (q (q (q (w 0x2cc212802900a6 0x1240028de5092e 0xe9a000c0030002 0x20ac21280530bb2) (w 0x379400088550b8e 0x602480050006 0x1fa40418da70edd 0x1262ac8606800b)) (q (w 0x1c4002404d841e 0x17da02cc0011016 0x430d82b918ba 0x18c026838480c7) (w 0x235c48380590216 0x2484111894111e2 0x2962000c0010006 0x13621283e7129e))) (q (q (w 0x202cc3110869 0x150c20740639bce 0x400282b90ce2 0x24844788223120e) (w 0x122000c0630006 0x2504000820f0216 0x6031892111e2 0x20c1c282b91285)) (q (w 0x18c00180010a66 0x2002c53f0003 0x13ac3544049997a 0x62c08b846f00c7) (w 0x1ae212800114b2 0x11a40c5845b00c5 0x109400083df06e6 0x237c1db806a8003)))) (q (q (q (w 0x88c483808309be 0x19fc05d8417067e 0x18e00184250092 0x2804031800107cd) (w 0x124001867f0176 0xaa41914001800a 0x1616280008007 0x1982024c8af17f5)) (q (w 0x1dc42328e090a16 0x407d830d04d2 0x214469d886680c7 0x138c4ae886a80d7) (w 0x1c043ef885910b6 0x1ac42f406f863a 0x115412787e680d7 0x10cc4a2407387ae))) (q (q (w 0x45b582e703f6 0x1e6246885280ef 0x203fc23f0001 0x91c0004087848a) (w 0x29e1838000811b 0x2059c1c10001 0x158400040b5837e 0x33607f80008183)) (q (w 0x206ac0fd0001 0xb7400040d981f6 0x38616c800081b7 0x2073c2df0001) (w 0xb8400040eb85c6 0x3d6186800081e3 0x6d207cc2e70001 0x1411c40fb800a))))) (q (q (q (q (w 0x3fe125800081fb 0x2080c1b70001 0x924000410f837a 0x48616b8000822f) (w 0x2092c2db0001 0x2c6c000412b8b82 0x4e62298000826f 0x20a0cb830001)) (q (w 0x7ec000414d8d1e 0x54e002845082a3 0x20aac0051625 0x11d4000415b96de) (w 0x59654a800082bf 0x20b3c47d0001 0x12a400041698dda 0x5de2d8800082db))) (q (q (w 0x20c1c2150001 0x35a400041859bf2 0x62651b8000830f 0x20c9c8a10001) (w 0x1f0c00041a78436 0x6ae11680008353 0x20d9c22f0001 0x236400040898112)) (q (w 0x6de11b8000836b 0x20ddc5350001 0x1a8c00041bd8482 0x6660cc8000837f) (w 0x20e0c1d90001 0xb400041c991ce 0x1460288000805b 0x20e8c3eb0001)))) (q (q (q (w 0x142a641d98486 0x79e128800083bf 0x20f4c2670001 0x9cc00041f396d6) (w 0x82e146800083f7 0x2106c5db0001 0x1c00042139bc6 0x8561148000800f)) (q (w 0x2007c00f0001 0x4400042178886 0x4600281ce8003 0x12a0e7c005083d) (w 0x1400f404b800a 0x2740f28576800b 0xd3200fc0c30136 0x8660fd80c107da))) (q (q (w 0x15ac360812117f5 0x19ec463813e8437 0x102a09fc3e702ba 0x2e20aec0e1087a) (w 0xf9c09f85b30c16 0x80209fc67b0dba 0x229404842298e2a 0xc8407640918a66)) (q (w 0x24410082290406 0x6fa114c31d0d06 0x6fa116c2bb1186 0xb4100422f8f2a) (w 0xb60a381dd02ea 0x7943f38c770ae1 0x8c62de8850828f 0x8c42c58ded10a5)))))))) (q (q (q (q (q (q (q (w 0x8de17480e68467 0x1c3a11cc5e50b55 0x1f82043c121010e 0x1f9a039c073049e) (w 0x3aa11dc7dd1a76 0x38043eb423d85d2 0x3804415423f8fba 0x1240734241909a)) (q (w 0x122405741418282 0x39400840af882a 0x214c42d88e3091a 0x229408e892112ea) (w 0x2ec05742438a66 0x1c0fd40af832e 0x35c07c40078202 0x91605d8199032e))) (q (q (w 0xdc4246846d0021 0x86a123c11d0023 0x251210dccbd0202 0x92605a81fb07d2) (w 0x5441248de500ed 0x116c1cd84468497 0x1ce03982c0849b 0x89c0d786eb00f1)) (q (w 0x1ac03982e901e2 0x1bd418e868300de 0xf7c1268cbd0bfe 0x68c05a894507a6) (w 0x544125800d0392 0x115c1f2844480d7 0x125c0b281d880e7 0xc7c00b80330b5e)))) (q (q (q (w 0x5e03983e70296 0x11fa019c10f0431 0x111a039c4471c6a 0x116c65e85e700ca) (w 0x1ae035801680cb 0x202203cc1210e1d 0xba411c814b8342 0x25d418e868301e2)) (q (w 0x68c04381659242 0x4046f281fb197a 0x5944418048810f 0x3794043800d197a) (w 0x12608081a300d6 0x209c4188d3b1051 0x59670084e0810f 0x902043c0871055))) (q (q (w 0x21c037892502ca 0x379449089750346 0x1260358049197a 0x200440382471011) (w 0x3ac04982e9061e 0x1a8448380490392 0x379449089750446 0xbf42dc404980d6)) (q (w 0x596108892880df 0x5da0d7c1d103f5 0x3bc3d8408d811a 0xc3c1a6880107a6) (w 0x1ad42ea82e90242 0xec09741d98446 0x13c412a8035057e 0x310c198839d074a))))) (q (q (q (q (w 0xa40ec88cb0bda 0x5bc087800d092e 0x1ac05a8497035e 0x404024808d0966) (w 0x5943f3400d83aa 0x2c8421440358fae 0x1ba046c1210077 0x3c411380350bca)) (q (w 0x446383e1011a 0x125c00681af0346 0x32f40358049016a 0xba41878030801b) (w 0x1dac55587e68063 0xd63eb81b10fbe 0x3ac07c82270061 0x8ec3f0400d801a))) (q (q (w 0x12606780318fbe 0x15c401782a50461 0x29741e9841b0cfa 0x17b42c481bb148a) (w 0x17fc37a845b17f6 0x1cec69d873880d7 0x122037cdf10e7a 0x35c65e806b80d6)) (q (w 0x3409281010346 0x8fc3ef4121816a 0x25d4090819705fa 0x35c0d180b51242) (w 0xc3c3e940b5801a 0x3406b80cf0243 0x116c12980e705d2 0x59600680b501aa)))) (q (q (q (w 0x1f7c3f383d70fc1 0xba417e816f8fca 0x42452080b6835f 0x72c0e6816f021a) (w 0x11c18981530c3e 0x53c12b806b026a 0x7c00e81af0352 0x189c06b8127032e)) (q (w 0x1bd41118907063a 0x12bc05a8de50bfe 0x32f400680d902ca 0x20240238010803b) (w 0x93c0a58801100e 0xc7434182e90242 0x24844ba82230d42 0x49c00f805d1bca))) (q (q (w 0x1bd41118907032e 0x79c0a08de50bfe 0x379405a800d01ae 0x33c01a4047803a) (w 0x88c35a800d01ae 0x76023801d1bca 0x72023c2fd040d 0xe64501401d997a)) (q (w 0x27d422d85ed10fa 0x3641f3818f027e 0x746f28497019a 0x33c0d8406b801a) (w 0x43c06b81d10206 0x340358497003a 0xc3c3d840b59bca 0x39c1a682e907a6)))))) (q (q (q (q (q (w 0xba05bc2230d6a 0x365420d81b1054a 0x16242bd81fd082a 0x17405b80e10bd6) (w 0x35c0cb80bb0052 0xee01d80e680bb 0x65c02e82fd0069 0x3406b82230d6a)) (q (w 0x379424b806b016a 0x11c093400d803a 0x761118907032e 0xd6360815d0f19) (w 0x72023c4250db1 0x1bea00ec0d700a6 0x1bc224824903aa 0xbf4094876700d2))) (q (q (w 0xc422b850d120e 0x117403381a308b6 0x1cc22c80770202 0x37940a88223084a) (w 0x2972018ccbd001a 0x12202ec1bb084a 0x68c092805d1506 0x340188de501ae)) (q (w 0x2214246863e8093 0x112409989b701ee 0x241c06b8a59012e 0xe4299868d0446) (w 0x79c0a082e908b6 0x12400680311bca 0x29641b085368073 0x2ec20a843d07be)))) (q (q (q (w 0xe406b8197084a 0xc665e8031001a 0xe631a88a3129d 0x11bc033808f025d) (w 0x2964493833106be 0x7542f180390316 0x79c2128489038a 0x1260a88031001a)) (q (w 0x3e405480b11401 0x12600680490392 0x253c01c84050765 0x178a01cc4250c6a) (w 0x296419986a906ba 0xe621280390316 0x126018800d0092 0x3406b8425015d))) (q (q (w 0x3401c80490062 0x192018ccbd0062 0x75c6f2856b006a 0xf442bd8504806b) (w 0x111c0398395037a 0x1266f28cbd088a 0x43c02b817f0415 0x15ec22589450016)) (q (w 0x14340c383630b96 0x3794224804908ba 0xd40eb8595029a 0x12cc0338a4e8017) (w 0x404087803303aa 0xf40f0403383ae 0x3ac0bf83151722 0x302019c1870066))))) (q (q (q (q (w 0x61c019808500be 0x117422c850d025e 0x534005847f090e 0x3401881d7006a) (w 0x302005c00d084a 0x13421e834d008e 0xc400580cd03ae 0x4e418d400b801a)) (q (w 0x86c3c685dd03b6 0xce0eb8de5197a 0xba4017891b00e1 0x1a8448380f1030e) (w 0x14141d940358446 0x61c01a81b0807b 0x29644a7803d0af6 0x53465e80290002))) (q (q (w 0xc4005803303ae 0x68c0754001801a 0x109400e80008053 0x340188cbd0016) (w 0x2e0af80f88003 0x89c2bb823305c9 0x9344a281ff07a6 0x1bd4161810f0492)) (q (w 0x3600080170bfe 0x89c03280bd01d9 0x7cc07c82e90abe 0xb0c00681e901d6) (w 0x3fa006cde5002e 0x23e200bc07f00f2 0x230c020401d8622 0x400b81770966)))) (q (q (q (w 0x5e08781011bca 0xcfc04a806f0769 0x281410e8037095e 0x57c0d382970336) (w 0xac0ff80cb0486 0x21c044801902ea 0x14cc34682230d42 0x1ce2018c0011bca)) (q (w 0x18aa019c74102e2 0xcc04a89310022 0x55c14b88f9043a 0x24c0c481850192) (w 0x4740a5803103f6 0x241c350889712ea 0x379404382231242 0x4040d1800d0112))) (q (q (w 0xc60008017021e 0x3fc0da86150119 0x379424b80010062 0x5d409d4017802e) (w 0x80c3c186928063 0x4a40cb80690402 0x802019c0bb05d2 0xcc20081910056)) (q (w 0x3e408b815f1186 0x342ea805101d6 0x5c0c98533114a 0x8f447c402b8002) (w 0x2940f485a90067 0xac0c9892112ea 0x46f2800d002e 0x1c05f84b2801b))))))) (q (q (q (q (q (q (w 0x1e000822d0202 0x1094161840d0b35 0x6640af8051002f 0xae0c9822d01f2) (w 0xca005c0510015 0x29407c822f052e 0xac005892112ea 0x3411680070326)) (q (w 0x1e65e8de50002 0x42005c113051d 0x20041b8811d01ca 0x1a8448388071012) (w 0x3649089750446 0x43c00081d30081 0x10a008c00701b6 0x514005402b8406))) (q (q (w 0x4407381ff0276 0x1c06680d50002 0x1fc070870e8017 0x1c028800b0067) (w 0x3201ac0011bca 0xd425888c3003a 0x39c17480a701ea 0x379400880070066)) (q (w 0x4aa006c00100a2 0x230c29840338a1e 0x14400685a70066 0x400380d7092e) (w 0xa5c0dc400d9bca 0x8dc299868d0b56 0x294008800701ae 0x24844ba800d0016)))) (q (q (q (w 0x65a005c0011bca 0x8a414b80339abe 0xac100403582ea 0x1a4299868d0066) (w 0xae1118907024e 0xd410980cd0801 0x4406b81970176 0x1c070811700fe)) (q (w 0x46f2800b044e 0x3fc30a803a8017 0x125c000800d0016 0x72005c0111bca) (w 0xba40538bdd0a62 0x2a006c05101ce 0x8b4006400b997a 0x48c0ee8200801b))) (q (q (w 0xc41358295062a 0x7606c80d5019a 0x29447c8245113d 0x3400382e9003a) (w 0x88c483800b0022 0x3794000892112ea 0x5a2006c01101ce 0x4bc4ea401d805a)) (q (w 0x740de842500a6 0x18540078869062a 0x340b4814d0d82 0x2c0038de5092e) (w 0x1cc2006c0110002 0x80c404881119ea 0x22c04882010056 0x22406b80cd0426))))) (q (q (q (q (w 0xa1c00380111bca 0x8b40af8051045e 0x34000800b01fe 0x3fc0af80510072) (w 0x4005822d001a 0x139c000cde7197a 0x2e000800780f6 0x2a006c0811015)) (q (w 0x12c093400b8346 0x20c40387d3001f 0x3c01f40118cfe 0x4200ec083001f) (w 0x4d4111890709ee 0xae11e83268023 0x2c00080070022 0x1f4c1d18808800f))) (q (q (w 0x225c0158807101e 0x4003800d1242 0x13dc00e40078016 0x1e3c11189070017) (w 0x43e9800d900e 0x104c48681948023 0x20244a8884f09a6 0x1e3c40181610022)) (q (w 0x225c2ea88070fa6 0x402a80011242 0xae01488a88023 0x1e9c11189070039) (w 0x44000884d0fc2 0xbe4055401d89ee 0x23e4104801f018a 0xf340028015054e)))) (q (q (q (w 0x23c444b841300da 0x89449086b10de6 0x202c00e813310aa 0x20ec3f0884d022a) (w 0x42ea80110f4e 0x101a002c0070b6a 0xba4014892111e2 0x1f4a006c00d1a92)) (q (w 0x463c387d90c0e 0x1aac0bd400d801a 0x2ac14583a90456 0x6b40ca801f018a) (w 0x26dc0b08d3b09a6 0x200c408880912a2 0x248444b88070f1e 0x212c0098852803b))) (q (q (w 0x10d408582e90056 0x1ba400e820f1a92 0x4449088f1063a 0x3411286f30db6) (w 0xa6413f400d8b6a 0x1e9c00540118456 0x1b408280e28017 0x44005813310aa)) (q (w 0x241c47888970c26 0x202c11189210bfe 0x1f844268861022a 0x1400687a71076) (w 0x1600385b50002 0x163c33340078a7a 0x7c06280ab0456 0x135c3588413032a)))))) (q (q (q (q (q (w 0x200c404895102c2 0x201c40787d30f1e 0x17fc37a8921112e 0x36660803e8017) (w 0x33240b08be903de 0x20c43840138002 0x87c24f80aa803b 0x3c00f80c50412)) (q (w 0x88c483803f0f56 0x17fc30980110dea 0x8c41e64029826a 0x1e0c5f481cb1086) (w 0x4d401481ed002a 0x248444b854b003a 0x7e200ac5ff0dea 0x2da406280ab097e))) (q (q (w 0x2fa40c08283046a 0x212c35f82a1117e 0x543cf883310a2 0x175402280130022) (w 0x17fc309892111e2 0xc2d540118002 0xe2c1de82e90f06 0x175448f88c10a26)) (q (w 0x9a001c31d0d06 0x15ca009c1f103d6 0x31c2c78669039e 0x94015c0ab0012) (w 0x1a0c0f6803f003e 0x1e1c2ff86f5063a 0x135c25d87df035a 0x14cc3ec8013096e)))) (q (q (q (w 0x1f74490889703ca 0x1f943ef80030652 0x443c387dd03ca 0x1754003800b0002) (w 0x1b42001c001000a 0x6540d68d250982 0x259c5ee84130302 0x20244db8161008a)) (q (w 0x201c3e9878f1006 0x248444b85d50a96 0x7404180288023 0x11e43ac401382c2) (w 0x1a52009c013003b 0x23040b1838b0626 0x248447881f9123e 0x34941a1859c8053))) (q (q (w 0x81401481eb0d62 0xca404c80210412 0x1f7c15e867f0106 0x4c3c387dd03ca) (w 0x225c2da85d50a96 0x16d429e80111242 0xe00280010006 0x88c483825f001d)) (q (w 0x9fa007c92111e2 0x50a008c22b0536 0x24240798719093e 0x3140d681a5091a) (w 0x97c438800f003e 0x248444b88f1007e 0x184c0b080110dea 0x4e00080830bfe))))) (q (q (q (q (w 0x6340d6828b1aa1 0x1eac438801f018a 0x12dc2ff86f5007e 0xb6490889702c2) (w 0x1ebc11888590106 0x4e000854b0026 0x1b5435383a107b5 0xfcc1ab84dd0da2)) (q (w 0x9f44fd857f05ca 0xc74380815904f6 0x15fa018c0c50b16 0x7e405582a3031a) (w 0x314018801103ee 0x241c01f8127003e 0x23c418e87010446 0x17fc37a86131242))) (q (q (w 0x162c42588330f3e 0x4c42888530106 0x11ca008c54b0002 0x96c64e85830722) (w 0x1ac2009c0a303be 0x840098163004a 0x88c483803f024e 0x17fc37a85730e1a)) (q (w 0x1c0449088970386 0x1f7c0418013863a 0x1f9c0f287e518ee 0x1e1c3ec87dd028e) (w 0x1c2ff86f50022 0xc600180050002 0x427b8083001d 0xb200ec001003a)))) (q (q (q (w 0x23c412f800f091a 0x16d42a580831242 0x34016c001001f 0xc400e80010106) (w 0x16ac3e9401d800a 0x164c2b9815504b6 0x1a0c3ec81c7094a 0x19a42ff86f5063a)) (q (w 0x263c381630012 0xd4c0c6828b04dd 0x1ac410f81f7004a 0x2da417d88f88067) (w 0x17443e98297004e 0x58c00480f31166 0x49c00f80210066 0x1e1c2da854b007e))) (q (q (w 0x14cc33e87e70fb2 0x24844788223120e 0x7943ee85ff0dea 0x7429e80830fbe) (w 0x1400080030062 0x264e289208007 0x170a00ec0c30291 0xfc0d281ad02b2)) (q (w 0x2484478800903ee 0x7bc00e84be804f 0x364038b69001a 0x1e7c12b8083004d) (w 0x20cc425800d1066 0x184c00182570f3e 0x3600080070bfe 0x1c002800f0021))))))))) (q (q (q (q (q (q (w 0x2a007c001001a 0x3c2ea802d002a 0x1c002800d02c2 0x7c252400b8002) (w 0x7dc01f81ad034a 0x1bd449088f10012 0x81425240098bfe 0x95c2da80330fa6)) (q (w 0x363ec87870a96 0x1f940a38c770025 0x2400f8021001a 0x1f9c041803f024e) (w 0x23c4111890704ae 0x1e1c2ff86f51242 0x1f7c0f287dd0fb2 0x95c0418008801b))) (q (q (w 0x263ef87dd0fb2 0x3cc25280250975 0xfc093801f0042 0x248444b8223120e) (w 0x12ea007c5ff0dea 0x3c0f781ed0826 0x243e9820516d2 0x7943ef800d0baa)) (q (w 0x2c3c387d90fba 0x140038921112e 0x24e400182570002 0x16ec3c740038002) (w 0x20c0004005826a 0x2617e803e800f 0xcfc0bc8bdf19a1 0x1c004400b8002)))) (q (q (q (w 0xe29f8002800f 0x1f643c3857d0fa5 0x1c00187e10002 0x1d22001c0010106) (w 0x7e2004c37d0166 0x18c0ad400d8156 0x3ac0f1853a801f 0x4dc06680b30012)) (q (w 0xaec0b981be8013 0x14cc110867e8023 0x7610780158106 0x29540df84ef1501) (w 0x10c402c401f8576 0x8540be8bdd1b4a 0x109400f85f900a2 0x35c00b40278002))) (q (q (w 0x109400f811f057a 0x15441d940178072 0x7e212820d0e42 0x1af409886070da5) (w 0xe40048017003e 0x5e0008183004e 0x253c1ef8449025d 0x6c22d847f0906)) (q (w 0x2543b7400f801e 0x200c40080df117a 0x14cc32e80050106 0x2546be401b8002) (w 0x740418943024e 0x88c29989070036 0xc00b8001001e 0x344017400f8a86))))) (q (q (q (q (w 0x19fc2c5888d1a3e 0x201c4058811101e 0x200dc31d0e02 0x1c8419d401f803a) (w 0x35c5d782c306b6 0x7c04180ad024e 0x6c11189070012 0xc2a18017001e)) (q (w 0x641d040098002 0x2bac05d8b690802 0x20ac01f812706ee 0x20ec041886110be) (w 0x1400d8009003a 0x14cc483868d0cba 0x60c00b800f0446 0x162a180010006))) (q (q (w 0xa52004c1670525 0x14c410780830502 0x6cc17480a717ba 0x2e2007c05102be) (w 0x14343c88a59060a 0x1dbc5ad8801036e 0x202400080830572 0x1ba41df8110802f)) (q (w 0x286c00b81190e62 0x3c4088425009e 0x124c40480010022 0xc00e8003000a) (w 0x140008ddf0002 0x2c0ce816c802f 0x2ec4048051001e 0x1a8415e80d70cfe)))) (q (q (q (w 0x1400080030446 0x46c03080ea8017 0x11340838769025a 0x20441608b0505d2) (w 0xc7406b870d0016 0x202440782bd01be 0x4041878f1006 0xc00e8017000a)) (q (w 0x140008ddf0002 0x85c2618da48017 0x1fc46e400f80a2 0xa5c0df8291098a) (w 0x1a3405d82b911da 0x4299803f01be 0x3c40587a71076 0xce40cf400f8022))) (q (q (w 0x46028816d052e 0x105420d886f0ff1 0x3f437583d310be 0x21845758b610cca) (w 0x1bd405d80990022 0xddc01f82bd0d1a 0x3c42f85330bfe 0x1e9c41d800104ea)) (q (w 0x4c35d400f9016 0x20c0078dde8023 0x1400080030016 0xca005c53f000b) (w 0x1234010802903d6 0x14cc32e825f0132 0x55c15d81be801f 0x1254019807f0862)))))) (q (q (q (q (q (w 0x197405d80990042 0x26dc299867f057a 0x16d43c78809100e 0x159a009c083042a) (w 0x39442ba834f0a5e 0x1fc21882bb09da 0x19fc10180bb092a 0x14410a8001002a)) (q (w 0x14429e854b0026 0x2c00280030002 0x19040b5800c8027 0x62a006c20916c2) (w 0x2ec06e84250c02 0x2c00980010cfe 0x13ec2b94013800a 0x8c07e8cd103f2))) (q (q (w 0x2d840068665004a 0x5607d81f8801b 0x1bd411186a10019 0x14cc32e825f0bfe) (w 0x27c375400d8106 0xfc03e805b0142 0x5e2ff86f5032e 0x6604d809d05c9)) (q (w 0x20040d180ef01d5 0x35c36d82630342 0x14f440482bd044a 0x4200dc0011022) (w 0x162c29e8809136e 0x200c403880f0036 0xc13a80830f1e 0x4c0058001000a)))) (q (q (q (w 0x7629e80048037 0x21440fa8205001d 0xaf433f884310b2 0x14cc32e808304be) (w 0xcf44b485aa801f 0x1054390829706f6 0x1441ad84010012 0x1a340d586c304c6)) (q (w 0x35c33f80bb0a66 0xaa004c001057a 0xa40f586b10686 0x123410282090042) (w 0x214c423885b03ea 0x97c04c800f0012 0x9d4041867f057a 0x14cc32e868d0a96))) (q (q (w 0x7400085ff0dea 0x4c00580050006 0x148c06940098036 0x1bac1ed832d07ea) (w 0x2d8434c866501fa 0x7d4102820916d2 0x1a34575865d04be 0x12943228014801f)) (q (w 0x97c0fa820516c2 0x3a400740158cba 0x88c4838127002a 0x1a3457585ff0dea) (w 0x3e00b80190a66 0x19ac2b9815511f1 0x1294079859305f6 0x84102803302c6))))) (q (q (q (w 0x2164428823103ea 0x97c2ff86f51086 0x264299865d0106 0x7d200ac67f057a) (w 0x97c419884b001a 0x264299865d0106 0x42006c67f057a 0x197412f800f091a)) (q (w 0x77a007c58b0a66 0xabc624802102c6 0x3c24f849d106e 0x542c58aeb001a) (w 0x19fc15e825f0132 0x14cc32e868d0106 0x14f42ff86f5132a 0x4c005801b0012))) (q (q (w 0x152c00182750002 0x35c0e04003800a 0x466e81270176 0x1600080830006) (w 0x4f43b580750fad 0x233400240098362 0x40038008800b 0x50006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h95 h96 h97 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2526260 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4069 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1176 u95 95),(R u98 Z2145 98),Z3317⟩,⟨(R u39 Z319 39),(R (R Z1364 u31 31) u59 59),(R u112 (R Z2483 u111 111) 112),Z3613⟩,⟨(R Z665 u79 79),Z1516,(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨Z970,(R (R Z1900 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4101,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1224,(R u112 (R u107 Z2250 107) 112),Z3424⟩,⟨(R u1 Z424 1),Z1401,(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨(R u15 Z735 15),(R (R Z1631 u16 16) u31 31),Z2768,Z3886⟩,⟨Z1021,(R u98 Z1948 98),Z2994,Z4006⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4148,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1264,Z2320,Z3495⟩,⟨(R u15 Z518 15),(R (R Z1445 u76 76) u96 96),Z2624,Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1752 39),(R u127 (R u119 Z2841 119) 127),Z3916⟩,⟨Z1069,(R Z2037 u48 48),(R Z3096 u59 59),Z4026⟩⟩,⟨⟨⟨Z275,Z4164,Z275,Z275⟩,(R u18 Z1299 18),Z2362,Z3546⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2673,Z3810⟩,⟨Z935,(R u98 Z1836 98),(R u119 Z2891 119),(R Z3938 u76 76)⟩,⟨(R u82 Z1119 82),(R u107 Z2093 107),Z3220,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4074 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1187,(R u98 Z2157 98),Z3323⟩,⟨Z353,Z1370,(R (R u112 Z2487 112) u128 128),Z3617⟩,⟨(R Z692 u16 16),Z1534,Z2733,Z3866⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2965,Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,(R u112 Z2261 112),Z3452⟩,⟨(R u65 Z446 65),Z1407,(R u98 (R u82 Z2586 82) 98),Z3704⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2781,Z3899⟩,⟨Z1037,(R u39 Z1962 39),Z3003,Z4010⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4152,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1273,(R Z2327 u125 125),Z3505⟩,⟨(R u107 Z554 107),Z1453,(R u119 Z2633 119),Z3786⟩,⟨(R u82 Z906 82),(R u107 Z1792 107),(R u119 (R Z2855 u103 103) 119),(R Z3922 u76 76)⟩,⟨(R u18 Z1077 18),(R u112 Z2054 112),Z3113,Z4030⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R u112 Z2368 112),Z3559⟩,⟨(R u15 Z633 15),Z1500,Z2683,Z3826⟩,⟨Z940,Z1850,Z2912,Z3943⟩,⟨Z1129,(R u107 Z2103 107),(R (R Z3225 u125 125) u128 128),(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4078 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1192,(R u107 Z2200 107),Z3328⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),Z2512,Z3632⟩,⟨Z701,Z1546,(R Z2751 u125 125),Z3875⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2971,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R (R Z2297 u47 47) u61 61),Z3463⟩,⟨(R u65 Z452 65),Z1413,Z2604,Z3737⟩,⟨Z830,(R u98 Z1735 98),Z2794,(R Z3903 u96 96)⟩,⟨Z1044,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3016,Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1282,Z2339,Z3524⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),Z2653,Z3793⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),Z2875,(R Z3926 u76 76)⟩,⟨(R u18 Z1087 18),(R Z2060 u103 103),(R (R Z3122 u123 123) u128 128),Z4034⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1329 82),Z2374,Z3578⟩,⟨Z643,Z1504,Z2694,Z3832⟩,⟨Z951,(R u39 Z1866 39),(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨Z1141,Z2117,(R Z3229 u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,Z4093,Z88,Z88⟩,Z1202,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3339⟩,⟨(R u1 Z417 1),Z1395,(R Z2538 u97 97),Z3668⟩,⟨Z717,(R (R Z1627 u16 16) u31 31),Z2757,Z3882⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z2989,Z3998⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,Z1256,(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨(R (R Z509 u66 66) u76 76),Z1424,(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2804,Z3912⟩,⟨Z1057,(R u39 Z2014 39),(R Z3092 u59 59),Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1290 18),(R u112 Z2357 112),Z3540⟩,⟨(R u15 Z620 15),Z1479,Z2664,Z3801⟩,⟨Z922,(R u98 Z1826 98),(R Z2881 u55 55),(R Z3934 u76 76)⟩,⟨(R u82 Z1107 82),Z2083,(R Z3198 u61 61),Z4042⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1344,(R u112 Z2474 112),Z3591⟩,⟨Z653,Z1512,Z2710,Z3847⟩,⟨Z963,Z1886,Z2946,Z3956⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),(R u63 Z3268 63),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4071 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1182,(R u98 Z2148 98),Z3318⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1366 u31 31) u59 59),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3614⟩,⟨(R Z666 u79 79),Z1525,(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1227,(R u112 (R u107 Z2254 107) 112),Z3437⟩,⟨(R u1 Z426 1),Z1403,(R u34 (R u18 Z2561 18) 34),Z3688⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 (R u1 Z1663 1) 34),Z2776,(R Z3895 u76 76)⟩,⟨Z1023,(R u98 Z1949 98),Z2995,Z4007⟩⟩,⟨⟨⟨Z194,Z4149,Z194,Z194⟩,Z1265,(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨(R u15 Z524 15),(R (R Z1446 u76 76) u96 96),(R u119 Z2626 119),Z3773⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1765 39),(R u127 (R u119 Z2843 119) 127),Z3917⟩,⟨Z1072,(R u112 Z2051 112),Z3097,Z4027⟩⟩,⟨⟨⟨Z281,Z4165,Z281,Z281⟩,(R u18 Z1303 18),Z2363,Z3550⟩,⟨(R u15 Z630 15),(R (R Z1497 u95 95) u125 125),Z2678,Z3813⟩,⟨Z936,(R u98 Z1837 98),(R u119 Z2895 119),(R Z3939 u76 76)⟩,⟨(R u82 Z1120 82),(R u107 Z2094 107),Z3221,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4075 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1189,(R u98 Z2158 98),Z3324⟩,⟨(R Z378 u16 16),Z1375,Z2488,Z3618⟩,⟨(R Z694 u16 16),Z1535,Z2736,Z3868⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),Z2966,Z3985⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,(R u112 Z2266 112),Z3458⟩,⟨(R u65 Z447 65),Z1410,(R u98 (R u82 Z2587 82) 98),Z3706⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1719 34),Z2787,Z3900⟩,⟨Z1038,(R u39 Z1965 39),Z3004,Z4011⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1274,(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨(R u107 Z558 107),Z1455,(R Z2644 u123 123),Z3787⟩,⟨(R u82 Z907 82),(R (R Z1795 u97 97) u103 103),Z2859,(R Z3923 u76 76)⟩,⟨(R u18 Z1081 18),(R u112 Z2055 112),(R (R Z3118 u123 123) u128 128),Z4031⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1319 82),(R u112 Z2369 112),Z3560⟩,⟨(R u15 Z634 15),Z1501,Z2690,Z3827⟩,⟨Z941,Z1852,Z2920,Z3944⟩,⟨Z1130,(R u107 Z2106 107),(R (R Z3226 u125 125) u128 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1197,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3333⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),Z2513,Z3635⟩,⟨Z706,(R Z1547 u96 96),Z2753,Z3879⟩,⟨(R u82 Z998 82),(R u34 Z1924 34),Z2972,Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,(R Z2298 u47 47),Z3464⟩,⟨Z460,Z1414,Z2610,Z3738⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2799,Z3908⟩,⟨Z1046,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3017,Z4015⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4157,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1285,Z2349,Z3536⟩,⟨(R Z588 u16 16),(R (R Z1471 u31 31) u61 61),Z2654,Z3795⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),Z2878,(R Z3930 u76 76)⟩,⟨(R u18 Z1089 18),Z2064,(R Z3123 u128 128),(R Z4035 u96 96)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1332 82),Z2375,Z3579⟩,⟨Z650,Z1507,Z2696,Z3835⟩,⟨Z952,(R u39 Z1867 39),(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4095,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1205,Z2223,Z3341⟩,⟨(R u1 Z420 1),Z1398,(R Z2539 u97 97),Z3680⟩,⟨Z721,(R Z1628 u31 31),Z2761,Z3883⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),Z2990,Z4003⟩⟩,⟨⟨⟨Z173,Z4145,Z173,Z173⟩,Z1259,Z2307,Z3489⟩,⟨Z512,Z1429,(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2805,Z3913⟩,⟨Z1058,(R u39 Z2015 39),(R Z3093 u59 59),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1293 18),(R u112 Z2358 112),Z3542⟩,⟨(R u15 Z621 15),Z1481,Z2665,Z3803⟩,⟨Z924,(R u98 Z1827 98),(R Z2883 u55 55),(R Z3935 u76 76)⟩,⟨(R u82 Z1109 82),(R Z2086 u43 43),(R Z3199 u61 61),Z4043⟩⟩,⟨⟨(R u39 Z316 39),Z1349,(R u112 Z2476 112),Z3595⟩,⟨Z654,Z1513,Z2719,Z3848⟩,⟨Z964,Z1887,Z2948,Z3957⟩,⟨(R u119 Z1159 119),(R u34 Z2134 34),(R u63 Z3269 63),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4072 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1184,(R u98 Z2151 98),Z3319⟩,⟨Z329,(R (R Z1367 u31 31) u59 59),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3615⟩,⟨Z671,Z1532,(R u119 Z2727 119),Z3861⟩,⟨(R u18 Z972 18),Z1905,(R Z2962 u123 123),Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1230 u96 96),(R u112 (R u107 Z2255 107) 112),Z3445⟩,⟨(R u65 Z441 65),Z1404,(R u98 (R u82 Z2577 82) 98),Z3691⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2778,Z3896⟩,⟨Z1027,(R u98 Z1950 98),Z2997,Z4008⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1267,(R (R Z2325 u111 111) u125 125),Z3498⟩,⟨(R u15 Z529 15),Z1447,(R u119 Z2627 119),Z3774⟩,⟨(R u82 Z901 82),(R u107 Z1780 107),(R u127 (R u119 Z2847 119) 127),(R Z3918 u76 76)⟩,⟨Z1074,(R u112 Z2052 112),Z3111,Z4028⟩⟩,⟨⟨⟨Z287,Z4166,Z287,Z287⟩,(R u18 Z1305 18),Z2365,Z3553⟩,⟨(R u15 Z631 15),(R Z1498 u125 125),Z2681,Z3817⟩,⟨Z937,(R u98 Z1839 98),Z2897,Z3941⟩,⟨(R u82 Z1121 82),Z2096,Z3222,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R u98 Z2160 98),Z3325⟩,⟨Z400,Z1381,Z2499,Z3619⟩,⟨(R Z695 u16 16),Z1536,(R u119 Z2738 119),Z3873⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2968,Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,Z2276,Z3460⟩,⟨(R u65 Z449 65),Z1411,Z2594,Z3733⟩,⟨(R u112 Z818 112),(R u34 Z1723 34),Z2788,Z3901⟩,⟨Z1039,(R u39 Z1971 39),Z3013,Z4012⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4154,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1277,Z2329,Z3517⟩,⟨(R (R Z559 u76 76) u79 79),Z1464,Z2647,Z3789⟩,⟨(R u82 Z909 82),Z1799,Z2871,(R Z3924 u76 76)⟩,⟨(R u18 Z1082 18),Z2056,(R (R Z3119 u123 123) u128 128),Z4032⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1323 82),(R u112 Z2370 112),Z3572⟩,⟨Z637,Z1502,Z2691,Z3829⟩,⟨Z948,(R u39 Z1854 39),Z2921,Z3945⟩,⟨Z1132,Z2109,(R (R Z3227 u125 125) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1199,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3335⟩,⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),Z2525,Z3639⟩,⟨Z707,(R Z1552 u96 96),Z2755,Z3880⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2977,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,(R (R Z2299 u47 47) u61 61),Z3465⟩,⟨Z472,Z1415,(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2800,Z3910⟩,⟨Z1048,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3071,Z4016⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4158,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1286,(R Z2351 u48 48),Z3538⟩,⟨(R Z590 u16 16),(R (R Z1473 u31 31) u61 61),Z2655,Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2879,(R Z3932 u76 76)⟩,⟨(R u18 Z1094 18),Z2070,Z3177,Z4036⟩⟩,⟨⟨(R u39 Z310 39),Z1341,Z2380,Z3582⟩,⟨Z651,Z1509,Z2697,Z3837⟩,⟨Z960,(R u39 Z1868 39),(R (R Z2935 u59 59) u61 61),Z3954⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),(R u63 Z3265 63),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4097,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1211,Z2239,Z3395⟩,⟨(R u1 Z421 1),Z1399,(R u34 (R u18 Z2551 18) 34),Z3682⟩,⟨Z722,(R (R Z1629 u16 16) u31 31),Z2762,Z3884⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z2991,Z4004⟩⟩,⟨⟨⟨Z174,Z4146,Z174,Z174⟩,Z1260,Z2309,Z3491⟩,⟨(R u15 Z513 15),(R (R Z1441 u76 76) u96 96),(R u119 Z2621 119),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u119 Z2834 119) 127),Z3914⟩,⟨Z1063,(R u39 Z2017 39),(R Z3094 u59 59),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1296 18),(R u112 Z2359 112),Z3543⟩,⟨(R u15 Z622 15),Z1490,Z2670,Z3806⟩,⟨Z926,(R u98 Z1828 98),(R Z2884 u55 55),(R Z3936 u76 76)⟩,⟨(R u82 Z1113 82),(R Z2088 u43 43),(R Z3200 u61 61),Z4044⟩⟩,⟨⟨(R u15 Z317 15),Z1355,(R u112 Z2479 112),Z3596⟩,⟨Z663,Z1514,(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨Z966,Z1898,Z2958,Z3958⟩,⟨(R u119 Z1168 119),(R u34 Z2135 34),(R u63 Z3271 63),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4073 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1186,(R u98 Z2154 98),Z3321⟩,⟨Z332,Z1369,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3616⟩,⟨Z681,Z1533,Z2732,Z3863⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R u107 Z2257 107),Z3451⟩,⟨(R u65 Z443 65),Z1406,(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2779,Z3898⟩,⟨Z1032,Z1955,Z2998,Z4009⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4151,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1268,(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨(R Z536 u43 43),Z1452,(R u119 Z2632 119),Z3784⟩,⟨(R u82 Z902 82),(R u107 Z1781 107),(R u127 (R u119 Z2850 119) 127),(R Z3920 u76 76)⟩,⟨Z1076,Z2053,Z3112,Z4029⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4167,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1306 18),(R u112 Z2367 112),Z3555⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),Z2682,Z3823⟩,⟨Z938,(R u98 Z1841 98),(R Z2911 u128 128),Z3942⟩,⟨Z1126,(R u107 Z2102 107),(R (R Z3224 u125 125) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4077 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1191,(R u98 Z2163 98),Z3327⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2511,Z3620⟩,⟨Z700,Z1545,(R u119 Z2739 119),Z3874⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2969,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1245,Z2281,Z3462⟩,⟨(R u65 Z450 65),Z1412,Z2597,Z3735⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u34 (R Z1729 u2 2) 34),Z2793,Z3902⟩,⟨Z1043,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3015,Z4013⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4155,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1280,Z2335,Z3521⟩,⟨Z568,(R (R Z1469 u31 31) u61 61),Z2652,Z3791⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2872,(R (R Z3925 u76 76) u96 96)⟩,⟨(R u18 Z1083 18),(R u112 Z2057 112),(R (R Z3120 u123 123) u128 128),Z4033⟩⟩,⟨⟨(R u39 Z307 39),(R u82 Z1325 82),(R u112 Z2371 112),Z3575⟩,⟨Z638,Z1503,Z2693,Z3830⟩,⟨Z949,(R u39 Z1855 39),Z2922,(R Z3946 u96 96)⟩,⟨Z1135,(R Z2115 u97 97),(R Z3228 u125 125),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4091,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1200,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3337⟩,⟨(R u1 Z414 1),Z1394,(R Z2537 u97 97),Z3641⟩,⟨Z713,Z1617,Z2756,Z3881⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z2978,Z3997⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,Z1254,(R (R Z2300 u47 47) u61 61),Z3467⟩,⟨(R Z483 u2 2),Z1420,(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2802,Z3911⟩,⟨Z1051,Z2011,Z3086,Z4017⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4159,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1288,(R u112 Z2356 112),Z3539⟩,⟨Z618,Z1478,Z2656,Z3800⟩,⟨Z917,(R u34 Z1813 34),(R Z2880 u55 55),(R Z3933 u76 76)⟩,⟨(R u82 Z1103 82),Z2074,Z3195,Z4040⟩⟩,⟨⟨(R u15 Z314 15),Z1343,(R u112 Z2472 112),Z3589⟩,⟨Z652,Z1510,Z2700,Z3840⟩,⟨Z961,Z1877,(R (R Z2938 u59 59) u61 61),Z3955⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),(R u63 Z3266 63),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1212,Z2243,Z3412⟩,⟨(R u1 Z423 1),Z1400,(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨Z723,(R (R Z1630 u16 16) u31 31),Z2767,Z3885⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z2992,Z4005⟩⟩,⟨⟨⟨Z186,Z4147,Z186,Z186⟩,Z1262,Z2311,Z3493⟩,⟨(R u15 Z517 15),(R (R Z1443 u76 76) u96 96),Z2623,Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R u127 (R u119 Z2837 119) 127),Z3915⟩,⟨Z1064,(R u39 Z2021 39),(R Z3095 u59 59),Z4024⟩⟩,⟨⟨⟨Z244,Z4163,Z244,Z244⟩,(R u18 Z1297 18),Z2361,Z3545⟩,⟨Z625,(R (R Z1495 u95 95) u125 125),Z2671,Z3808⟩,⟨Z934,(R u98 Z1829 98),(R u119 Z2888 119),(R Z3937 u76 76)⟩,⟨(R u82 Z1115 82),(R u107 Z2091 107),(R Z3201 u61 61),Z4045⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1363 u31 31) u59 59),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3602⟩,⟨Z664,Z1515,(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨Z967,(R (R Z1899 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨(R u119 Z1171 119),(R u34 Z2137 34),(R u63 Z3273 63),(R Z4065 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
