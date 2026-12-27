import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2563651 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (lf 15637749927) (lf 120410282221707) (lf 9150634525732254580904)) (node (node (lf 3154239499) (lf 100065222246416) (lf 3154239499) (lf 3154239499)) (lf 91880723694654925561987088) (lf 102158438002440724053245970) (lf 132507057856689)) (node (node (lf 963853893275631750) (lf 1876003) (lf 963853893275631750) (lf 963853893275631750)) (lf 101167352037526) (lf 119311441764505) (lf 68726792364093)) (node (node (lf 794653) (lf 16643981376) (lf 794653) (lf 794653)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3522863))) (node (node (node (lf 13355786375) (lf 3359083) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 15906480331) (lf 15772442827)) (node (node (lf 114910844559497) (lf 10939990040) (lf 114910844559497) (lf 114910844559497)) (lf 63225878437907) (lf 5973385299) (lf 134156727894194)) (node (node (lf 1269787) (lf 11677491246) (lf 1269787) (lf 1269787)) (lf 94300641436780481642561560) (lf 9150562459341049888920) (lf 8658067569)) (node (node (lf 811043) (lf 128657222615126) (lf 811043) (lf 811043)) (lf 11953940565911115726914) (lf 1859683) (lf 3522875))) (node (node (node (lf 900812294115631238) (lf 3506545) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 1712209) (lf 132507057873069)) (node (node (lf 12013723795) (lf 138548666662936) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 9003002018649834406036) (lf 136905641320661)) (node (node (lf 120409073885339) (lf 119858981978166) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272303001642) (lf 120410617757850) (lf 3326211)) (node (node (lf 1368103) (lf 128657893703776) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 1941733) (lf 3342663))) (node (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 132506252353737) (lf 1892527)) (node (node (lf 47832447000599) (lf 133051376877596) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 118761685827734) (lf 13872528070710125199448)) (node (node (lf 121508719730837) (lf 126456320278586) (lf 121508719730837) (lf 121508719730837)) (lf 35738222026781) (lf 123709890977997) (lf 3309861)) (node (node (lf 100617059360903) (lf 16913309820) (lf 100617059360903) (lf 100617059360903)) (lf 13490512009) (lf 62129454243881) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 119860459298954) (lf 59930565173291)) (node (node (lf 385039) (lf 117657408552976) (lf 385039) (lf 385039)) (lf 132503030849681) (lf 118211795902611) (lf 64329148555315)) (node (node (lf 84122774184073) (lf 15704342563) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813337) (lf 136903762043081) (lf 14020102025498287898684)) (node (node (lf 532497) (lf 15033172035) (lf 532497) (lf 532497)) (lf 1135011022429913260) (lf 1843297) (lf 3277107))) (node (node (node (lf 11208417415) (lf 3506539) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 14027432077) (lf 68727060930667)) (node (node (lf 936845489248256136) (lf 10201071640) (lf 936845489248256136) (lf 936845489248256136)) (lf 100617462112403) (lf 7852466261) (lf 2007157)) (node (node (lf 3959644179) (lf 11677769774) (lf 3959644179) (lf 3959644179)) (lf 136901614297257) (lf 1558296054712647754) (lf 8658034785)) (node (node (lf 1859747) (lf 123159932829786) (lf 1859747) (lf 1859747)) (lf 1745101) (lf 106994141370980030466244642) (lf 3350935))) (node (node (node (lf 5033287691) (lf 3473779) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 7583965257) (lf 139104396091597)) (node (node (lf 14161436819) (lf 100066027552796) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 48934106488855) (lf 134706483601589)) (node (node (lf 981886983818403986) (lf 128655075131446) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399648939) (lf 68725987057755) (lf 3514795)) (node (node (lf 30239724199943) (lf 138553498501216) (lf 30239724199943) (lf 30239724199943)) (lf 117661167575174) (lf 1612345848116297798) (lf 3359055))) (node (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 1080987069898653896) (lf 62129722695729)) (node (node (lf 3691175943) (lf 11678277678) (lf 3691175943) (lf 3691175943)) (lf 1396146674501828646) (lf 66526426882133) (lf 136905641238745)) (node (node (lf 990895282651873428) (lf 136351925076026) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723570860061) (lf 121510733455517) (lf 3227943)) (node (node (lf 8486285992611741450374) (lf 136354877866086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15638143177) (lf 66528037642281) (lf 3539287)))) (node (node (node (node (lf 89070240874630) (lf 3408231) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 5436448843) (lf 1630362445917470762)) (node (node (lf 95667176464518) (lf 15369109520) (lf 95667176464518) (lf 95667176464518)) (lf 1466419) (lf 120410953375891) (lf 1666395641519816754)) (node (node (lf 119307280507017) (lf 16241680498) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023607) (lf 123709622493337) (lf 139104597410012)) (node (node (lf 4362313745) (lf 16107044931) (lf 4362313745) (lf 4362313745)) (lf 4362575921) (lf 12987084341976316444752) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3309933) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 8707854109071898132620) (lf 68726792478765)) (node (node (lf 3422773267) (lf 123155503644696) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 16443416787) (lf 68727329415253)) (node (node (lf 6107389979) (lf 131953073193006) (lf 6107389979) (lf 6107389979)) (lf 833265998702641304) (lf 121510733439179) (lf 8657838145)) (node (node (lf 1482915) (lf 128657491050586) (lf 1482915) (lf 1482915)) (lf 1630279) (lf 1089999767986790562) (lf 3522881))) (node (node (node (lf 10403029131) (lf 3342709) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 62127843418129) (lf 9298240007368016167116)) (node (node (lf 99516339658901) (lf 117658213859356) (lf 99516339658901) (lf 99516339658901)) (lf 12148170901) (lf 1540279456911376406) (lf 9150688575524852891828)) (node (node (lf 4093878299) (lf 138550679928886) (lf 4093878299) (lf 4093878299)) (lf 103366643826858) (lf 68725718605853) (lf 3490079)) (node (node (lf 88858040197222780681601030) (lf 15705350250) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5973286983) (lf 128108608643271) (lf 3490127))) (node (node (node (lf 918828891648401546) (lf 3473791) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688745) (lf 63227757764691) (lf 13577380161132188794928)) (node (node (lf 100615582834835) (lf 524323) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 66526426882121) (lf 136905574121656)) (node (node (lf 221207) (lf 14630469696) (lf 221207) (lf 221207)) (lf 68723570810909) (lf 139103322218709) (lf 3244331)) (node (node (lf 3825541159) (lf 136355146301546) (lf 3825541159) (lf 3825541159)) (lf 6107537483) (lf 136905372803303) (lf 3473755)))) (node (node (node (node (lf 4764852231) (lf 3539303) (lf 4764852231) (lf 4764852231)) (lf 32438747488267) (lf 7315529805) (lf 15906726091)) (node (node (lf 5435957263) (lf 133050571571216) (lf 5435957263) (lf 5435957263)) (lf 63225475784723) (lf 981902380739747986) (lf 134706483716275)) (node (node (lf 972861642219094152) (lf 16912769148) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524816023593) (lf 136904298930329) (lf 1139544861982818492)) (node (node (lf 10625756967207180632080) (lf 123159664394326) (lf 10625756967207180632080) (lf 10625756967207180632080)) (lf 614467) (lf 15101296856) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 3408241) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 183623811153990) (lf 110016824868412175078228012)) (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 14564368533) (lf 112434528969722038816768052)) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 120960977617098) (lf 3227907)) (node (node (lf 1482925) (lf 138553095848026) (lf 1482925) (lf 1482925)) (lf 6912925767) (lf 893029) (lf 3227973))) (node (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 101553901350691461164236816) (lf 1974503)) (node (node (lf 1237015) (lf 15369207836) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 118211661586583) (lf 66528306077785)) (node (node (lf 103914386186389) (lf 119859250413626) (lf 103914386186389) (lf 103914386186389)) (lf 102816283967642) (lf 105180088500219139439820828) (lf 3178789)) (node (node (lf 96218610196615) (lf 16242221170) (lf 96218610196615) (lf 96218610196615)) (lf 7047159881) (lf 1044962122311188646) (lf 3162451))) (node (node (node (lf 139279) (lf 85771570872336) (lf 139279) (lf 139279)) (lf 62126769446957) (lf 50033618214931) (lf 16175177905)) (node (node (lf 118209782161559) (lf 14630469667) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 66526963769417) (lf 1121530463204868280)) (node (node (lf 157231907782670) (lf 15435874368) (lf 157231907782670) (lf 157231907782670)) (lf 103916399665309) (lf 139103322218653) (lf 3408175)) (node (node (lf 7046897705) (lf 138554572243056) (lf 7046897705) (lf 7046897705)) (lf 7181262859) (lf 136905372803273) (lf 3277149))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3514795) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 129206375243915) (lf 9150666052578913616040)) (node (node (lf 3154239495) (lf 102264245534736) (lf 3154239495) (lf 3154239495)) (lf 91882494649641645356941328) (lf 102158438020455122562727954) (lf 1085497268139327664)) (node (node (lf 963870385950048390) (lf 1876131) (lf 963870385950048390) (lf 963870385950048390)) (lf 100617260679318) (lf 123709622509769) (lf 14020102025498824900700)) (node (node (lf 204817) (lf 16912449600) (lf 204817) (lf 204817)) (lf 139100905971869) (lf 9298167940976811344028) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3391851) (lf 10134610055) (lf 10134610055)) (lf 90068884478223274941366282) (lf 13758980237) (lf 15772442795)) (node (node (lf 792713258540826760) (lf 95667712540696) (lf 792713258540826760) (lf 792713258540826760)) (lf 92487031301390908245950482) (lf 6241820755) (lf 134156727763122)) (node (node (lf 3959660571) (lf 117659421818926) (lf 3959660571) (lf 3959660571)) (lf 101717107974297) (lf 1794139) (lf 8658067553)) (node (node (lf 1368227) (lf 131955757547606) (lf 1368227) (lf 1368227)) (lf 1679561) (lf 63229100089443) (lf 3277117))) (node (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 6510223437) (lf 139104127639757)) (node (node (lf 14161207443) (lf 10469269532) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 1761367) (lf 136905641320629)) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272303001626) (lf 1810525) (lf 3350935)) (node (node (lf 30239724216359) (lf 131956428636256) (lf 30239724216359) (lf 30239724216359)) (lf 118210990497927) (lf 2007269) (lf 3244363))) (node (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360112928808026126) (lf 123709085524113) (lf 131957100691630)) (node (node (lf 3691175955) (lf 136349911810076) (lf 3691175955) (lf 3691175955)) (lf 31339772796967) (lf 118211594469526) (lf 13872528070710125199416)) (node (node (lf 121508719730829) (lf 128655343566906) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311931) (lf 139103322218715) (lf 3326245)) (node (node (lf 127005875364007) (lf 128658296356966) (lf 127005875364007) (lf 127005875364007)) (lf 14564335817) (lf 66527500755017) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 128656552321162) (lf 59930564976683)) (node (node (lf 96216999387275) (lf 119856431841296) (lf 96216999387275) (lf 96216999387275)) (lf 132503030833297) (lf 133605361361107) (lf 64329148424243)) (node (node (lf 101715094462613) (lf 15704809578) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136309) (lf 119311441666201) (lf 139104664527069)) (node (node (lf 794641) (lf 1876035) (lf 794641) (lf 794641)) (lf 1135011022027194524) (lf 6510321753) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3539307) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 15906611405) (lf 62129722712141)) (node (node (lf 936845489248239752) (lf 10201096216) (lf 936845489248239752) (lf 936845489248239752)) (lf 133602945179827) (lf 7852499029) (lf 68727597867123)) (node (node (lf 6107127827) (lf 15369355310) (lf 6107127827) (lf 6107127827)) (lf 136901614297241) (lf 1558296054712647706) (lf 8658034753)) (node (node (lf 10773348927599370633250) (lf 14630559834) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1876173) (lf 133606435250403) (lf 3375425))) (node (node (node (lf 2885902347) (lf 3539315) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 7584096337) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 47834326425623) (lf 139104933028053)) (node (node (lf 981886983818403978) (lf 131953610063926) (lf 981886983818403978) (lf 981886983818403978)) (lf 103916399648923) (lf 53332555816989) (lf 3547567)) (node (node (lf 56628540203047) (lf 15435874405) (lf 56628540203047) (lf 56628540203047)) (lf 126457260597382) (lf 1612345848116297766) (lf 3408207))) (node (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (lf 35737416622125) (lf 1080978823225868432) (lf 62129454063665)) (node (node (lf 5838659591) (lf 12215148598) (lf 5838659591) (lf 5838659591)) (lf 1396146674501828630) (lf 53332287348809) (lf 136905641238713)) (node (node (lf 990895282651873420) (lf 138550948364346) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723839311925) (lf 139103053766861) (lf 3309863)) (node (node (lf 8486322021408760414342) (lf 138553901154406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14564270217) (lf 108807456308923179341512744) (lf 3359067)))) (node (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 6241755211) (lf 1630362445917274154)) (node (node (lf 95667109314694) (lf 126453501706256) (lf 95667109314694) (lf 95667109314694)) (lf 32439284441139) (lf 133605092909203) (lf 1666395641519685682)) (node (node (lf 119307280490633) (lf 16643981347) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136297) (lf 136903762026649) (lf 139104597409980)) (node (node (lf 6510092317) (lf 16643981379) (lf 6510092317) (lf 6510092317)) (lf 4362543153) (lf 123709890961617) (lf 3506487))) (node (node (node (lf 110510650499207) (lf 3342701) (lf 110510650499207) (lf 110510650499207)) (lf 6862972516324592599178) (lf 5436432455) (lf 68727060930637)) (node (node (lf 5570256915) (lf 10201374744) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 14295916693) (lf 68727329415221)) (node (node (lf 50031738707987) (lf 133052584837166) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424628740264) (lf 121510733439131) (lf 3162371)) (node (node (lf 1417385) (lf 131956025983066) (lf 1417385) (lf 1417385)) (lf 5839069255) (lf 1876069) (lf 3547567))) (node (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 62128917192777) (lf 9298240007368016167084)) (node (node (lf 117108525703317) (lf 119857237147676) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 1540278906820018198) (lf 9298262528114529304756)) (node (node (lf 6241361947) (lf 12482773050) (lf 6241361947) (lf 6241361947)) (lf 103366643826842) (lf 68725987057749) (lf 3522847)) (node (node (lf 88859811084653856798556166) (lf 16107044965) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7047028807) (lf 15638257863) (lf 3539279))) (node (node (node (lf 918828892453707914) (lf 3506559) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622097) (lf 63228026200147) (lf 13577380161131920359472)) (node (node (lf 118207768879251) (lf 1335360) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 66526426882073) (lf 136905573990584)) (node (node (lf 221199) (lf 15033172032) (lf 221199) (lf 221199)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 3309867)) (node (node (lf 7046766631) (lf 138554169589866) (lf 7046766631) (lf 7046766631)) (lf 7181279307) (lf 136904835915977) (lf 3490139)))) (node (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (lf 58827831894059) (lf 7315628109) (lf 15906726059)) (node (node (lf 5436219409) (lf 136349106503696) (lf 5436219409) (lf 5436219409)) (lf 32439284424723) (lf 1089988771796639890) (lf 134706483585203)) (node (node (lf 972878684850667668) (lf 100067235512366) (lf 972878684850667668) (lf 972878684850667668)) (lf 66524816023577) (lf 136903761928345) (lf 1139544861982818492)) (node (node (lf 319523) (lf 14362124374) (lf 319523) (lf 319523)) (lf 680003) (lf 15101296848) (lf 3391803))) (node (node (node (lf 110511187435657) (lf 3441009) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 183623811153934) (lf 110016824881924623227781164)) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 16443482325) (lf 112434676543674628493180980)) (node (node (lf 120407060603027) (lf 12214337590) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 990912328639266970) (lf 3260675)) (node (node (lf 1876141) (lf 15033213024) (lf 1876141) (lf 1876141)) (lf 5839052807) (lf 958565) (lf 3260741))) (node (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (lf 25841409253391) (lf 132506252353741) (lf 1974447)) (node (node (lf 3691192343) (lf 126454307012636) (lf 3691192343) (lf 3691192343)) (lf 12685058197) (lf 118761685926086) (lf 66528306077753)) (node (node (lf 121506572230797) (lf 123157785346106) (lf 121506572230797) (lf 121506572230797)) (lf 1548349) (lf 105181121517887267174711324) (lf 3195173)) (node (node (lf 100616656707719) (lf 16643981413) (lf 100616656707719) (lf 100616656707719)) (lf 14027399367) (lf 1908841) (lf 3293523))) (node (node (node (lf 3154255887) (lf 9663963152) (lf 3154255887) (lf 3154255887)) (lf 62125695672337) (lf 63227757748243) (lf 16175145169)) (node (node (lf 118209782145171) (lf 14631067738) (lf 118209782145171) (lf 118209782145171)) (lf 101167352135846) (lf 66526963769369) (lf 2072701)) (node (node (lf 237593) (lf 15704342592) (lf 237593) (lf 237593)) (lf 139100906021045) (lf 139103053717661) (lf 3440943)) (node (node (lf 11879653543) (lf 136355683172466) (lf 11879653543) (lf 11879653543)) (lf 58829979607051) (lf 136905372803241) (lf 3342685))))) (node (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 129207314768011) (lf 1925227)) (node (node (lf 122887) (lf 9664200720) (lf 122887) (lf 122887)) (lf 97318524526737) (lf 120410953392339) (lf 1990771)) (node (node (lf 1253401) (lf 15435874339) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 136904298930391) (lf 14020102025498824900668)) (node (node (lf 532505) (lf 14362001475) (lf 532505) (lf 532505)) (lf 139100905906333) (lf 9298167940976811278492) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3441003) (lf 11208351879) (lf 11208351879)) (lf 90068884532266470469812234) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 936828446616682632) (lf 100065759117336) (lf 936828446616682632) (lf 936828446616682632)) (lf 92487031319405306755432466) (lf 7852433491) (lf 1099011914909499570)) (node (node (lf 6107144219) (lf 119858445107246) (lf 6107144219) (lf 6107144219)) (lf 136901614297269) (lf 51133398278219) (lf 8658067521)) (node (node (lf 1400995) (lf 136353804124246) (lf 1400995) (lf 1400995)) (lf 1745097) (lf 106993846205060452603936802) (lf 3309885))) (node (node (node (lf 1812062219) (lf 3391859) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 7583965261) (lf 139104127639725)) (node (node (lf 12013756563) (lf 10940022812) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 48934106587207) (lf 139104664576213)) (node (node (lf 120409073868939) (lf 15369420854) (lf 120409073868939) (lf 120409073868939)) (lf 1414163272302936090) (lf 53332555817045) (lf 3449251)) (node (node (lf 56628003282983) (lf 133055940280416) (lf 56628003282983) (lf 56628003282983)) (lf 127007083520135) (lf 1892455) (lf 3293515))) (node (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (lf 11745452199) (lf 132505178546321) (lf 1974385)) (node (node (lf 5838659603) (lf 138548935098396) (lf 5838659603) (lf 5838659603)) (lf 31339772796951) (lf 1777753) (lf 13872528070710125068344)) (node (node (lf 846763051944411276) (lf 131953878499386) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570860085) (lf 123709890977949) (lf 3162407)) (node (node (lf 127005875298439) (lf 131956831289446) (lf 127005875298439) (lf 127005875298439)) (lf 15638077641) (lf 66527500754985) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 128657491845258) (lf 58830516477995)) (node (node (lf 96216999387271) (lf 123154966773776) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 120410819158163) (lf 63228563054643)) (node (node (lf 119307280507029) (lf 16107044899) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 136903762043033) (lf 139104664395965)) (node (node (lf 794689) (lf 15435874371) (lf 794689) (lf 794689)) (lf 35738222010417) (lf 6510321745) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 14832738445) (lf 62129722712109)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 14564368595) (lf 66528306159701)) (node (node (lf 3959644171) (lf 126455514972206) (lf 3959644171) (lf 3959644171)) (lf 136901614280857) (lf 1558296054712582170) (lf 8657969249)) (node (node (lf 1384611) (lf 15369715802) (lf 1384611) (lf 1384611)) (lf 1876181) (lf 1053968771944571042) (lf 3408193))) (node (node (node (lf 5033385995) (lf 3277173) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 7583965201) (lf 132507057627309)) (node (node (lf 86321931657363) (lf 10469507100) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 1540279456911474758) (lf 139104933028021)) (node (node (lf 981886983751221386) (lf 133053121708086) (lf 981886983751221386) (lf 981886983751221386)) (lf 103916399583387) (lf 68725718605909) (lf 3383707)) (node (node (lf 56628003266567) (lf 15436914790) (lf 56628003266567) (lf 56628003266567)) (lf 1646665) (lf 1612345848116068390) (lf 3440975))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 1728595) (lf 13577380161132188991568)) (node (node (lf 5838921751) (lf 12482723875) (lf 5838921751) (lf 5838921751)) (lf 1396146674501730326) (lf 66526963769431) (lf 136905641107641)) (node (node (lf 8117414155484147122316) (lf 548928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311917) (lf 121510733389981) (lf 3326247)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 8560262142083443769480) (lf 108807751456828358694338600) (lf 3391835)))) (node (node (node (node (lf 1543626759) (lf 3457383) (lf 1543626759) (lf 1543626759)) (lf 58827026571307) (lf 7315497035) (lf 1630361895557480490)) (node (node (lf 1187857) (lf 128652524994576) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 133605361344659) (lf 1666395090623021106)) (node (node (lf 119309428007049) (lf 16644333688) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136281) (lf 136904298930377) (lf 139104597278908)) (node (node (lf 4362280977) (lf 16912449603) (lf 4362280977) (lf 4362280977)) (lf 11806492703664571351088) (lf 123709823844560) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (lf 8633859947400709554314) (lf 5436432399) (lf 68727060930605)) (node (node (lf 5570453523) (lf 15369175064) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 14832836821) (lf 68727597867093)) (node (node (lf 50031738707979) (lf 136351119769646) (lf 50031738707979) (lf 50031738707979)) (lf 1116994424494424216) (lf 121510733373595) (lf 3187075)) (node (node (lf 1482921) (lf 133055537627226) (lf 1482921) (lf 1482921)) (lf 6912811079) (lf 827491) (lf 3178821))) (node (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 62127843385361) (lf 8855504637150434525356)) (node (node (lf 954862087250813074) (lf 123155772080156) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 119311441748119) (lf 9298276040562678857908)) (node (node (lf 51131384569883) (lf 12482797626) (lf 51131384569883) (lf 51131384569883)) (lf 103366643761306) (lf 68725987057741) (lf 3178785)) (node (node (lf 88859811120682653817520134) (lf 16108003440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5973352521) (lf 128108608413863) (lf 3211601))) (node (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 63227623530515) (lf 16175177961)) (node (node (lf 100615582834823) (lf 1335363) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 66526963769429) (lf 1121530463204868280)) (node (node (lf 188431) (lf 827456) (lf 188431) (lf 188431)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3326251)) (node (node (lf 3825606697) (lf 133057014022256) (lf 3825606697) (lf 3825606697)) (lf 7181393995) (lf 136904835915945) (lf 3178845)))) (node (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (lf 58827026554891) (lf 14027432139) (lf 130307900334283)) (node (node (lf 114908697043081) (lf 138548129792016) (lf 114908697043081) (lf 114908697043081)) (lf 63225878470707) (lf 1089990970819895442) (lf 133605898215603)) (node (node (lf 972878684850667656) (lf 102266258800686) (lf 972878684850667656) (lf 972878684850667656)) (lf 66524279021593) (lf 9150593986187843240136) (lf 3129472)) (node (node (lf 352291) (lf 15369683030) (lf 352291) (lf 352291)) (lf 811075) (lf 15101264080) (lf 3473723))) (node (node (node (lf 110512261177481) (lf 3457393) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 183623811121166) (lf 139104396091627)) (node (node (lf 14161191059) (lf 133051108442136) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 14832803989) (lf 112434676557187076642734132)) (node (node (lf 102814874558603) (lf 12214362166) (lf 102814874558603) (lf 102814874558603)) (lf 33539064422427) (lf 120960977617050) (lf 3285391)) (node (node (lf 1876149) (lf 15369764960) (lf 1876149) (lf 1876149)) (lf 6912794631) (lf 1876195) (lf 3293509))) (node (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 123709085556881) (lf 1925351)) (node (node (lf 5838675991) (lf 128653330300956) (lf 5838675991) (lf 5838675991)) (lf 16443220149) (lf 972895731106496662) (lf 66528305946681)) (node (node (lf 121508719730843) (lf 12483076154) (lf 121508719730843) (lf 121508719730843)) (lf 35738222026805) (lf 105181121531399715324264476) (lf 3227941)) (node (node (lf 127005875314855) (lf 16644874360) (lf 127005875314855) (lf 127005875314855)) (lf 14564270279) (lf 66528037642343) (lf 3342675))) (node (node (node (lf 3154239499) (lf 10939924496) (lf 3154239499) (lf 3154239499)) (lf 62126769446953) (lf 63228026183699) (lf 16175145137)) (node (node (lf 118209782145159) (lf 15033172003) (lf 118209782145159) (lf 118209782145159)) (lf 101167352135830) (lf 123709622509781) (lf 68727329366109)) (node (node (lf 237585) (lf 16107044928) (lf 237585) (lf 237585)) (lf 103916399599773) (lf 139103053652125) (lf 3457327)) (node (node (lf 12416524455) (lf 138554706460786) (lf 12416524455) (lf 12416524455)) (lf 99740291233316286277107722) (lf 136904835670185) (lf 3318163))))) (node (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 128657491853515) (lf 59930565173323)) (node (node (lf 3154239495) (lf 9664225296) (lf 3154239495) (lf 3154239495)) (lf 97318524493969) (lf 133605092925651) (lf 64329148555347)) (node (node (lf 3825410071) (lf 15436374118) (lf 3825410071) (lf 3825410071)) (lf 35737953558581) (lf 123709622509721) (lf 14020102025498824769596)) (node (node (lf 794649) (lf 14630469699) (lf 794649) (lf 794649)) (lf 851282596235411612) (lf 9298154428528259072156) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3457387) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 15906513101) (lf 1941613)) (node (node (lf 936845489248256140) (lf 102264782405656) (lf 936845489248256140) (lf 936845489248256140)) (lf 102816619602099) (lf 6241853525) (lf 133605831098546)) (node (node (lf 50031738724379) (lf 123156980039726) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 50033349713947) (lf 8658034801)) (node (node (lf 1466531) (lf 138552827412566) (lf 1466531) (lf 1466531)) (lf 1876169) (lf 106994141352965631956762658) (lf 3326269))) (node (node (node (lf 2885804043) (lf 3424627) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 6510223433) (lf 130307900154029)) (node (node (lf 14161240211) (lf 95667980976156) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 48934106587159) (lf 139104664576181)) (node (node (lf 981870491076804746) (lf 126456051843126) (lf 981870491076804746) (lf 981870491076804746)) (lf 1414162721943142426) (lf 53332555817037) (lf 3482023)) (node (node (lf 56628540153895) (lf 136354475212896) (lf 56628540153895) (lf 56628540153895)) (lf 127008023044231) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (lf 792729753094504590) (lf 132506252353681) (lf 62129722695761)) (node (node (lf 47832446984211) (lf 11677319203) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 53332287348821) (lf 13872528070709319761976)) (node (node (lf 990878240020267148) (lf 133053390143546) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570860077) (lf 139103053766869) (lf 3211559)) (node (node (lf 6715398561535624495238) (lf 133056342933606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14027399305) (lf 66528037642313) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 1679437) (lf 1630362445917470794)) (node (node (lf 95667176464522) (lf 9664503824) (lf 95667176464522) (lf 95667176464522)) (lf 1080961229026328744) (lf 133605361377491) (lf 1666395641519816786)) (node (node (lf 101715094462601) (lf 16107462768) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 136904298930389) (lf 139104127525053)) (node (node (lf 4362313753) (lf 15704342595) (lf 4362313753) (lf 4362313753)) (lf 4362575929) (lf 6510288977) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167055019) (lf 15906480269) (lf 68726792478797)) (node (node (lf 3422740499) (lf 119856968712216) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 14832804051) (lf 66528306159669)) (node (node (lf 6107127819) (lf 128654538260526) (lf 6107127819) (lf 6107127819)) (lf 136901614182553) (lf 1558295504352788506) (lf 8657969217)) (node (node (lf 1417379) (lf 126458467762266) (lf 1417379) (lf 1417379)) (lf 125358554317000) (lf 1089997568963535010) (lf 3473729))) (node (node (node (lf 5033517067) (lf 3309941) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 62128917192781) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (lf 12685058227) (lf 1540279456911474710) (lf 9298276040563618513076)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 68725718605901) (lf 3244315)) (node (node (lf 56628540137479) (lf 15704342629) (lf 56628540137479) (lf 56628540137479)) (lf 5436416071) (lf 1612345298024710182) (lf 3457359))) (node (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 50033618231379) (lf 13577380161132188991536)) (node (node (lf 47832446984199) (lf 12483584058) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 53332287348761) (lf 136905574121688)) (node (node (lf 990895282651824268) (lf 14362001472) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723839311901) (lf 139103053766813) (lf 3162411)) (node (node (lf 3288670247) (lf 133056611369066) (lf 3288670247) (lf 3288670247)) (lf 1663051) (lf 108807751488355205353373736) (lf 3440987)))) (node (node (node (node (lf 2617368583) (lf 3506535) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 6241787981) (lf 15906726115)) (node (node (lf 3288473615) (lf 131951059927056) (lf 3288473615) (lf 3288473615)) (lf 63225878454323) (lf 1089990970954121427) (lf 134706483716307)) (node (node (lf 828746454143238280) (lf 16912449571) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524816023605) (lf 123709622395033) (lf 139104060407996)) (node (node (lf 6510092313) (lf 119861129461846) (lf 6510092313) (lf 6510092313)) (lf 581699) (lf 123709823844560) (lf 3211577))) (node (node (node (lf 110511187370119) (lf 3375473) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 5033746447) (lf 110016382146554406048989228)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 16443449557) (lf 68727597867061)) (node (node (lf 85232590957988797898440714) (lf 138550143057966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1531963) (lf 120410684874907) (lf 3195139)) (node (node (lf 1876137) (lf 136354072559706) (lf 1876137) (lf 1876137)) (lf 56630687899719) (lf 860261) (lf 3195205))) (node (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 62128917192721) (lf 1974507)) (node (node (lf 954862087519248530) (lf 10469810204) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 119311441649815) (lf 2039929)) (node (node (lf 86322065875085) (lf 117660227125306) (lf 86322065875085) (lf 86322065875085)) (lf 846779546229620890) (lf 68725718556701) (lf 3277089)) (node (node (lf 100617059377319) (lf 16241279077) (lf 100617059377319) (lf 100617059377319)) (lf 7047094345) (lf 15504007335) (lf 3342673))) (node (node (node (lf 3154255887) (lf 83572547584016) (lf 3154255887) (lf 3154255887)) (lf 62125695688721) (lf 63228026216531) (lf 16175177937)) (node (node (lf 118207768879239) (lf 14362632278) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 66526426865689) (lf 136904768684216)) (node (node (lf 1812127759) (lf 1876032) (lf 1812127759) (lf 1812127759)) (lf 95509714830349899516968988) (lf 123709890863261) (lf 3359023)) (node (node (lf 7046832169) (lf 136355548954736) (lf 7046832169) (lf 7046832169)) (lf 6107521035) (lf 128108608430249) (lf 3244381)))) (node (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 14832738507) (lf 130307900334251)) (node (node (lf 114910844559501) (lf 85772107743256) (lf 114910844559501) (lf 114910844559501)) (lf 63225610002451) (lf 1744981) (lf 134156727894226)) (node (node (lf 972878684850651272) (lf 11677466670) (lf 972878684850651272) (lf 972878684850651272)) (lf 94298575369917379513745432) (lf 8265118743802991411352) (lf 8658067577)) (node (node (lf 417827) (lf 126458199326806) (lf 417827) (lf 417827)) (lf 630857) (lf 123709823844560) (lf 3506491))) (node (node (node (lf 900803498022609030) (lf 3482023) (lf 900803498022609030) (lf 900803498022609030)) (lf 4094042157) (lf 183623408467982) (lf 132507057873101)) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 16443416725) (lf 139104933028083)) (node (node (lf 120407060603019) (lf 117659958689846) (lf 120407060603019) (lf 120407060603019)) (lf 32439015923739) (lf 120960977551514) (lf 3293443)) (node (node (lf 1026919682631073954) (lf 126458870415456) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 98531217821732469624815622) (lf 1908965) (lf 3342661))) (node (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 132505178579089) (lf 1925295)) (node (node (lf 47830433718279) (lf 131951865233436) (lf 47830433718279) (lf 47830433718279)) (lf 16443154581) (lf 118761685926038) (lf 66527500640313)) (node (node (lf 121506572181645) (lf 15369453626) (lf 121506572181645) (lf 121506572181645)) (lf 35738222026797) (lf 123709890978005) (lf 3260709)) (node (node (lf 127004935774343) (lf 16912449637) (lf 127004935774343) (lf 127004935774343)) (lf 15638012103) (lf 62129454243913) (lf 3359063))) (node (node (node (lf 122891) (lf 95667175669776) (lf 122891) (lf 122891)) (lf 62126769446929) (lf 102157552558725185994768402) (lf 132507057856721)) (node (node (lf 819738705199775878) (lf 15033720928) (lf 819738705199775878) (lf 819738705199775878)) (lf 828762948696850582) (lf 136903762043093) (lf 68727329366077)) (node (node (lf 532509) (lf 16241279040) (lf 532509) (lf 532509)) (lf 139100906021037) (lf 9298167940976811344076) (lf 3506479)) (node (node (lf 11342766217) (lf 138555109113976) (lf 11342766217) (lf 11342766217)) (lf 129207314784459) (lf 8855486620552901755048) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a500c48f09b5 0x2212501c27704fe 0x2816501887f04ea 0x1722503c44b0871) (w 0x172a504c397073a 0xeba505c19b0342 0x28143394a0d87c6 0x1de03b825e941f)) (q (w 0x1dea508c86b101d 0x17744e34a1390b6 0x2fc1a94a15937e 0x1ec63a587b0942f) (w 0x216250cc12106a5 0x4c44ad485990b6 0x287628583ae9437 0x1b823bbc86b0eed))) (q (q (w 0x4c44b04a1f8bba 0x21cc38e4a21935e 0x1d44512c7491447 0x1d34434871c944f) (w 0x2152515c8551453 0xc6c3724a2d90d6 0x1ffc4358868945f 0x284442a4a318e3a)) (q (w 0x1e6643587989467 0x6ac3de87fd0ec1 0x28ac3724a358742 0x28e63a38814946f) (w 0x7f417e4a3b8b9e 0x28fe5158a1e947b 0xbf23c5ca2d0f15 0x123c29c4a41860a)))) (q (q (q (w 0x291620e8a0c9487 0x21a4523c86b106d 0x1774524c71d0ce6 0x293621883ae9497) (w 0x293e07882b705f9 0x20ba3a9c74b0ea5 0xe8431c87b910a6 0x29460e5825c8c73)) (q (w 0x20da529c2b505f9 0xad41a84a558eee 0x1c743a5887494af 0x296e51586e094b3) (w 0x1d1452ec86f0e39 0x3dc2704a5f9026 0x283e2ee8a0e94c3 0x2232531c21b04bd))) (q (q (w 0x42532c18d0312 0x1e1a533c1a70572 0xa8c3ac878790be 0xc4417442a38356) (w 0x29ae1b1839494d3 0x1c12536c2d90da9 0x29be38f86b706ca 0x29c613885e90cdd)) (q (w 0x29ce1ed83e309c1 0x203e3368a47101d 0xaea50cc35b1431 0x9243894a75859a) (w 0x1dec1304a77848e 0x25cc2b1898294f3 0x12b45224a7b92e2 0x14fc29e85990b36))))) (q (q (q (q (w 0x1fdc42987b894fb 0x1bda53fc5590742 0x146437b4a818a1a 0x2a1635f86a29507) (w 0x2a1e4c1838112a5 0x45a544c38106a5 0x200c4004a8b864e 0x2a3e41f87ce951b)) (q (w 0x22a2548c4610b39 0x1f42549c8b10e62 0x1dfe3bf87d19006 0x1eb23a2c7450f1d) (w 0x423d6c86510ce 0x1faa54ac13b027e 0x1d243cf4a9790d6 0x2a66433879a8f3f))) (q (q (w 0x27223cfc79f0fe5 0x256a54dc95b0702 0x272254ec9530e62 0x1cc44b84a9f8e4a) (w 0x2a544ac4aa19352 0x23ec0084aa391de 0x50409c813d11f7 0x2a5c4314aa39546)) (q (w 0x2a9e48c8010954b 0x42479c8f30021 0x23bc00848ff91fe 0x2aa63a187be91df) (w 0xeba52cca590f29 0x2872555c5750ae2 0x1d1c3be4a1d8a02 0x1ebe3d78261155b)))) (q (q (q (w 0x17042e183870e25 0x522557c1bb037a 0x420a4c14b0016 0xbb20a5c3af1206) (w 0xa441a1478b8f16 0x17042e187109207 0x166c29c8a451563 0x216c3f14ab38ac6)) (q (w 0x2ade43587de956b 0x1d2c4214ab990aa 0x23ac00848438ce6 0x1df441f887091d7) (w 0x2aee130877d8e3a 0x98455ec74b0f01 0x2ad43e64abf8fd2 0x2b0e0f183029583))) (q (q (w 0x253a562c56b075d 0x2b1e4a1893f09da 0x1d42564c86710c9 0xc444e347498e92) (w 0x1d6a3a8c94312e6 0x2b2e0d5879710c2 0x1e22566c32b05f9 0x1cf63af82a50e7a)) (q (w 0x1e264ce88f7037d 0x1c4a47bc7b50741 0x6fa567c5c10b86 0x1d8a48cc9e11232) (w 0x1bca3a1c1ab0e86 0x170c35047638d7e 0xd42569c5bd15a3 0x2b5e1a98ad580ba)))))) (q (q (q (q (q (w 0x4256cc49109bd 0x1afc3504adb818a 0x2b7e43587c895bb 0x1f84570c8670fd9) (w 0x1c9438f898095c7 0xebc22d859495cb 0x1bdc36585f91556 0x1cac4d24ae78de6)) (q (w 0x2ba635f86ee934b 0x2bae393872f1301 0x2bb6391871f138d 0x2bbe4b987291301) (w 0x2bbc398872b138d 0x2bc651c87e495df 0x1e3a579c72b123d 0x11dc4d7478f9426))) (q (q (w 0xd844724a1393ce 0x11dc4bf4af586c6 0xdbc49b4af792e2 0x17742e64af9918e) (w 0x2bf6474801095f7 0x35a57fc5a31381 0x15b40b34b0185a2 0x16f42e1869e9607)) (q (w 0x140424484de960b 0x2c260d181e8960f 0x1bc2585c80310e5 0x1472586c5bf0b86) (w 0xbf2587c3a7075a 0x20f2588c0f10566 0x13b449a4b138e8e 0x21ac4104b159246)))) (q (q (q (w 0xda410d83449043 0x2c6642d8846962f 0x14e02980590145 0x14f42a0841f0815) (w 0x1eb63d687069637 0xfb258ec82110c5 0x21543734b1f8416 0xb3416a83529643)) (q (w 0x1e3e3c782629647 0x1d64592c85f0e65 0x874593c1ab0006 0x1ab43724b29842a) (w 0x2cb643388449657 0x25ea597c21b04c5 0xa598c9f10622 0x20e2399c7350e66))) (q (q (w 0x1aac34947359592 0x2cce43387789073 0x2cd61878311117d 0x2cde48d8311123d) (w 0x1e8259cc36312e5 0x1aac383474b8e96 0x2cf60e585ce9677 0x16be0d485bd0b5d)) (q (w 0x1e423ccc79910c5 0x177459047478e8e 0x115c13b86729643 0x291e52387c888af) (w 0x1c4259fc6a90e21 0xd4c1194b418c7a 0x2b162b38ac48467 0x12dc3684b438a72))))) (q (q (q (q (w 0x287407984dc968b 0x2d262ed83ec968f 0x2cfa422cb331089 0xd525a5c68f0c4e) (w 0x20fc41345338a66 0x20523cec79d104f 0xa741a147478e8e 0x2d3610d8612902b)) (q (w 0x86c309879d0689 0x2d3e43388228f3b 0x1aa43894b518f1a 0x211c42d882496a7) (w 0x2d56347860f108f 0x97a5abc74b0681 0x2ccc4114a5594aa 0x2cce0e582e89047))) (q (q (w 0x1f625acc4bb0e2d 0x176c2e447d990be 0x14e40a1849a96b7 0x9cc44b4b5d8a7e) (w 0x2d7e12b82751262 0xd625b0c6290e11 0x2adc41b4b638422 0x2d9618a8980956f)) (q (w 0x138c26f83dd0795 0x2da6247854096cf 0x204a5b5c6290ce1 0x28f45844b6d90b6) (w 0x2dbe2b083ae947b 0x23325b8c5610a71 0x12d41d74b7386d2 0x2dde01684e096eb)))) (q (q (q (w 0x14f2516ca2d0f91 0x13f42704b79883e 0x2df625b83ae96f7 0x2dfe25b83eb075d) (w 0x2e0627e8503075d 0xcd25c1c515075d 0x19742d74b858366 0xb643694b878c4a)) (q (w 0x2dba5c4c6ef0dee 0x219c3f04b8b8abe 0x25e42d1897a971b 0x2d2e5a5860e971f) (w 0x2e462e6874705d9 0x17fa5c9c2cd0661 0x2e5637786f30416 0x97a5cbc8270c25))) (q (q (w 0x210c3c04b99955a 0x210e0fe8b088f03 0x3145cdca3d0605 0x22864508010973b) (w 0x1d363a688630e11 0xe840018b250f69 0x198432f85ac964b 0xa4c14d8b26973f)) (q (w 0x1c3416e86d4964f 0x2e8e25785989743 0x6b40084ba589be 0x2e9e23083ae835b) (w 0x2ea637785c31711 0xc0a5d5c5a10d41 0x10942cc4bad856a 0x29142cc4baf8b3a))))))) (q (q (q (q (q (q (w 0xad41ac4bb18b36 0x166c1f185989767 0x2ede25b8710976b 0x2ee622d8677075e) (w 0x16b25ddc5fd0ddd 0x1cc44c145ad8b7a 0xea42c24bbd8e46 0x200c42045838b06)) (q (w 0x15ac1ff853e8b0b 0x298650e8a60977f 0x1bba5e0c4bb0d3d 0x1bca5e1c5fd0a12) (w 0x6aa105c6ef0416 0x2de42a0473d8e7a 0x2f1615a86a696f3 0x28da5e3c2a905f9))) (q (q (w 0x2b844364bc98d56 0x2f3638e85291797 0x2c925e7c7230a92 0x1a7a5e8c3f107ee) (w 0x17c2054bd38b56 0x1c725eac53d0a72 0xcfc34a4bd78e5e 0x1d343f54bd98c2a)) (q (w 0x135c260474d8a52 0x18a430744d789b2 0x1fae2378b2489b3 0x2f6e26884cd01ca) (w 0x7423f5c4790fd5 0x2f762e785c90bc2 0x20fc5efc8710e39 0x1dac52f8bdc97c3)))) (q (q (q (w 0x3ac001873f0ffa 0x134c07283f70772 0x10f400b85df0fd6 0x204c3e785cf0b92) (w 0x21c442d883f0fc6 0xfc41fb83b910de 0x145c28883ae97c7 0x2e0e2878b8297cb)) (q (w 0x14b25d3c45b174d 0x1fca5f3c3f5024a 0xb741a84a25944a 0x5f444f4be985a6) (w 0x15242964beb90ee 0x2fbe436871c97db 0x20025f8ca2b0dcd 0x9f433745858b0a))) (q (q (w 0x1d840d585e117e7 0xdb41d087bd0ffa 0x1c0c38484a90596 0x1a825fac83710c6) (w 0x114c3364bf7856a 0x17a45f94bf98bbe 0x2fee14886a297e7 0x247a5feca5905d5)) (q (w 0x30064938bff831a 0x10fc601cbe10f9d 0x2fee3548bfa980b 0x231a603c3531239) (w 0x18f449b4c0982fe 0x303632081be9817 0x1bcc1058b95059a 0x304618282ea981f))))) (q (q (q (q (w 0x1c9c38f8c0b1261 0x304e0c088c69817 0x18a60ac44b0cd9 0x8c45d94c1780ca) (w 0x202c2d485c89833 0x30760c388a29837 0x219c5f74c1f924e 0x1c14611c8651843)) (q (w 0xd6c0b688c6984b 0x218c38187050aa2 0x5b638e886910d6 0x2c2e38e8b0b0fcd) (w 0x30a61dc8c2789a2 0x24dc615c381118d 0x1c0a616c5490a96 0xc9c1804c2f9846))) (q (q (w 0x219c4364c3183b6 0x1efc1d04c3390ca 0x41c08d88a28f7f 0x1f8437284d1060a) (w 0x1c0c432886710ae 0x1b1425f89370a92 0x6fa083c6a9096e 0x364180864103b6)) (q (w 0x287c26883051262 0x216c42a87e30dca 0x1c74434886f10d6 0x24ac47486a90d92) (w 0x21945c684d08d93 0x1524083870301b2 0x41e35486c5126e 0x24d242bc031022d)))) (q (q (q (w 0x1b2634f86c10d92 0x1722432c31b123d 0x24c42ee8a5f94be 0x82c6068b94971b) (w 0x30d653a86f2981b 0x303661a82af1819 0x17742e48a330dcd 0x172261ac92d1262)) (q (w 0x19fc377480f901e 0x247c1b1891c986f 0x30ee1b1891e9873 0x19b441ecbe11079) (w 0x2e042808c1e97c3 0xea449584db183f 0x249c2878c0e987b 0x30fe30b869e981f))) (q (q (w 0x112c4074c418d82 0x200c3f34c438bba 0x309e0768c26988b 0x5e2623c3b91236) (w 0x30cc3844c49810a 0x312e1b18c338e3a 0x311c15a891d123e 0x24c431e89370a92)) (q (w 0x1a7c35185a11886 0x310e31383b9020e 0x310a626c23114cd 0x310e49a8923162a) (w 0x1662623cc471259 0x314625d8c4f896e 0x30fa629cb8d1259 0x3104621892718a2)))))) (q (q (q (q (q (w 0x24b449283cb187a 0x310625d8598987b 0x30fa5facbf5123d 0x10e2620c4e51882) (w 0x1d2c43a4c438882 0x1c22628c71d068e 0x24741b483430f32 0xa440628011028a)) (q (w 0x23a454a88c70242 0x159c25d89370d46 0x30f42a085390a86 0xf2c26d47998c4e) (w 0x30f651f8930952b 0x102402a805f02d9 0x1aa41d48627124a 0x1b1449b84bb097e))) (q (q (w 0x14f20b6c61d0d3e 0x12ec0b6840515b6 0x1874474869f0d4e 0x2f5c48f416d8f32) (w 0x1e563d987948c3b 0x137a3ccc369118d 0x307a56dc4db0056 0x2f5e56d83a91256)) (q (w 0xee40b686990d91 0x185c35346c9925a 0x248c61f86c90c2f 0x314a364c16d17ae) (w 0x28c42c84c1f8772 0x248c3648c469463 0x3032364c16d17ae 0x3036360892b11d2)))) (q (q (q (w 0x1a8c606832b0de5 0x2c5427786c11146 0x5b45eb8923000e 0x3104493416d89ca) (w 0xd0a0b6c6c902da 0x3b417546c986d2 0x19b42c2859097af 0x303627285988b0b)) (q (w 0x249a0b6c65d02d9 0x24c45ca872d1706 0x1c8c6074c419256 0x16ac620863d126e) (w 0x24d4360869f0d46 0x23a41d4816d1816 0x2b6c54a416d9256 0x9a4053887e952b))) (q (q (w 0x2fd204bc075012e 0x1ffc41b859117f2 0x248438e886910d6 0x24c4390892911ce) (w 0x1524498844b125a 0x18fc2078bf58c4e 0x5b41d78643126e 0x112c3384bf99256)) (q (w 0x200c439861c981f 0x2e52623c5911002 0x14142ca4c538a0a 0x1f8c06e84d098ab) (w 0x228c38e886f10b6 0x248c27285190772 0xb4c36a8c550b2a 0x30fc49b87211256))))) (q (q (q (q (w 0x2fe4493892d1262 0x190c31f842b084e 0x2fe60b6892b075e 0xbf461fc0291611) (w 0x2fe430b4c5785f6 0x2fe60988c508c2f 0xbec17e81b5187d 0x203e2ed880e987f)) (q (w 0x108430b85391249 0x24ac0b683af0856 0x13942c8416d8cba 0x190c5fa89368c2f) (w 0x12c45ca4bf5881e 0x2fd41d784ad18b3 0x2f825fac16d1256 0x1774313872d0896))) (q (q (w 0x24c44938bf5126a 0x2adc2664bf5925a 0x1cb422583b90cda 0x2fd632b8bf4956f) (w 0x1f3433880970879 0x1f8c435885b106e 0x25e22584cd0fbe 0x202c37b85a9101d)) (q (w 0x1ef40df87fd065e 0x2e5445183a10d86 0x139427584ef09ce 0x248422583b9012e) (w 0x24ac49488e911ce 0x11b431386050d0a 0x191c498892d02da 0x190c49b8723081e)))) (q (q (q (w 0xebc213842f0c7e 0x123c491892b0916 0x249c0b68bf5124a 0x2c542ee8ab6812f) (w 0x18fc4988097126a 0x123c2458923075e 0x24ac4938bf5124a 0x24b40b6846d0c4e)) (q (w 0x191e2138594812f 0x14141d7880f8856 0x1c8438e4ab7890e 0x1f9c4018bf590e6) (w 0x11b44918c5b899a 0x16542728c5a98bb 0x190c2158427126e 0x316262dc92308da))) (q (q (w 0x316a62cc3af1706 0x133262dc9230772 0x316c62c4c5f9616 0x5b404b8ab71262) (w 0x165255bc92d1256 0x2e0c25884af186e 0x24ac55b863f075e 0x1b9a55bc09702da)) (q (w 0x21a4435885510ca 0x139428388a30e3a 0x24c42ee8597186f 0x217c3da4c5b925a) (w 0x1ad42d483a1100a 0x19b450f85c90892 0x200c41b8855102e 0x13343ef87e710d6)))))))) (q (q (q (q (q (q (q (w 0x165a3dac3b90bba 0x316c49187b509ca 0x190c2158427126e 0x24a44738921081e) (w 0x11b431386050d0a 0x24c4605809702da 0x1ed64968ab7126a 0xebc25684af0b29)) (q (w 0x5b404b87b51256 0x17742208be0812f 0x302c04b86271262 0x195c4968ab7126a) (w 0x5b62ee85c8812f 0x11042cf47b58b42 0x2ade10183008fcf 0xe82605c725123d))) (q (q (w 0x1cd438147b98f72 0x30843cd4c5b8cda 0x4c4610c3450f37 0x318e16e835298c3) (w 0x1bba04bc65d012d 0x12c43774c658be2 0x311e2a48c4698cf 0x200c439861d1261)) (q (w 0x1c442a185911002 0x25c62389370d7e 0x24c42258a9509ca 0x311e35f871090e7) (w 0x2a5422584e51461 0x24941ff85390a86 0x24c449583af10e6 0x31a62828a9490e7)))) (q (q (q (w 0xbf2439c873124e 0x4c41a34c6b8dda 0x249c5558c4698db 0x24ac390872d126e) (w 0x2f4407384d298df 0x16a42e781cf0fd6 0xe843de87fd1016 0x281c27584e707ee)) (q (w 0x1f8c40987cf0b22 0x21ac42d883f0ffe 0xee4434886f10e2 0x248430ec61d0896) (w 0x103c302892911ce 0x24b4498892b075e 0x31c62a489231236 0x304a639c0310149))) (q (q (w 0x24941ff85390ada 0x304e49583af18e2 0x31c63838af9123d 0x16545ca85770d52) (w 0x24ac6138c7589ca 0x218c49683b90df6 0x31de220886910d6 0x1544218806f118d)) (q (w 0x113443f8c770a86 0x167263cc9310882 0x139403c887f08ba 0x1f3c1dc843d184e) (w 0x24b438e8871107e 0x31e42a18bb098f7 0xebc38e8c7b18ee 0x246c4918bb19256))))) (q (q (q (q (w 0x21cc3428c13124e 0x31de04b893118de 0x24945b8c3ff16e1 0x304c4938c7718f3) (w 0x21cc49583af0d0a 0x304e04b893118de 0x15d4492861d124d 0x24dc6238543158a)) (q (w 0x239c490891b1826 0x103c30286851252 0x21cc491892b075e 0x24b404b893118de) (w 0x2f7400b85ce8c3b 0x1ff4405876b0b52 0x13ac27383a10f7a 0x204c3e78591087a))) (q (q (w 0x21ac42d883f0ffe 0x2484434886f10e2 0x112c1dc892911ce 0x177c3fe8c1a97bb) (w 0x5400187eb0e7e 0x133426883f708f2 0x1f243ef8a07087a 0x1ffc401886b102e)) (q (w 0x112c1dc85911002 0x304e10085fe8fbf 0x1a145eecbdd0e39 0x24c4637840f0c0a) (w 0x248c170892d012e 0x150c5ee4c1b8a92 0x306c49283ff0a72 0xebc20786050d0a)))) (q (q (q (w 0x31bc43989231256 0xb8449680971262 0x4bc2964bdd8c3a 0x11bc0758bdb17a2) (w 0x1fb426684d108f2 0x216c3f1886d10ce 0x11042248c7510de 0x24ac49488e71242)) (q (w 0xee437d8931081e 0x21a44358863125a 0x24741088c6c97b7 0x1a9c5e286250522) (w 0x10e41f78be30b42 0x24a4473892117b6 0x1ecc3d083b905c2 0x21c441f87cf10ea))) (q (q (w 0x24c4637892d0e3a 0x1aa438347a1812e 0x2f6e220859a8f67 0x165422e807910fd) (w 0x10e429284cd09ca 0x1e842a18bdb087a 0x216c41f87e30f9e 0x31bc38e886f10e2)) (q (w 0x24b41dc80971262 0x2f74493861d075e 0x31bc43989231256 0x249c63c80971262) (w 0x187649583af17ba 0x139449287df124d 0x2e542a18ac50aea 0x187449b86bf188e)))))) (q (q (q (q (q (w 0x1a1449488e71242 0xebc207892d0c0a 0x31bc43989231256 0x172230ec0971262) (w 0x4c429647a18b42 0x1ef63de83a08f9f 0x1d842e487fd076a 0x7d434f81ab0b42)) (q (w 0x19cc35486b50d6e 0x205c4208a1f0dce 0x18d4400880310ba 0x177439385850b22) (w 0xffc29c47e38896 0x1f8c2a18549124a 0x24844938a9509ca 0x103c496892911ce))) (q (q (w 0x24d4498892b075e 0xc6c45148018c3a 0x210618a8bf0907f 0x1aa442ec5a10d3d) (w 0x21544098a1f0b92 0x21a4437886b10b6 0x1b52438c5dd0e4e 0x21ce34f86a705a6)) (q (w 0x24d439388651869 0x1bec43985a11262 0x2aa43b648659256 0x1ad418e81d10742) (w 0x204c50f86e70b96 0x21bc435885b10aa 0x2484420871d10d2 0x1774393892911ce)))) (q (q (q (w 0x1bec43985a1126a 0x21941da83bd1256 0x141c451892d1262 0x103c4008a9509ca) (w 0x200630e892b075e 0x177439383b914bd 0x16844968931126a 0x24ac30e86fb10e6)) (q (w 0x1c72400c8011246 0x2106393881390e2 0x296a42dc931125a 0x1c443548a9509ca) (w 0x24ac04b8c011556 0x187449a85dd0e4e 0x200449b892d1262 0x2c541dc885a90cb))) (q (q (w 0x216e4918935125a 0x283a420c8411269 0x110422e886f907a 0x210427288718b2a) (w 0x2aac1dc89350e4e 0x2194491885b124e 0xebc4968801126e 0x1876498861d1256)) (q (w 0x17ba400c2410c71 0x21062e485cf03e6 0x4c40928c2b1239 0x187632b861c90b7) (w 0x281a432c4ff1529 0x1ffc1f8886b0f92 0x24dc2a485910fbe 0x112c27284b5188e))))) (q (q (q (q (w 0x24c46208b950772 0x24a447389210cae 0x25c30286851256 0x1f2636083a9125a) (w 0x1fca52dc5130de5 0x1f2449147f39006 0x195c5ca47c9924e 0x24ac43287c91706)) (q (w 0x1f2630e86c10752 0x18845ca84b50a71 0x5142a048038cae 0x1f24401892490cb) (w 0x1874360869f1256 0x249c398891e8f93 0x152431987de9007 0x297e32b89308fbf))) (q (q (w 0x2c541dc81070fbe 0x239c4908a951246 0x24d430286851252 0x24dc25b892d0f92) (w 0x24b2083c61d0d8a 0x28b450f47df987a 0x2c541dc8a5f140e 0x14e41f78a951246)) (q (w 0x1f2449a8107124a 0x12ec25b86a9125a 0x21bc49641078c3a 0x1664493486f9262) (w 0x187425d84b7020e 0x1f8c3198584820f 0x112c2ee89250a92 0x195c31089310a72)))) (q (q (q (w 0x249c49488e71242 0x24b43e4893509fa 0x1c4449b84e50d3e 0x25c083861d096a) (w 0x24c41dc88128b0b 0x248c272892d0cae 0x16163e489350b0a 0x24b449183b91719)) (q (w 0x1a7c2d089350c43 0x41c3e48a950cae 0x34c26041078b0a 0x16163cd83428983) (w 0x10e23cdc4fd1529 0x15c438847e39806 0x24dc49386c51027 0x24b2516c71f0e52))) (q (q (w 0x300c21e4a5f983e 0x21fc58ac0791553 0x24d45168106971b 0x41e04b861d0f92) (w 0x187638e8bcb0a55 0x12d42ce47c9824e 0x2aac3884bcb8b36 0x2f8e1dc843897bb)) (q (w 0x41a60dc3b9140d 0x307c49141078cba 0x1c842d0892d090e 0x41c34b8bdd126e) (w 0x195c498892b012e 0x188632b8620983f 0x30ae49281210c39 0x30ac1ac87c91239))))))) (q (q (q (q (q (q (w 0x14aa615c925118e 0x21b443387ed024a 0x11b461547ed8e3a 0xebc2b085770a86) (w 0x2f7449b8721183e 0x24c449580970d2e 0x41c34e86230cae 0x21b6390887090cf)) (q (w 0xc54615c2fd1235 0x21ac42a86e7060a 0x141c451871d10d2 0x188443684e509aa) (w 0x24dc390869d0b42 0x25c083869717ba 0x24b432b89310bba 0x219c4958c1f075e))) (q (q (w 0x219e1dc8c5e8c43 0x2e5462984e51246 0x24dc3908621126a 0x25c495869717ba) (w 0x24c4496810708da 0x11043f146218cae 0x41c25684af0b2a 0x16542728c5c8fc7)) (q (w 0x1f8c1d7841f083a 0x195c49881071256 0x18941f789230772 0x13943ef47e3812e) (w 0x24d41d7841d0b2a 0x2f7462386a90962 0x18943f189371556 0x24b408380971256)))) (q (q (q (w 0x2e8a3f1c6210cae 0x8ca434c107095a 0x8ce36a8ba10372 0xbf418181fd03d1) (w 0x23a45d8823283d3 0x21a437d8657012e 0x8ce31086a11256 0x21ae220845d1719)) (q (w 0x21ac2ca84e5184d 0x3240f4891b0466 0x1c00580c3018e 0x23a443483af0932) (w 0xee449281071256 0x8ce3f1892d1246 0x30343738ab90999 0x1c06181e9166e))) (q (q (w 0x1a6c49a84990bba 0x2aac5ee8c470962 0x248c1dc8233126e 0x11b404b892b11d2) (w 0x195c498892d020e 0x231c2a187ec83d3 0x11b43f642338aee 0xebc2bb88c70a86)) (q (w 0x24940f4892b090e 0x30dc43847e3820e 0x1a6c62989350bba 0x121c1d78931125a) (w 0x1f7c49a48699256 0x1aa42cc84e50a0a 0x7a43f188690d42 0x7a63108657020e))))) (q (q (q (q (w 0x110449683b91629 0x15842ca845d10fe 0x18842728c5e8c43 0x122c49183af0772) (w 0x11b449581e9091e 0x24d2083c92d020e 0x24c40838c6f0e4e 0x2c0204bc0970cae)) (q (w 0x6a42d640bb8176 0x7a60d382be820f 0x1b420f3c1a303cd 0x170c36942bf8b86) (w 0x16c60d485b08b5b 0x8d215ec1a70579 0x68c0f54235834a 0x18862e186ce83d7))) (q (q (w 0x29b215dc1a70575 0x170c36a46cf8b86 0x19562e086548da3 0x180a2ffc5bf0bfd) (w 0x170432846038b7e 0x194e2e086528ca3 0x29d2300c5bf0c01 0x170c5bf46d3834e)) (q (w 0x1f8e2e18b448dab 0x2e82434c1a9173d 0x674111486b8976 0x21b63938a1e8447) (w 0x1aea2f5c5b70bd5 0xe5c1df46bb8b76 0xff61cc83fc877f 0x17b2112c19d0449)))) (q (q (q (w 0x16dc2f745ed8b6e 0x1af62dd86bc8bdf 0xa9235cc5bb0d71 0x66c0e842a5833e) (w 0x18ee2dc863a83a3 0x120a31bc5b90c6d 0xe6c23f44838736 0x12061cd848088ff)) (q (w 0x752110c19d0441 0x66c0e941d58336 0x169e0d085a683a7 0x16a22d2c1a10b49) (w 0x3cc58345a98342 0x287e07a8c3091d3 0xa8a536c72714e1 0x15cc2cc42a3833e))) (q (q (w 0x29d60ce8b2894e3 0x2ee255cc39917a1 0xe6c3f54b018b26 0x2b9e5868ae68fd7) (w 0xa39fc73f0005 0x1cdc00147418e82 0x1ce639c80028e6f 0x6aa001c73b0005)) (q (w 0x1d6c0d5473b8eb2 0x1d6e3ae81aa8eb3 0x6aa3aec75f0355 0x1edc1d041ab8ec2) (w 0xe863dd83a08ebf 0x201238ec8750e39 0x217c3b2476190be 0x1dbe42f876e8ecb)))))) (q (q (q (q (q (w 0x1d6239bc8610e6d 0x21843af475990c2 0x1ede42988068ebf 0x206a3b4c8530ed1) (w 0x214c39c47bb90a6 0x1d6e429875a8e73 0x20223dcc8530f71 0x20d40014805906a)) (q (w 0x1d7641a875c8007 0x1f121d0c8350741 0x1ff43ed47c58ffa 0x1cfe3fe873e8fb7) (w 0x1db23dec7fd0f79 0x1ea43ba476d8f52 0x1e9e3d487a68eeb 0x423a0c7a90e81))) (q (q (w 0x6c400841a38346 0x6a60d480108363 0x420d2c1a50021 0x6bc00841a7834e) (w 0x1ea647a8010835f 0x423fec9070021 0x243c00848079222 0x206e46280109013)) (q (w 0x4241ac9150021 0x21f400848539216 0x2600481be8023 0x6fa006c00d037d) (w 0xe742d3400f801e 0x16961ce85a4837f 0x6fa2d3c39d0b51 0x16d42d241bf8b6a)))) (q (q (q (w 0x169e2da85a68b4b 0x21a22d4c5bd0b61 0x170c43545b18b7a 0x21863928a6a90bf) (w 0x2c02434c727141d 0x13a43de486b88c2 0x302c49b487589e2 0xbfe17f891a90fb)) (q (w 0x10fa462caab10f9 0x2a3c29784d302ee 0x29745ef8ae1156a 0x2bcc49a48f597de) (w 0x25e32e8096920f 0x2a3c485c3f517c5 0x2446491890f97be 0x24b4220892f124a))) (q (q (w 0x24dc49a8a950e3e 0x1b1436084bb0b2a 0x25c083869f096e 0x18a45ee8936922b) (w 0x24ac2ee866d0c4e 0x24ba507c097125e 0x121c4918097121e 0x29ae496892b075e)) (q (w 0x28b439386771261 0x316433d86ee945b 0x11045358a2d126a 0x12bc25684b10b2a) (w 0x249449583af122a 0x28b657087ca922b 0x1b22535c4411215 0xbcc36946c9824e))))) (q (q (q (q (w 0x25c083869e95e7 0x2c1e1c686e29603 0x2b2442a866f0e0a 0x2f7c5f78a291626) (w 0x122c2af8bd4962b 0x25c49583af122a 0x2ca600f8b08922b 0x2d160068009034d)) (q (w 0x110422d8a0f1261 0xc5406d8bfc941f 0x8cc2ca4b7f9236 0x11b45ef8b13141e) (w 0x283e1fa852e8467 0xad448e8b8d8262 0xa4451187f316fe 0x126411985071146))) (q (q (w 0x24bc08386a10192 0x249448a83a9012e 0x8ce580846d125a 0x15dc2958127118d) (w 0x8cc49a4b7f8a86 0x15dc535859a8467 0x2a3c54c86c9118e 0x2452535cbdf17de)) (q (w 0x2e6c48d4b9f975e 0x288c62284cf01c2 0x228c00380c30192 0x141428c89230932) (w 0x2c042368b9f09ca 0x8ce48a83a90466 0x24dc498864917b9 0x24ac38f87271603)))) (q (q (q (w 0x116c4628594973f 0x2e7c49a892b172a 0x1a82462c9150466 0x14145d0c4990192) (w 0x1a7c5cf8935118a 0x24541d481070466 0x21c44984233812e 0x15d4438c59508b6)) (q (w 0x24d41d4892b10e6 0x2e7e1ea8a34918b 0x245449681071189 0x116c33148c5812e) (w 0x2ec622d87de9747 0x24ac43985750b36 0x25c48a83a9020e 0x231427289350d52))) (q (q (w 0x179451a48c58466 0xdbc48f4bb98bc6 0x231c611870717a3 0x24dc35485430aee) (w 0x245411988c50d7e 0x110454a891097c7 0x24944968be30b2a 0x183a488c097125e)) (q (w 0x1fac0d583fb0c62 0x73c2e383b70f7a 0x134423781f10612 0x3842678bfd05de) (w 0x31143ca82b51236 0x288c38e891d169e 0x248c4518a6b17de 0x244427285050a32))))))))) (q (q (q (q (q (q (q (q (w 0x248449486a70522 0x103c496810711ce 0x25c4978925122a 0x8cc46286bf126e) (w 0x171e3cc87068613 0x8d23ccc5430aee 0xd4c1a881b900ba 0x2316555885f0da2)) (q (w 0x244600380c31735 0xd641a982470469 0x2f8e00580c714d7 0x2312605ca290f55) (w 0x308c3cc48c59256 0x2aac49b88c5123a 0x1aa404b83a91256 0x24b449a88710d36))) (q (q (w 0x21c648a82330612 0x23163838a190a55 0x28a45f7886315c2 0x24dc2368925183f) (w 0x2a5c5bf4c318a86 0x30c448e879910c6 0x1e6649b846d124a 0x28145bfc83d0ce1)) (q (w 0x30d619e86129863 0x116c49886291861 0x1e642ca844108ba 0x245443886bf126e) (w 0x1a6c3548097125e 0x2cda3ccc2330612 0x2154372830505fa 0x2f8c24c84d51452)))) (q (q (q (w 0xc2434d83a909ca 0x8cc3548799126a 0x2e32438c915012e 0x24742368bef15c2) (w 0x25c497892510e2 0x244448d48718612 0x288c62284cf01c2 0x146449184991146)) (q (w 0x1e6427288710a0a 0xea4184846d0d36 0x21f2184c233122a 0xc2448387998d7e) (w 0x10742cd42338466 0xd0a184c5610a72 0x116c43748718246 0x2cde2ca844108ba))) (q (q (w 0x1394618c3b90999 0x288c6228b37186f 0x123c491846d0ac2 0x24541198309125a) (w 0x2e8c2ca4b37926a 0x3742674ba38ac2 0x14644518b0b187b 0x2cdc5d18c4189ca)) (q (w 0xc24236848f1246 0x8ce48a8233012e 0x1c945804309920e 0x1e64495891f0e5e) (w 0x8ce48a82330612 0x10fa184c27d0355 0x12bc5e047999582 0x1a8425886a6922b))))) (q (q (q (q (w 0x288c3f98be69603 0x20dc5018670966f 0x2e8e32c89309407 0x2f7c4138bc189b2) (w 0x24942d0893707ea 0x157c2b88915125e 0x3176099822098b3 0x189c4098bc1126d)) (q (w 0x16845ef88270c1e 0x2f544928c4f07ea 0x24ac1d78c59125e 0x2f7a5e0c0970466) (w 0x24bc49884d9104e 0x1a7c62c8c4e98bf 0x24ac1d782331782 0x31743994bc1812e))) (q (q (w 0x106c3de88f70ee6 0x11c1dd83b3047a 0x183c30a85290a5e 0x209c3f9843b0872) (w 0x24a45ef8a23151e 0x313e1fa88e71242 0x1c5462ec2510ca9 0x1cfa409c81318df)) (q (w 0x202c1dd80450256 0x6fc21d84390a5e 0x288c6278a8f0fe6 0xfd4473892117be) (w 0x127c2e2892f0d0a 0x31642ca84411246 0x122c24384ad124a 0x24ac1d78bc108da)))) (q (q (q (w 0x1d0a5e0c0970466 0x1b046324c4f86da 0xeec1d98b2498b3 0x31de2a88be698eb) (w 0x1c2242ec46d10b9 0x2f9c54b886317a2 0x15dc46385430c52 0x2b7c5014bd19746)) (q (w 0x24c431480790876 0x110422e845b10fe 0x8cc1fa8bd10b2a 0x280e04b892f1782) (w 0x12625e8c551166d 0x2b5c11a4c798186 0x1fc056873e98f7 0x202c21d8499010a))) (q (q (w 0x6fc2bb8bdb10e6 0x317c46387d10b42 0x24844958bd11446 0x148c1d4868511ce) (w 0x2f4649783f50df6 0x10ea63ec7411019 0x166a63fc0791806 0x21fa640c57708ba)) (q (w 0x15dc5ed8c8118fe 0x141c451817b118e 0x2f4649783f517a2 0x231c640818310fd) (w 0x2f4428c88a302f6 0x280c5e082330b8a 0x61448f4a03812e 0x2457e4bd19146)))))) (q (q (q (q (q (w 0x1a8a5edc00d001e 0xecc3f54c7f88da 0x32160c288a29907 0x280e11986591405) (w 0xfd43e880790875 0x110422e887f1446 0x25c2cd8c87925e 0x280c49b8bc10aea)) (q (w 0x322618a8a369407 0x2eaa645c2171469 0x18a46194bab8522 0x323649789311867) (w 0x231a647ca250a59 0x17a41514c9182fa 0x1b8417280af0586 0x28a442a84cf146e))) (q (q (w 0x3022649ca23188a 0x324a604c91f0282 0xd6c1a183950dbe 0x24dc5ee87170d52) (w 0x19c433986290c5a 0x28a454c87ab106e 0x2814604891d17de 0x1a14494892b123e)) (q (w 0x24942b08097125e 0x25e0908bc11406 0x248a5bfc62916fd 0x24c4236848f012e) (w 0x109c22d85390a7e 0x1584220845d083a 0x24d45e08a03124a 0x30262b0859a812f)))) (q (q (q (w 0x25c5e08a03124a 0x324e07c84de812f 0x2eba64ac1fb05f5 0x21fc0ca88a30a32) (w 0x11b429e419588ba 0x6546044c978242 0x280c4928097123e 0x143c62c40979782)) (q (w 0x280e397891e832b 0x25e1198ba3012e 0x8ce3478b190f99 0x10e25d1c47d1571) (w 0x308c3834bc18762 0x247c64ccaf91813 0x1aac2b985431937 0x15c449b80971266))) (q (q (w 0x14aa64ec92b075e 0x327449a4aa5954a 0x1fb623b87ec993b 0xebc25d84b51729) (w 0x1d3264fcc9d1256 0x24bc3a6c62907ea 0x11dc48f8af90cba 0x174e2e984da9943)) (q (w 0x328449b4ca39246 0x150c64f86ef1946 0x12ec2578571096a 0xebc2af89250ae6) (w 0x327404b89331256 0x1fcc40b4c9f9262 0xfd41dc85c90a52 0x1fb463489229943))))) (q (q (q (q (w 0x12bc2a180971266 0x15cc463855f124a 0x12ec25a8c9f18ca 0x327664e892b075e) (w 0xda40938aa50e0d 0x1b24345852a954b 0x1a2c38346c98e0e 0x327664e8598993f)) (q (w 0x307c59682910d25 0x329648e8ca397de 0x1c52653c4770c39 0xe0438a4ca98962) (w 0x32b65e084da9957 0x32be48f831b1791 0x2ae2658cc45099d 0x2072659c3bb0766))) (q (q (w 0x1d0440f481d8f7a 0x18dc3de8830996b 0x196454a46378486 0x31f663e85a49063) (w 0x133430788270fc9 0x11dc1fa83b90b46 0x2b6c05f8afc996f 0x14f402f8afd89be)) (q (w 0x14445e84cb98a72 0x327649583af193a 0x28d2552c5511549 0x5e265dc6350c66) (w 0x18a43364cbd8256 0x319e33d8c66997f 0x31bc3884cc197aa 0x1c42661c6cb18df)))) (q (q (q (w 0x49c3644cc58d96 0x154429546c98aa2 0x2ebc64e4cc7824a 0x244606489109993) (w 0x2fbc4978ae117cd 0x332e16e82be97cf 0x3336090829106a5 0x3523f7cb190fdd)) (q (w 0x333e0b7816b0172 0x3292668c02709c5 0x231c2a186ab154a 0x32bc4514aa58aee) (w 0x11dc4918507194b 0x321a552c4e5154a 0x32742728bb10cba 0x327455286ab0b36))) (q (q (w 0x2a9649a80971266 0x1c5a5d8c3f51799 0x166a5e6c7111996 0x2f3464e8575084e) (w 0x32742ba80970752 0x33244928aa5126e 0x2f6e4958bda954b 0x30b62a18c2d0e2d)) (q (w 0x10ec5038019077d 0x112c51843bf8896 0x1b840fc85ea990f 0x1d043e045eb946e) (w 0xefc23e80450032 0x14a42968a070876 0x15f41d743bf8896 0x32be38b87c18af6))))))) (q (q (q (q (q (q (w 0x231a665c46d1761 0x24ac092885b195e 0x10ea657c52d10b7 0x33562968cd382e6) (w 0x335e36284870981 0x2eda66cc7431065 0x49c6034bb7896a 0x2edc5e64c078242)) (q (w 0x2f665ec852e99b7 0x17a433981f50dc5 0x337e314870299bb 0x33861d8846d09b5) (w 0x1272671ca070a52 0x339627084db0186 0x6fc24087db1015 0x134400a843e8903))) (q (q (w 0xb2435d47db8776 0x138235dc6e10dce 0x1b1c3504ce781f2 0x33ae0ee830099d3) (w 0x33b620b84130871 0x10e402480150e81 0x1fdc2ad4cef887a 0xb94615455b8f72)) (q (w 0xc1406c86930522 0x1a3c05a847e8fef 0x202c2d24c2b8d22 0x33ce07b84e299e3) (w 0x10f421c804907f9 0x33de21180a499eb 0x200261dcc3b0e09 0x177433686730836)))) (q (q (q (w 0x33ee1d884e099f3 0x33f620d84130c1d 0x20ba65cc48f1971 0x1fdc26747bb8f76) (w 0x33fe3a1881e8fef 0x30e2680c3c109b5 0x1aac66f4c3986a6 0xd641bf82349a07)) (q (w 0x1b443678c3e9a0b 0x341e0a08352987f 0x1382684c2dd0da1 0xb3c15e4d0b878e) (w 0xbaa686c35906aa 0x4f41aa4d0f8522 0x32a689c2311a23 0x31c24d4d15819a))) (q (q (w 0xffc5b88d178a7e 0x2f4268cc3a90ac2 0x2e9c5e8c5950a2e 0x1f7a68dc3a51256) (w 0x327468d86ab0cba 0x1f7e49a8bff124e 0x1d0c31983670e09 0xa5c405880d10ea)) (q (w 0x131434786930b4a 0x1f9c21c8cdd0772 0x239c490892909ca 0x2c4c3ef8d1d8d56) (w 0x2c6442c8ac90fa2 0x29745f78a2317be 0x14e41f78d1b1262 0x327430289351246))))) (q (q (q (q (w 0x30223efcbff124e 0x150c2b288c706d2 0x2ffc49389350d56 0x139428b8ca49a37) (w 0x24d44958ba70b2a 0x32961d28bff124e 0x2c4c68e87f7146d 0x2c6442c8ac90fa2)) (q (w 0x2fbc5118bdf156a 0xfbc652893114ba 0x11b424d80c70a7e 0x32741d28d1b0fbe) (w 0x248c5ff89271a32 0x24d449b89330d56 0x2a9449347df8c0a 0x2e9c2cd4d1b97fe))) (q (q (w 0x249c5da8d1a9a3b 0xcec3834d1b97fe 0x2b8456486930a56 0x150c52e8bef1632) (w 0x1f7c49284771a36 0x24dc49986ab1246 0x1fdc595433b926a 0xea468e47df88e2)) (q (w 0x2ffc49387f79256 0x2cac6528c9c9657 0x2cae5ff89271266 0x2cac49886291875) (w 0x2b2449a89330d56 0x171a595c92f17de 0x249c59585430aca 0x24d449986ab17fe)))) (q (q (q (w 0x2e322e3cbef1592 0x2b842e3892508ee 0x248c19d892f17de 0xcee48e89371266) (w 0x171e13e831910c1 0x2ffc493892b1a39 0x2ed404b4b2b874a 0x346e5ff89271877)) (q (w 0x172414886090681 0x41c1dc85e50d42 0x1efc3a18659125a 0x18bc35486b70d6a) (w 0x2b2438487070c62 0x29745f7874b16da 0x24a432b892f0e3a 0x248c49a88e71242))) (q (q (w 0xda42a18097079a 0xcec68d8565118e 0x247449b8bff124e 0x32ec2e3891e8c13) (w 0x1c2438386b70d6a 0x1c745f787b11592 0x231c1b486091262 0x24a468d85430aca)) (q (w 0x24dc49a88e71242 0xcec04b83cd123a 0x21ca304cbff124e 0x2ec42368659020e) (w 0x18244928b2b0a86 0xcec04b83a51256 0x195c4978bff124e 0x14a41f888749a37)))))) (q (q (q (q (q (w 0x202c439846d099a 0x297c1dc85a10b4e 0x24ac302865d125a 0x248c49a89211252) (w 0xcec04b83a50d0a 0x18244928bff124e 0x2fbc5708a5d156a 0x30d42964d1f9a36)) (q (w 0x24bc64683f50c52 0x249448e89371a3e 0x2fbc5a78ae10c12 0x297a61acd1b1262) (w 0x24d430285a70cba 0x202c68d86851246 0x2484494854d0f7a 0x249449b8c350a9e))) (q (q (w 0xcec04b83cd0c12 0x6aa646cbff124e 0x18a45378613042e 0x171c646892f07ea) (w 0x247449a88e7123e 0x2b245a7871d0f62 0x1ef468d893117de 0x153c49089290a9a)) (q (w 0x18244928937186a 0x249c19d8097079a 0x189c341433b97fe 0x1fde3fb8c9c8c13) (w 0x158449284771761 0x195c49787f70a86 0x248c5ff8927193a 0x329449947f79266)))) (q (q (q (w 0x150c2b28c9a986b 0x1aac5ff8927186a 0x24dc3fb89351266 0x2cac2a18ca2986b) (w 0x248c61a892508ee 0x1fdc49a89330d56 0x31c23fbc9370676 0x2ae2595c5430aca)) (q (w 0x11b42664c3581d6 0x41c1dc887318e3 0x24ac2728659125a 0x2ad42ce83a51246) (w 0x25c230865714ba 0x1fde5ff89270fee 0x15842cd841d16b9 0x249c5528c9d0752))) (q (q (w 0x2f42552c33b17fe 0x1aac5f78ac91656 0x3245f14b2b926e 0x19745ea849b16bb) (w 0x21be1d283a310de 0x6ac65d88750fbd 0x231c12183710c66 0x150c2b287070e06)) (q (w 0x11042318cdd10de 0x239c49089291656 0x2c6455a89311246 0x2fbc5648a5d10b2) (w 0x24cc3558bdf1626 0x23123efc3cd126e 0x1a4c1488bb50a86 0x2a943ef892508ee))))) (q (q (q (q (w 0xcec4918bff124e 0x2b245708a5d1632 0x24cc35587f717de 0x2f2219dc935126e) (w 0x30ec19d47df907e 0x231a41fcbff124e 0x145c451891f031e 0x159419d80970b3a)) (q (w 0x21be5ff8927107e 0x21bc2318c9110fd 0x20fc2b2833b012e 0x6fa437cbff124e) (w 0xfd439d8c5f0ec2 0x1974384892f06da 0x1adc35a892d1976 0x1b9c51b85dd0bd2))) (q (q (w 0x139428b88a30636 0x24d447389211252 0x2b2452e8859126e 0xf34342893117de) (w 0x21fe5ff8927012e 0x19c432e8629125d 0x118c4348a05125a 0x21fc2ce88c58882)) (q (w 0x2c4c49b8935123e 0x249c04b893117be 0x1974496487f97fe 0x150c3fb887e954b) (w 0x21bc492833b107e 0x1fde46280968677 0x32ec18c827d0729 0x1c2438386b70d6a)))) (q (q (q (w 0x21be319866c907f 0x13f42cc487f888a 0x141c64248c59a3a 0x2ffc493833b0b32) (w 0x141c3ef4b2b923e 0x159464c47df89ca 0x2ffc4938b2b0a86 0x24dc49986ab123e)) (q (w 0xf6c6724b2b926a 0x1f7c2cc4bd1874a 0x247c5ff89270676 0x2f8e49a89371266) (w 0x30ee1d283c119c9 0x1672304c5db0c11 0x15dc64e8c8597a2 0x1f7c564870715f2))) (q (q (w 0x2cac5f1854317de 0x24dc49a89330d56 0x247c5ff89270676 0x167441e87f68fbf) (w 0x140c49a8a911262 0x249c19d87df012e 0x1a4a19dc93717fe 0x1fde14887df88da)) (q (w 0x2f3257cc3ef0a7d 0x166c64e84270752 0x140c6424b2b976a 0x231c49287ed1246) (w 0x150c55585790ac6 0x249c19d892b1656 0x14fa3f6c93317fe 0x2c0638b2b8816)))))))) (q (q (q (q (q (q (q (w 0x2f9a5f1cbd50936 0x15e446385430cae 0x25c5da8563124a 0xcec5ff89270fda) (w 0x1974434892c991b 0x11042318b37125e 0x231c2a189350b3a 0x2ed42b189250af2)) (q (w 0x2ffc49387ed012e 0x24c45ef8b130676 0x1db40e84869991a 0x203418e831501be) (w 0x169c37385cd09a2 0x24b452f85dd0772 0x1a1449a86050cba 0x21645b68ab50fda))) (q (q (w 0x228c5f3893114ba 0x139428185171246 0x15e4463854310d2 0x25c5da8563124a) (w 0xcec5ff89270fda 0xad417d40df991a 0x47c05b80d6863b 0x15a41d740b7823a)) (q (w 0x1dc4111433b8ada 0xf0c27042238eb6 0x1fb640e85ec8edb 0x2d2a434c6490e21) (w 0x14f429f846d07de 0xc0416681e8926b 0x13943794a5f8606 0x3942694b4b860a)))) (q (q (q (w 0x13fc1d74be788f6 0x139c2c84bff8a12 0x144c1d74c8d8aa6 0x12ec5c445138a36) (w 0x31962f88c651923 0x283625a84251419 0x32661d285f91711 0x326e1f785311959)) (q (w 0x1fb2651cd170a71 0x17541804ca583ee 0x4ec29e4cad89c2 0x7f417a81e69a2f) (w 0x346e27085d90052 0x347e36683250de1 0x34860e8873f0ed5 0x348e322837f0e2d))) (q (q (w 0xaf2692c76703a5 0x349e1a88355018a 0x34a61d283e51711 0x1672695c5991801) (w 0x34ac2b08c9d1a52 0x24ac06f8c01124a 0x34ac2b185989a57 0x1a3a695cc01124a)) (q (w 0x168c696ca5d1632 0x328c522859a9a5f 0x2e0c2b0850f1a63 0x34ac28289251256) (w 0xc0a695cc0101be 0xc943794d338566 0x34de16e85ac9a6b 0x34e632283850e2d))))) (q (q (q (q (w 0x17d469dc3290ded 0x34fe01c811c9a7b 0x35061d283a91939 0xecc26980af19dd) (w 0x33be405880d0f7a 0x6c17383f71a41 0x173421c80af03de 0x33bc2d283b909a6)) (q (w 0x19b437e868f0d26 0x150c2a687e70ce6 0x11dc47389211252 0x11042ce4cef90fe) (w 0x34840bb843c9a43 0x197449683b909a6 0x2db458c8cef0a56 0x20dc3e88c450fe6))) (q (q (w 0x176c5148a2314ba 0x24ac32b8b891262 0x30046a080df0c0a 0x34ac4998477126e) (w 0x17fc0da85ac99df 0x195c32e8c531a43 0x248c5c48ce507be 0x34ac291892b19de)) (q (w 0x33be6008d4101be 0x228e45180e11235 0x1b34379832d064a 0x32742fe8bda9a87) (w 0xbfa6a2c6430c8a 0x1bac349829105ce 0xb9e0e080d90d52 0x29dc17fc3ef0c49)))) (q (q (q (w 0x82c2a18bdb0a52 0x350c6a282e70e22 0xb9e2ed85cd08ee 0x228e194832f1145) (w 0x189409383ef0a5d 0x348c12388c7123a 0x34e632287171a72 0x1c342958c07118d)) (q (w 0x2f6c69c85430af2 0x1aa434982911146 0x11dc6a186ef0dee 0x2db458c84d305ce) (w 0x288c52e8c450fe6 0x197449685af0772 0x30044998d2b08ee 0x3322173ccef01be))) (q (q (w 0x248c6958523190a 0x316a173cc0105ce 0x317c22586290d0e 0x15245d883f51262) (w 0x228e49789331a56 0xed4025862f1649 0x172430a860f077a 0x228c2f8892d0b46)) (q (w 0x1fcc5b68b4f17da 0x29745f7847308fa 0x24844948bb11446 0xfd449980df11ce) (w 0x176c6958549125e 0x18a441889309147 0x1bbc1d286a90e06 0x11dc43189231712)))))) (q (q (q (q (q (w 0x24ac5d88a2908da 0x1524497893301be 0x249c49b88a31a56 0xe145ed48a385ce) (w 0x152c46387170706 0xf441df4bdb8a86 0x2f6c5d88c8708ee 0x112c503866d0c4e)) (q (w 0x17142f885f51262 0xfd406f88e71242 0x20dc2ed88a3124e 0x288c3f987d11452) (w 0x24cc69582e7125e 0x87c23e8740877f 0x30b43df891d17b2 0x248449485470a8a))) (q (q (w 0x183c313861511ce 0x1dcc098822097b3 0x14b423e804b0e7e 0xed411e8bd91762) (w 0x172430a860f077a 0x2d3c1df892d0b46 0x2fbc3f98b6d1632 0x239c4908a2314ba)) (q (w 0xb9c49783f51266 0x176c45189271a56 0x19b41e98ca48443 0x24c42258a070ce2) (w 0x248449486270cb2 0x2f021dfc5c50dae 0x7f42ec4bc18882 0x24c450383b117b6)))) (q (q (q (w 0x151c37b83bf0cb2 0xcac60e4bd98a8a 0x1aa4348829d1236 0x30b448e86ef0dee) (w 0x24b42d1860f0c4e 0x1f4458c8b4f17b2 0x288c52e8bef106e 0xfd42d489331452)) (q (w 0x249c69582e7125e 0x246e11080df1146 0xebc20783bf195d 0x11dc23989231876) (w 0x2ec441b87d10fe6 0x148c4958a291446 0xb9c49783f51266 0x1b2c48d89271a56))) (q (q (w 0x228c06f82210dde 0xcfc1ac891c877f 0x1bbc35486910522 0x14b430a81210422) (w 0x2fbc3f98b19169e 0x24b42d18a2314ba 0x37c110891b077e 0xb9c49783f51266)) (q (w 0x150c3f342219a56 0x2ec43438702867f 0x20dc431866d067e 0xfd44998a2918be) (w 0x24c431482211a56 0x176c2f882e7125e 0x350406f892b1712 0x248a1dfc9370442))))) (q (q (q (q (w 0x17c61d883b919ca 0x17c42e485db1751 0x24b42d18a5d16da 0x24bc4998523077e) (w 0x350406f8d2b05ce 0x216c29743bf8442 0x24bc1fa893308ee 0x216e1df8d2b05ce)) (q (w 0x248c62a8bc119c9 0x1f443f9864710b6 0xfd429180df1446 0x350469582e7125e) (w 0x24ac1df8aab193a 0x191e06f85f30442 0x2ec442dc5430b31 0x34ac110893308ee))) (q (q (w 0x3152451c2e7125e 0x346c55583b11886 0x1f4445189231876 0x16a4291892b1446) (w 0x34ac173892f07ea 0x88432386f7077e 0x1eec31d464781be 0x1064333823d1082)) (q (w 0x1724307861507ae 0x1f445b68b4f0872 0x17c45118a5d17de 0x1bec323892d0b46) (w 0xfd41108d41077e 0x1b5c49482e7125e 0x24cc695852301be 0xb9e2398ba28443)))) (q (q (q (w 0x30c21dfcb2d17dd 0x11dc62045f188ee 0x37c60085051246 0x88669589330442) (w 0x1a82323cb0b0be1 0x1b0c69a47bb98d6 0xad411583509147 0x249e24a86a69237)) (q (w 0x24ce326828b0d05 0x338a585c2510e29 0x14e256fcadf152e 0xeba210c42b0842) (w 0xad41a94ba3884a 0x2f662258cbe9783 0x2f6e36182af0d45 0x1602552c3b91549))) (q (q (w 0x1afc62387130702 0x30763258712980f 0x30b61d78649188d 0x16725d0cba10d3d) (w 0x25c28a8c4187ca 0x316e06f82211802 0x189262fc5150b39 0xad462b4c6b8b42)) (q (w 0x14ac0908c38990b 0x145426d846d0d36 0x1fcc49280df012e 0x218c383835b1446) (w 0x300411086a91452 0x32761ed859c9873 0x145462d86ef1872 0x37c6008221012e))))))) (q (q (q (q (q (w 0x5dc2954c39926e 0xfdc04287eb09a6 0x248c5528439087a 0x18cc314892f1872) (w 0x1f4462287f30e06 0x24945148a2310c6 0x24dc1e688e71252 0x145462d86ef0d52)) (q (w 0x37c1108c01012e 0x231c1b4891c9873 0x15042b28afd028a 0x231e2478cb91936) (w 0x1d0416280e717f9 0x178400b875b03a2 0x24b42d385c90b9e 0x1f1c32e87b70ed2))) (q (q (w 0x10f467a80490f86 0x231c4918aa50872 0x18cc31a8629125e 0x1f445b687030e0e) (w 0x28a45118a5d10c6 0x24844948c390a46 0x1aa449b868511ce 0x316c37b83050dde)) (q (w 0x88460080970a2a 0x317c04b41d181be 0x110406f82211802 0x2a4449841d183a2) (w 0x88404b851503a2 0x145442d80df1802 0x37c1108c01012e 0x1da662086ee83a3)))) (q (q (q (w 0x88404b85150d7e 0x25e0e88c0101be 0x17fa06fc3690d91 0x1d643c141d1840e) (w 0xe943658b948443 0x1e0e66183ae8d93 0x1ede5628cc5075d 0x5e23e1c33b0a7d)) (q (w 0x33c065485b8262 0x231e23684e2819f 0x1d0a473c3a50b01 0x172a48ec27904fa) (w 0x1ae2491c5e5038e 0x2dd2494c7bd109e 0x11b45e7492d883e 0xb2c2548928925f))) (q (q (w 0x124c07d84de8953 0x1c242548702926f 0x12540a185408953 0x2bf60838914954b) (w 0x1472600c1ef1a49 0xae41ac451d87d2 0x213e3de884e9873 0x345a620c21f0c29)) (q (w 0x12b424e4c5b892a 0x326e42a86e098bf 0x32961d486491799 0x32be2fa832f0ded) (w 0x1c54388842718b9 0x17d419486f098bb 0x32fe1d486549973 0x1332661c477099d))))) (q (q (q (q (w 0x299c1a94cc588ee 0x1eac431883e9993 0x28a45904ce39452 0xd163cf83449643) (w 0x2e0c28285611945 0x1e7e38586ee8ac3 0x2aaa43ec87d012d 0x33be2ce859b0a2a)) (q (w 0x24c604b8a031261 0x280e401892b19dd 0x241a692c6c70e25 0x280e43e80971406) (w 0x116c04b8b83120d 0x19fc3884d2b9256 0x24ac5d386cb0ae2 0x34d63e888288cff))) (q (q (w 0x2e9c365867f0ddd 0x280c69589071256 0x25c401887d1262 0x19fe2568bd4812f) (w 0x166a401c0c90935 0xa84399487d8ac6 0x241e25b85ac8543 0x16842e549318de2)) (q (w 0x81c3014a038382 0x1ad465d4d2b87d2 0x108c0384d398d6e 0x350e093852a9a83) (w 0x351601480c30345 0x97a6a3c22d06a9 0x141c2704d498422 0x353618d894e9a97)))) (q (q (q (w 0x32ea6a7c05d0349 0xd626a8c5e70bd2 0x9bc39d4d538462 0x4bc39f4d5584d6) (w 0x63449d4d578256 0x15dc2b983ae9ab3 0x9ac13781aa9ab7 0x3c00688ea9abb)) (q (w 0x5041aa48eb928a 0x23ae00488ea9abf 0x358625b84ad0d3d 0x1c526b1c4ad0931) (w 0x12d45b74d65859e 0x14fc063853896df 0x31e62568c789acf 0x1e661dc87990be1))) (w 0x23aa427c84f0d75 0xae41a948eb928a 0x1b9c51985cc9ad3 0x1467)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(41,792727552393306248),(59,1360113478899417105),(75,1425454),(91,65289816507438526236926088),(93,116560246309013),(103,64383048328715367900954771),(111,7708172398800220013494626989596701),(131,15705358563),(164,119859250954395),(165,7822338331537795268742),(182,13208413754460270772294),(202,9187573055923462873301),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194621209362531),(232,1080992019110232241),(233,10847144907794660253702),(234,10847144912192706764806),(243,819750800968704134),(244,1089973376486105234),(245,1035927981128999046),(261,136905573990569),(272,11252964273515818975266),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(281,1508769654561849426),(282,1053937981860438154),(336,963152109616575732607795412998),(337,282280554095039643588122443794),(338,11289920815357093109778),(349,837769598330101906),(350,1089971177462849682),(351,1117027414004367540),(371,284756435538809090376894529542),(383,1062978719843696715),(388,1000289707586632952700958244898),(398,1094477526137757862),(413,1026942225773822109),(415,123709554401361),(418,1562782060006162458),(464,14794739153262386675778),(479,3039360),(510,12175328519691929477130),(528,130306826453197),(555,111225898279992692725637137),(575,12470404365078758055954),(576,34458149440711615975153682),(577,12470512453668838203410),(596,4237315833064303522959802078134545244209348674),(608,73752592536779443454320793),(619,73752592532275843088703636),(620,13356005721448725102666),(649,1121521666105114777),(654,9150634522432981614804),(665,8154447284909110681770),(685,2515266406971510306941989988876316),(688,616567287988934789903635087562),(705,1135030266232520860),(706,576493741612089370),(722,194620672491619),(723,194621209395299),(724,16242262243),(726,1135041812513849524),(727,16242229475),(728,1859759),(739,96718677800186443045756969),(745,1049465721267609810),(757,7627077366491404415415201427030088),(758,13282196222757367775272),(759,13282196226605859799080),(760,12618090917005437370455),(767,1080992019110232232),(768,1117020816129196200),(769,1117024664621220008),(772,1085481871217631337),(779,12987485179385918226512),(782,576511335945879578),(784,1135043461982863540),(795,2271899778577775247328590166507581),(796,2515288693821595292415957181939756),(797,13429788193594314162220),(803,4722884453457749278807),(808,1135039063399416012),(809,1135039063399415980),(810,1080994218401956012),(831,8634067138825179275468),(860,13724918087124272185396),(861,7627107077052457967525339046019156),(862,13724936103172250435636),(868,76473745650164372365574357),(871,1135043461982617785),(872,1135043461982617780),(873,837771247731761298),(874,134704738697353),(910,3539072),(921,14351864145614343323654),(922,3121521),(923,14499438098204019736582),(924,14647012050793696149510),(925,14315123789751604543522),(926,2312442300355490579888528234397714),(927,14942159955973048975366),(928,15089733908562725388294),(929,15089887040847405711394),(930,3449143),(931,2941239),(932,3514655),(933,3547451),(934,316950433158366403938015133756),(936,1117015865104793657),(937,3547423),(940,14499591230488700059682),(941,14647165183078376472610),(942,14794739135668052885538),(943,14499591248083033849922),(944,3187043),(945,1139547611231617208),(946,3186983),(948,1121530462735106249),(950,972895730502123655),(951,3186987),(954,3350827),(955,3383599),(958,2482304),(959,2744623),(960,11179303431549678649392),(961,626472924366164552817562976456),(963,3186995),(964,963869287847886934),(965,1697887849535553558),(967,1400645325454360590),(970,3547447),(972,34760417753075723381850126),(973,8486515702034347999432),(974,32644945066126123295170586),(975,9335174027911947329752),(976,1612413468148555846),(979,3350845),(980,80273610948675),(982,11843386224801097678908),(983,1445681871819423758),(984,3547457),(985,14020628948305098539068),(986,13208891140419489685574),(987,76473745632148873740386504),(988,14647165200672710262850),(989,75264598406563314047271062),(990,14942313105852063088706),(991,15052993570294320398402),(992,1139536064882999453),(993,8412701696994047139994),(994,3318091),(996,4722780864068645773341),(999,1558296054712582203),(1000,3514703),(1004,3187027),(1005,12619077197077225750535),(1007,1666447868389384242),(1009,1117027414004408500),(1011,123709823844433),(1013,2028466291749516060052333485178886),(1014,2434149150677748508063339809095720),(1015,3039579),(1017,3514715),(1019,1666447872617250931),(1022,1035908187906162790),(1024,2515288693821595292415957181939761),(1025,1089988771796639923),(1026,3285347),(1027,1089951383434608754),(1028,1080944184179867760),(1031,130307229155533),(1033,626471413208890032881827225804),(1034,11585073225236054728730),(1037,702641815480746012),(1038,13318999627365622546498),(1040,3383659),(1041,2973999),(1043,3481963),(1048,1085486271882215624),(1050,1116972981198831736),(1052,13651153631026661179442),(1054,3022976),(1055,34714232180086052712446159812967899255549509206050),(1056,7302553858654636807934968194465862),(1057,1035929630799093894),(1058,3039535),(1059,3039595),(1063,4192714342501109059612010883309064809450373186),(1065,1053922586415644778),(1067,6789090952341408063623),(1068,3449209),(1069,1288079525166628878),(1070,134156726853715),(1071,136355885326525),(1072,11806479192865622130736),(1074,986403780672577675),(1075,576517383058546770),(1076,1139544862318362829),(1077,9335137994166656245969),(1078,13872496542763753201752),(1079,111225898334040836526440525),(1080,1414163272303001629),(1081,76171477315282266889027794),(1082,122408203798455938494070850),(1086,139103322202320),(1087,13577380167729594302541),(1104,684627416971264024),(1105,1121529912375042229),(1122,1085492869623152855),(1123,118210788769875),(1139,8265136760399987286172),(1140,118211795427475),(1141,819754099772031030),(1143,837749804301860922),(1145,80273610948672),(1146,4722776358269995270214),(1147,14315123807345938333762),(1149,981864992377716826),(1151,1008886590141939808),(1153,1414228693312036890),(1155,1135041812513890484),(1157,12322906983029065572432),(1159,4722848424660730306640),(1160,1035943925054292115),(1162,133605831188693),(1164,1135006073687965820),(1165,8966176069101918019757),(1166,123616834470152191827386402),(1169,13208413748962376736809),(1171,1094498968963268755),(1172,2434178864865468816033824912195636),(1174,1026942225639629000),(1175,950328247362216010),(1176,76171514204269013099806900),(1177,8892375593004521857169),(1178,7505387898412236316570225952514146),(1179,1094493471136735379),(1234,1117010363989803073),(1280,1094495120471548102),(1281,1612413472376422503),(1282,95667176218673),(1283,1504264404458881094),(1284,196819561537603),(1285,196819561537571),(1286,125359158403281),(1287,1558304301049856026),(1288,3383655),(1289,8929260079443331440723),(1290,9150621011627119288416),(1291,846779546229465235),(1292,102816283074587),(1293,1008908577555570715),(1294,1026940026482163865),(1295,100616656593031),(1296,1035947773545725979),(1297,3506304),(1298,2842752),(1299,2351232),(1300,3383424),(1301,3088512),(1302,2842959),(1303,113643749955257344559947801),(1304,576514084792107088),(1305,316949223900487379383126261798),(1306,2028448957264014187371642338213922),(1307,576527280542253112),(1308,3481959),(1309,1914086473058533414),(1310,69519986937908557633470598),(1311,4722911482203815600216),(1312,100617260548153),(1313,1094495670428688586),(1314,1026940026280878283),(1315,3023183),(1316,576522881690370096),(1317,4722911480553876881456),(1318,584376615431939793531317059724),(1319,1094475876802961555),(1320,11142297321521979711530),(1321,1094477526137757846),(1322,1661854653933240334),(1323,1094478076094898346),(1324,2547840),(1325,1121530461929537689),(1326,3440768),(1327,8929061901822569136274),(1328,8412683683694915035271),(1329,11142315338119512449038),(1330,15033565249),(1331,1094477525801844870),(1332,11437526296992653131814),(1333,8633918497494601515146),(1334,13577348635934796931113),(1335,14020088512500382261301),(1336,123709555384477),(1337,118211527385238),(1338,2170465435547780508135207559380998),(1339,139104596893867),(1340,1891538234929102862),(1341,995363693812990016),(1342,1026944424864342170),(1343,2028478672963555933725056765018140),(1344,1121523864993988761),(1345,1121523865665077401),(1346,1139547611231568050),(1347,851266649557827642),(1348,1139513522008596634),(1349,6752269523437428572296),(1350,3514721),(1351,3481935),(1352,132506252411081),(1353,123155503915032),(1354,1035946675981140168),(1355,3383643),(1356,3416379),(1357,8264992611671437213754),(1358,123157785616442),(1359,1135030260057505857),(1360,123159933100122),(1361,707150362641645626),(1362,1094495119531794579),(1363,1134987379708313724),(1364,70374113460238),(1365,1139536065151606984),(1366,3481903),(1367,139103590367388),(1368,16980418780),(1369,9335065931624279081170),(1370,3449175),(1371,824256049930616982),(1372,247615514018863101733507317766),(1373,576487143736918030),(1374,3547439),(1375,1544761063621574670),(1376,2810191),(1377,1040432131183337622),(1378,1139536064883155144),(1379,9150593984536427307062),(1380,3416445),(1381,11548112178695171801122),(1382,1121496924475826326),(1383,16980418748),(1384,133606032556210),(1385,16309330098),(1386,846779546229497995),(1387,103366643826827),(1388,986407080079573139),(1389,118761685926023),(1390,1139547611231699122),(1391,1022603762376592208827599511626),(1392,3416411),(1393,2842967),(1394,16644055165),(1395,9335174030110500782264),(1396,1139547611231748312),(1397,16644055153),(1398,136354475286653),(1399,16644833409),(1400,2941271),(1401,837771247530205330),(1402,1134992872366907451),(1403,1089990962430238784),(1404,120960977158219),(1405,13208413754460270542886),(1406,1094503367748329685),(1407,8634085096041432768608),(1408,133605831123122),(1409,8080597228530393317516),(1410,16309330130),(1411,930969599633468175431185702961),(1412,1035923583082487942),(1413,1139544862049927341),(1414,16711983288),(1415,1117018616703426774),(1416,842274297670213779),(1417,3481969),(1418,316950433453554853060027416641),(1419,94905289007684416478355482),(1420,3449203),(1421,1053962723422060682),(1422,3121515),(1423,65289669010057027776749704),(1424,4722911480553876947000),(1425,102816753819802),(1426,2028448957264014187361744988487686),(1427,16616688732438838669006218255830958086),(1428,1035923583082487945),(1429,8634067138824306376842),(1430,3416435),(1431,11142315338119445266446),(1432,1117021357562339383),(1433,11437445227251558137903),(1434,1116976274834137143),(1435,576519582350270493),(1436,1008875042450677819),(1437,114852675792889122835365948),(1438,13208332681418425950255),(1439,139104060407925),(1440,1139544862318485724),(1441,9335079442422691348680),(1442,8412526043962317013138),(1443,68916704763853643288092819),(1444,7969930299079226622057),(1445,136905572950073),(1446,13355929156954310008879),(1447,3416427),(1448,2974007),(1449,139104060145781),(1450,35063092006408789468790858),(1451,1950091627960090666),(1452,1139545411738575036),(1453,1612416766616289350),(1454,1053958323832209555),(1455,1080943079768596527),(1456,114852675792884724251983932),(1457,102816283836459),(1458,1116927895785627673),(1459,1035946125889290374),(1460,1094495120404332698),(1461,111225898334040836727767088),(1462,3449191),(1463,8412728729038447386824),(1464,1058469622188753101),(1465,702630265642000443),(1466,1026942225639637192),(1467,972895728220422279),(1468,120410617782426),(1469,1013428127954157718),(1470,1103507267595632840),(1471,4722929494952654798896),(1472,1026944424662982860),(1473,1121521666642092236),(1474,1116994424494465176),(1475,1090000867967975594),(1476,76171514204269013838266580),(1477,1026944424931451080),(1478,1558304301049856059),(1479,1053968764360220736),(1480,31435871654542306642804758),(1481,833265998635532440),(1482,75264635363109006095352008),(1483,1914089222441615402),(1484,1914056233065988110),(1485,8486326530506415587462),(1486,69519986919883712622649478),(1487,16617155289764583561958767352223170594),(1488,9003105606939157643476),(1489,1026942225304133832),(1490,1013428677844312214),(1491,1085492869623087313),(1492,9298280542513307254996),(1493,134156726853683),(1494,1094477526070509718),(1495,15101264077),(1496,576519582350270546),(1497,1094477526070542490),(1498,15101296841),(1499,139104060383445),(1500,20106703344301110340738612848971055138),(1501,1121530462131003561),(1502,16912490593),(1503,1139539913039519898),(1504,1094478076094898330),(1505,1121530462063894697),(1506,1094498968359362743),(1507,828762948898046099),(1508,4722929499351238246456),(1509,15101239504),(1510,9335169527061367455956),(1511,563003285842837578),(1512,8929206035155875668169),(1513,1099011915513651410),(1514,1053963273782313164),(1515,1396163716999209010),(1516,111225898334040836727963745),(1517,1121529911972421813),(1518,9335151509363786260680),(1519,3473536),(1520,576522881959002192),(1521,73148646153823890047664332),(1522,1026944424662892697),(1523,1540294300318351379),(1524,134702725243050),(1525,85772108693528),(1526,12765709902292852490266),(1527,3408000),(1528,576527279736946744),(1529,111225898316026438285271081),(1530,28723617905),(1531,1099011914909311159),(1532,576510784042319914),(1533,133604756594739),(1534,576491542320398358),(1535,1121521666105204940),(1536,14462706747891402465286),(1537,2744448),(1538,70373710807054),(1539,5132066197314388150353245138157755),(1540,576529479565541436),(1541,2629760),(1542,15101296729),(1543,13577380161132188934192),(1544,1396217593001820182),(1545,8855486620552901755047),(1546,13577380161132188991585),(1547,61057026490673648194666635),(1548,8966176068551893532811),(1549,12322934004627232448586),(1550,1139544862318100653),(1551,463043376614634570411462582354),(1552,576493741612023834),(1553,3121280),(1554,576529479565672508),(1555,576509136654090295),(1556,576517383058546710),(1557,916177787583101432530488442964),(1558,626472924476876542457211945160),(1559,576529479565672540),(1560,1540287703315832914),(1561,4722929494952654897212),(1562,2028466291749552949036881277018130),(1563,1540350376485249106),(1564,1094477525197996179),(1565,8929264583050610270409),(1566,1540279456911474713),(1567,623996742240588306150480822446),(1568,13355924648406880313355),(1569,183632468197446),(1570,3514711),(1571,1139547611231781084),(1572,157231907782663),(1573,4722929492202868973627),(1574,8966176068551625236614),(1575,1012672734756945604285477224482),(1576,576493191252230170),(1577,616567892894588977933727752392),(1578,1121520017039089872),(1579,8486331036855090659496),(1580,9187573055923462799573),(1581,1094495670428213395),(1582,9335151511563212128465),(1583,1089990971155439762),(1584,576510784109502506),(1585,1103484725191131290),(1586,623997044361412295409798979800),(1587,9187564034979104710865),(1588,9187514500331140169928),(1589,1062978718233084003),(1590,1414180314733232170),(1591,9335151511563212128460),(1592,1540347076943732806),(1593,7674534665130284777607),(1594,2028456387322249135360833805762570),(1595,1558314197728321565),(1596,981904030141407383),(1597,70729097265498520043225259),(1598,262474119589653374185372729350),(1599,134156727500883),(1600,123708816728209),(1601,2028466291749516060051783729364998),(1602,73450729886136926427529384),(1603,576522881220706392),(1604,4722911482202137485337),(1605,145657470096019569166547312004427082432546),(1606,106390195055573522593783888),(1607,576511335945814042),(1608,623997044472097264001439473880),(1609,972895731106373785),(1610,828762948696940713),(1611,120960976576539),(1612,76171514204273961640591561),(1613,15200693644017212915800),(1614,123709555286215),(1615,940873120095320660024565923891),(1616,264950604278852041718247383122),(1617,8929215044004330766538),(1618,9335169527061703000269),(1619,4722884447410435317786),(1620,1139531666299707580),(1621,1139544860908806301),(1622,70428452361209932601024662),(1623,1121523315305160857),(1624,1932092624492707862),(1625,247615514129584100224161562642),(1626,13318846477486608433158),(1627,34760602292582301121052759),(1628,1121530463137489065),(1629,20771479616325677961960456857401491490),(1630,1288079522683576334),(1631,1080994218402029740),(1632,5050916749138479490110685816955084),(1633,12618090910408166268950),(1634,12618090910408166268998),(1635,1558314196654506013),(1636,8965964399367460831366),(1637,950329897300754523),(1638,103366642786331),(1639,66498742345067553988214924),(1640,968389378673074311),(1641,183623811153947),(1642,12766651151866193903690),(1643,626471110239484295984830455961),(1644,13466573562360965169186),(1645,9335169527061367455961),(1646,931042135440921994812029796393),(1647,114852675792886373922201692),(1648,118761684885575),(1649,174245343505405999321032553800880154443810),(1650,8929206035155875692742),(1651,972895730301067417),(1652,1139544311555596466),(1653,1040432681274646678),(1654,183624683593798),(1655,1139547610225058000),(1656,222108463186019),(1657,968389381894381703),(1658,100957481266341228285886534),(1659,7674768884196946591880),(1660,33615965075103633936962293803352315611877976113218),(1661,118761685434439),(1662,1630361895557636173),(1663,13318999609771288756258),(1664,1040450275608510665),(1665,940873120095347694268727517276),(1666,626468389012561405766419038346),(1667,986391685037965469),(1668,1135043461982617789),(1669,1040450275608019079),(1670,8929066404872709161106),(1671,1396214294534086678),(1672,846779545692643467),(1673,1058449279075721355),(1674,63475173277808086433841299),(1675,990912328638898323),(1676,8929282601297611768013),(1677,574474002033400409435051335854),(1678,1085492869623152852),(1679,1139547610493149365),(1680,623995835435588178280642674888),(1681,1139539913106481325),(1682,1139544312226742453),(1683,8929070911221921120426),(1684,76171514204266814009647305),(1685,1117024664621359281),(1686,576524531696156754),(1687,4722888963655520280658),(1688,599231896087867832412541731028),(1689,842273746773524627),(1690,2974031),(1691,1135041812513849533),(1692,20771641895413477735266988153133924386),(1693,1121523865061089449),(1694,1121523315305275561),(1695,7969822195092963901585),(1696,914325292021031050),(1697,12765561280206010277917),(1698,116009685147786),(1699,846779546028163211),(1700,1360181098931675150),(1701,1013428126947156118),(1702,9150404751430072582169),(1703,94018647244934),(1704,20771641885508748347590385332159676450),(1705,1058448728715903115),(1706,117269494144196338226946082),(1707,14942272563556993163270),(1708,12214607926),(1709,1026944424931295389),(1710,122105197422654854925770786),(1711,986391685037899933),(1712,133605831155925),(1713,981904030141407378),(1714,1139544860908757171),(1715,120960977551507),(1716,1094478076094660755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563651,get4 s2563651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ae0b580b902dd 0x35b6125824d0e2d 0x35be15786c30d41 0x13626b8c6d90e05) (w 0x3141a8485d90ba 0x49c58b4d7386aa 0x1d4428688b0962f 0x2b1429e430f861e)) (q (w 0x324664886ee9aeb 0x2e265c48d211729 0xaf2690c29115ad 0x351427042bd85a6) (w 0x1e041304d7789b6 0x2dac10d8a548f03 0x35e617b835894ab 0x69a6bdcc5f09c1))) (q (q (w 0x12bc5d14d7d8182 0xaea5d1c5410a7e 0x35fe353869f05a6 0xc026c0c22d1a19) (w 0xc3c4a14d8383c6 0x36162d08614861f 0xbf2411c8230c25 0x2c240da81fd03d2)) (q (w 0x9dc4414d8794be 0x362e14e86929b13 0x1cea6c6cb0d13b9 0x2af412e476f8ede) (w 0x364614e82e89b1f 0x364e1f483df09c1 0x16926cac2590681 0x1c3469b4d978396)))) (q (q (q (w 0x33ee2728cfa9a6f 0xd4a6ccc56f0a7d 0x11043384d059a0a 0x126c257853e9b37) (w 0x13cc5174d9d90ca 0x367e257849a945f 0x35d26d0c1cb137d 0x159e1d285671952)) (q (w 0x32a614983650681 0x18426bac64f0e2d 0x1a426d1c21b0b46 0x1afc5fb4da58b46) (w 0x18941a482ba9b4f 0x1c44389841f059e 0xd243124da98c86 0x36ae38887130a62))) (q (q (w 0x14fa299c70f0a65 0x14cc38a8dad8696 0x1b4c6d586190c36 0x2ffc1f48ba10de2) (w 0x1a7c0648da9075e 0x14ce6b086bf0d42 0x2e8460385070661 0x17046c682bb1b56)) (q (w 0x358429981bd036e 0x1a7c0648da90dae 0x1c4a299c6bf0d42 0x16fc5a2864506fe) (w 0x82c37786d3059a 0x1a7c06485330de6 0x237a299c6bf0d42 0xee421e46198302))))) (q (q (q (q (w 0x363622686728c37 0x250a3bec77d04c5 0x3b42674da19b42 0x25cc0c588849b53) (w 0x36ae0558a6594ca 0x26f46d7c18d12ed 0x36ce044843a9b63 0x22ba6dacb33012d)) (q (w 0x80c3784db7830e 0x36ee39789f89b73 0x30526dec44b0875 0x2d5c38e4c158e5a) (w 0x201a6dfc36316af 0x201e4ec800d0012 0x257c006800911dd 0x28b6516843a9b83))) (q (q (w 0x10ea6e0c00f1b81 0x12ec15f4a47948e 0x169a6e1c7170e26 0x3c4794dc58ec2) (w 0x371e4bb8009001a 0x37260f080f50605 0x1b3e3508b010d9d 0x372e4bc83b912dd)) (q (w 0x349a6e6c2d506a1 0x12bc24c4dcf86fe 0x2d665ac82be9ba3 0x195201bc0370231) (w 0x1c4c11a842b0cb6 0x1c426e9ca770e2a 0x19742d44b0b9616 0xb346e645a98bb2)))) (q (q (q (w 0x80c0fe82669b9b 0x18865ac86209bab 0x2d662a4854b11c9 0x1a826ebc1a30605) (w 0x19845b34dd98b62 0x377640681be9bb7 0xfd421c4ddf8e86 0x378e1fa843a9bc3)) (q (w 0xc0a6f2c49316cd 0x19640834de783c2 0x2ebc2c34de98cae 0x1afc3894deb8b32) (w 0xfdc1f887ea9bdb 0x37c621586549bdf 0x161a63fc6a918fd 0x1c522c3c3a3074a))) (q (q (w 0x3fa6f8c7131be2 0x99a6f9c4df15b6 0x37d614381d9011a 0x37de22e8463075d) (w 0x1bc437983e91825 0xe9460986f69bf3 0x37ee6fc85ad096e 0x7d41638417173d)) (q (w 0x1c14381866d047e 0x14fa5cfc7210cde 0x37fe2028dfd827e 0x9d4700c5dd0cdd) (w 0x381601d81189c07 0x381e2668ac10871 0x1a0a6afc3811abd 0x19643004e098bf2)))))) (q (q (q (q (q (w 0xdec38946018d06 0x2e9c2ca4e0b8d9a 0x383e1fa852c9c1b 0x3022708c465075d) (w 0x50429e4e138d52 0x339400383ca9c2b 0x18a45f04e17893a 0xe0c38a4be18e42)) (q (w 0x386e10d86109c33 0x1cea70ec77f04c1 0x17cc1d747878f0e 0x388602f814c9c3f) (w 0x2bb44e4872913fd 0x2ef454f897295db 0x1f041c2871a953f 0x168c51d8bde977b))) (q (q (w 0x323e0938c8e9477 0x388e4b484f3114d 0x11aa712c4771a85 0x27ca713c3a50752) (w 0x20dc3364e2987ea 0x38b606384de9c57 0x38be26d83df1529 0xc0417d80c103d1)) (q (w 0x15c432a871a9c63 0xf9c020471b8752 0xd407b811c9c67 0xe8c5f28a909c6b) (w 0x136c1ef86f69c6f 0xe5c1d987ec9c73 0x15403947ed8b6e 0x29f62b28a7c9c77)))) (q (q (q (w 0x47a71ecb810b39 0x144c1968e3f81a2 0x2dbe2818b6e9c83 0x34da63cc4d518f1) (w 0x1546a04d378976 0x304e2df8c129a83 0x2daa499c45f1265 0x3c5a24b6b8e42)) (q (w 0x2cee38f8b3a968b 0x379a5b0c72116c1 0x140466b4de781fa 0x2f461f18bd099af) (w 0x380a64cc3a71931 0x142471c4e038e4e 0x21ce58288729c73 0x24a2364c3ad0d91))) (q (q (w 0x1cb45ec49298b76 0x159e1d6856697b3 0x2ef26fccb0d1bf1 0xee43f64bbd8376) (w 0x28fe3938a3e8fdb 0x2f22720c1bd1c81 0x1cb46434bc98e3e 0x33763938cdc990f)) (q (w 0x354265dc5b91975 0x16e469c4d518b6e 0x2ee62db8bb89a73 0x2c522b0c50f0ac1) (w 0x140484b158e3e 0x15ec66b408f811e 0x32363918c8c8123 0x340a43fc72110fd))))) (q (q (q (q (w 0x2c6c04cd78e4e 0x36063928dbe9a07 0x33e252ac72114a9 0x92432a4cf98e4e) (w 0x37064af8dc09b7f 0x1b4658086d10d41 0x172a668c02319a1 0xee42e64e438b46)) (q (w 0x391e40685a69c8b 0x39260f480071611 0x1382725c3b913d5 0x78c6fc4e4d8796) (w 0x394606386a69c9f 0x394e3ac8797063d 0x39564f585dd13fd 0x17b272bc44b137d))) (q (q (w 0xedc3f545ed99fe 0x279c2ee89fa99ff 0x278c2ee89f09cb3 0x150c7128a7a9cb7) (w 0x3400788349c4b 0x185272ec9dd0012 0x2fc0a34e5f87ea 0x2fc58482f89cc3)) (q (w 0x3e417e42f9800e 0x399615a86ce9cc7 0x2d8a733c64b0e2d 0x11dc3474b638242) (w 0x192c3108c1c9cd3 0x30762b187168c43 0x136a735c5771701 0x7ec18e45318a62)))) (q (q (q (w 0x1aac4f04c85990a 0x201a736c9dd13b2 0x3c41a8aa70d56 0x201e7368009001a) (w 0x2a9e13382f106a1 0x24006800f0351 0xa9c5a24e6d8b7a 0x39c600781a29cdf)) (q (w 0x27d2739c44d1131 0x1e8a73ac9f90d56 0x17c0a347a38eba 0x1b8a73bcd7306aa) (w 0x8841404e798bba 0xa06247869e8443 0x14fa73dc48f15b5 0x11b46494e7d8282))) (q (q (w 0x39fe62284d29927 0x3a06737837d06a9 0x1cd65b0873516d5 0xbf2740ce8106b1) (w 0x3a0e15a831d0052 0xa40ed8e6f05f9 0x138c1ee8b749d0b 0x11345b543dd89be)) (q (w 0x370c65f82be96eb 0x14d473b4cbf9be2 0xf941f186f68a6b 0xad415385ac9cef) (w 0x3a1e05f83588b5b 0x3a2665f824d1b85 0xbf2650c4771941 0x308c59d4e8b81f6))))))) (q (q (q (q (q (q (w 0x31fc3834e8d8e3e 0x1fcc4318c7f8a56 0x1b82747ca231452 0x1c7c65d8d5109e2) (w 0x3a4e14e82ea9d23 0x3a5619283291cd9 0x2fda74bc37b06a5 0x1ebc1ca4c6398c6)) (q (w 0x3a661df86928f5f 0x3c006800910a5 0x89c6b9485393a2 0x3c00481a49d37) (w 0xaa615482fa9d3b 0x298a74fc12311a5 0x1a42411c21b1046 0x211e2d18e1b108e))) (q (q (w 0x211412e4ea1853a 0x1afc37848458d22 0x3a962d189ae9d47 0x3a7a753c3f51351) (w 0x2d441744e9f8262 0xa742d181cb1c36 0x1054252881c96a3 0x1a441e981f70bde)) (q (w 0x172c2e786150d2a 0x168c10d8b5104ba 0x1e444138a39155a 0xa74174878d165a) (w 0x36c456478d8396 0x72c5c8479181da 0x2d4606c84de903b 0x34007800911fd)))) (q (q (q (w 0x229406e893e9723 0x36c45b47918f22 0x34008493f8396 0x2e464de8b909d53) (w 0x3400780090ff9 0x1dfc21d47fd939a 0x363c38e477f84be 0x253c0e589e89b1f)) (q (w 0xf6c1f18a00929f 0x3aae3908bde9403 0xee4756c089087d 0x3ac607682ec9d5f) (w 0x29a42e586a91755 0x21643a28b6d0dc6 0x3ace0c289729757 0xbba3a3c7470b95))) (q (q (w 0xb240d54eb58536 0x3fa75bc5bb03e2 0x2c002832d064a 0x2a7c3668aee81ff) (w 0x216e044885a9d73 0x5a40b2806f0afd 0x3af60c288b09d77 0x362a75fc07d0e7d)) (q (w 0x16fc3774d8b88ee 0xfd44f14ec18b86 0x3b0e21e843b0772 0x3b165af8a0512f9) (w 0x298c4a481cb13c5 0x21844bd4ec784c2 0x36ec1ca4ec993e6 0x80c1474ecb90c2))))) (q (q (q (q (w 0x1cbc39589f69d9b 0x3b463148e1a9d9f 0x29c0528205051d 0x3b4e0c288b6840b) (w 0x8d276ac2b50d45 0x2e1276bc5b10c46 0xd142964b858372 0x94c12680a69db3)) (q (w 0x3b762a1816a9db7 0x1ef276fc72512dd 0xdac6274ee18aa6 0x21be227886e989f) (w 0x3b8e2aa85530f7d 0x1b446a2823117d1 0xad45e28a53063a 0x3b82529ce6517ee))) (q (q (w 0x3d41804ee18aaa 0x1a147184ee583ca 0x3ba640581be9dcf 0x3bae35586b71bbd) (w 0x1d0a6b8cd710b21 0x1c12776c3130616 0x59236dc66f0db6 0x4e41a94eef80ca)) (q (w 0x1b8c37f866e9de3 0x3bd641386109de7 0x1cca77bc18d12dd 0x14643794ef9825a) (w 0x18a477a8eaa9df7 0x3bfe0b88bfc9dfb 0x3c062cc85731bed 0x32045f28f038b3a)))) (q (q (q (w 0x266444488d11e0b 0x26740c6818902fe 0x3632456c185115a 0x2c0424c4d8d84fe) (w 0x182c2964f078d4e 0x2b8463f4f098e12 0x7041334c7f9592 0x3c366fb859c9e17)) (q (w 0x40a787c0e90e65 0x109c5f24f11819a 0x1af625286bc9e27 0x1f7a78ac7650e75) (w 0x37dc2cf47df8d52 0x166278bc5190d96 0x5ba78ccd1d0a1e 0x14446fb4f1b8972))) (q (q (w 0x1c5278ec5990b36 0xa742c24f1f8d7e 0x3c8e3938e789e43 0x172c2e783d30bdd) (w 0x98c0bb82ee8bdf 0x3be60948ef89e4b 0xd9c0e481c30e76 0x31441a08ca91e4a)) (q (w 0x1c743a58795157a 0x3c3e0718f0e9e4b 0x2d5a793c4f90b21 0x3646084b578436) (w 0x3ca65c1859c9823 0x166c2ce85771705 0x1a4435e86949e57 0x1d8442885a50d7b)))))) (q (q (q (q (q (w 0x1a42796c73b0e86 0x202c0d585a50d5e 0x3afe0418ebe9e5f 0xaea798c21304b9) (w 0x1b1438a42bb8192 0x302e60583949e67 0x166a1dfc3bf0d21 0x289c0bc4f3588ce)) (q (w 0x16647898cda944f 0x1662789c5630b36 0x4c463f4f379556 0x1b3c17e4f398a92) (w 0x4c44818f388d9f 0x384622f8e109207 0x37ea79cc21b0681 0x1c4a6fdcdf905a6))) (q (q (w 0x1a5279dc2d905aa 0xfa40e84f3d8b46 0x1f020e8c7631d46 0x1d8c7518f1f07d2) (w 0x17fc1f486f29e7f 0x37c268fcd1f0d9a 0x3d060dc86cd059e 0x18ea674c2ab19d1)) (q (w 0x105431d4cd999b2 0x3d163668df09e87 0xcac2f9851b0ded 0x2fbc5a786149e8f) (w 0xbea7a5c5a31e93 0x38027a6c2cf05aa 0x2c1e39585dd160e 0x16625a6c3f51699)))) (q (q (q (w 0xc8c71f4f4f9706 0x3d4e06c8a269ea3 0x20e2456c8ad12dd 0x29641774f5588ee) (w 0x34461168d1094b3 0x375a7abc13d1d01 0x39bc0078009001a 0x1ce43a781369baf)) (q (w 0xe5c1cd84d2826f 0xdd63d183748e9f 0x2cf23d1c5490e0d 0x22404b4f598772) (w 0x24c649886f69eb7 0x1bca7aec4bb0b59 0x1c844e14f5f9a6e 0x12d41f4851e9ec3))) (q (q (w 0x302228fc6f30de2 0x2241314c098a92 0x3d96044825e9ec7 0x353659a8d4d1149) (w 0x2cd659a8b651151 0x1bca5b2c00d1d39 0x2e8274ec6cd065a 0x340a34f678d7e)) (q (w 0x3645664f69801e 0x2aee0e58aba959b 0x3dae145828d1689 0xbf419383231bad) (w 0x31ee63d83509baf 0x3db644d83111101 0xbea607c275181d 0x1ec4424f6f8346))))) (q (q (q (q (w 0x3dce2a48bb09ee3 0x35a7bac0890879 0x2ea05cc0b9097e 0x35cc0a340bb897e) (w 0x2ec44c744bf86aa 0x25ba7bbc39b130e 0x375a4ccc9990e62 0x387430d4dd79cde)) (q (w 0xa442c24e1d8396 0x399e1c28e669ef3 0x1b827bdc21b1841 0xc027bec5bb0b6e) (w 0x97a7bfc1c1060a 0x3b44a04f81867a 0x4ac5924f83932e 0x1c1c20c86369f0b))) (q (q (w 0x8a474046378e06 0x3e2611483549f0f 0x3a5a7c5c06d02d5 0x3aa27c6c00d1cde) (w 0x47a754c009001e 0x1bc0b340bb8176 0x3e4636586f29f1f 0x38827c5c3851f15)) (q (w 0x59a710c4311ad6 0x45a7c9c56901a6 0x69c7b74f9581a2 0x34fe1938d3e9edf) (w 0x3e5e0ce819b04c5 0x3e6632283851bd9 0x3e6e19182ab1cc5 0x363a494c3d71251)))) (q (q (q (w 0xc9c6754f9d8422 0x3e7e1598ef099d7 0x3e8609e813911fd 0x1f023c7c78f05dd) (w 0x3e8e08d811707d6 0x9527d2c0650149 0x1906036822b0c82 0x5aa7d3c5ad0de5)) (q (w 0x5fc46a4e219c42 0x3eae1dc816c9f53 0x14aa793c4471e4d 0x1bca173c52d05ce) (w 0x39127d6c32d0d86 0xee42e74faf8396 0x2d6e5ad86f69f63 0x23ae47583111cb9))) (q (q (w 0x34004800f1035 0xcbc2fa86f09037 0xe141c18dc09f67 0x3ede069811a9f6b) (w 0x34004800f1011 0xa7423b86949f73 0x274c4c88a349f77 0x7fc5944a35921a)) (q (w 0xe2412781669653 0xa746ca8d90849f 0x1a8406486d29b2b 0x19c0514fbd8d3e) (w 0x1cfa033c1110a26 0xc8209ac133026a 0xa4417743219596 0x3efe2388b249597)))))))) (q (q (q (q (q (q (q (w 0xad44a9821b17f1 0x33fc2684bf98522 0x6044664cff899e 0x31b610d8c6c9f83) (w 0x14aa7e1c3f30fd9 0x3f1623b8cc302e2 0xfee09783fb0a5d 0x2d927e3c13d11e5)) (q (w 0x3c7834fc9848a 0x39e44b44fcb968a 0x3c1a7e6c96112ca 0xb743504fcf968a) (w 0x1cb439189f89fa3 0x227452a88969fa7 0x259252ac883112a 0xec2344d899b12))) (q (q (w 0x3f5605380a3083a 0x25f27ebc0ed1a1d 0x22a27ecc8bb032e 0x371a0c3c18d030e) (w 0x39b47e74fdb8706 0x2447d4fcf801e 0x3ee27eec00f001a 0xee44f24fb993aa)) (q (w 0x3f764d68fdc9fbf 0x222a754c8911d51 0x9dc1304fe180f6 0x3f864d9888b1fc2) (w 0x3527a6cf4d1c61 0x12f60b2816b097a 0x2e827f1cb4515b9 0x16ac5294fe59ac2)))) (q (q (q (w 0x3f9e0118bac94a7 0x38541a985671005 0x2d9a2b3c1410ade 0x200e18084e3005a) (w 0x3fa64b581311371 0x27dc4fc8bc913e9 0x2d140048b9a9fd7 0x340048e709fdb)) (q (w 0x3fbe35f8df89ce3 0x38aa7f8c2d303d1 0x28fc6438a290dfa 0x6aa715c44b0bba) (w 0x4944ac4ff384da 0x7e47294ff59196 0x2f1e0788bc69fef 0x2c2222bc5dd08ad))) (q (q (w 0x20dc339402d805a 0x315c7248e309ff3 0x27b473a8da49c93 0x168c49a4da593ea) (w 0x3fee3148c2e926b 0x26ca40dc8d91035 0x109c76d4ffd96c2 0x28fa328c6530ca2)) (q (w 0x1ec44d4edb8d56 0x2e616f80b89fff 0x3ada16fc2571d89 0xe047da4eb78336) (w 0x36363978d8c9d8b 0x318a50bc0c1142d 0x1c844374c63854e 0x38063938e0090df))))) (q (q (q (q (w 0x1902793c7291e4d 0x1c9c22b46418516 0x204e2b8881288af 0x17b2694c3a71a51) (w 0x6e431045ed8b6e 0xbe606282f88c43 0x3362775c1a11dd5 0x67c5934cd98b72)) (q (w 0x30263918c08964f 0xd522b3c3810acd 0x2c346fd45358a6a 0x35c63948d709bf7) (w 0x20fa427cf7d109d 0xe9c71b483f8e5e 0x1e8e39187a29c6f 0x204a320c37d0c81))) (q (q (w 0xf8c69448138d8a 0x3bae2dd8eea9a53 0x2dfa607c72f181d 0x1c8c4814b7f8e42) (w 0x27dc6d289e48e47 0x12bc1d48b2a9207 0x35ea595cb1b0936 0x27026bdccd1004e)) (q (w 0x3a9c3cc4da58c52 0x158c5d047999352 0x40062b185949f6b 0x2f2e2ce8bcb0a41) (w 0x255a801c409170d 0x49c47249579c46 0x2fc45e48e549c47 0x15cc78d8598a00b)))) (q (q (q (w 0x401e0c188789e37 0x45a804c17b11bd 0x5ec803500b81ea 0x144468e4beb97d6) (w 0xee44d750078b32 0x403e2688cc3201b 0x29b453785b51bbd 0x186a537c6291da2)) (q (w 0x27a47ff8ddf889a 0x1d3c4c24fff9136 0x236c09389ae8e9f 0xeb47da8ab0a023) (w 0xacc0d34fb58b86 0x2fc48028e58a027 0x267c27988b6a00b 0x40565cf86e2933f))) (q (q (w 0x405e2ce8e33023d 0x22ea7f5d0051fd5 0x7ec7245005a012 0x150c7464e319c62) (w 0x2e7e65d8b9ea013 0x2e92438c36910e1 0x117622e8df71702 0x21ca5d2cd01075d)) (q (w 0x40ea4d01922a 0x67c3ac82a30ece 0x1d6664a8c568547 0x27dc4d184ed1385) (w 0x32560938e0e98af 0x3a2a80cc07b14c5 0x112c30d501b8566 0x7fe0ff8b08a03b)))))) (q (q (q (q (q (w 0x3b6e4c18edb12fd 0x25f20ffc1ff0601 0x229a76dc9791db6 0x2fa280fc953032e) (w 0x3994368831d04ca 0x2fa615a85b11bb2 0x30640838c630da1 0x28f45d64c63856a)) (q (w 0x3ec5cd4a3d856a 0x1aac6044dd98566 0x2c444218d32a043 0x63476d484381e2) (w 0x137c3fb8b9a9a67 0x25bc35587f781f2 0x1efa76dc98312fe 0x3a34482898d189e))) (q (q (w 0x177472a85e90c66 0x19cc33885b71cb2 0x139476d4e5584ea 0x163c72a4e5989da) (w 0x25c27c84f50b16 0x2cb472c8a29106e 0x1fdc62b4e5597de 0x2cb472a8e7513ea)) (q (w 0x13940c3858917de 0x18a480a47f79a66 0x25fc4bd85dd0d56 0x25d447889791306) (w 0xb1c65d4e5592da 0x13d40c68e549cb3 0x28a44318855106e 0x11b46974e558cbe)))) (q (q (q (w 0x197c07c84df13da 0x279473a89f518ae 0x34cc27287f71caa 0x23323fbc1870b12) (w 0x23cc0c08c63027a 0x39947b74c57831a 0x210c62b4d2f8352 0x34ce0c387f717d2)) (q (w 0x36407c84d11159 0xc0c0648a5e9cab 0x25e471589829ceb 0x6344be4edb831a) (w 0x1cca76dcedb202b 0x14ac47b81cd0266 0x28e43f9886f15f6 0x10c2a48a231626))) (q (q (w 0x23cc4b885dd1d56 0x23c44bc898312a6 0x25c0c6896d12ea 0x11b449b84f909ea) (w 0x137c24784e10762 0x139427688ad01f2 0x61c69987f71db6 0x25c47b9897a8267)) (q (w 0x15245b041cd9306 0x197c0c681cc9ee7 0x137c247846d0266 0x139427688ad01f2) (w 0x4ce0c387f71db6 0x90420a81c51469 0x1adc38485cd10c2 0x218c5b686d90dba))))) (q (q (q (q (w 0x28a452e8c090f56 0x13e427a8097179e 0x15244b2836313ca 0x1c2430385c8839b) (w 0x30244318b6d0db2 0x27b45e78a2914ba 0xd8c2a481cd0cbe 0x27e44f289651366)) (q (w 0x123c1d8813312fa 0x3e426f84e108da 0x3b6c27284ed115a 0x4ce0c38d330fee) (w 0x7361aa837f1f19 0xe046888f9f11e5 0x75c6ea831c8c0f 0xdfc0a280571ed2))) (q (q (w 0x8b452b835906f6 0x8a47c647f7856a 0x8a465f41cd839a 0xa9c15a81a71a26) (w 0xe041aa83530566 0x3f1a51ac181119a 0x28d40c088cd0272 0x3e741aa4a358266)) (q (w 0xd4c15981a49a67 0x63451a4dd586aa 0x361e3428d86946b 0x33e276dc7c11f15) (w 0x185c2704f698a8a 0xed41fa8f6901b2 0x10f46de83b11b96 0x4c404481790896)))) (q (q (q (w 0x1ffc41b87490fa2 0x254c4b88a291446 0x1bec4b6897512f2 0x292a30bc18d012e) (w 0x16c7ea844b04d2 0x23342b780650a7e 0x25e40c38a650302 0x4cc0c686170b12)) (q (w 0x3e456c4617946a 0x13b427d88ad1152 0x3f6c0b444fb89ca 0xe401d87c11f16) (w 0xe140b24ad992ee 0xc8c193800f00da 0x23340668ad9022e 0x61c53280f10302))) (q (q (w 0x4cc2c4897711e6 0x33408b46178c2e 0x5a41c1800e9ed3 0x185a7c6c7c11f16) (w 0x137c4564617831a 0x1c627cec4e509da 0x814125803b0f82 0x110431380a7014a)) (q (w 0x28a441b8a4b1c02 0x9c41368e529f3f 0x28fc16486a91f3e 0x25d44bb82e117e2) (w 0x221408285dd11e2 0x25c514883708ae 0x324c2954e5392f2 0x1394276858b115a))))))) (q (q (q (q (q (q (w 0x233451187f31ca6 0x233409f89710302 0x14402b81870302 0xe417c4c938242) (w 0x2fc0c381491ed2 0x394e09d8fc085f3 0xc1422b82f91109 0x394c5148bf1106e)) (q (w 0x23cc05f80c71f3a 0x25c4bc85dd1926 0x4cc51a8617031a 0xacc1ac42f9a02a) (w 0x6347e04457845e 0x185c0c686068c2f 0xb4477786168c0f 0x2bda51ac1e9059e))) (q (q (w 0x324e27684cf031a 0x11b4729c56f0a79 0xbf406c84cf1926 0x185c2c48a65146a) (w 0x33e2777c8ad09da 0x113c2d0859119fa 0x11b4252884f0d3e 0x36472a84cf076e)) (q (w 0x1aa42768f7d0bba 0x358c7db4cf98d0a 0x391272ac69f1742 0x3bbc67c83010382) (w 0x20dc3ff81870df6 0x288c6228a2910aa 0x2db45048bef169e 0x2c8418285dd14ba)))) (q (q (q (w 0x391645684ed147e 0xc142e68cfb1641 0x28d452f82fd0382 0x33ee52e8b6d0bba) (w 0x3b6e4bb8edb1b8d 0xec4270850b031a 0x29940e081d70b9a 0x61c07c86170b12)) (q (w 0x29c53983ca9ddf 0x163c270867304d2 0xc041828b2109ca 0x3e467d8f9b1dde) (w 0x297441b8b6d1c8a 0x61c30385dd1452 0x299430b80650116 0x6344bc46078b12))) (q (q (w 0x23ca303c60719f7 0x181e3038e45831a 0x3e327cdc3811ba9 0x46c01c803b161e) (w 0x13b459083051ed2 0x2c3e0668589115a 0x3c45e38eef0601 0x24dc73a4bc7830e)) (q (w 0x2c8477784e51f3a 0x2c3c5e383050646 0x29942ee8a5d16da 0x61c07886170b12) (w 0x2c30b8f9b19f6 0x181e17c81330c0e 0x324a587c13d0c2d 0x61c37d80d919f2))))) (q (q (q (q (w 0x28a442a88370ffe 0x2fbc5a78a23188a 0x177452e8b6d1412 0x2f1e45684ed147e) (w 0xb3c1688fa302dd 0x2c17e81e9037a 0x39520f4c617030e 0x2f1c0f483011406)) (q (w 0x2c8451f83050d52 0x61c00588ad09da 0x29745b685dd0c2e 0x25ec507897083d3) (w 0x197c236818d05a3 0x7042e683b109c6 0x61c07c83050602 0x9a478585cc9407))) (q (q (w 0x163c27086730762 0x3e45018b2109ca 0x20dc3f98b6d03d2 0x17745148a2314ba) (w 0x185c09f8cfb030e 0x14402b805d161e 0x290459041e98242 0x2fc0638f9d19f6)) (q (w 0x181c0f48e45018a 0x29205fc2f90266 0x2fc80a41338076 0x7a615b8926817f) (w 0x2fe05f818d1301 0x12741d284ad1c99 0x67c0d0869485f3 0x181e23b8f3c8b9b)))) (q (q (q (w 0x3ab217cc2f916cd 0x2fe44bd492787ea 0x283e4888b669407 0xbe2520c32305f9) (w 0x196c04b4b0f81f2 0x1840058d9c978f 0x324e6a38dd497f3 0x2fe66ea8bf906a9)) (q (w 0x341249ac93512f5 0xb4c6b24cf9834e 0x25e449a897e85a7 0x318e6318d2e926b) (w 0x351e4bc864712fd 0x25e44a98da312fd 0x3147284d6592f6 0x6346a389709b47))) (q (q (w 0x371a6a3cef709da 0x2c3c0c34dd5831a 0x25c48108982961f 0x3aec0c6835b12fe) (w 0x393630b858914ca 0xc8c193850b1db5 0x3e456c8f690232 0x23a4726818d019a)) (q (w 0x185c6a38b0f019a 0x2b662c4818714ca 0x351c07c8b9d161d 0x315a56ccad9030e) (w 0x61c15a88431512 0xd6c76e48438c2e 0x86c2368c210a56 0x41c501897b0d4e)))))) (q (q (q (q (q (w 0x195c0988bef15c2 0x634032895312e2 0x162453280bf1c8a 0x13b46184b0f8c2e) (w 0x32c2368493115a 0x2c3c15b80f1019a 0x33ec4218a5d156a 0x2b6404b81870c2e)) (q (w 0x1a9c23682d09087 0x195c4b881071406 0x2b84090818d017e 0x2b64421809717de) (w 0xd6c8048a869087 0xcdc24d8bf91c2a 0x287420087c29407 0x3e1c7f64a878a16))) (q (q (w 0x2e6c1538a871a7e 0x25dc4bf8a0301f2 0x39140c680651f26 0x185c0c3858914ca) (w 0x3b8c1b28e8c9407 0x1b840fc85e3063e 0x28a442a86ab1792 0xc7c7298982863f)) (q (w 0x3ac39b87410f2e 0x13b46e584d117ce 0x25b402188ad0936 0x297455a88f112ea) (w 0x2e6a18fc95312fe 0x414170831f01f2 0x61c0328f9319f6 0x39145018a350c2e)))) (q (q (q (w 0x6342c4884314ca 0x15bc32b8934863f 0xc140ff8f688bc7 0x2d3c2f189831792) (w 0x13ec52e8bef1632 0x185c0c380f112fe 0x63405f8843063e 0x1014083887283ff)) (q (w 0xc7e29e85410ade 0x123c45684ed10cd 0x1947c9831f08da 0x185c2c48a65030e) (w 0x3c468a431f99f6 0xc7c7228495056e 0x210c30b818703fe 0x4fc09d8e4483ff))) (q (q (w 0x7fe421861703fe 0x25ec18fc5a31cbd 0x7fa24ac97f12e2 0x3efa0ffc0bf0cb6) (w 0xd8c39144fb88f6 0x399474145e39532 0x1e5e0038d7a8e47 0x210e1d1864317b9)) (q (w 0x314a433c22d06b1 0x124c35349358d82 0xacc68242b7856e 0x2c0a28d9c9407) (w 0x2a1e2828ec0946b 0x46256cc4010a71 0x34a42354b0f8966 0x10040a2853e9737))))) (q (q (q (q (w 0x2f9e1ef83ca973b 0x2f5262bc27504c1 0x9d43374ad995b2 0x2e042138cda9a0b) (w 0x122c5ea4d158a0a 0xf0c26e4d298752 0x35ee1b78b609a8f 0x1bcc1058b930d41)) (q (w 0x6dc1988b0c9727 0x36344b24331837a 0x121c6344d9d9106 0x136a62cc50518b2) (w 0x10742054c6987b6 0x39464ea83ae9c9b 0x35a72ac0bd01a9 0x35e08c811d05ae))) (q (q (w 0x232a63ec39d18f9 0x24ea73ac8a7031e 0x1c7c4fc4b35966a 0x383c4dc4ebb8e4e) (w 0x388c4dc4edb93e6 0x3bbe20f84069c47 0x26c277bca251c1d 0x8c2704f0b9ffa)) (q (w 0x1c844fb4f3d804e 0x5fc43c4f878e3e 0x36c45a4f8d8312 0x4c42954f9b928a) (w 0x3e7e0988ef69f3b 0x383a7d1c0791139 0x4c41fa8079145a 0x119c4d689d11122)))) (q (q (q (w 0x150c2ce8441174e 0x28947ce4a2d8ae6 0x291e5238b6a9f6f 0x278c7dfc0891575) (w 0x6344bd4fc19292 0x25c27eac9c11f8f 0x3af44b94fdb831a 0xfd40988ed89d7b)) (q (w 0x3ff60bf88d29fdb 0x4026466817b1151 0x2d82810c185113d 0x218c3098e0f067a) (w 0x288c51488270fe6 0x408e31487211d56 0x40964bd81971171 0x409e4b883631e15))) (q (q (w 0x40a654a846d0f91 0x49c7bccf791d1d 0x40b60988f78a057 0x40c6392902f86c6) (w 0x40c27f6c21b1fd9 0x3fb45e350318a86 0x25ec46683692067 0x25c2818c5432062)) (q (w 0x40c681890359ffa 0x150c4f98af52065 0x195c81889b91306 0x40c432b8a2ca063) (w 0xe8c1d2857e945b 0x40ce2368fb6a063 0x1df281bc5432059 0x3e7c4bd477d8396))))))))) (q (q (q (q (q (q (q (q (w 0x25c7f68fd49f3f 0x28b42a183630cb6 0x28b454f85431f3e 0x3fb67ed89a89f3f) (w 0x2a527cfca2d1f3e 0x2fbc5708f9d08da 0x28b432e90310a86 0x3fb45168f9f153e)) (q (w 0x16846804f9f945a 0x3b6e5128eda9a03 0x260a69dc5fb1a75 0x28b481cc9c9031a) (w 0xd8c4bd4a2d9f3e 0x2fbc5708f791c1e 0x3e7e1fa90229ef3 0x3de2811cb051749))) (q (q (w 0x40ee2a18f798262 0x409a81eca2d1f0e 0x3e1c2a1903d1846 0xda48155027945a) (w 0x3fec36c8be0a057 0x25f281ec44b190e 0x28b47c38543205e 0x40ac81788cca07f)) (q (w 0x41065168f870a86 0x136c43983b10f69 0x19747ce897908da 0x41042b9903706c6) (w 0x2b848138543207e 0x3e1c52e8b6d17de 0x40bc4c047b5945a 0x28b47c385430f6a)))) (q (q (q (w 0x32ec37f8cdc8f6b 0x321c7938c1509ea 0x25e44b985dd0896 0xd94478896d12fa) (w 0x20dc42a902d06c6 0x3e1c5118a29151a 0x26042f18beea05b 0x1ed432e902d138e)) (q (w 0x409c5168f870a86 0x6f42de86d08f6b 0xc4c0e382eca05b 0x1f141da8cf4a06f) (w 0x1adc32e81ab135e 0x1c1c1cf84490c6a 0x1f442e3883f0e12 0x2fbc51187b11592))) (q (q (w 0x261c30285430e3a 0x3e1c1b188f91356 0x1ed44b889b71366 0x1bba2e3ca2d204e) (w 0x15cc2bb8ec11c3e 0x1f1632e903a8f6b 0x23345ca83630f65 0x1ece76085430b0e)) (q (w 0x11b426d83db1e55 0x3b043d98d5b1f3a 0x2b2457085432056 0x11b47ce47b397de) (w 0x1ecc8188a950a86 0x28b43e28bef15c2 0x198468d47b38b8e 0xf0434b87c58dee))))) (q (q (q (q (w 0x1ed46ad90230be6 0x3045794cf58aee 0x40fe1958e62a04f 0x25f25cacec11729) (w 0x1ecc820c7210e4a 0x174434f47b3945a 0x12bc25d84db0dde 0x410c67a8deaa087)) (q (w 0x3fb43d989ad0b8e 0x384c5ca4cf58f66 0x26cc39085430b0e 0x33d44b88363145a) (w 0x3b2a67ac5c70f66 0xc1413f86a90f5a 0xf9473b888b0dde 0x15cc6ad859d1bee))) (q (q (w 0x26b42e3854319ea 0xd8c51689b30e42 0x31ca2e3c7b312e2 0x171c7f647ad9e7a) (w 0x388c76d45c78f66 0x27e439785430cba 0x27ca3d9ca2d0b8e 0x11b467acbb10cba)) (q (w 0x1ecc2b985772046 0x27e439789b90a86 0x27223d9ca2d0b8e 0x260c3d98e23831a) (w 0x40a447247b38b8e 0x1cbc4dc85430b0e 0x1ecc51689f91306 0x118c2ce47b38b8e)))) (q (q (q (w 0x37dc0c4889c945b 0x27843d985730b3a 0x260c71185c71306 0x3aec4ff45c78b8e) (w 0x1414572903a8f67 0x234a765c5c70cba 0x3b6e4578971031e 0x3b2e2e385071d96)) (q (w 0x27443a6865913a9 0x25dc32e846d06c6 0x3b2c73589ad160a 0x171c2828ae50a86) (w 0x2b9481588cc9d97 0x40860bf9020a053 0x1414572902f2051 0x171c28385431db6))) (q (q (w 0x274432b89d49db7 0x11b418d8bb11642 0x27744bb89cd116a 0x3b6c73589ad160a) (w 0x13942a18ae51d96 0x3b2e2e385070a0a 0x260476dc18d138d 0x3de654f8f78a053)) (q (w 0x3fb4765865d0a86 0x36944e1503b9d96 0x3de67bc8fec9b4b 0x25f2817d02f12e5) (w 0x33ec7158bef0bc6 0x2a7c8148657205e 0x3de47f684e50a86 0x40ec76585c70a86)))))) (q (q (q (q (q (w 0x61c2868ebc8bc7 0x171c76585e30a1a 0x180401c80aa8bc7 0x3de63148b4c9d97) (w 0x13627eccc871fb1 0x3f6475e502f87ea 0x41160c788e4a077 0x141c73588c11306)) (q (w 0x171e2f189e10b8e 0x27cc0838ccb10e5 0x171c2f19038a08f 0x2ec46a188dc8b8f) (w 0x222a2f1cbef15c2 0x25c446990498322 0x2a4455545e38bc6 0x136c23685e2a097))) (q (q (w 0x150c516859d07b6 0xcdc2bc8aaf1556 0x1cac4b845e38b8e 0x3b3c4be504d936e) (w 0xf0c5304aeb95d6 0x178c5488aea9d9f 0x171c2bc8aaf1556 0x40944e045e3866e)) (q (w 0x325664a88d4a04b 0x86c09383611db1 0x413e4e088d51d4e 0x3ea630b8fa912e5) (w 0x3a9c3e750518bc6 0x30435350539382 0x3e4060c4df1afe 0x408a82ac46d09be)))) (q (q (q (w 0x15f457785432066 0x41540c350578af6 0x2fbc57090531f3a 0x150c82b8107066e) (w 0x41442f18aef0b8e 0x414a2f1c5e31fda 0x3cc08c5051944a 0xe8c4735053819a)) (q (w 0x1db607e876c91cf 0x2aaa3e4c7c911a9 0x2a5423687c9155e 0x136a82ac3370a86) (w 0x239c2ce83db2066 0x171c2a1865d20aa 0x1e8406050338bc6 0x137c26d80f90762))) (q (q (w 0x3e740c2846d1162 0x2db432b89c3142a 0x26fc5118a5d0fe6 0x40cc2bc89730cba) (w 0x178c2e383370a86 0x40ce32b8aea8f43 0x16744698df72091 0x25c44d485710af2)) (q (w 0x178c81987a1135a 0x200433947a18b8e 0x321c2ee84f5182a 0x237c46d8f270896) (w 0x350c47188d7119e 0x288c3ff88370fe6 0x64c46948019452 0x103c40089712093))))) (q (q (q (q (w 0x2a5423684af0b02 0x150c32b865d11ce 0x178c81986050df6 0x16063d085890b8e) (w 0xe52400cdaf0f81 0x22c7224daf84ea 0x9041f88638a0ab 0x13d460a86730f9e)) (q (w 0x321c2ee88370fe6 0x25f45148a230896 0x6344ba896d1302 0x181437d854319f6) (w 0x200432e83cd2066 0x178c3d085810cae 0x16063d08fdb0b8e 0x2aac2f1c3e519dd))) (q (q (w 0x18e635f86ef1d82 0x1e862e385811f52 0x38bc350849315e5 0x1f042f98d93020e) (w 0x3b043b183370f42 0x171c2c086bf0dde 0x239c32b8b948f43 0x200632e86bf0c72)) (q (w 0x239e396873112f9 0x25cc4e1872f1f6d 0x3e647364af39352 0x61c196832b0a66) (w 0x15e43e085f915e6 0x1974717846d1002 0x3b043b185430f42 0x160435f86ef0416)))) (q (q (q (w 0x408c08345818b8e 0x140c55540c18182 0x1e8682789728a07 0xcdc55785031f51) (w 0x26a2400c5c70b02 0x3612579c9712092 0x1aa404b869f0436 0x28dc5a7865b08da)) (q (w 0x27047538bef1762 0x25cc50e88b10636 0x13942a189bd138e 0x15e4577857d0b02) (w 0x27426c2c5c71002 0x61a582cb051996 0x15f42a18b05143a 0x171c6c2857915de))) (q (q (w 0x36da665c8010b02 0x36164d689a9143a 0x15e42be86571996 0x332e2c085c71002) (w 0x140c5708c951381 0x32562a18b0517de 0x1602557caaf0a05 0x186264ac5c7192a)) (q (w 0x150c64a8619990e 0x16046658aeb09ca 0x28fc5fd8584992b 0x26fc093836108da) (w 0x25cc46a89c30f92 0x197430c8aeb138e 0x332c2728543192a 0x160419b85c7155e))))))) (q (q (q (q (q (q (w 0x171c19b8aaf15e6 0x150c82846198b02 0x197459089be8f93 0x2874458831b0f92) (w 0x26f44e389731386 0x332c575858109ca 0x171c30c857d0af2 0x271e2728fd88f93)) (q (w 0x271c50e8c8713a9 0x16042a187c909ca 0x171c30c857d1996 0x18642bc857d1b0a) (w 0x25da30cc5810b8e 0x1f044de88b5032e 0x143428285c71002 0x16062c086190a12))) (q (q (w 0x2b944ff872b1305 0x2fdc15a8c3e8b8f 0x25ec59b88cc8c33 0x20066f585828f93) (w 0x161c40084af1061 0x141c81087c89003 0x171c2c185431002 0x25f4619897a9003)) (q (w 0x4022418c5c71306 0x1aa442e49bda042 0x2fbc7fd8bb1169e 0x237446f885d87ea) (w 0x171c3e4817f11ca 0x1e6a400c8010a86 0x2ddc51e479b895e 0x1e6c6f549c7975a)))) (q (q (q (w 0x20042c385830cba 0x23940bf89828f37 0x26f4283879a9003 0x308c785479b8b06) (w 0x1e6e3cd9034955f 0x3fe23d9cf870f65 0x222c3bb844d04ee 0x10fa3bbc9b31fc2)) (q (w 0x25ec44283f500f6 0x26e4392897095cb 0x141462c8dea95e7 0x2dde3cd85830b0e) (w 0x14a41fa8cc711b9 0x308e0be888497f7 0x24d2619d04117dd 0x37ac2828ec12086))) (q (q (w 0x1e6c282858716ee 0x2243be45878b06 0x224c0e588808f37 0x25e43be893a926b) (w 0x89c5a24b778112 0x34446644c3f855e 0x32560c6895a98b3 0x30fc1a94cc992a6)) (q (w 0x299c5354c3f86aa 0x19403682349997 0x79407e8bac9b0b 0x17409c81a49f6f) (w 0x258a7ecca571782 0x27027f0c5431762 0x2ec47ea4ff99762 0x356c7358a90a013))))) (q (q (q (q (w 0x150c2e38587160a 0x171c439846d2012 0x196408389150a86 0x40ce5d38f2aa043) (w 0x16044a98c9512be 0x196408389150b0e 0x2a446ad4c95a042 0x41262828ec12087)) (q (w 0x1d1418782911b69 0x11b452e8a950d4e 0x25cc4df89431ff2 0x11b4804504f820e) (w 0x413c0c3850d152a 0x2a7c818865b0a86 0x19642c390212092 0x1eee63c87baa013))) (q (q (w 0x5741be800d14d5 0x34ec4e380fd1fb2 0x402415a8bc50f76 0x35bc824857f0756) (w 0x161c810865b192a 0x1eee32c8107122a 0xa942f282430f0d 0xb043718c2f0e0e)) (q (w 0x2bc35086d10d52 0x1d1453482ed0522 0xc440e58ac910aa 0x25045f78a2914ba) (w 0x26dc32d89250c32 0x26ac48a86850a86 0x25c44ac89b911f2 0x3fb2152caf3135e)))) (q (q (q (w 0x41c3dd82a52092 0xa962c385810cb2 0x3baa160c5070b39 0x218c817870317e6) (w 0x1fc454b8b13104e 0xfd43a6852906da 0x39ac81145e58c52 0x2f623a6c5730aee)) (q (w 0x2a3441b88631ae2 0x112c31488291042 0x1e1c680902e8f0f 0x1794236874d12b6) (w 0x25ac4a9896512d2 0x17142a1895f12c6 0x286441f47878b8e 0x2b8456487ab0a56))) (q (q (w 0x25ec4f68bef1452 0x263c48489cf13e2 0x356c1e68cf51762 0x171c2a185bd0d3a) (w 0x17944ee47bb88da 0x17964e8897713aa 0x1eee2de87bb0e99 0x1d44188d4d0f5d)) (q (w 0x5841a48063023e 0x1b44699835b02c6 0xa409e81e7036a 0x176468d81c11aee) (w 0x37dc1f283e705be 0x25c2e385430b3a 0x13843dd85730cc2 0x17947358d5b0782)))))) (q (q (q (q (q (w 0x171c2e2854319ea 0x15cc3dd887308da 0x2fdc42f8fd882c7 0x58e3dd81631f6e) (w 0x29920f3c1390351 0x21744e145e5840a 0x25f23d7c9c91382 0x171c4c1897b10ba)) (q (w 0x150c3d7818d0f77 0x3bbc3c381630b8e 0x58e2c08587054a 0x356c2f983c10f89) (w 0x1ed48118ec10d2e 0x1e1e2b985770a0a 0x208441b839116d5 0x2c745b047af8896))) (q (q (w 0x27044e1902f0f6b 0xe408f47c59392 0x6941a84a19865e 0x3164534ca670272) (w 0x1ebc39a4a979a22 0x25c81782750896 0x25ac4a9896512b6 0x4f453347af92c6)) (q (w 0x37ca58ec35106aa 0x2b5c34c86f5065e 0x2f6c7368a17046a 0x3bc40d24ad789be) (w 0x2c7456b822914ce 0x136c2e88adb1fb2 0x1e1c33085a10f5e 0x150c2c082a50b0e)))) (q (q (q (w 0x4f425e4ad782c6 0x4e46b444bd8352 0x4f40f344bd897a 0x14345ed84bc83cf) (w 0x12f62de8bff085a 0x2c7600e80a514c9 0x12f41e38cd109c6 0x2b5c5ff8a0d085a)) (q (w 0x19842d087af0b7a 0xa942c381630f0e 0xd4a25ec5430b02 0x3cf458e4ad783ce) (w 0x36944e44b1d9a16 0xfd4307818717b7 0x14ac3f88827204a 0x2c7428683530242))) (q (q (w 0x15fc212842d15ae 0x12f423684af0d3a 0x1e1c33085a10f5e 0x1604152858702c6) (w 0x61c75e44bd8a86 0x1f160c387c495af 0x29925f9c5430b42 0x2fcc197811f0072)) (q (w 0x3a540ee82fa97e7 0x14343e24c59856a 0x39b40b0835b17e6 0x1ebc25e837d06f2) (w 0xa942c387870b42 0x19840b185430b02 0x407c2868ade897b 0x9d42258b6b106e))))) (q (q (q (q (w 0x25944ad809707ea 0x1ebe4b1896b12a6 0x29a23e2cfb71fb1 0x1a6c5c94a69827a) (w 0x2d946578adf9be6 0xd4c1aa8a670452 0x35bc1d58a691ad2 0x2c742a187870f5e)) (q (w 0x1f143c3842d084a 0x1f162a187870f5e 0x18c56f8a19011d 0x1792047c00b06b2) (w 0x332c006808f00b2 0x32047c37d1ade 0x35bc0478ccb1a7a 0x17d42ec408f86fa))) (q (q (w 0x141e380091aee 0x5740b0837d011e 0x10b421283ab0f8a 0x150c3c387af1ade) (w 0x1e1c2a1903a811f 0x15fc047850d09ca 0x1e1c33084bd122a 0x3bbc2c3858102c6)) (q (w 0x614457408f854a 0xf044d68a6102c3 0xc446908bfc82c7 0x12f64db8fd91282) (w 0x17dc445803d07d9 0x1cd47ee8441089a 0x12f41ad837906fa 0x249413a816311f6)))) (q (q (q (w 0x124c27080d90cc2 0x39ac6ad874d0782 0x26e44d685430aee 0x2bcc4d989b112e2) (w 0x26a481e89b6807b 0x25644dc8543007a 0xf657989b31362 0x23c01e87871fd9)) (q (w 0xf615285870b02 0xc22047c7b31fc1 0x3bcc6ab836d06d6 0xc441e6852b107e) (w 0x1eac41b88550bba 0x27b46ad8ae11592 0x273c4f889e31292 0x28a48238f771212))) (q (q (w 0x2ec43dd8b0517de 0x150c54b80130e46 0x21cc236808f0f66 0xa9401e8107122a) (w 0x27b20b1c5810b0e 0x1c1c48489f11a72 0x2ec41e681ed0e12 0x3ddc6ad8b451592)) (q (w 0x1b445828bef208e 0x150c1ad837906fa 0x2454439846d0f66 0x9d44f64309820e) (w 0x25c5d887bb1f82 0x1ecc2a181630c32 0x21cc236808f0612 0xa9401e8107122a)))))))) (q (q (q (q (q (q (q (w 0x31ca0b1c5870b02 0x3fe2184ca65011a 0x3fe2184c309030e 0x2a5c1ad8831031a) (w 0x23c3d985430612 0x161c152887308da 0x15fc21684250b02 0xf4083891502c6)) (q (w 0x23e152803d0cc6 0x3c2c3df9037189d 0x1d1435a844501b2 0x2f844a084e11592) (w 0xf0c5f78a5d185e 0x261c3d98a970e46 0x26e431488f91356 0x26dc4d985dd1362))) (q (q (w 0xd6c5574163879a 0x2aec4a043098a86 0x249430c808904ea 0x356c4b8830902c6) (w 0x41c48a85431cd6 0x26cc4dc89ad0f66 0x40f44d44163935e 0x26c44d989b702c6)) (q (w 0x1ecc04789b912b2 0xa942c385810a86 0x150c42e408f807a 0x25ac4b2872112c6) (w 0x14ac5708c3282c7 0x2e4c34d83530242 0xf0c56d8a6108da 0xc267608107152e)))) (q (q (q (w 0x3cac1f28e130ddd 0x15dc2a1830906b6 0xc262828ec11ab6 0x137c71c82911821) (w 0x297423687450d4e 0xc244f989511762 0x3b046ad81070a86 0x338421f43098a0a)) (q (w 0x198a25ec3f51762 0x23c2c081630612 0xc262c382a5007a 0x15de8208dbb1305) (w 0x2ecc2f2c22d0349 0xadc7ec866302ba 0xc222fbc1070eda 0x3b046ad85f70aee))) (q (q (w 0x160404781630a0a 0x58e2c382a5007a 0xc2654a869b1729 0x21742fbd0151385) (w 0x58c2bb90391faa 0x1da20b1c543054a 0x14146ad8ffb0d52 0x26cc39089b10a86)) (q (w 0x58c4d689b9054a 0x12a239ac587011e 0x321c5f08ac90bbe 0x1c844d5898717de) (w 0x26a4207844b0c52 0x1a142a187350afe 0x26c44dc86d7122a 0x58c4d782a51366))))) (q (q (q (q (w 0xf601e8107011e 0x380448e887f0f7d 0xb2c35a86ff0bba 0x197441f8fcd12c2) (w 0x2b243d5883710aa 0x24e41888bef1452 0x1c7c4aa895d11da 0x23e4b2896b12d2)) (q (w 0x23a0b1c65f0079 0xf344a985430cae 0xf2047c95f1ab6 0x7143b742a58cba) (w 0x9841b6836b044a 0x1eac556883f04be 0x28a45ef80891592 0x9d4152896117de))) (q (q (w 0x23bc0218a9112ca 0xf34047876d126e 0x161c2a18e6b1ab6 0x23b44af803d0c0a) (w 0x25a438f895512ba 0x16044a9809712d6 0x1604664408f82c6 0x270a047c08f054b)) (q (w 0x195c01e436b831a 0xb7c78288ba86db 0x2241768abb01b6 0x27944a583110396) (w 0x12a60c4889281b7 0x16742208df71496 0x29743a280db04ea 0x22462b40db8f66)))) (q (q (q (w 0x36c4fb894f0bbf 0x36e3d98bdf155a 0x36a39ac3111755 0x14aa06dce6b0ae6) (w 0x136c405846d1aae 0x172c1d883bd0b4e 0x24ec2ee81cb15f6 0x25b44be89791302)) (q (w 0x2b845b680db11e2 0x1a142a18bef14ba 0x25c73587b30c0a 0xf40b1836d0cba) (w 0x1cd44bb40db8b0e 0x27742ee81cb14ba 0x27544e689451256 0x58c01e865d01b6))) (q (q (w 0x318a06dc36d0f66 0x356c49b876d03ce 0x294c81686191cd6 0x161c2b980db056a) (w 0x36e0b1808f007a 0x1d3625784b51529 0xba23b4c18d1285 0x29743a28bfd127e)) (q (w 0x250c0cb88a48edf 0x2cca3b7cd4d0ede 0x1dbc4bc893b166a 0x1b423b7ca5d0e8a) (w 0xd4c1ac83790c46 0x11b431188728f5f 0x4840ae852b06a2 0x38d23ddc5430f5e)))))) (q (q (q (q (q (w 0x31345b28eff060a 0x1a7429586250456 0x2b842a18a9508da 0x1f16157829117de) (w 0x36d4418ccfb137d 0xc4464389f690bb 0x1f14272885d061e 0xa443b78a5d0e8a)) (q (w 0x2b843dd8543012e 0x1d34576876917de 0x84463585ca8edf 0x24ec5bb85dd0396) (w 0x1dbc4be89791302 0x25c5768a5d16da 0x1d342bf842b083e 0x1974818808f0b0e))) (q (q (w 0x58c06d836d007a 0xeac1d6857e86db 0x188c0ae8a568edf 0x161c3a686190f5e) (w 0xad401e865d2062 0x12bc25d8ed48c33 0x1dbc30c836c8c47 0x23e047816301b6)) (q (w 0x2a444b282751f7d 0x254c392865f012e 0x25ac4b089390a0a 0x356c3c3803d0b02) (w 0x36e2c385051d82 0x2b8412f8b630a55 0x1a6c38e8bef157a 0x22437784db08da)))) (q (q (q (w 0x37dc1f283db05be 0x356c2b985431e56 0x15dc04b85051d82 0x14147608d5b1522) (w 0x161c04780db02c6 0x37dc0c4888281b7 0x254c79585051d82 0x14142c38ec10ae6)) (q (w 0x6921b6c581011e 0x3f640ae8bb31832 0x36c49b876d06da 0x161c2828ec11ab6) (w 0xa9406dc08f007a 0x1aa460f9038854b 0x2a545ca830908da 0x72c4a54309953e))) (q (q (w 0x321c4b9436d93ca 0x1394286903a8a57 0x23c32b85430612 0x36c818865d054a) (w 0x1e6c4a5408f807a 0x3d844e440db93ca 0x9d47b242a59fa6 0x1a6e4d690428613)) (q (w 0x26cc2ee8a2d0eed 0x24944d781cb0d36 0x39ac6ad81630cba 0x1c7c4d6803d0b0e) (w 0x58e04789411372 0x26dc0b1808f1fd9 0x6244454163811e 0x3cac4d68df70d37))))) (q (q (q (q (w 0x58c4d685870ae6 0x23c7f6808f12e2 0x2a8c60c88fa82c7 0x39ac6ad89370eda) (w 0x36da3b7c959135a 0x26a415a8619207e 0x58c2c3876f0cbe 0x23c01e858112b2)) (q (w 0x25a43958bb0807b 0x25642a189530c72 0x15c4060846d12c6 0x3064af85030aea) (w 0x1cd441d8a2d1b39 0x72c32b89650bba 0x197c04b865d12c2 0x254c49c89690e56))) (q (q (w 0x1afc2f186ee82c7 0x257c2818aab02c6 0x33242c0803d0182 0x1cac58240c18b02) (w 0x58e4d689dd12ee 0x12f65ef8a8f0979 0x412a2c3c7c912e1 0xf42a181630a06)) (q (w 0x18663958b368bc7 0x3ff23b7c17f11b9 0x2bac2c3876f1762 0x58c281902308da) (w 0x178c2b885750a86 0x5fc49d4587807a 0x36468747779192 0x1c741ee86a70f2a)))) (q (q (q (w 0x1e1e2a18bb108da 0x1dbe08383110ede 0x1e6e4718b3713e1 0x2bac3cd876f0f91) (w 0x15d481a854302c6 0x58e01e85870bc6 0x25044648b371291 0x178c575854302c6)) (q (w 0x177439a41639f52 0x113403d87808b0f 0x178e4be888505be 0x3e3239ac17f11b1) (w 0x1cd4281859d1bee 0x178a39ac03d0ae2 0x16746fb893b0396 0x26044be85030bba))) (q (q (w 0x25c39a897712f2 0x197432b8aeb0ae2 0x3ea401e81630cbe 0x26a43c389c082c7) (w 0x408c2858ebc8bc7 0x26a44e08bb108da 0x15ec2be818d0a86 0xe0456787c115de)) (q (w 0xf40b185790182 0x41c0c685e28e6b 0x2b3c577857d0e6a 0xe0476d87690622) (w 0xf40b185790182 0x2242c38a788bc7 0x26fc4e181cb04ea 0x197c04b865d031a))))))) (q (q (q (q (q (q (w 0x3b6c3b485e30cae 0xf40b1857915de 0x12f4689897a8b0f 0x414c04b88f30112) (w 0x142c767803b152e 0x25cc3e08a65030e 0x150c2c3897712e2 0x2bbc06083810afa)) (q (w 0x58e01e81630af2 0x58c7d485050c71 0x39b47f144bd807a 0x69c09e81648b0f) (w 0xae46c98ecf0216 0x41c1298add1726 0x17cc2fc8f3f1be2 0xe045678bff0dde))) (q (q (w 0x3734736410b8d7e 0x42c29986450c3e 0x1afc2be8f3f1786 0x301c1c08acf0f82) (w 0x12f42be857b0af2 0x30601e80c102c6 0x232c4b1861912d1 0x16044ac854312a6)) (q (w 0x42c2bc8cc88217 0x353a085c03d0b02 0x140c5e08a570eda 0x2fdc2e1885f1556) (w 0x3e44de4163856e 0x140c1e084e104a7 0x58c2de81071556 0xade08580c1007a)))) (q (q (q (w 0x12f65e0805d14ad 0x2e1215bc2b71f51 0x3a0c1d782351d9e 0x295c56784bd1bce) (w 0xadc2be83811fb2 0xf408582b50c46 0x5fc4a9410b8182 0xade2c088cb046b)) (q (w 0x19740ff8ecf203d 0x15f42bc87c112b6 0x42c060803d056e 0x25a44a9872b12be) (w 0x94c4e345e38b02 0x197432f85bd0a06 0x178c085803d02c6 0xdfc48d41638182))) (q (q (w 0x58e0b18fa884a7 0x9430cc0a314c9 0x3a0c5d68ecd003e 0x2f047ec815b01fa) (w 0x58c2bc83810cbe 0x42c2f182530cae 0x2b7200fc03d0182 0x17cc6c9810705e6)) (q (w 0x1f045ff87630dde 0x1afc06082b70afa 0x16044af803d003e 0x2f0c4518dc08217) (w 0x15f47cc87c117fe 0x42c15b895f0d7e 0xf400f80c10b02 0xdfc62c8e6c8217))))) (q (q (q (q (w 0x3edc0d484bd06f6 0x1afc76a84931b4e 0x1d8c63c82fc82b7 0x56c08382531d2a) (w 0x1afc6d382b51daa 0xf4060801f0216 0x16742338f8c803f 0x2a543a68e16807b)) (q (w 0x3ec0d240c1803e 0x14ba085c3031bce 0x2e2c060415b8242 0x21ac2308f3682c7) (w 0x25fc39289fd19de 0x2ac461641a993b2 0xade62284d084a7 0x24ea230cedf134d))) (q (q (w 0x23022f1c9510e4a 0x25e230fc8a90e4a 0x3472311c9eb0e4a 0x347231cc72513c2) (w 0x1454129863912ee 0x2784392897684a7 0x1cd61fa88228c73 0x1da645481831109)) (q (w 0x3840e58abf09a1 0x94c7608ba68edb 0x167a129c2530b3e 0x1bbc33d82530a1e) (w 0x6a412986c10a1e 0x254c1b48f3884a7 0x1dbe4c1897b119a 0x41123c3c72513e5)))) (q (q (q (w 0xa347e5479b8e4a 0xa443b747af9266 0x178c3a58759190a 0x3dc4572876d0fa6) (w 0x1a0c134879b0f5e 0xee436186e90dda 0x37a432d8ba1012e 0x118457986390cae)) (q (w 0x187c32c862309ca 0x143c28a8d5b0a32 0x16745c1842b0352 0x3b622f1c2530c72) (w 0x23c2f146c3824e 0x23e0d4825315e6 0x2e9c0ca865715f9 0x18e412981a9011e))) (q (q (w 0x2e2c28a8a90811f 0x94c31c808f032b 0x158c6f48ba0811f 0x2aaa2f1c6bf0ae2) (w 0x141476086ef0bf2 0x94c04786bf0bc6 0xea466042538352 0x195c7608e0d0b2a)) (q (w 0xfd476189a08bc7 0x1dbe7af85948edb 0x59a3cbc0230f2d 0x86c3bf479b80ca) (w 0x6344bf47af87ea 0x5146bc82668f77 0x150c5b047c5845a 0x208e6c985fe8f93)))))) (q (q (q (w 0x40241dc1411d01 0x2c9242ec0050016 0x97242fc4a30166 0x1c50748a383e2) (w 0xc1c1ae839491df 0x84c10c873f0356 0x98412f81c30392 0x4ca47dc7b1157a)) (q (w 0x4ce2bd87c11c22 0x246e39484ed1461 0x24ae0b38a0d023d 0x24ce08c8a0d0155) (w 0x2e1a04fc09f02dd 0xd8c6714937884e 0x62444c493f8e4a 0x3c14470489992fe))) (w 0x1eec4e289d902fe 0x3ddc89912fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,133605495619799),(22,1035937327380496551),(27,7969898747490334834823),(30,1085491219751206977),(41,792727552393306248),(51,5050884557557899726109563908374667),(59,1360113478899417105),(71,9298280541963080966258),(72,9335146994218279608473),(75,1425454),(79,66498631664601462463430801),(91,65289816507438526236926088),(92,134700644655253),(93,74054676273596627674144904),(95,74962256289190918019350625),(96,8486497689285307326664),(103,64383048328715367900954771),(107,65289816381322892860866696),(109,72544035498877165318299690),(111,7708172398800220013494626989596701),(127,1121498024188764299),(131,15705358563),(133,64986515114354248252702858),(153,5132046385739734056614862401945740),(154,122407096840672632358789126),(155,1825580289944514897476308764278790),(164,119859250954395),(165,7822338331537795268742),(173,1558330689328922698),(176,119856968712257),(177,69521647356570215791648968),(182,13208413754460270772294),(195,1245281),(202,9187564041576979865819),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,9187568552323432063090),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194621209362531),(230,76472970648196653763477643),(232,76473745663680668939780273),(233,10847144907794660253702),(234,10847144912192706764806),(243,1022419930287661190),(244,1094498968963309715),(245,1035927981128999046),(255,74961887142613322904313953),(258,72543223806133316550246540),(261,136905573990569),(272,2028399432408039214169089823227920),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(281,1508769654561849426),(282,12482723869),(295,623988277693617491513252724884),(297,1121528813466951794),(320,1099011914909573335),(336,963152109616575732607795412998),(337,2312447264809442618846977190068263),(338,138554573062273),(340,828762948898177171),(347,1932092624492609558),(349,950361788171845811),(350,1103514961828012178),(351,1117027414004367540),(352,123709488234649),(360,12766200861172085293082),(361,139102986346675),(367,131951059410991),(371,7017998479299053705291418459914246),(380,73148498570861897797746822),(383,1062978719843696715),(388,1360149214235320362),(391,67707852753721205614714937),(398,1094477526137757862),(399,13355960682153648021546),(400,2434136759790973803798492227059736),(408,136904567079064),(413,1026942225773822109),(415,123709554401361),(418,1562782060006162458),(437,131956428636225),(438,8855473083357954695207),(442,2515266397298923014271456770277404),(464,14794739153262386675778),(479,576524531696156722),(494,8412710711340798935190),(509,1558304301049856011),(510,12175328519691929477130),(528,130306826453197),(555,8670811988390866796691),(558,8412728725739240865937),(560,138552827453526),(575,12470404365078758055954),(576,34458149440711615975153682),(577,12470512453668838203410),(586,109416715953217782218752042),(596,126453501706305),(606,1094478076094898315),(607,8043627195683057139850),(608,73752592536779443454320793),(619,73752592532275843088703636),(620,13356005721448725102666),(637,19109680895795185690677187267669344262),(641,9335079445721964552407),(649,1121521666105114777),(654,9150634522432981614804),(655,75264635291046463315312792),(661,1008868445112696896),(664,8154447287659701821638),(665,9335174031210683580598),(666,8154375214670621786268),(685,2515266406971510306941989988876316),(688,75264561522086766345658570),(691,9335142492817742848157),(699,16913399937),(704,1094496220117393467),(705,1135030266232520860),(706,576493741612089370),(707,76473745663674068514472104),(722,194620672491619),(723,194621209395299),(724,1089998668676251814),(726,9298262511619103187123),(727,16242229475),(728,1859759),(739,16913465473),(742,203417369329699),(745,1049465721267609810),(751,1360149214235320358),(753,9187564039927376863448),(754,842269349062525062),(757,7627077366491404415415201427030088),(758,297137347494716228791800496162),(759,891425031574052344718489354278),(760,12618090917005437370455),(763,16107962480),(767,1080992019110232232),(768,74962293209714411527602344),(769,1117024664621220008),(771,111829881547431942942285874),(772,1085481871217631337),(779,1278049),(780,1008903083084841096),(781,1504258906229702670),(782,576511335945879578),(783,138548666703896),(784,9335169527061702738093),(785,138553901195366),(795,4237315833064222388369022851401518292576829506),(796,16913309825),(797,13429788193594314162220),(800,8892389092256384262289),(803,4722884453457749278807),(808,9298240007368015487118),(809,1135039063399415980),(810,1080994218401956012),(831,8634067138825179275468),(845,119856431841345),(860,13724918087124272185396),(861,7627107077052457967525339046019156),(862,921139219441970303187357696050),(865,27808651491857247890653213),(868,9335174029561080512725),(871,76171477315281164491440278),(872,9298276039463032750258),(873,837771247731761298),(874,134704738697353),(877,63145794043468081231188187460934246448),(909,626471413208890032881357258924),(910,3539072),(913,76171477315281164759916679),(921,14351864145614343323654),(922,32644945142686766466457614),(923,14499438098204019736582),(924,14647012050793696149510),(925,14315123789751604543522),(926,2312442300355490579888528234397714),(927,14942159955973048975366),(928,15089733908562725388294),(929,15089887040847405711394),(930,3449143),(931,1400676665629884454),(932,3514655),(933,3547451),(934,1035949424760234184),(935,188030850195478),(936,1117015865104793657),(937,3547423),(940,8486331036855090684078),(941,14647165183078376472610),(942,14794739135668052885538),(943,14499591248083033849922),(944,3187043),(945,1139547611231617208),(946,3186983),(948,10201727040),(950,827014676889547573699134709774),(951,75264561508571018922795192),(954,3350827),(955,12215091254),(958,4722830383870988599310),(959,2951812344557387202574),(960,316946806048744545341571121166),(961,626472924366164552817562976456),(963,1135035757615726657),(964,963869287847886934),(965,1697887849535553558),(966,163354646046384696539016463816118745096239),(967,16624574905800796888285198),(968,117659959230487),(970,3547447),(971,1089990971020664967),(972,4543799527835667981839947006664718),(973,8117274542246028517515),(974,32644945066126123295170586),(975,9335174027911947329752),(976,4746638510284303715111246880006191),(977,14020088509750865256508),(979,3350845),(980,80273610948675),(982,65289927295974515405848711),(983,32342123342433154566053902),(984,3547457),(985,138555110064257),(986,13392899209596144156732),(987,76473745632148873740386504),(988,14647165200672710262850),(989,16241598578),(990,14942313105852063088706),(991,15052993570294320398402),(992,1139536064882999453),(993,8412701696994047139994),(994,542274261241364605049249054859),(996,14020520860263969022012),(999,1558296054712582203),(1000,3514703),(1004,3187027),(1005,12619077197077225750535),(1007,1666466566462398514),(1009,1117027414004408500),(1011,123709823844433),(1013,2028466291749516060052333485178886),(1014,36271648796553706417479720),(1015,3039579),(1017,3514715),(1019,626471110534501579180253347979),(1022,1035926881885814886),(1024,16912711804),(1025,8486470663287348846742),(1026,3285347),(1027,76171477310752275358351477),(1028,1080944184179867760),(1031,130307229155533),(1033,76473524289237686672859340),(1034,11585073225236054728730),(1037,810742502202245148),(1038,31435871654542306642878486),(1040,3383659),(1041,8855486620552029077654),(1043,3481963),(1048,15436873830),(1050,1116972981198831736),(1052,13651153631026661179442),(1053,68916852234211894783967389),(1054,3022976),(1055,4237577169922119083631047376055497164277121058),(1056,7302553858654636807934968194465862),(1057,9335151508814030446797),(1058,287236849347309189185243791398),(1059,287236849716500806075570077743),(1063,511805950012342414503419243233543486767170),(1065,1053941280395296874),(1067,6789090952341408063623),(1068,3449209),(1069,1288079525166833686),(1070,117657945956491),(1071,16617236416925606785221221818539524102),(1072,11806479192865622130736),(1074,986403780672577675),(1075,842270998598467723),(1076,1139544862318362829),(1077,9335137994166656245969),(1078,13872496542763753201752),(1079,13577366650333038387277),(1080,1414199006430904349),(1081,9298276039463033012434),(1082,122408203798455938494070850),(1086,139103322202320),(1087,1657393389933232205),(1104,684627416971264024),(1105,11142090152090762821673),(1110,1753174),(1122,1085492869623152855),(1123,118210788769875),(1139,16107184225),(1140,118211795427475),(1141,74960116241692341310070841),(1143,8486470648443270512787),(1145,80273610948672),(1146,4722776358269995270214),(1147,14315123807345938333762),(1149,4828285576670432177931104467669742351640838158),(1151,1008886590141939808),(1153,7505115550093248009750285254524978),(1155,1135041812513890484),(1157,12322906983029065572432),(1159,4722848424660730306640),(1160,1035943925054292115),(1162,133605831188693),(1164,1135006073687965820),(1165,544988887400505424),(1166,123616834470152191827386402),(1169,13208413748962376736809),(1171,1504261105521311791),(1172,2434178864865653283477311055216692),(1173,4624906904185382819165433150668936),(1174,1026942225639629000),(1175,950328247362216010),(1176,9298280542513306992820),(1177,4624936612328326437093035213947016),(1178,8486322008206566809616),(1179,8929282592500579123370),(1183,20771641885506027784754795814830170146),(1195,9150548933144977547322),(1228,123159664664662),(1231,8486466127797655748697),(1234,1117010363989803073),(1246,1278104),(1280,1094495120404390089),(1281,626468388938756412872705859722),(1282,95667176218673),(1283,1504264404458881094),(1284,196819561537603),(1285,196819561537571),(1286,125359158403281),(1288,3383655),(1289,8929260079443331440723),(1290,9150621011627119288416),(1291,103366643605651),(1293,1008908577555570715),(1294,1026940026482163865),(1295,100616656593031),(1296,1035947773545725979),(1297,3506304),(1298,2842752),(1299,70370489188366),(1300,3383424),(1301,3088512),(1302,123709555286161),(1303,113643749955257344492838937),(1305,316949223900487379383126261798),(1306,8929210537655118815371),(1307,576527280542253112),(1308,3481959),(1309,4722884455657577693222),(1310,73450729886136376067539078),(1311,544999334170386520),(1312,824258249557745814),(1313,1094495670428688586),(1314,1026940026280878283),(1315,37783101309046965628436494),(1316,576522881690370096),(1317,4722911480553876881456),(1318,584376615431939793531317059724),(1319,1094475876802961555),(1320,11142297321521979711530),(1322,41875550224941885146564326238527291406),(1323,1094478076094898346),(1324,576490992228941846),(1325,1121530461929537689),(1326,3440768),(1327,8929061901822569136274),(1329,11142315338119512449038),(1330,1835152),(1331,1094477525801844870),(1333,8633918497494601515146),(1334,13577348635934796931113),(1335,34714767716475112885402438281566097306805923577890),(1336,123709555384477),(1337,118211527385238),(1338,2170465435547780508135207559380998),(1339,139104596893867),(1341,995363693812990016),(1342,1026944424796725402),(1343,2028478672963555933725056765018140),(1344,1121523864993988761),(1345,1121523865665077401),(1346,1139547611231568050),(1347,136904567431383),(1348,1139513522008596634),(1349,6752269523437428572296),(1350,3514721),(1351,3481935),(1352,132506252411081),(1353,123155503915032),(1354,1035946675981140168),(1356,3416379),(1357,8264992611671437213754),(1358,123157785616442),(1359,16913268865),(1360,123159933100122),(1362,1094495119531794579),(1363,465521978879489530049099808910),(1364,70374113460238),(1365,1139536065151606984),(1366,3481903),(1368,16980418780),(1369,9335065931624279081170),(1370,3449175),(1371,824256049930616982),(1372,247615514018863101733507317766),(1373,4722830383871055749134),(1374,3547439),(1376,2810191),(1377,1040432131183337622),(1378,1139536064883155144),(1379,9150593984536427307062),(1380,3416445),(1381,1396214294466838550),(1382,1121496924475826199),(1384,133606032556210),(1385,16309330098),(1386,846779546229497995),(1387,1835160),(1388,1053963273782313099),(1389,118761685926023),(1390,1139547611231699122),(1392,3416411),(1393,2842967),(1395,9335174030110500782264),(1396,1139547611231748312),(1397,16644964481),(1399,16644833409),(1400,2941271),(1401,138553095888986),(1402,1134992872366907451),(1403,1089990962430238784),(1404,120960977158219),(1405,13208413754460270542886),(1407,8634085096041432768608),(1408,133605831123122),(1409,8080597228530393317516),(1411,7627097171416228316220263823319101),(1412,1035923583082487942),(1413,139104597278893),(1414,16711983288),(1415,7969952822571901829256),(1416,842274297670213779),(1417,3481969),(1418,37783396497502685851615297),(1419,94905289007702009469853725),(1420,3449203),(1421,1053962723422060682),(1423,65289669010057027776749704),(1424,4722911480553876947000),(1425,102816753819802),(1426,2028448957264014187361744988487686),(1427,2028404386284037923462673126735878),(1428,126455515504777),(1429,73148646149317537614151818),(1430,3416435),(1431,11142315338119445266446),(1432,1117021357562339383),(1434,1116992773347082297),(1436,1008875042450677819),(1437,14020088512500852293692),(1438,13208332681418425950255),(1439,139104060407925),(1440,1139544862318485724),(1441,9335079442422691348680),(1442,1026919683100868776),(1443,68916704763853643288092819),(1444,7969930299079226622057),(1445,136905572950073),(1446,13355929156955450859567),(1447,3416427),(1448,118761685925911),(1449,139104060145781),(1450,35063092006408789468790858),(1451,4722848401019082522671),(1452,1134992874514653275),(1453,108208048306936699987705926),(1454,1053958323832209555),(1455,1080943079768596527),(1456,14020088508102268911676),(1458,1026919682631098536),(1459,1035946125889290374),(1460,1094495120404332698),(1461,13577366650333239574576),(1462,3449191),(1463,8412728729038447386839),(1464,1058469622188753101),(1465,702630265642000443),(1466,13577366650333239312401),(1467,8486321999411614703658),(1468,120410617782426),(1469,1013428127954157718),(1470,1103507267595632840),(1471,563012083009585200),(1472,1026944424662982860),(1473,1121521666642092236),(1474,136351858401432),(1475,1090000867967975594),(1476,5111783787408652626005325860470984),(1477,1026944424931451080),(1478,1558304301049856059),(1479,1053968764360220736),(1480,1008905284121591904),(1482,9187577558973267247304),(1483,1914089222441615402),(1484,1914056233065988110),(1485,76171514204273410609610896),(1486,990912328303599755),(1487,2329668603827925542803029412029136331589442111276283396130),(1488,9003105606939157643476),(1489,8412701700842472407194),(1490,69823878770938177635631308),(1491,1085492869623087313),(1492,9298280542513307254996),(1494,1094477526070509718),(1495,15101264077),(1496,576519582350270546),(1497,1094477526070542490),(1498,15101296841),(1499,139104060383445),(1500,2454431560583041301546289728946210),(1501,1121530462131003561),(1502,9335151509361906786461),(1503,1139539913039519898),(1504,1094478076094898330),(1506,1094498968359362743),(1507,1974318),(1508,563016481593032760),(1509,9150598488137800417432),(1510,9335169527061367455956),(1511,563003285842837578),(1512,1089990971021205705),(1513,1099011915513651410),(1514,1053963273782313164),(1515,1396163716999209010),(1516,13577366650333239771233),(1517,9298240005718076661856),(1518,9335151509363786260680),(1519,3473536),(1520,563012083009781840),(1521,73148646153823890047664332),(1522,1026944424662892697),(1523,128108541304966),(1524,9298276039460415529135),(1525,10470228112),(1526,12765709902292852490266),(1527,3408000),(1528,576527279736946744),(1530,28723617905),(1531,1099011914909311159),(1532,599229175598801197092744413318),(1533,104580717175522187203534930),(1534,576491542320398358),(1535,1121521666105204940),(1536,14462706747891402465286),(1537,2744448),(1538,70373710807054),(1540,563013731606028348),(1541,576496490458316848),(1542,15101296729),(1543,13577312604388260847663),(1545,1080992019110232231),(1546,1657386792527921249),(1547,61057026490673648194666635),(1548,8966176068551893532811),(1549,12322934004627232448586),(1550,1139540463198101692),(1552,576493741612023834),(1553,9664200733),(1554,576529479565672508),(1555,576509136654090295),(1556,576517383058546710),(1557,916177787583101432530488442964),(1559,576529479565672540),(1560,1540287703315832914),(1562,2028466291749552949036881277018130),(1563,1540350376485249106),(1564,1094477525197996179),(1565,8929264583050610270409),(1566,1540279456911474713),(1567,73450656103665879947215002),(1568,13355924648406880313355),(1569,183632468197446),(1570,3514711),(1571,1139547611231781084),(1572,157231907782663),(1573,4722929492202868973627),(1575,123617277192009961460531234),(1576,576493191252230170),(1577,616567892894588977933727752392),(1578,1121520017039089872),(1581,1094495670428213395),(1582,9335151511563212128465),(1583,1089990971155439762),(1584,576510784109502506),(1586,623997044361412295409798979800),(1587,9187564034979104710865),(1588,972895731106586825),(1590,11585037213481465954351),(1591,9335151511563212128460),(1592,1540347076943732806),(1594,2028456387322249135360833805762570),(1595,1558314197728321565),(1597,8633923006042299809964),(1598,32040297801453765893636102),(1599,8458366497383761163934009743867930),(1600,123708816728209),(1601,2028466291749516060051783729364998),(1603,62128917282904),(1604,4722911482202137485337),(1605,145657470096019569166547312004427082432546),(1606,12987070831177098764368),(1607,4722780864068108902429),(1608,76171514204269013838307544),(1609,6936818045462168944774),(1611,120960976576539),(1612,9298280542513911234761),(1613,15200693644017212915800),(1614,123709555286215),(1615,940873120095320660024565923891),(1616,284758551638698846532672381015),(1617,8929215044004330766538),(1618,9335169527061703000269),(1619,4722884447410435317786),(1620,11585118260682304167978),(1621,1139544860908806301),(1622,70428452361209932601024662),(1623,1121523315305160857),(1624,1932092624492707862),(1625,247615514129584100224161562642),(1626,13318846477486608433158),(1627,34760602292582301121052759),(1628,1121530463137489065),(1629,2535581007851665260734022372622370),(1630,1288079522683576334),(1631,626472622208523650349258932396),(1633,12618090910408166268950),(1634,12618090910408166268998),(1635,1558314196654506013),(1636,15033909306),(1638,103366642786331),(1639,66498742345067553988214924),(1640,118211594018951),(1641,183623811153947),(1642,12766651151866193903690),(1643,114852565094406983399596124),(1644,307042983687456028022492430370),(1645,9335169527061367455961),(1646,113652604392412726822567977),(1647,114852675792886373922201692),(1650,8929206035155875692742),(1651,972895730301067417),(1652,1139544311555612853),(1653,1040432130579177622),(1654,183624683593798),(1655,1139547610225058000),(1656,222108463186019),(1657,968389381894381703),(1659,7674768884196946591880),(1660,626468388938715869480406302854),(1661,15435874401),(1662,1630361895557636173),(1663,465523393786755840861655188370248951742470),(1665,8929066404873044705419),(1666,111225898279994892218802223),(1667,986391685037965469),(1668,1135043461982617789),(1670,8929066404872709161106),(1671,1396214294534086678),(1672,846779546028187787),(1673,1058449279075721355),(1674,626470808303217832652583919825),(1675,990912328638898323),(1676,8929282601297611768013),(1678,1085492869623152852),(1679,626472924366146514227314466984),(1681,1139539913106481325),(1682,1139544312226742453),(1683,8929070911221921120426),(1684,1094503367077224661),(1685,1117024664621359281),(1686,576524531696156754),(1687,623996742166607659126263726214),(1688,599231896087867832412541731028),(1690,2974031),(1691,134706416558269),(1692,2535600817311215543840439949131810),(1693,1121528812863414441),(1695,7969817691493336531089),(1696,111611974123661),(1697,12765561280206010277917),(1698,116009685147786),(1699,7969961829224621981831),(1700,1360181098931675150),(1701,1013428126947156118),(1702,1116992773347090489),(1704,2535600816102142132265419658395682),(1705,1058448728715903115),(1706,117269494144196338226946082),(1707,14942272563556993163270),(1708,12214607926),(1709,1026944424931295389),(1710,122105197422654854925770786),(1711,1139531114798727325),(1712,133605831155925),(1713,981904030141407378),(1714,896341737088814160764230697007),(1715,120960977551507),(1717,990895282651816076),(1718,139102986313901),(1719,1121529913046163637),(1721,103366643761299),(1722,1139531665762648237),(1725,114852565058373786924490781),(1726,98416425255046),(1727,8966135548799832473746),(1728,562985691509047338),(1729,1040432681274695830),(1730,8633859946850014077069),(1731,569508639874179046496250413171),(1732,8855274904080005603375),(1733,111829918476942290041921591),(1734,1657386792259166225),(1735,576487143736950822),(1736,11437499272096421175334),(1738,6369444173129812637842476311650351),(1739,13060772240176380764199),(1740,1139531115805253786),(1741,13577744960948678787120),(1743,1089992620221554834),(1744,8486511180284925698087),(1745,133605830647955),(1748,1540279456911474743),(1749,1008920677552586888),(1750,8117553791813956362419),(1751,96718788444595699669467183),(1752,1876192),(1753,183623811153967),(1754,11437765008663691845682),(1756,1121530463204548777),(1758,1504264404458881038),(1759,1080994218401956011),(1761,9335169527061367193780),(1762,213862662881379),(1763,98967590600768),(1764,824256600088977543),(1765,126458199072832),(1766,102816753819818),(1767,76473487157030168680571050),(1768,995415378779332754),(1769,9335151508261589835914),(1770,98967590600801),(1771,68915671624570731414888598),(1772,69521167570066619963170950),(1773,968389380350853254),(1774,224308023312483),(1775,12322934004626560786446),(1776,1504261105521393734),(1777,1504261105521393678),(1778,8966153565944704819334),(1779,968374537145409671),(1780,1974499),(1781,9298172442927037055132),(1782,1139547611231781052),(1783,247615514129579596624601300998),(1784,9335151511563211866284),(1786,788223404620783751),(1787,1026944424327389329),(1788,9187577558973266985127),(1789,623997044361407791257462661287),(1790,990912328102027403),(1791,1058466873409249419),(1792,13577348635934797389872),(1793,111225640025577860217970735),(1794,7969898747490334834833),(1795,3247018815225808371782),(1796,9187564045973885362352),(1797,1139547610761617589),(1798,8892357587952868196564),(1799,1558304301117038618),(1800,1085492868750647441),(1802,990912328639144093),(1803,599232500292505206097327055048),(1804,1139544860908757149),(1805,13355929156955920621615),(1806,31133049948863736691679246),(1807,9187528014429429596364),(1808,4787193425973211725245750300614796),(1809,138553498501185),(1810,7018260929841785696351109249458205),(1811,131955691233424),(1812,1135035757280059467),(1813,38690238458684245210308696),(1814,972895727415115923),(1815,1049465171511795922),(1816,599232499111769452597506089134),(1817,941344690761965702),(1819,132506252288153),(1821,918845935957803149),(1822,1026944424528707788),(1823,7969822201690302128264),(1824,9187397382547679944840),(1825,13208386729564038815782),(1826,80273610948705),(1827,224308023345251),(1828,599232499111769452597506064552),(1829,1135033558256771143),(1830,128656887865482),(1831,75264635363083714307678375),(1832,1080980472493310064),(1833,1139531116342124698),(1834,954879131560116373),(1835,1035951067181662289),(1836,20771479616320841815933116225465679906),(1837,9150639029324163661929),(1838,1116991675178483832),(1839,1630361895557619754),(1840,981870491076845706),(1841,968375087236792473),(1842,76171477315281164759933111),(1843,1139543211641249949),(1844,13651113095330339184727),(1845,8412728729038313152669),(1846,124806650757288),(1847,8412557571359201657000),(1848,1026919682631073959),(1849,1089950282312196177),(1850,837755302798958650),(1851,136903225057464),(1852,113643749955257346237980728),(1853,1094495120471548039),(1854,990912328102273181),(1855,1932092074401251350),(1856,68915671624569631903293594),(1857,1094477526137757831),(1858,68915671629080378624761991),(1859,842270998262898835),(1860,626472622208523650349258932401),(1861,968375087236792467),(1862,563016481593065532),(1863,601692661014597148005957599258),(1864,4192710258614144095408718211193115768867061794),(1865,11437499272096421175318),(1867,1139513522210095258),(1868,576524531696025650),(1869,846779546028318867),(1870,1139547609419391129),(1871,119857236893723),(1872,287236849716500806075570118703),(1873,1139547611231748280),(1874,8486484121854260568154),(1875,1008926170479853643),(1876,810742502202146832),(1877,28455182449),(1878,183623408468015),(1879,1504258906229653551),(1880,1396163716999208998),(1881,15033171993),(1882,11437247068317056942099),(1883,1819518574713471015),(1884,134705208270977),(1885,138554572284025),(1887,14942159963120948363279),(1888,16711983320),(1890,1139514620849135674),(1891,747786514375139103323181146126),(1892,96723363782084074471358512),(1893,5030634340138847922045896944132236),(1895,8412683683695116361863),(1896,109412398870107956040917039),(1897,126454038577217),(1898,1099011913835569335),(1899,124806113878154),(1901,136354475212865),(1902,846763051944345693),(1904,122408351372412926619615298),(1905,123315045737123898500644930),(1906,1040432681274515591),(1907,6863017558368784269427),(1908,222109000056931),(1910,123617129618052973334986786),(1913,62481180045575623294736281731837919280),(1914,1914089222441812010),(1915,576519582350270490),(1916,14351864159359312551942),(1917,1121530462734844057),(1918,563012083009732650),(1920,8412728726288996737169),(1921,1026944424595398801),(1922,1026944420635943057),(1923,8966135553199758000274),(1924,63145347830456800377835441619514777626),(1926,1026944424595849361),(1927,14351864157160289263626),(1928,64684246671374755394920582),(1929,76473708765682324488282265),(1930,10884029392041627942946),(1931,626472924550604970307626410129),(1932,1121528813669064924),(1933,1013427026764472460),(1934,1026944424863801489),(1935,1139547611231649980),(1936,4722884429816101527578),(1937,13872496542763753201720),(1938,21270183481367067735327128900281384994),(1939,1585333595798208585),(1940,1121521666642018508),(1941,1121521666642018461),(1942,4125806661722910743014263376384913609589063714),(1943,549957784193497929607120731413282958934050),(1944,11142099159290017587238),(1945,1139544311153205436),(1946,132506252443793),(1947,1139536065151566024),(1948,11585037196439035723823),(1949,139104060121269),(1950,118761685377159),(1951,76473745663674069051441309),(1952,9335174029561348661427),(1953,13429788193594314154028),(1954,76473745650166568704188588),(1955,1121523314298642585),(1956,576519582752784426),(1957,4722884455657577725994),(1958,8929075414271926919334),(1959,1121521666642116812),(1960,7969817698090674757768),(1961,83021718044686),(1962,111830250545370408986271794),(1963,68915671624569631903293579),(1964,13208332681419566800943),(1965,1425423),(1966,9298262516566905512115),(1969,166029410254886),(1970,166029477404714),(1971,76473745663672971553325268),(1972,6789108968389319221384),(1973,8892357563211104788625),(1974,9150404794861318774800),(1975,828762946549137542),(1976,79169132552207),(1977,114852565058373787260248124),(1978,183623811121199),(1980,109412398870107955571154991),(1981,4722848401019082498074),(1982,1693423836756484184),(1983,100615380738087),(1984,91276150149420264703877134),(1985,981902378725490711),(1986,16617195854582279560451134473835200518),(1987,136355549028477),(1988,846779545893945483),(1989,9335043388333347782801),(1990,10470162497),(1991,8117490716677812420753),(1992,1139547609419653304),(1993,8080633257327412322444),(1994,6789217056979600720008),(1995,166029410197518),(1996,9335174031210683146397),(1997,125906296438807),(1998,1558296054712647739),(1999,4612194984015327617083),(2000,8264983604474263158880),(2001,138548129792015),(2002,7674552679528794251400),(2003,623997043402050974995499638963),(2004,1835164),(2005,13208413754460270772311),(2006,1121529912375025817),(2007,13208337187767973240879),(2008,1612345298024849446),(2009,1121530463137374361),(2010,9335147001915733975254),(2012,1080962878159519856),(2013,111829881506892948957519927),(2014,9003105606937009922230),(2017,297137952068374072137322389544),(2018,104584701487576381735501911),(2019,15704342625),(2020,1026919682966642856),(2022,7626800101776549144912080545464376),(2023,73450656238788712510881960),(2024,1094498966950027442),(2026,15705309290),(2027,1396214296614469687),(2029,14630527066),(2030,981883686357368922),(2031,1080990361923018823),(2034,9003105606939157668054),(2035,8965959893569615552647),(2036,1135026965348057115),(2037,5111781311528574055189794104475704),(2038,15034171482),(2039,76473745663680668939780263),(2040,1103514962096447634),(2041,1000289707586574404256400736290),(2042,981886983817609243),(2043,2129900615736198756450881027457048),(2045,4722929496602325114972),(2047,827018908129600988872463540271),(2048,1139534415481471184),(2049,73148720008353628869181578),(2050,131951865561200),(2051,1085492869623152793),(2053,6789226061979496546439),(2054,1035947767103152199),(2055,103371644061172647422779414),(2056,8486484144393913065499),(2057,842273747645841542),(2058,16107044961),(2059,557138306461838821665126088838),(2060,11142315338119512449041),(2061,968376736571383955),(2062,12322934004627232448526),(2067,102266997989527),(2068,16644833400),(2069,73446966471072129072193565),(2071,13356005721448725102683),(2073,9187564041576979792029),(2074,14631010394),(2075,11437526317883373985814),(2076,16913268860),(2079,1121514516997619865),(2082,1134992876326363161),(2086,136354072633434),(2089,7969961800084342595720),(2090,6457018031068129837153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa44cc0891a91 0x253e03781670226 0x25fc3dd81851179 0x254610d8c508f77) (w 0x1d0a03bc27700ed 0x14d45c349c7847e 0x273e66189708a6b 0x22a24fec2b31d0d)) (q (w 0x2b842974a0f8306 0x50c0618b1a9433 0x1f2222bc14308ae 0x7fc4c047c986b6) (w 0x78415981a29463 0x17c20d1c30105fa 0x383a529c61b1582 0x117c3db4a618fe6))) (q (q (w 0x3abc04b47b788ca 0x29e623b852e94d3 0x26f254bcc231199 0x5fc4714aa38a32) (w 0x2afe0bf88de955f 0x3caa560c1851181 0x18e42e38b8308b6 0x187c8228a9f0aee)) (q (w 0x260c54f85c70a32 0x5ec79588cc959f 0x2e0c22d85190c3e 0x2a7c2bb86390b8e) (w 0x166a30fcacf0e4a 0x32044424acf9716 0x102620f840895bf 0x25a3c3c78712f5)))) (q (q (q (w 0x8cc6f04ae584c2 0x1aa4579844108ee 0x324437785e30b2a 0xee430f86850c72) (w 0x196431185a308c2 0x15dc04786570f0e 0x2bca119ca9f0b8e 0x16542a18b8b1942)) (q (w 0x168c11985db0cf6 0x195c64c86230f0e 0x1a1431c84610cb2 0x2a7c2e38577011e) (w 0x319c2ca42338c3e 0x196454a81631c1a 0x8cc04786851932 0x15dc31c85c70c3e))) (q (q (w 0x1cc45c8408f953e 0x1cbc4b942339b8e 0x24ea230c8e71386 0x25e44bd897f0f1a) (w 0x250a2bbc97512da 0x26fc4e089c50f1a 0x15da2e3c9bb1312 0x8ca2bbc5c70e62)) (q (w 0x171e0de81b70376 0x382c389837f0465 0x1cac4fd45e3811e 0xd146a1461f92fe) (w 0x235423b8361024e 0x178a1a2c731138a 0x1cc44bc46238bf6 0xcb45b24639937e))))) (q (q (q (q (w 0x1b0c4664787865e 0x1cc44bd4345868a 0x1cc44e246c39382 0x18e43088d650b46) (w 0x1e3654e86c30436 0x239e4a187311275 0xcb675c832d0df1 0x1be64e2873112fd)) (q (w 0x2716575851508c1 0x27ee4f8872b12f5 0x2a7e72e872b1b8d 0x15dc19483250465) (w 0x1cbc4bb83ae8aef 0x1cbc4664aed9ca2 0x1cbc4544af391be 0x26944b7472f9176))) (q (q (w 0x49c5308828934b 0x1e8439888cd092a 0x23c5ff85810afa 0x150c55085c715de) (w 0x25d224ac6c30436 0x32d22c0c9bb0e62 0x5c0cd839b08f6 0x97426688410102)) (q (w 0x2af455a8b6d14c6 0x86c3c6882b104a 0x11843328aef0dae 0x1be42d183370b02) (w 0x1e3631c83b90d86 0x32dc37c86bf1fc9 0x2bbc272808f1542 0x18451a47a19332)))) (q (q (q (w 0x1afc3858be29053 0x8cc19486d29083 0x2b7434f82cd0192 0x8ca064caef011e) (w 0x3242bb46d38652 0x2bbc36b86f1060a 0x37a432b86590cca 0x2a74230865b012e)) (q (w 0x15de4148dd28193 0x15dc6e686d31a4d 0x21043258be30e1e 0x23c57784610cae) (w 0x1e546da88e68aef 0xa4423684cd0fd2 0x15dc56e869f17ee 0x210437880c9060a))) (q (q (w 0x2bbc272808f0c96 0xee432d8de90cae 0x118432c86391332 0x2bbc6dc85e28aef) (w 0x1afc2b389bc8bc7 0x15dc577808f0bc6 0x1b4e12580c88acf 0x2a743c686bf1bda)) (q (w 0x15dc34182690ace 0xfa428489990f42 0xe8c1d283cd0a36 0x37a457784e5011e) (w 0x195c36186590c72 0x159e230865b012e 0x1c4458586750191 0x171c230808f158a)))))) (q (q (q (q (q (w 0x2ffc24a88688193 0x2bbc04780c90f42 0x196431c8de90b8e 0x196c04b86570d86) (w 0x239a064ca9d08c2 0x211c34182910eb2 0xebc37c86491d42 0x1b2c35f86e90dda)) (q (w 0x23c54e80c90d52 0x196431c85c715de 0x196c04b86570d86 0x2c92064c56708c2) (w 0x173c10e8087076a 0x2af45b6825d04c2 0x2d54415882508e6 0x15de2d183f50c1e))) (q (q (w 0x1c5c33ac3811f51 0x15dc4b8870f958a 0x18e42c085c712da 0x25c32b86c30cb2) (w 0x1184324840f0cb6 0x2a823c6c269011e 0x1cc44c485770e1e 0x171c0cf829f0f1a)) (q (w 0x103c32b86c30b02 0x72c134808f0c92 0x196c04b86590c72 0x10dc307457788c2) (w 0x28e441382610b9e 0x1a444258849157a 0x1d6447381cb0aee 0x18e42d1865b012e)))) (q (q (q (w 0x118432b86c30cb2 0x36b438b457784d2 0xfbc1fa8aa1158a 0x1a4442488270c1e) (w 0x168c34185770522 0x1bb41d786f90c92 0x1aa436586bf0dd2 0x18e42e38aef011e)) (q (w 0x118432b86c30cb2 0x178a2bbc0c90ace 0x178e230867d0cf2 0x118457786230d05) (w 0x1e8425a867e8c47 0x188c3248bff075e 0x159c06485770bc6 0x37a42e38aef011e))) (q (q (w 0x195c36186590c72 0x3d9c1a240c988c2 0x86c24a83f51332 0x15f42b58a9d1542) (w 0x188c1d7835b0a86 0x1ba41f487130e22 0x37a42e38aef0d06 0x195c36186590c72)) (q (w 0x2edc230865b012e 0xd1604780c90c4e 0x23c2f186d30e25 0x211224ac4610cfa) (w 0x239a2b3c1cb053a 0x2a7410d85671c62 0x1be42d18269012e 0x1cc444645678c72))))) (q (q (q (q (w 0x97c2bbc07b1ee2 0x3dac348884b157a 0x9a42e384610522 0x26642848b428bc7) (w 0x3d641f78aa108da 0x2db430a8e5f0d1e 0x1de43bd8b4f165a 0x1d6447381cb04ba)) (q (w 0x196c04b85c70bc6 0x1bb436686a904d2 0x125435f86f90b46 0x23c0648627068a) (w 0x1b0c32c863915de 0x2662284c4610cae 0x10640438bff1c3a 0xa5466c8a75081e))) (q (q (w 0x1a3c348839b016a 0x160433285c70df6 0x18e437c85a304d2 0x239c04b8215033a) (w 0x8446e7823303da 0x1afc37685670a12 0x196c32b86c30d52 0x125436684610cb2)) (q (w 0x2bbc0648627068a 0x15dc13041ed811e 0xa340f6884b157a 0x239c6e781cb0466) (w 0x159c13480970c72 0x2bbc36686bf0dda 0x189c24a86a9011e 0x195c36183450192)))) (q (q (q (w 0x84423086590cb6 0x3dac53241ed8a12 0x1b3437681ed0eb2 0x3243138345092a) (w 0x2bbc04786590cb6 0x8ca064c5c708c2 0x294c55041ed8516 0x311c3db86390df2)) (q (w 0x1184577808f0cb2 0x266433b84410b8e 0x28345778e1109fe 0x32423084e50b8e) (w 0x19dc064434594ca 0x3247088bb708c2 0x15dc230808f0b8e 0x3262308bc7068a))) (q (q (w 0xd160648b8313f5 0x27a20d4c1a90c3d 0x3244bc872b1706 0x21ac558808e892b) (w 0x13fe064808f0b26 0x24ea284cde91ac1 0x12522b3c8a901c2 0x336c3138cb70cb2)) (q (w 0x14240d4834509ca 0x2f5482684fd134a 0xea425683ad0cae 0x324287808f096a) (w 0x13f66a68b34896b 0x14a2284c56317c5 0x189c5708cdb0a86 0x17c465b84770fc2))))))) (q (q (q (q (q (q (w 0x2694284904d07ea 0x13940478b81092a 0x2a7a24ac9fb0192 0x15de0de81b70376) (w 0x12522c0c5751949 0x15dc2c086570cb2 0x3240d484b5011e 0x16060648b83092b)) (q (w 0x27342948ae30be1 0x19642a183f508ee 0x2ac44ce89d1135a 0x139404785090b02) (w 0x125428281a9096a 0xeac67741a98192 0x125427f808f0352 0x25e20d4c6570192))) (q (q (w 0x166a24ac9e90e56 0x3aba2c0c0c909fe 0x164e1fa87e5151e 0x1a9c3418f6b17d5) (w 0x25c2c984cd08da 0x2e84363870b0cb6 0x196408384950772 0xfa48268345134a)) (q (w 0x15e428185170cae 0x160455585630aea 0x6a434282530aee 0x139404784ff096a) (w 0x6144be41a98192 0xd162138cee84a7 0x2bac28c81850e5d 0x2bca24ac1a90192)))) (q (q (q (w 0x12540bd818315be 0x1464287872f15da 0x3240d48aeb138a 0x60e2bc85988193) (w 0x11844bb8a2d1555 0x1cba0d4c08f0192 0x25dc0d48f1d02f6 0x324230818315e6)) (q (w 0x3242cc417b811e 0x5f457941a988c2 0x5ec44281a90af2 0x362a0bdc461011e) (w 0x1256712817d8fde 0x15e4579817f02f5 0x5ee04784610352 0x125a0d4ca911e6d))) (q (q (w 0x15dc0d444619c2e 0x5ec064808f15de 0x12d63cf8682892f 0x13fe2b1856f1f51) (w 0x15de54981871d65 0x47c08e80291e21 0xcbc01c8a81041e 0xa62fd8d3b051a)) (q (w 0x3245328fa90aee 0x6dc0d4849702f6 0x16060bd80c9011e 0x6a42bc803d12ed) (w 0x5ec064808f0b32 0xcb40f684b48b27 0x23c3e085f908ca 0x160424b817b0192))))) (q (q (q (q (w 0x15dc7d48a650b8e 0x3a7411941ed8b26 0x3ea42bb81ed1cce 0x5ec064808f0b26) (w 0x24e2047c581092e 0x32676389611576 0x28a20bdc47709a5 0xedc2e441ed811e)) (q (w 0x2aac01d80b68467 0xede2798c3c865b 0x40aa232c27f0ce1 0x23c5f744978aa2) (w 0x12d22bbcae1096b 0x164e34a8581965a 0x2ff22e3c08f1445 0x17c614e85e3811e))) (q (q (w 0x34b230fc37f1ae9 0x31142e34623811e 0x5e4265843e8c73 0x15e481a44cb8fa2) (w 0x268465389ee8cef 0x1db421d46799c1e 0x14bc1fd8f848cff 0xecc570854f0a9a)) (q (w 0x23d45f78bb10776 0x16d469643fb87ea 0x68430a468f8b76 0xe5c1fd4615833a) (w 0x185423b88f50d1e 0xfee1fa8bef169e 0x134a30ac08902f1 0x10de2978179086e)))) (q (q (q (w 0x2a2347c3f5148d 0x2f7a361c08d0062 0x356c80346cd972e 0x3d454546d39c6e) (w 0x1d242e34035806a 0x1bc22f80aa8dd3 0x1be632d80928ddb 0xfb2387c0cd02cd)) (q (w 0x6e4147472b8056 0x1c84612428f836a 0x144c3b1472f8c52 0x1db60478aba8e63) (w 0x2aac28bc5171459 0xcb478b478d9e3a 0xcb674e86f30d96 0x17ba3cfc1b91e89))) (q (q (w 0xfd436645ef85c6 0xffe1ff8e7c8d9b 0x2aea3d0c08f0e39 0x31ea3dbc08f00f6) (w 0x6e432b8de91fa2 0x2bdc16847e1855e 0x1fbe5c585988fcb 0x1efa412c16d12f1)) (q (w 0x2972414c449088a 0x1aac6174841811e 0x31542828162908b 0x35f402b8266908f) (w 0x268a424c0f505ee 0x1a5423684771bb6 0x27b452e85a31632 0x51432f89b3011e)))))) (q (q (q (q (q (w 0x295c404829113ea 0x78c4f28d7306a2 0x375a425c1e11926 0x75c4ea884b044e) (w 0x268c2798a3690d3 0x25f44fb901b0636 0x202435482d9011e 0x8b445d8df10f3e)) (q (w 0x21a4117822716ca 0x7840eb89d51096 0xdec1bf8fb8845f 0xbf2117c1d7045e) (w 0x27547378fb905aa 0x5fc4be42d983ae 0xb641be879f91be 0xb640f08c9285b3))) (q (q (w 0xec446389a29097 0x21a651d8ca70c3a 0x15444348dfb0f65 0x26cc32f88df13da) (w 0xbc44048145027a 0x27e44f281c1018a 0x27d40f0884b0242 0x8bc16c8a5703c6)) (q (w 0x4e409e880883c7 0x1ece16c8e9a845f 0x2a9c1428f8d12f9 0x89c0f14869844e) (w 0x202402b886905fa 0x212c11782d90f66 0xc8c80241e383c2 0x39bc7dc8ad50346)))) (q (q (q (w 0xb640eb89d503c6 0x68e0f0884b045e 0x22c44b41e38602 0xe54134818904ce) (w 0x28a43d5897d011e 0x23c16cc35b060a 0x1ece0f1822d0346 0xfd44d187f314f1)) (q (w 0x5144d982f91446 0x197c64989ed0242 0x145d689f50cc2 0x1ece3d981a30016) (w 0x212e44b818912f9 0x23c3d948698116 0x297458c89028f67 0x62444b488d9d12))) (q (q (w 0xe048024897811a 0x27547378cbf143e 0x1ecc1598809054e 0x23c52e8b191206) (w 0x68c5d6865f0cc2 0x225c13348c78522 0x231c113837f111a 0x197c52e8b191206)) (q (w 0xa440d18bad0cc2 0x1ecc1598809054e 0x22ea3d9c97d011e 0x231e195889784a6) (w 0x3ee20f1c1e30f66 0xc0a3d9c323064e 0x225a0d1c1a303c6 0xb6440441e38f66))))) (q (q (q (q (w 0x231c0478b8501ea 0x78c113835113fa 0x78e0d182f505e6 0x8bc3cf42d985f6) (w 0x8be1ac82d903c2 0x2c6448183810f3d 0x1984047865f14ba 0xb6611782b50522)) (q (w 0x22323d9cd110f3d 0x35f40118267011e 0xbdc330865f0f66 0xd4452b8291054e) (w 0x225a16cc1a305b2 0xbec6be888d81ea 0xb640d181e3045a 0x20240788896918f))) (q (q (w 0x68c11688c703c2 0xfec4d942d985b2 0x2db42728b5a912f 0xee42d18a5d1852) (w 0xc746a286a6918f 0x279446389f5056a 0x68c06c86610b62 0x231e4f682d903c6)) (q (w 0x202607d80fd1011 0x68c40488c71345 0x1a42404c65f011e 0x197c4f685a30b02) (w 0xbec14889f513ca 0x16060f1831d0d52 0x1bc4103886904cd 0x202411686610b02)))) (q (q (q (w 0x1e7a16cc1e305b2 0x27541a582d91d02 0x78c17d8809045a 0x8ba0f1c8090f66) (w 0x68c17b8809045a 0x5fc4bd41a383c6 0x3e0c26841e391ba 0xc444a9422f998a)) (q (w 0x2abc4c042d992d2 0x1ece0478f488b03 0x2d3c25a48098436 0x231e0478b5690d3) (w 0x3142473c4c915f5 0x9d412e4903853a 0x26660c2887684bb 0xe641ce860f131d))) (q (q (w 0x26960478d8e9347 0x134426984a10905 0x1c1425586b88907 0x28a443183631896) (w 0x271620e8cf68d73 0x2c0a18b5d1635 0x9fe13f8d9a93f7 0x166a516c14706a9)) (q (w 0x4e40b24a478af2 0x3f6c2bc89a894a7 0x6244c14a61a06a 0x3bec0804a8b913a) (w 0x63447f4a918a0a 0x29940458a9391e6 0xc0448380231522 0xbcc15989310402)))))))) (q (q (q (q (q (q (q (w 0x1dba54ec2b5054e 0x2a746498b891c4e 0xa9c15a89310bfa 0x15c0db802305e6) (w 0x299254ec65b0116 0xfa47d34a9f8116 0xad449885ff074a 0x196c33085ff854e)) (q (w 0x198454e4aa185e6 0xefa54eca9f1542 0x112c5bf43bf8b46 0x2a8616f8f64953f) (w 0x2b5a557c08f1851 0x2bfc4df4abb81ea 0x2aee55d901295ab 0x3d3a56fc27516d5))) (q (q (w 0x26f4571cd5b1902 0x25ec0c288b895d7 0x23c41e4aed8c52 0x2bbe79589bc907b) (w 0x2bce047866d0882 0x2bca0bdc3b902f5 0x2bb641e8b0d15da 0x404a211c4231c75)) (q (w 0x6144c1488d911a 0x223457688c115e7 0x24c42ed901301ea 0xa9c1798abb056a) (w 0x273e4e7896e911b 0x24555861f0f05 0x2bb62d485f50be6 0x1c5a30fc5750c3d)))) (q (q (q (w 0x26f21a2c575068a 0xd161a28af78702 0x242bc82271459 0x39dc2fe85950ede) (w 0x1bdc36483af0a12 0x2bb433183451706 0xa9c15982b5111a 0xac07e80f505ee)) (q (w 0x404c1798abb161a 0x10241158b86868b 0x165400485630e16 0x1b241d78e770bfa) (w 0x2c345c186f30dee 0x190c57b87168813 0x24da204c4090aea 0x356c4de4509883a))) (q (q (w 0x2a822cac5090b36 0x2af42ca821115d6 0x25c0478b0d0e3a 0x102449885ff0bfa) (w 0x3d41a2865f0cba 0xbcc55d82b52026 0x29c44de4595854e 0x2c342ca83af1706)) (q (w 0x102449885ff0bfa 0xa9c17982b50cba 0x404c07a8abb068a 0x2c3433d8aee868b) (w 0x3d415382b51262 0x2aec1a2901305e6 0x2b9c4358cee8813 0x2aec1a28409161a))))) (q (q (q (q (w 0x146480b434585e6 0x9541458fa9137a 0x1c4c028813d0172 0x192c1bf8229039a) (w 0x102658680050366 0xa345328ba719dd 0x192422f86828b2b 0xfac08886d5007e)) (q (w 0x1bc425b8595041e 0x10245a285fb1a76 0xd1400282f7054e 0x40201fc2f3161a) (w 0x3ea21f5cbff0a26 0x2d144838a9106fa 0xd140028b0d0bf6 0xad401f89310566))) (q (q (w 0x952204c2a705e6 0x1ac33e84090c9a 0x8a400282b307d6 0xfc49885fb168a) (w 0xa9c1798b0d056a 0x19ec2cf406b868a 0x1bcc7ae8f571f52 0x17ec5a2822900d6)) (q (w 0xad4153803f1262 0xfe1a282f3161a 0x25cc4e18bdb1a09 0xadc2e3406b811e) (w 0x10265ec806a856f 0x2b1438684d51775 0x2a7429f8865039a 0x5140028c9300b6)))) (q (q (q (w 0x34dc5ce4595868a 0x81c37b86f107d6 0x16543e2824b168a 0xacc15a81451926) (w 0x2c341a28005054e 0x12c424e459585e6 0x17ec3308e2e8bf7 0x2b5c28286f30dee)) (q (w 0x40417982b50b2a 0x25c1598345000a 0x99c10385fe8203 0xad44988a9d0cc2) (w 0xfc17b82f3054e 0x3ea22cac345045a 0x19d404b83451a22 0x1662326c0970b2a))) (q (q (w 0x146415a8efb1a6e 0x19d617981010c9a 0x212405c8207202d 0x19d46498d110f1a) (w 0x193477d85190dee 0x40404b822d0b2a 0xbcc5868345000a 0x1bcc05c90168203)) (q (w 0x4f41f589bd065a 0xacc5a281cd0c3e 0x2c341a28005054e 0x83405b40b985e6) (w 0x3bec28c86cb0dee 0x10bc6df40b7937a 0x4f438b816b06aa 0x2e405b8d130af2)))))) (q (q (q (q (q (w 0xbcc01f8345054e 0xfac5cd859e8173 0x356c0b5806900ca 0x2ea034c005027a) (w 0x1a44de8efb0a32 0x2ee58685fd041a 0x3bec28c8f5d0b31 0x17fc2f98069137a)) (q (w 0xad405c89310176 0x2c341a282a70566 0x2982034c2f3007e 0x1aa42d6869308ee) (w 0x43425a86f3165a 0x2fe40b2816b01a6 0x4f445680650f76 0x2b5c7d48a6501f2))) (q (q (w 0x1415a829100d2 0x14d2034c2f3068a 0x135443240b98462 0x95611482548177) (w 0x28d2196c9071521 0x7347ab85830176 0x10ac5c386630bea 0x1bc41f58a91083e)) (q (w 0x2c340028d370de6 0x317c2fd86f28177 0x10be2018b8687d7 0x2ac331850908d1) (w 0x8341038a6500ca 0x3a0449885fd0bea 0x2c341538fa90702 0x95c03483490696)))) (q (q (q (w 0xbcc1a2803f0202 0x2ec2cc420d856a 0x95c03483490696 0x834196803f0202) (w 0xacc1538345000a 0x3e4201fc2f3056a 0x2dc0e640bb8a1e 0xd2c106803f0702)) (q (w 0xbcc1538b0d00d2 0x4f43cd403f868a 0x25e2034cfa914ca 0xaac52040b78952) (w 0x8367608f0c8203 0x10f2179c285012d 0x2c8c5b2432d889a 0xcac541434583fa))) (q (q (w 0xf3c1e9866c8953 0x135607084d0879f 0x51a287c12102cd 0x175460945358ac6) (w 0x165601f83008b07 0x3f9a2d6c08f1815 0x91c50b45d5804a 0x39b456845f593fa)) (q (w 0xad45d98247068a 0x6921a2c2d503fa 0x2f122fdca57142e 0x27f406185f51dae) (w 0xd145e045f58016 0xd1615a82fd0606 0x368c2d885d71479 0x1c2fa8303068a))))) (q (q (q (q (w 0x181c4b845f5856a 0x25ec4bc896f12fe 0x25e41df897e8bff 0x373a1dfc08f12f6) (w 0x13b443646078372 0x16562ca82fa8c9b 0x165233ac3b918e1 0x34c233dc1db0652)) (q (w 0x166443e84b71a2a 0x19f67298fa8896f 0x2a5a349c3811a0d 0x1afc34f46c99f1a) (w 0x1b5632d87e08d97 0x3762378c3a91025 0x12f42fd470d800e 0x1dbe2de8fb48bf7))) (q (q (w 0x210a0ffc72903fd 0xe8c76747298756 0x1f860058a028f8b 0x1d32409cec11921) (w 0x23c518474d874a 0x88e0ce82229087 0x3fea22bc00b08ad 0x1c9c52547218e42)) (q (w 0x217e1cd885e9093 0x13ea117c4c3045d 0x1cb471544fb8736 0x2e668980b88e5b) (w 0x3faa432c7271de5 0x1b5c0ff486b9d76 0x1f161d387c483ff 0x2112446c7271641)))) (q (q (q (w 0x1c94625471f8e3e 0x21161928d1e8e4b 0x2dda477c0fb11dd 0x1b5c4354907811e) (w 0x24c62d88f0690d7 0xdee1bf837b1cd9 0x10ea0a2c14510cd 0xfbc621486795f2)) (q (w 0x1d6c3c28282926f 0x1d6e32b8bd48507 0x2ac468e845b095a 0x40344cb445b90fa) (w 0x3b723c2c67f087a 0x27f629785290242 0x222c4d98ddf135d 0x75c04b4a03932e))) (q (q (w 0x160e1ef858283af 0x101a50bc1bb1705 0x1f443c24407883a 0x409c35147858b8e) (w 0x524028816e945b 0x93c0b44149829a 0x124c15c86a6849f 0x7ee0fd8ab68573)) (q (w 0x2932518c06d0155 0x15c0a64a3587da 0x290602d840c947b 0x1b32525ce291371) (w 0xa944d489c117b6 0x383c1fa8cd2854b 0x29360b58fa88d9b 0x27da16cc2d91271))))))) (q (q (q (q (q (q (w 0x252e4a5897d0622 0x27de78f8251188d 0x29c63078d350875 0x13940478a372051) (w 0x3cc7b44a83860a 0x2a5e50e90529523 0x25aa065c0f30195 0x2a7657a88cb06de)) (q (w 0x5a2550c6c71c31 0x367c2a041498292 0x39643d14ab78a7e 0x240a3d1c4f509f2) (w 0x3b44a34abb811e 0x2b4632f8096928f 0x254a573c44b12f9 0xee44a34aeb953a))) (q (q (w 0x25e24a3c4cf099a 0x29f2577c08f1852 0x106c53f4af58282 0x3cac2318ae295f3) (w 0x2b3e28b8ace95fb 0x2df2529c0cd14a5 0x2bfe2bc8183176a 0x320471e8b811e01)) (q (w 0x2c7631c8cc2960b 0x32b2590cac90969 0x3c22591c0f90656 0x2fbc630886315c2) (w 0x3bea599c1311452 0x22470e4b358656 0x5fc4bb4b3784ee 0x3b440e4b4391b2)))) (q (q (q (w 0x3874449481d8772 0x23c5d84b559102 0x15c40dd8e1e96b7 0x34b25aecd6d0aea) (w 0x934047847716a6 0xd544b04b538496 0x23c65381212022 0x9141258b530b46)) (q (w 0x35b42b185790a86 0xd544b14b5396ba 0x329a5b1c121024e 0x23745b18b77811e) (w 0x92c2bc824516a6 0x158c33b8d6d0a86 0x23c5ef46779ada 0x39cc1428a6896a7))) (q (q (w 0xfd45a98a8f1216 0x35b42b189b513ea 0x9346f689e713de 0x2aac2fc86770496) (w 0x19de0dd8d6d16ba 0xf7c33b8ce51159 0x37b42b881bb1556 0x35b42b1824b049a)) (q (w 0x24e40478c8e8cef 0x2d4a485c8c91282 0x25067d789399472 0x284c4b0817d0a51) (w 0x5f64858941135e 0x5f44f389411299 0x2e472488ad012e 0xf7c32f900319ca))))) (q (q (q (q (w 0x1aa43758aab0be6 0x19dc5c3871307de 0x6ec0d981b90bb6 0x15c42bc8543048a) (w 0x92c1268ded0aea 0x27ba0becd6d0ac6 0x15d61f783f5170e 0x49c2ba85770a59)) (q (w 0x158c4da8543048a 0x37b46b6857911c2 0x22f2093c24b049a 0x15d64a684a9031e) (w 0x25fc2ba82e11a4d 0x91409389670372 0x92c1268ded11c2 0x49e6b6817d0af2))) (q (q (w 0x9a437b83051815 0x29ea2bac36102fa 0x16242ba893b092a 0x23c37786a90df6) (w 0x3a6224acd6d02fa 0x234c4648477053a 0x35b42b18579092a 0x23c0be86ef0d52)) (q (w 0x35b42bc89bc892b 0x5f424a85758952 0x5f42ba4127824e 0x125630388ca82fb) (w 0x9346f682450c0d 0x37b424a82350496 0x9146b68579049a 0x22b4093817d0496)))) (q (q (q (w 0x339464e8aaa824f 0x9340dd8ded024e 0x35b42b185710496 0xee42d1816c824f) (w 0x47416b811882fb 0xb5e4bb8aaa846b 0x12562bc88d91555 0x12522bac76f13b1)) (q (w 0x3fd216bc2d702fe 0x17cc55546779d3e 0x82e35f820a8dd7 0x1f923b7c17f1195) (w 0x132a3f2c08f144a 0x3eac4db44cb8e92 0x2143f548bd935e 0x169469648c980fe))) (q (q (w 0x26040c288be9197 0x23860c48b54917f 0x10c2485c74902f1 0x624440494180b6) (w 0x1a6c4b848819276 0x259e2ee8892929b 0x26c24bfc20b0b0d 0x265c4da88bd1d4a)) (q (w 0x26dc51788ae917b 0x26d6047899712e2 0x237c4718a3f11b5 0x372a4f3c17f13b3) (w 0x22456849ef8cba 0x284e1dd848293eb 0x286206dc08f01b5 0xfd425a85c70996)))))) (q (q (q (q (q (w 0x11342324a198112 0x6ec5da878288cb 0x1c5c3258d230c3e 0x9d4338478386fe) (w 0x1e0c3f18598944b 0x400a3c1cb0b0372 0x187c322822b0172 0x2e63c1856306fe)) (q (w 0x1445c1812704a9 0x1461bf861f0376 0x3a6c1138355028e 0xdfc0dc8dc30cc6) (w 0x2e43c185630af2 0x265c0be89ae828f 0x22f212ac9b71362 0x29745708b6d0cf2))) (q (q (w 0xbdc4018e4f096a 0x198c0d18267154e 0x4841a88543011e 0x127425f835500ae) (w 0x93412485711ae6 0x158c05c81470e16 0x15e1bf87830af2 0x3a620a3cb811875)) (q (w 0xdfc23b8ca7199a 0x1e0c354808f0a86 0x3bdc4d042f7915a 0xd540908ca7011e) (w 0x150c1bf82f714ee 0x1eec3c1808f0172 0xf145768dc285ef 0x1f8467c824903ca)))) (q (q (q (w 0x6cc0dc8355039a 0x15c33080b906fe 0x7363c181bb1556 0x69c17883c515d9) (w 0x2e0c2f980510dee 0xdfc30f81b91b86 0x6ec55580570172 0x582028c1cd0f06)) (q (w 0x189c232888b0f1a 0x22641a88d7300a2 0x9d45ef8b13155a 0xbdc53d89b3124a) (w 0xdfc0dd85890df6 0x1e0c02b86610ac6 0x51c5554051811e 0x187c0dd805700a2))) (q (q (w 0x3822028c7830ac6 0x49c2b88aab174e 0x144310864b142e 0xdfc30f81bb0f06) (w 0x1c5c2bc853480a3 0x12f45e085f50492 0x1461bf805114ae 0x3b9202bc31b1199)) (q (w 0xb7c5ba40b98656 0x7a093c97d110a 0x1c6f2414796d2 0x15e02b889e82c3) (w 0xc346aa8f310e75 0x2043be41cd860e 0x39c75a42498432 0x104420c860e85ef))))) (q (q (q (q (w 0x7e40f885ca878b 0x3b0416a858688cb 0x82e78f87630416 0x3cca25fc5ab1b45) (w 0xb8c43045358af6 0x28a45ab8d8f0f56 0x1bca2b8c3630436 0x168c4b0461f9f7a)) (q (w 0x86c528462192c6 0x192e0478c028c8b 0x1834331cb6d1eb1 0x300c21f877d14ba) (w 0x372c60246798772 0x123c6684783811e 0x200e28b8b8a8fc3 0x3d4a374c6e902f1))) (q (q (w 0x27dc1054899811e 0x25ec1fa87828417 0x2e0c28f478392e2 0x147e35f87310ec6) (w 0x24ec45ec44d166d 0x2496442897d12f2 0x19841c8896710c9 0x20dc42a8863107e)) (q (w 0x3db444e8a290f56 0x223c443887b1136 0x1b4c50749678312 0x1b4a4bbc977110a) (w 0x6140c488771122 0xf344b3497792ee 0x22446ad85790a86 0xe4443249678312)))) (q (q (q (w 0x20dc42a8863107e 0x265e2ee8a290f56 0x40bc4d0c65d1129 0x17a4627880d037e) (w 0x2154413839510ca 0x28a45ef87ab106e 0x265c4498967140a 0x3db444e8d5b079a)) (q (w 0x2244443887b1136 0x212c0478189111e 0x25342bc854312ee 0x1a143648a650aca) (w 0x378c32e897a90f7 0x1e42268bdf151e 0xcb2448c885011e 0x2a3c03c801f1b96))) (q (q (w 0x21ec442889117be 0x25344bb884b011e 0x21ee3648a650aca 0x24ea448c5491235) (w 0xb6c0b54967984e 0x356005806501aa 0x2daa16dc1310a5d 0x4624cbc97d05be)) (q (w 0x39a44cd49f7895a 0x16ec2da89ab13ae 0x226c7aa889c9337 0x152438f488b9116) (w 0x6ec1d5807293af 0x212467d8a1480e7 0x3b6c04782751492 0x36044fc436b86d6))))))))) (q (q (q (q (q (q (q (q (w 0xc8e1918f94941f 0xd124fbc4b313ed 0x2f1478380c70186 0xb427040c3856a) (w 0x16745a1845c942f 0x3ea44de85070d92 0x28be4de80f908bb 0x167478e842d17c9)) (q (w 0x11240e28d38885b 0xee430d8afb1c06 0x195c46d89e711be 0x2c4c46788c30cba) (w 0x320a4f3cbdf1472 0xfd40978ead0fb6 0x279c46e8bfb1c1e 0x171c3e88c450fe6))) (q (q (w 0x235c466808f0112 0x14642c084e51186 0x279e7d489bd0b3a 0x25a3f7c5170fdd) (w 0x3dd45684a69811a 0x2f4c46d83b914ef 0x2a3c66a83f511ba 0x23c25a8bdf15c2)) (q (w 0x110425d84af0a86 0x1e3478e859d1bd6 0x40d47c689bd1686 0x168c77e4a7b9f52) (w 0xd6c25e8a9c954f 0x28dc25387029557 0xe5462787bf0d6a 0x179c51488630f56)))) (q (q (q (w 0x1c0e51488370cde 0x2bb61ca86690e09 0xc5c18c86df173d 0x1644333871e8dbf) (w 0x2332585ca290ffe 0x199c3828b37989e 0x2d560fc88c311ae 0x1c1433882c7138d)) (q (w 0x35441618f2e938f 0x2d544e386290c6a 0x7e42f38ee31dc2 0x230c46b8a3f0dc2) (w 0x20dc2a986ab119e 0x2c64514886310aa 0x23324e3c72714ba 0x218c4e384f90dbe))) (q (q (w 0x230c46b8a29106e 0x154c3558727119e 0x1bec54e88cc938f 0x2d5e5e488e296ab) (w 0x30ac2d28b370e5d 0x39e42f48a5d1632 0x1f6451488550dc6 0x3b8c77088f71016)) (q (w 0x271c5ab84ed09f2 0x235c5ac85530aaa 0x1bec39388cf1186 0x154e46a88e30d56) (w 0x17a46a882c51e5d 0x1aac39386e31cf2 0xcdc1b947d98c6a 0x1f6436f82c716aa))))) (q (q (q (q (w 0x18cc3df87bd0f4e 0x20dc4318b190c6a 0x28a452e8e8d0e3e 0x1c9c46788c311ae) (w 0x21541b9c6ab0e42 0x1c9c27a84f91452 0x13d62a988d511c6 0x13d45148b0b1935)) (q (w 0x1aac39388d50aa6 0x28745d244f591c6 0x11c446988d116e2 0x1694696846d08e6) (w 0x35443a1849f101a 0x3a3438f82c70c6a 0x233c46188d711b2 0x1aac39088dd0e4e))) (q (q (w 0x1b9437081f900ae 0x28ac3558a3f0e4e 0x13d4393866513b2 0x23320fcc8e30d56) (w 0xf543718673071a 0x23322a9c7270bce 0x1d842d285dd1b1a 0x110443c8cdd0e76)) (q (w 0x23642ce8deb0fde 0x34b416288c311ae 0x13dc250889f1d32 0x18d42a98373093e) (w 0x3a3438f883710aa 0x1c840fc84e51452 0x238c35586fb0e4e 0x9fc43c41f989ea)))) (q (q (q (w 0x1c0446c8f1d0b36 0x1c9c51488370a86 0x234c2a68d5084ff 0x2f243708d19062e) (w 0x16642728be50a0e 0x9fc397870511ba 0x1a1446788c311b2 0x28a443188550a86)) (q (w 0x1aac27a81f90e4e 0x2f2213fc8cd11c6 0x238c13f8057181a 0x15e0fc854309ea) (w 0x40dc0e388e717e1 0x1c743ca85dd0626 0x3afc77441c78e4e 0x7e610d8a6314a2))) (q (q (w 0x1d8475f877d037d 0x9b4138873b0356 0x7e610d8ed103f2 0x167203dc07b1bc5) (w 0x31a454a427f8a0a 0x128651686f486e7 0x2ae440586b11195 0x13d61fb83f50e7e)) (q (w 0x6740d08e5f1211 0x154e77b89c089ef 0x1a2431ac8510d71 0x32a43088d81123a) (w 0x1d2c75588270c52 0x1ac61b1872f0e3a 0xbaa31ac91d0c69 0xc1c149858502e2)))))) (q (q (q (q (q (w 0x1ae61b1871d0f2a 0x114c43881310ab1 0x1fec3df829d102a 0x1c743a5891d0c6a) (w 0x1ae4392841706c6 0x1a24494866e8ab3 0x32a43088d810d62 0x1d2c75588271626)) (q (w 0xd8c39784ab0e3a 0x1a263148725082e 0x105c34483d71915 0x21845bf866f061a) (w 0x1c743d88eab1626 0x1c941b1872f0956 0x183421c46898c52 0x5426847018fa2))) (q (q (w 0x2cc23f873f087a 0x1c0434a84d90a4a 0x244c3df83d307b2 0x31143e889db1326) (w 0x2cb475588271446 0x12ac3328f8717de 0x18a439283630e5e 0x2ce3ee8969043e)) (q (w 0xe7c67e85a30bd9 0x3aac413866b0166 0x18a431a891d0e4a 0x6ac4b486651f0e) (w 0x276c13e891304f2 0x2cc2ac8be08167 0x1ac431a829d102a 0x276c4c989130d12)))) (q (q (q (w 0x19947c3871d0e96 0x1c941b1872f0956 0x1ae44b489f10c52 0x2ce4b486651f0e) (w 0x184210fc38114ad 0x1c6a1cfc19d0342 0x37dc57f8f1b00da 0xf662bc859b1902)) (q (w 0x11fe2a6846f1761 0x156671b8b8b200d 0x39f20cac1951e31 0xc54176466b8ade) (w 0x135627984d48d63 0x181a35cc08f1841 0x10da303c22700a2 0x99a21bc47901ca))) (q (q (w 0x192c6f047018422 0x120e3ee84828c97 0x2fc238dc5650b31 0x198448f4727811e) (w 0xade27982b68ec3 0x84429f87c906a9 0x18a426c861107de 0xa6423a86948f4f)) (q (w 0x20b441787330f72 0x7dc334863b19b2 0xf4c02480190482 0x2af472182631b1e) (w 0x2cb45ef8a390e3a 0x168c7a4841517de 0xf4e355872e8533 0x11d610586eb15d1))))) (q (q (q (q (w 0x26f231dca011715 0x22d40c48877160a 0xe4c33946eb9152 0x168c81747b98dc6) (w 0x18ee31d801e8f93 0x13ac2c78def0871 0x1f441dc8c2909a6 0x16423ecca23188a)) (q (w 0x1eea2a3c5470886 0x63445845338a66 0x20b610d8f24902b 0xa74149829b03f1) (w 0x2f7c4168abd104e 0x325c74c41f98e3a 0x22a238ec29d1206 0x13cc4db482f902a))) (q (q (w 0x13442698477115e 0x15ce2b9903290e3 0x140e0d485031189 0x6a62b1845b0351) (w 0x116e3bd8ab519fd 0x1eea43cc5630a79 0x168434686a78d4e 0x2a143dd468d88da)) (q (w 0x141466188ac9163 0x1e46ef48c589ca 0x23463ca87a09197 0x3c1444d48e385de) (w 0x26042c090290312 0x34b2473c8bf13ba 0x209c3078bb10dfa 0x23de04783f517be)))) (q (q (q (w 0x1eea48fc3f5087d 0x5843dd49299872 0x25ec1e9897c82c3 0x7c78e49c79306) (w 0x2d0c4ecc5070fde 0x288e7d489bd0d92 0x2dc4354872f12f5 0x3dec4bd4a2b8d46)) (q (w 0x13346e589ef0ec2 0x13945f28a2b08da 0x297455a8a23115a 0xda409185850522) (w 0x1b245a1878d1306 0x3ea44be88cd137a 0x1b245a187ef011e 0x1fba511cfa9137a))) (q (q (w 0x125c4b84a2b8a32 0x2d0c3c689831446 0x23347d489bd0d92 0x195c4bd4497811e) (w 0x15644b885511666 0x1e344c18369092e 0x3ea44de86c91686 0x327a24bc08f119a)) (q (w 0x28a42c2861d10c6 0x15644b88551011e 0x1e344c183690246 0x3ea44de86c91686) (w 0x110466e4a23919a 0x155c5f28e910b2e 0x2cec68c87050a86 0x28ac4c089c70d56))))))) (q (q (q (q (q (q (w 0x37c5179035115a 0x2a6457082971276 0x3c8442c883710c6 0x29745148bef0b0a) (w 0x23c43dd8a2312fa 0x260c1b4812312da 0x26f43648b430f1a 0x125c04788cd1f52)) (q (w 0x8044988b0881bf 0x3a0c2ca8b110b56 0xcac25480c3056a 0x3b44fa8a268403) (w 0x31dc4bd82011276 0x40d40928bef15c2 0x1e3451589531002 0x26f45a188cd01be))) (q (q (w 0x23c4568fa90d92 0x5fc5158a7a8403 0x26f428c8b430402 0x27644568fa90d92) (w 0x3ea44de86c91686 0xda60bf8a7a8403 0x78a24bc615012d 0x2fbc5478ae10d9a)) (q (w 0x29da2abc08f17be 0x2f7c54783691b96 0x150c22085570cba 0x27644568f1d0b3a) (w 0x2d0c4de87ef206a 0xda60478fa90d92 0x1124339839317e1 0x23c51488370bce)))) (q (q (q (w 0x17a437f87028aaf 0xe441c78865146e 0x28a441b8a5d10b2 0x32ec36d4597811e) (w 0x23c1ca83170632 0x247435b8a368bd3 0x15343df85e90726 0x218c2ab8597107e)) (q (w 0x235c51487ab106e 0x5fc55f88c3119e 0x27bc4b34597811e 0x2d84354897b1daa) (w 0x1b36047897d0e0e 0xf3c00c80490fd5 0x24ec0768c27144e 0x23c435486ff1daa))) (q (q (w 0x66047846d12ea 0x646178d510dc1 0x2b8429686cd06e2 0x11bc42c883710c6) (w 0x29745148bef08da 0x4942a889530c3a 0x23c44b680df12fa 0x2b3c81a8597119a)) (q (w 0x2f946fb8801081e 0x141c45685810f1a 0x2d0c1b484e50a22 0x8047d489bd0d92) (w 0x24742f44019811e 0x13c42ab40498f7e 0x1f6c641843e86d3 0x383c1fa8173025e))))) (q (q (q (q (w 0x297455a81e317f6 0x2fbc5708bdf151e 0x279c04b4371811e 0x103c2158ecb0512) (w 0x10b42a1851917ca 0x22b471b8f1d007a 0x15644ec88e5206a 0x26f45a1817f0f1a)) (q (w 0x1b247d4801908ce 0x103c32b8370879f 0x119c2ce84e517ca 0x2764456897511e2) (w 0x642ac90350aa2 0x2d0c3c68801119a 0xf3c7d489bd0d92 0x60008a128033))) (q (q (w 0xdc614282871ba9 0x3ac21e7c08b012d 0x10b60478a5d0e8a 0x36ba06fc0df12a5) (w 0x23c5244511811e 0x27b444b89f88ab3 0x6244cc4597811e 0x67c0cd878e8bd3)) (q (w 0x23c55446cd833a 0x1e3e02b88de8db7 0x1da23f7c1891129 0x396c4f647698bd2) (w 0x1b6e04486da90cb 0x1aac6964897812e 0xd0a461c08f08ee 0x30ba46bc13106c6)))) (q (q (q (w 0x18ce047854f0c66 0x24c609783f70a5d 0x25f221bc12b086d 0x32cc21d4825904a) (w 0x26660448f7512cf 0x305a4ecc3791cd9 0x96c52c49e78116 0x96e0478903053a)) (q (w 0x1eea247c48f0f75 0xabc3dd42ab8556 0xac615887ba855f 0x1eea363c6c70f75) (w 0x1a7c3dd46a18d42 0x1a8e35187ba8d3f 0x1eea352c6a50f75 0x1a1415f45ab8b56))) (q (q (w 0x240e53387ba857f 0x1eea34cc6990f75 0x1a5c3dd469d8d3a 0xe5604783948d2f) (w 0x1eea24ec6850939 0x1b143dd46bf8d7e 0x1b9604786e48d8b 0x1b82373c08f0dcd)) (q (w 0x23c37146e1811e 0x121e24387ba8dc7 0x126a245c48b0f75 0x124c3dd449b8d0a) (w 0x19c604786708927 0x1c22336c08f0cd9 0x23c3374709811e 0x1c1604787048cdf)))))) (q (q (q (q (q (w 0x1c1a2c8c08f0b21 0xad43dd4707811e 0x1b0636087ba856b 0x1eea339c08f0ce5) (w 0x1a142d749ef96d2 0x1f8e34287e28b5f 0x1eea4fac6851751 0x30643dd487390e6)) (q (w 0x288e62387ba9427 0x309a513cbad0f75 0x1bc43dd4a29811e 0x28b63428bcc8de3) (w 0x23d2524c68519c9 0x23c51b48f5811e 0x17ae04785ea946f 0x1aea048c0910f75))) (q (q (w 0x24543dd46bb811e 0x296658087ba922b 0x30ea52ec68518c9 0x1a145f14a678d0a) (w 0x29ee3428ca294ef 0x1eea542c68517a1 0x2a943dd4a999742 0x2aa63428d18954b)) (q (w 0x1582323c08f0c8d 0x316c3dd45618d0a 0x297e3428a5e959f 0x340a57fcd6f0f75) (w 0x23c4274b018d0a 0x204e3428812909f 0x1eea51dc08f1475 0x39943dd4add95ba)))) (q (q (q (w 0x1b4636887ba9613 0x1eea585ce7b0f75 0x3a0c3dd42818502 0x201e34288069667) (w 0x1eea59bcbf70f75 0xc743dd4a5794ae 0x2d566f687ba863b 0x1eea5abc685197d)) (q (w 0x35fc3dd4b599d46 0x1616047858496bb 0x2d8e0478e8f0f75 0x3012500ca010f75) (w 0x1a145c34b69811e 0x2dd63428f1296e3 0x1eea5becf1f0f75 0x3cfc3dd47638ec6))) (q (q (w 0x7460e887ba970b 0x1eea5c3cce90f75 0x31fc3dd4b899e0e 0x1a146fd4b93811e) (w 0x2e6e0478f24972f 0x1eea367c6cf0f75 0x23c7a54a4f949e 0x2e960478f7c9743)) (q (w 0x3f3231bc08f0c6d 0x23c5194ba9811e 0x2eae0478f209467 0x3922435c68510d5) (w 0x1a148014bad8d0a 0x2ede3428f4c9763 0x2fa5ddcfef0f75 0x7a43dd40bf811e))))) (q (q (q (q (w 0x1e5e342879683d3 0x1eea17cc68505f1 0x34bc3dd47238e46 0x1fde3fb87ba9783) (w 0x1eea5e1cda30f75 0x23c3be401f803e 0x2f1669487ba8efb 0x1eea521ca430f75)) (q (w 0x30fc3dd44bd897a 0x2f467cc87ba979b 0x1e0230ec08f0c39 0x1a142d44781811e) (w 0x2ece5d987ba8b53 0x1eea595c6851655 0x23c47d4bd39f9e 0x32604780c891f7))) (q (q (w 0x1eea230c68508c1 0x1b2c3dd4bdf9ece 0x2ba657487ba8d97 0x1eea15ec6850579) (w 0x23c1fd47318e62 0x1b5636a87ba87f7 0x17fa487c08f121d 0x1a141f545ff8d0a)) (q (w 0xefe34283be87d7 0x1eea1a2c3450f75 0x1a1428445fb8bf6 0x10be342842e8a13) (w 0x317a5f1c6851a19 0x1a1425b4be58d0a 0x17d62fa87ba896f 0x1eea5f5c08f1d31)))) (q (q (q (w 0x2b4c3dd45d58baa 0x2ade3428ab695a7 0x1eea3f2c6850fc9 0x25fc3dd45878b0e) (w 0x51e0a387ba92ff 0x2542550caa10f75 0x23c66f4951811e 0x2fc60478c8897df)) (q (w 0x92215cc2b90f75 0x2aac3dd4249811e 0x14d629a87ba9557 0x1eea10fc21f0f75) (w 0x23c7bd451f8a3e 0x12fe25f87ba97e7 0x19e22a9c08f0aa5 0x23c3444679811e))) (q (q (w 0x266e342899a8d13 0x2bb2250c4a10f75 0x82c3dd4aed811e 0x28960478a248417) (w 0x13d2381c08f0e05 0x1a147f844f5811e 0x187e30f87ba97ef 0x18d22b8c08f0ae1)) (q (w 0x21ec3dd4635811e 0x30e06187ba90f7 0x1eea23fc08f08fd 0x1a1430347e18fc2) (w 0x1a165f487ba8c0f 0x1ee214cc08f0531 0x11d43dd47b9811e 0x18ee31d87ba88eb)))))))) (q (q (q (q (q (q (q (w 0x151a3ecc08f0fb1 0x23c4164547811e 0x7e604781f8905b 0x1eea047c08f0e39) (w 0x3eb43dd471d9a4a 0x80610087ba97d3 0x1eea080c1010f75 0x281457240198032)) (q (w 0x200e4018f1c8f77 0x25c44a98c6d12f5 0x25e418f8970940b 0x2fe635586e295cb) (w 0x325fdc4e50de9 0x3bd2142c287050a 0x26da5fecb530b46 0x1e825ffc9a909da))) (q (q (w 0xb2c5f54c03957a 0x1e843a582971e72 0x35ac0a6816a980b 0x6d60da8844980f) (w 0xefa327c64f1779 0x2542422c93b053a 0x3c9c1734bbd853a 0xb9e2e387f3151a)) (q (w 0x302e29c84ad14f5 0x1c12606c5190f21 0x2be63558b3b15f2 0x229645281851275) (w 0x292608cd591285 0x1e346084c138226 0x305e44088a5128a 0x1ddc4a28f051821)))) (q (q (q (w 0x304612583888eef 0x2202199c2d50665 0x14645f447778eee 0x306614886a29103) (w 0x229234fc46d0d3d 0x109c38b47778eee 0x1e02452c381148e 0x71613885e1038a)) (q (w 0x64e46d819312f1 0x1db2523c29d17d5 0x125438c4c1f80ea 0x308623b8bea892b) (w 0x1af2611c9390b95 0x1d0c426881f0bde 0x17be183830d0eba 0x22b427280d91639))) (q (q (w 0x1c745488e3f1ed2 0x1c761c1803b1e76 0x1a8a612cb5b1fa9 0x309423684770562) (w 0x150c38e863d0e16 0x2a5c456856f14c2 0x29946d887c10076 0x28c2158c57d15ae)) (q (w 0x1be4054428b8516 0xac4145800f051a 0x2b5c3e08e110076 0x2c0038a651b62) (w 0x1e0a158cfa90af6 0x39140118e050a16 0x2a40af806500ea 0xac432c86571b56))))) (q (q (q (q (w 0x2b5c01d8fa90ade 0x1d0237cc18d14ca 0x4bc23787bf0fb6 0x110c3e88c450256) (w 0xfd42e38a19184a 0x142c7ea88ad1236 0xf3456b84e50cae 0x6344b6897511e2)) (q (w 0xf040e58cfa8e3b 0xac3ca810305da 0x36434083ed0f42 0x46460b83051e76) (w 0x40a438e8f51023e 0x25c6e380d11c82 0x63437c8289051a 0x15bc530857d0a86))) (q (q (w 0x2b5c01d828b0562 0x23fa015cfa914ca 0x57c032811901ee 0x3dc7d08a3c823f) (w 0xe0c068823502ca 0x36ac099828d1722 0xec145856f023e 0x2994708802b15ae)) (q (w 0x15ec2be82b1075e 0x1a04395411f9f52 0x8d471f8f3b0206 0xac41468b911ea2) (w 0x4ce7d4803b0516 0x19408c802311fd 0x4cc6d580a902be 0xac56b803b023e)))) (q (q (q (w 0xac41d78a651c22 0x8e7d4857b0afa 0x1d438587991531 0x2a43418107137e) (w 0x195c1f484e50cb2 0x256c15786a2823f 0x154c7e281310d8e 0x2e442e38c450fe6)) (q (w 0x3f54456811f051a 0x139432b850b1ac6 0xec145802b0046 0x2b5c53083af1c22) (w 0x15ec158854314ca 0x36c47d4857d0ade 0xae12d86e88047 0x59208fc57915ad))) (q (q (w 0xe446ca41338242 0x22d40c788d884b7 0x47e08f89bc855f 0x371c75481911035) (w 0x47c28b82d68323 0x9c4130411f8d92 0x5d4787873b0386 0xddc11f825e8563)) (q (w 0x1a4216bc33d058e 0x231c10985a51d6e 0x202c3d282d70682 0x4a40e581c90e7e) (w 0x178c177812d02e6 0x1e5455e829d0056 0x210458c87a10e96 0x36446cb86908057)))))) (q (q (q (q (q (w 0xac440582c70596 0x2aec10982190e7e 0x38c0b889511756 0x1e5458c802b01d2) (w 0xa743d08841157a 0x3a608f8fa88057 0x19f208fc193137d 0x1aa460c419390f2)) (q (w 0x11c425586228563 0x8ce1eb82328597 0x246216bce7f0b8d 0x271c4c0433d87a6) (w 0x2a745b9898286ef 0xfb65908b6087d3 0x2e7a238c5631561 0x3c8c27484f10616))) (q (q (w 0x262c48085b3147e 0x12d456488590bba 0x2db40e38b531626 0x150c5ad41c79082) (w 0x15ee32f89d11562 0xd8c1b0849513c1 0x17042e183a706b6 0x2ac42bc838686c3)) (q (w 0x6ec2e181bd0e26 0xc1428843878b82 0x25c5d689d50f56 0x197c32b865d03da) (w 0x6ec0de81b71b8e 0x1a0c2338ea8892b 0x6dc0de826904e6 0x27542e085bf0376)))) (q (q (q (w 0x61445a427384ea 0x371c2e18b350cfb 0x1a8e0de81bb036e 0x274448c85a31185) (w 0x6dc0de865f0af6 0x170c59b84770376 0x191c59b457b8b7a 0x1ff43c485bd0b86)) (q (w 0x1b1e0de81b70376 0x10c03e8d491761 0x89237cc5c10756 0x1dd437c8f65047a) (w 0x380442484190f7e 0x16cc4e8865713aa 0x170c59b83371316 0xd6c1ca46f98b7a))) (q (q (w 0x188c4f086dd0e26 0x13c437c85a31186 0x25c13986c709d2 0x2c4c55687ab0af6) (w 0x2cdc23b8b5303da 0x371c2e085c30b7a 0x1ff435189dd135a 0x6dc0de81bb0f12)) (q (w 0xe541828bac8af7 0x7b43d5825704e6 0x6dc6e3895f06c2 0x2782363c1bb037a) (w 0x27442d188c31562 0x150c36380970cbe 0x257c09887fd16ee 0x6dc0de81bb0f12))))) (q (q (q (q (w 0x23642a1824e8d8f 0x2f4663861d018e 0x1a9448c846d0932 0x1b1c57082910aea) (w 0xd8409884b50b0a 0x170c2de857b12be 0x27744d68dc7075a 0x6f40db81bb0d46)) (q (w 0x15d614886a08933 0x4c42e185bd0b0a 0x1d6418283948af7 0x119c300865b04d2) (w 0x17041d381891d52 0x6ec0de81b71b8e 0xe1c19e89d08b83 0x371c4af8361092a))) (q (q (w 0x27540dd81bd036e 0xa440f687ab0b82 0xd844ee857b0b0a 0x6ec0de81b71b8e) (w 0x1a8c4d6895f0262 0xb419a8300867b 0x6f426f84e30a0e 0x3e433e402d836e)) (q (w 0x197c386849d005a 0x6ec3518dc7075a 0x2cdc24c81bd036e 0xb62de85c3067a) (w 0x141c373831b1169 0x5b41d88a4909ca 0x177401689d10b46 0x1a8c4ee8dc7075a)))) (q (q (q (w 0x21045b688590932 0x16f42e1833d166e 0x6f40db81bb0ffa 0x22d423382c0805b) (w 0x371c5a1818512ee 0xcd60de81bb036e 0xb624c802d13aa 0x19741d8892713a1)) (q (w 0x22413081c10bb2 0x2ab454785bf0b7a 0x198404b827316a6 0x6f40db8dc7005a) (w 0x3d6a016c9ad0376 0x352c7cd433d8cc2 0x2a1c47582ed01b2 0x6ec0de81b71b8e))) (q (q (w 0x2c344754387928a 0x6ec0db81bd060a 0xcc428c8ec0892b 0x273419e891e8663) (w 0x19744e84499935a 0x2bec4e684998932 0x2db4547833513aa 0xe1c1d8884116a6)) (q (w 0x12544688eb1133a 0x6ec0de81b71b8e 0xb44a2833113ba 0x17641dc87fc870f) (w 0x6f423b84d30762 0x16fc0dd81b70b7a 0x16f454c8ab50382 0x3b44d683ad0b86))))))) (q (q (q (q (w 0x6dc0de81bb0f12 0xe1c01689451082 0x15ee00f8598870f 0xb41c38f9b0a0e) (w 0x17042ba82ea8b83 0x371c24a85c30b7a 0x25140dd81bd036e 0xec424c4575805a)) (q (w 0x13947918a49139a 0x24642ba8bc9100e 0x6dc6e38495075a 0x210442c81bb037a) (w 0xcc44ee8b53151e 0xb41c3833513aa 0x2ac42bc80e8805b 0xb64208745005a))) (q (q (w 0x102a1c3c5651c29 0x14fc46c816b00aa 0x4841d5854302a6 0xa441b087250b0a) (w 0x2cdc569895f0712 0x18a46e385c30b7a 0x6dc238891913a2 0x196c4ea81bd0376)) (q (w 0x35ec46c4499805a 0x126453b85430aca 0xeb41d5865f13a2 0x246425a8ac91b8e) (w 0x6f40dd81b708e2 0x1266016865b13aa 0x16742b284670321 0x71c27289d50b32)))) (w 0x6dc0de86ab1792 0xc8c02d0376 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103375628089504463476408327),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,1278066),(15,121510666362994),(17,139104395985117),(20,75264524574524632911257745),(21,168799163937384779213640104099101727277084),(22,15369773274),(26,824251650810216583),(27,7969898747490334834823),(30,1085491219751206977),(31,1121499123834839191),(36,2329668621640077112017333238393589183991879524110379155490),(40,1139534413333717165),(41,792727552393306248),(43,9150287690829002579996),(51,5050884557557899726109563908374667),(52,1008927275360616587),(53,911200040096166724809433808943),(57,125904551518346),(59,1360149213027319825),(61,12322906976431257280529),(71,66499000275189672045895722),(72,9335020892325443477618),(75,1425454),(79,66498631664601462463430801),(89,614088988508747883508341940279),(91,15436218470),(92,1121523313090437255),(93,1139547610023633080),(95,9150666050926625734753),(96,8486497689285307326664),(97,8338910223695779127410),(100,747786514375157185341655736334),(101,64987511238522682488291475),(103,64383048328715367900954771),(106,544757696146978173362172469387),(107,65289816381322892860866696),(109,8855473083357954695210),(111,12483526720),(116,16980353180),(127,1121498024188764299),(128,824258247879999602),(131,15705358563),(133,64986515114354248252702858),(143,126458870857830),(147,111230030490288337657004079),(153,846763051541692443),(154,122407096840672632358789126),(155,1825580289944514897476308764278790),(162,986391134678147211),(163,995413728706117746),(164,66498963705999737037684882),(165,7822338331537795268742),(173,1558330689328922698),(176,1035946121862733938),(177,69521647356570215791648968),(182,13208413754460270772294),(189,12618090917005437362198),(190,108203325485551235583762519),(193,139103322177693),(195,1245281),(200,4645228910037307441201212406825015),(201,139102919475354),(202,1121528813669064923),(209,1080966727188471920),(210,94018043199622),(211,98416089710726),(212,1139543212178546907),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(218,9335174029561080242357),(223,194621209362531),(226,4169428075403597389838),(230,64473683330876377718920003313610309666),(232,76473745650164369412464754),(233,10847144907794660253702),(234,10847144912192706764806),(235,100616656707630),(241,15704752234),(243,1022419930287661190),(244,1017933924591100018),(245,1035927981128999046),(246,413),(252,2535581007247792619711620637384738),(253,100617193595030),(255,1035928528602734689),(256,16711385202),(258,72543223806133316550246540),(261,1139547609688113266),(262,1121520016770629777),(271,9334894775044075135090),(272,2028399432408039214169089823227920),(273,262473513392659557448776220682),(274,10994736881380184383498),(279,103371201177185291808202822),(281,13208332681419567013961),(282,972877035583225992),(292,463903200903553035),(295,76170444040882567483965588),(297,16107044889),(298,7261716727097430492021553269448794),(301,6369444173129997105283213407166511),(302,11142342363015744405542),(313,1031448014088445999),(319,136904298914000),(320,1099002568590942322),(321,2271877482961575959455378239143952),(322,8412526042863006523531),(325,8892267487368790024328),(327,131953543487662),(332,1382802750310584181911351040286974821047517218),(336,963152109616575732607795412998),(337,2312447264809442618846977190068263),(338,76171182126842491328790570),(340,828762948898177171),(341,100617462112370),(343,125904551608385),(344,115456573587507),(346,102816619585650),(347,544983388365463574),(348,1017931725836279922),(349,950361788171845811),(350,1103481976277581939),(351,1117027411990839411),(352,123709488234649),(357,517967839459205205),(360,12766200861172085293082),(361,139102986346675),(363,47834259308566),(364,1116994974383554617),(365,1558295504352788539),(367,131951059410991),(371,2454456318477612331858069003911174),(377,97318390079534),(379,11437373171306787553299),(380,69521278376613707965841523),(383,1062978719843696715),(388,1360149214235320362),(391,67707852753721205614714937),(398,842274297670320242),(399,13355960682153648021546),(400,2434136759790973803798492227059736),(401,6752323568832181616776),(406,1504264402646474766),(408,136904567431350),(409,1116996623853338792),(410,132506520920279),(413,1026942225773822109),(414,1892367),(415,123709554401361),(418,842273745968218226),(432,1031448014088544315),(436,544997683157868609),(437,74962256289213454383325231),(438,8855473083357954695207),(440,810745251450986593),(441,1035946675981140177),(442,2515266397298923014271456770277404),(443,76171477301774759091503164),(445,1139535512979595432),(451,1013430326775996573),(458,1441187618913452080),(463,199018853261347),(464,14794739153262386675778),(475,1540297598853333017),(479,8634112118189757825074),(482,1630361895557537869),(487,79724190720046),(489,4612231017211802509372),(492,626470204061682467768225734801),(494,8412710711340798935190),(500,1135009371148230715),(501,9187460449436949430387),(502,563012083009683516),(509,563013182521303127),(510,12175328519691929477130),(511,8670960626971792859293),(515,128657491894475),(516,61149599567608199656656304343408771119),(528,130306826453197),(529,111611974221965),(534,47832514355238),(535,8707921661414691922035),(539,12766687287315840819219),(555,8080516178032161120403),(557,412439344547089440561368749610893110755334),(558,14429683862),(560,69521278381151396816289907),(562,1612345298024603689),(568,139103590686939),(570,76473745609630876006285426),(575,563008783401017429),(576,34458149440711615975153682),(577,1010262439420710375717817466898),(579,118211795902578),(581,120410819158130),(583,120410953375858),(585,118211661160562),(586,125906295726137),(587,157241839927318),(588,1031448024088764591),(589,963886882650996851),(590,981901281160478835),(592,616567892599378012461369319538),(596,1121523865665069209),(602,416),(603,76473598022165837844799603),(606,846779546564911218),(607,1058472916428152946),(608,73752592536779443454320793),(613,15827698274045075341326),(618,12618117929805699014681),(619,73752592532275843088703636),(620,13356005721448725102666),(634,1393953121746632990587090987503092396695109638),(635,199027308847139),(637,2332724718724998253256490438705158),(638,136351656902713),(639,16980353243),(641,1139543212178546903),(644,1058460825155879027),(647,990878239617548315),(648,11806425149670160793647),(649,1121521666105114777),(651,123708548259985),(654,9150634522432981614804),(655,626472923923384140555722621042),(661,1008868445112696896),(664,8154447287659701821638),(665,9335174026812032729202),(666,1139527816330846322),(675,1585320401255989325),(681,8634085085595334041626),(683,544997683224977473),(684,62129386946608),(685,2515266406971510306941989988876316),(688,75264044999738604926877811),(691,819738700904136727),(696,37782879758955350617096239),(697,9187564041576979865757),(699,347),(701,1013429777423065202),(704,16644276344),(705,131957033328807),(706,32989308665882),(707,76473745596093685287944306),(712,1585320401323098192),(713,63228495937586),(714,1121499123901980838),(715,76171182126839185881825367),(722,194620672491619),(723,194621209395299),(724,1044962120431878259),(725,129208120270962),(726,35738154893360),(727,15436898419),(728,1859759),(739,428),(742,203417369329699),(745,1049465721267609810),(746,842273745229897842),(751,1360149214235320358),(753,30790016974870),(754,842269349062525062),(756,10201727041),(757,931039717331005828323848421448),(758,297137347494716228791800496162),(759,276899572657911084732245871725231149004965029429477410),(760,517946396499173398),(762,102816619323506),(763,16107962480),(765,6936818045460558168178),(767,916146359718113035512694964274),(769,1117024664621220008),(771,9335065914029274144883),(772,1085481871217631337),(778,157233317101590),(779,1278049),(780,1008903083084841096),(781,1504258906229702670),(782,50583642456090),(783,75264635300050911911919730),(784,8634112156672665083962),(785,63779392733266),(793,563013732679770189),(794,170161124192880507379636556270046649131042),(795,517249969260297448407461202620828797698114),(796,343),(797,8412728729038178885746),(800,8892389092256384262289),(802,91277847448039477437923375),(803,517970588104065111),(805,58829979648070),(806,113643491678320666228826199),(807,9335151492319476555933),(808,9298240007368015487118),(809,1135039063399415980),(810,1080994218401956012),(817,15532622434706970304559),(821,1139531115805499549),(822,1657386792527921232),(823,1657386792527921200),(824,1657386792527724592),(825,1657386792259289136),(826,1540347077950373975),(827,119859250954267),(828,3948067150367910387726),(829,1121499123834757255),(831,100953940049993600305070094),(834,9298276008673821450354),(836,1393959929221801902705929776795895486736629794),(838,97863179329587),(839,37783101309053013345042446),(841,1139531114798792861),(843,134705409843314),(844,134705409581170),(845,119856431841345),(846,124808731189362),(847,134155586125907),(848,134155586650226),(851,124258908258418),(856,11437526291493953937430),(860,32989308600346),(861,931043344219167655751412547668),(862,921139219441970303187357696050),(863,139104933027954),(864,136905641074802),(865,7674638264415126954119),(866,139104664330354),(868,1278096),(869,1139547610090717298),(870,247723820377620494),(871,76171477238696330990370930),(872,9298276030114096889970),(873,1085492869622636697),(874,132503701987442),(877,5369282607),(879,284383374490720373382679385148133515967118628992000034),(880,1693419988130267224),(881,1693419988130267192),(882,1693419988130136120),(883,1693419987324829752),(884,1745010702),(885,123709487775768),(886,8892253978219175354504),(888,9335133493865563725938),(896,792729752825872427),(897,1393961290351289868872409633434296028668166178),(898,1711436585663037500),(899,1711436585662906428),(900,1711436585126035516),(903,8117274542246364078220),(909,123709756735645),(911,563016481593196636),(912,563013732679901276),(913,76171477238698530349047922),(915,66527433523256),(916,1139544861915750605),(918,4612231016111619711064),(919,563013732679901244),(920,76473745596106880232661106),(921,14351864145614343323654),(922,32644945142686766466457614),(923,14499438098204019736582),(924,14647012050793696149510),(925,14315123789751604543522),(926,2312442300355490579888528234397714),(927,14942159955973048975366),(928,15089733908562725388294),(929,15089887040847405711394),(930,3449143),(931,1400676665629884454),(932,3514655),(933,3547451),(934,126458670014677),(935,188030850195478),(936,1117015865104793657),(937,3547423),(941,1085488471173906636),(942,14794739135668052885538),(943,14499591248083033849922),(944,15502671918),(945,1139547609419415666),(946,3186983),(948,1245328),(950,463901001410535438),(951,102265050898490),(955,1490998),(958,463901001343385614),(959,2951812344557387202574),(960,34155991687194967395319822),(962,8634112174271494750222),(963,9187505471138766872729),(964,963869287847886934),(965,1697887849535553558),(966,1139536065151049873),(967,9150666010240803037212),(968,117659959230487),(970,3547447),(971,981902925864427635),(973,8117274542246028517515),(974,32644945066126123295170586),(975,16107405424),(976,432),(977,34712057847899794159139143816845982177566975655970),(979,7708211984171665776226566818062434),(980,80273610948675),(982,65289927295974515405848711),(983,32342123342433154566053902),(984,3547457),(985,58830449360938),(986,13392899209596144156732),(987,463901001410535441),(988,931042135182645058132087799873),(989,11142617126028152455182),(990,14942313105852063088706),(991,15052993570294320398402),(992,1139536064882999453),(993,8412701696994047139994),(994,118210990121095),(996,109412398879118454434881627),(999,1558296054712582203),(1000,3514703),(1004,255045874817356928055368663046),(1007,1666466566462398514),(1008,986406525491798130),(1009,1117027412326383731),(1010,8634058074442594517018),(1011,123709823844433),(1013,2028466291749516060052333485178886),(1014,36271648796553706417479720),(1015,128652524994625),(1017,3514715),(1019,626466575550026991478833766514),(1022,1035926881885814886),(1024,16912711804),(1025,1026944424796692625),(1026,3285347),(1027,76171477031524700146016371),(1028,481939041164943407),(1031,130307229155533),(1033,9298280537015010918515),(1034,123155503390744),(1038,3837386685925720252463),(1040,3383659),(1041,8855486620552029077654),(1042,108207716328559133046915136),(1043,3481963),(1044,15053052125886106181698),(1046,2535566149850446600698311792255010),(1047,15033630744),(1048,15436873830),(1050,1116972981198831736),(1052,13651153631026661179442),(1053,68916852234211894783967389),(1054,369),(1055,4237577169922119083631047376055497164277121058),(1056,420),(1057,9150620989088540139584),(1058,70730646769448624687939643),(1059,75264118800228997047910600),(1060,544997684231667760),(1061,16107307120),(1063,62476231120297846563851675032787419202),(1065,1053941280395296874),(1067,6789090952341408063623),(1068,3449209),(1069,1288079525166833686),(1070,117657945956491),(1071,2028471242300489109506482273075206),(1072,11806479192865622130736),(1074,9150666053128802877545),(1075,12323415953562860650510),(1076,363),(1077,76171182108771461058199608),(1078,13872496542763753201752),(1079,13577366650333038387277),(1080,846825948315481241548315213846),(1081,9298276030116244635762),(1082,122408203798455938494070850),(1085,1117014215837745266),(1086,139103322202320),(1087,1657393389933232205),(1088,1121520014421336178),(1093,7505115550092362133623752429551632),(1094,544997684231733304),(1096,4612231007314721300560),(1099,11677597766),(1100,10133651470),(1104,684627416971264024),(1105,11142090152090762821673),(1106,9335065932173229383837),(1110,1753174),(1112,1139547609016713330),(1118,4169428079252425007121),(1119,16644243576),(1121,4612231017210795745367),(1122,103372345069028722682322966),(1123,481918149437308975),(1124,247615514129579597174357114895),(1125,1504264404861640721),(1131,11585118278275161350194),(1136,4665404862538723675847114367557646),(1137,30239925518358),(1139,2031736),(1140,118211795427475),(1143,1035946124077547667),(1145,80273610948672),(1146,409875400350056518),(1147,4612203991214985011282),(1149,589385676195812714046778662438842814054414),(1151,1008886590141939808),(1153,842271545871089778),(1155,1035927974148694058),(1157,235846989168654),(1159,481941791085092944),(1160,1035943925054292115),(1162,124259646742642),(1164,1135006073687965820),(1165,544988887400505424),(1166,123616834470152191827386402),(1169,13208413748962376736809),(1170,72544035498885959733739567),(1172,842266599142613106),(1173,4624906904185382819165433150668936),(1174,1026942225639629000),(1175,950328247362216010),(1176,190221619183627),(1177,4624936612328326437093035213947016),(1178,8486322008206566809616),(1179,183632469254214),(1180,359),(1183,20771641885506027784754795814830170146),(1184,71334740861516985543000203),(1187,12618608874393092939858),(1189,1117024661197946937),(1190,14630912090),(1191,4462667441652123926058495919726737),(1192,481917599077490714),(1195,9150548933144977547322),(1203,55497297290311987246705499096362401806),(1211,132506251927696),(1215,76473745596113477034147954),(1227,911196409776442062087251296303),(1228,6774572423133787505701353259548690),(1229,1666451723256750181),(1231,8486466127797655748697),(1232,127003257552912),(1233,199027308986435),(1234,26391433527334),(1242,113648177610738079072419930),(1246,1278104),(1250,923349533773119624),(1255,103371201321300479883870230),(1259,4612231017211466883163),(1260,8375673092609590755485),(1267,61057211016662830317445259),(1271,986406529451376754),(1274,9298280537014675341427),(1275,959382729375531144),(1277,1053962721878720659),(1278,104579020079579251822182474),(1280,986406529921523826),(1281,827016490278295077665666449422),(1282,94909310897861863928119343),(1283,1504264404458881094),(1284,196819561537603),(1285,196819561537571),(1286,125359158403281),(1287,76171181577315914944495658),(1288,3383655),(1289,8670811988389457387634),(1290,9150621011627119288416),(1291,69521204589650608743833750),(1292,481935193746563098),(1293,1008908577555570715),(1294,1026940026482163865),(1295,100616656593031),(1296,1035947773545725979),(1297,1139547610761887858),(1298,13577312604387119996975),(1299,842273746773524594),(1300,48384350666807),(1301,9187505493132153397393),(1302,9335169523761758765171),(1303,14429905052),(1305,36573843430029008950460454),(1306,321265106610177820609422879338280969666696),(1307,66528238829624),(1308,3481959),(1309,517972787932479526),(1310,981886983751221391),(1311,544999334170386520),(1312,128657491845263),(1313,990912328974811250),(1314,1026940026280878283),(1315,522480784196984887),(1316,8043753311868605218931),(1317,1135035763588563019),(1318,1008927275427774604),(1319,828762947018973298),(1320,11142297321521979711530),(1321,6936818031167041331340),(1322,41875550224941885146564326238527291406),(1323,846779546565165170),(1324,124259109585010),(1325,1121530461929537689),(1326,623997044324473769616368926835),(1327,6863013045421294633075),(1328,139103053758554),(1329,11142315338119512449038),(1330,1835152),(1331,8523377665534265466995),(1332,79724190687278),(1333,8633918497494601515146),(1334,13577348635934796931113),(1335,34714767716475112885402438281566097306805923577890),(1336,3984978658962830868494),(1337,118211527385238),(1338,2170465435547780508135207559380998),(1340,12765664862997775466522),(1341,8117553798412569755763),(1342,1026944424796725402),(1343,2028478672963555933725056765018140),(1344,1121523864993988761),(1345,1117015867454333044),(1346,981902930294153331),(1347,136904567431383),(1348,1139513522008596634),(1349,16912613500),(1350,3514721),(1351,3481935),(1352,7932928700348475007112),(1353,123155101335686),(1354,1035946675981140168),(1355,68916704736806203980669064),(1356,9003029041347177382002),(1357,8264992611671437213754),(1359,563012083009724464),(1360,1139531664151781490),(1361,136904298930332),(1362,986399381619105906),(1363,4612203994514123972650),(1364,8670983144970533838963),(1365,76169078846690581281251389),(1366,3481903),(1367,56630755123222),(1369,9335065931624279081170),(1370,3449175),(1371,8080637785666051260531),(1372,247615514018863101733507317766),(1373,517946396431958042),(1374,3547439),(1375,131951865233473),(1376,138548666662977),(1377,1040432131183337622),(1378,1139536064883155144),(1379,9150593984536427307062),(1380,3416445),(1381,1396214294466838550),(1382,1121496924475826199),(1383,990912325082046578),(1384,1925166),(1385,15369388146),(1386,8634112177563386011744),(1387,1835160),(1388,1053963273782313099),(1389,118761685926023),(1390,1139547610090455154),(1391,111225787599529898595065903),(1392,3416411),(1393,9187505493130878361745),(1394,109416273159245794571190314),(1395,131947905556544),(1396,1139547610493419634),(1397,1135009371148230714),(1398,7708107968795989421022639869624376),(1399,1035876298645831702),(1400,2941271),(1401,16912449561),(1402,1026944424796971165),(1403,139100906021016),(1404,4237311749011185027091816076414821594164592668),(1405,13208413754460270542886),(1406,1121521666641600657),(1407,1121520564580032626),(1408,6899902034917157068915),(1409,8080597228530393317516),(1410,1026944424528289937),(1411,7627097171416228316220263823319101),(1412,76171477238698530483658866),(1413,986407080079450226),(1415,7969952822571901829256),(1416,842274297670213779),(1417,3481969),(1418,37783396497502685851615297),(1419,94905289007702009469853725),(1420,3449203),(1421,1053962723422060682),(1422,517963990832963606),(1423,65289669010057027776749704),(1424,381),(1425,75264229494199290384801945),(1426,2028448957264014187361744988487686),(1427,2028404386284037923462673126735878),(1428,126455515504777),(1429,70730241085215083955568755),(1430,3416435),(1431,11142315338119445266446),(1432,1117021357562339383),(1433,842274297670066290),(1434,1121530462734835865),(1435,1099002566443196530),(1436,1008875042450677819),(1437,14020088512500852293692),(1438,13208332681418425950255),(1439,139104060407925),(1440,1139544862318485724),(1441,1876124),(1442,1026919683100868776),(1443,68916704763853643288092819),(1444,7969930299079226622057),(1445,136905572950073),(1446,13355929156955450859567),(1447,3416427),(1448,118761685925911),(1449,424),(1450,1139547610761625714),(1451,626472622134709627167352127603),(1452,1139547610493157490),(1453,58830046847058),(1454,8338874179505261527154),(1455,1080943079768596527),(1456,14020088508102268911676),(1457,53801811172330366824841242),(1458,1026919682631098536),(1459,1035946125889290374),(1460,4966629390),(1461,13577366650333239574576),(1462,3449191),(1463,8412728729038447386839),(1464,1062978718233084019),(1466,76473708702630280034459763),(1467,517964540790104090),(1468,120410617782426),(1469,1013428127954157718),(1470,1139547609687883890),(1471,563012083009585200),(1472,1026944424662982860),(1473,1121521666642092236),(1474,76473745596098084139671666),(1475,1139534962821079154),(1476,8338910223695174844530),(1477,1026944424931451080),(1478,1558304301049856059),(1479,1053968764360220736),(1480,1008905284121591904),(1481,1032495794575179479632694444058),(1482,9187577558973267247304),(1483,623997044287575753677247668339),(1484,1914056233065988110),(1485,2535548808413768866215935795871778),(1486,990912328303599755),(1488,517972787932512298),(1489,8412701700842472407194),(1490,206716307021912),(1491,1085492869623087313),(1492,931005871798895159290219675704),(1493,517946946456313882),(1494,569508639911113083534869594227),(1495,15101264077),(1497,842273747041992818),(1498,15101296841),(1499,6973707030560253460595),(1500,2454431560583041301546289728946210),(1501,76473745650164369412382834),(1502,4243233054552609906714),(1503,1139539913039519898),(1504,623996740100554288130782445682),(1505,124255217016946),(1506,1053963273782337650),(1507,1974318),(1508,563016481593032760),(1509,9150598488137800417432),(1510,68915708536074926610923634),(1511,563003285842837578),(1512,9335174026808475754610),(1513,68916815462319288170643570),(1514,1053963273782313164),(1515,1396163716999209010),(1516,13577366650333239771233),(1517,9298240005718076661856),(1518,9335151509363786260680),(1519,76473745587107379573063794),(1520,563012083009781840),(1521,6899902032168378056819),(1522,981904029939548275),(1523,128108541304966),(1524,1121515066619011186),(1525,63779392602162),(1526,12765709902292852490266),(1527,14020088509751939129436),(1528,544999332492271641),(1529,481918149437284378),(1530,28723617905),(1531,1103484175300837491),(1532,13872514559911175979064),(1533,1121530463204606041),(1534,517973337956999210),(1535,9150593986729276547159),(1536,14462706747891402465286),(1537,303),(1538,4243233067197262110767),(1539,66498963705999737037619338),(1540,563013731606028348),(1541,8117553800061971415155),(1542,9187491977934889467927),(1543,13577312604388260847663),(1544,1135011022429913265),(1545,65591900248760962237186188),(1546,1657386792527921249),(1549,12322934004627232448586),(1550,1139540463198101692),(1551,644071375254192175),(1552,522480784801194034),(1553,57181517660198),(1560,1540287703315832914),(1562,2028466291749552949036881277018130),(1563,1540350376485249106),(1568,13355924648406880313355),(1570,3514711),(1572,157231907782663),(1575,123617277192009961460531234),(1577,616567892894588977933727752392),(1578,1121520017039089872),(1582,9335151511563212128465),(1591,9335151511563212128460),(1594,2028456387322249135360833805762570),(1597,8633923006042299809964),(1598,32040297801453765893636102),(1600,123708816728209),(1603,62128917282904),(1606,12987070831177098764368),(1620,11585118260682304167978),(1621,1139544860908806301),(1623,1121523315305160857),(1624,1932092624492707862),(1628,1121530463137489065),(1630,1288079522683576334),(1633,12618090910408166268950),(1634,12618090910408166268998),(1635,1558314196654506013),(1636,15033909306),(1639,66498742345067553988214924),(1640,118211594018951),(1643,114852565094406983399596124),(1644,307042983687456028022492430370),(1651,972895730301067417),(1653,1040432130579177622),(1654,183624683593798),(1655,1139547610225058000),(1656,222108463186019),(1657,968389381894381703),(1661,15435874401),(1662,1630361895557636173),(1668,1135043461982617789),(1671,1396214294534086678),(1675,990912328638898323),(1685,1117024664621359281),(1692,2535600817311215543840439949131810),(1695,7969817691493336531089),(1696,111611974123661),(1699,7969961829224621981831),(1705,1058448728715903115),(1707,14942272563556993163270),(1709,1026944424931295389),(1710,122105197422654854925770786),(1711,1139531114798727325),(1715,120960977551507),(1721,103366643761299),(1728,562985691509047338),(1729,1040432681274695830),(1730,8633859946850014077069),(1731,569508639874179046496250413171),(1732,8855274904080005603375),(1736,11437499272096421175334),(1738,6369444173129812637842476311650351),(1740,1139531115805253786),(1744,8486511180284925698087),(1748,1540279456911474743),(1749,1008920677552586888),(1752,1876192),(1753,183623811153967),(1758,1504264404458881038),(1762,213862662881379),(1763,98967590600768),(1764,824256600088977543),(1765,126458199072832),(1768,995415378779332754),(1774,224308023312483),(1777,1504261105521393678),(1779,968374537145409671),(1781,9298172442927037055132),(1783,247615514129579596624601300998),(1784,9335151511563211866284),(1786,788223404620783751),(1787,1026944424327389329),(1788,9187577558973266985127),(1790,990912328102027403),(1791,1058466873409249419),(1792,13577348635934797389872),(1793,111225640025577860217970735),(1794,7969898747490334834833),(1795,3247018815225808371782),(1799,1558304301117038618),(1800,1085492868750647441),(1802,990912328639144093),(1805,13355929156955920621615),(1808,4787193425973211725245750300614796),(1809,138553498501185),(1811,131955691233424),(1814,972895727415115923),(1815,1049465171511795922),(1817,941344690761965702),(1822,1026944424528707788),(1823,7969822201690302128264),(1826,80273610948705),(1827,224308023345251),(1829,1135033558256771143),(1830,128656887865482),(1833,1139531116342124698),(1834,954879131560116373),(1835,1035951067181662289),(1840,981870491076845706),(1841,968375087236792473),(1843,1139543211641249949),(1845,8412728729038313152669),(1847,8412557571359201657000),(1848,1026919682631073959),(1850,837755302798958650),(1851,136903225057464),(1854,990912328102273181),(1856,68915671624569631903293594),(1858,68915671629080378624761991),(1861,968375087236792467),(1862,563016481593065532),(1865,11437499272096421175318),(1867,1139513522210095258),(1871,119857236893723),(1875,1008926170479853643),(1877,28455182449),(1878,183623408468015),(1879,1504258906229653551),(1880,1396163716999208998),(1883,1819518574713471015),(1887,14942159963120948363279),(1888,16711983320),(1890,1139514620849135674),(1892,96723363782084074471358512),(1896,109412398870107956040917039),(1897,126454038577217),(1899,124806113878154),(1901,136354475212865),(1907,6863017558368784269427),(1910,123617129618052973334986786),(1916,14351864159359312551942),(1918,563012083009732650),(1921,1026944424595398801),(1922,1026944420635943057),(1927,14351864157160289263626),(1930,10884029392041627942946),(1932,1121528813669064924),(1934,1026944424863801489),(1937,13872496542763753201720),(1940,1121521666642018508),(1941,1121521666642018461),(1942,4125806661722910743014263376384913609589063714),(1946,132506252443793),(1948,11585037196439035723823),(1950,118761685377159),(1952,9335174029561348661427),(1953,13429788193594314154028),(1955,1121523314298642585),(1964,13208332681419566800943),(1969,166029410254886),(1972,6789108968389319221384),(1975,828762946549137542),(1977,114852565058373787260248124),(1980,109412398870107955571154991),(1983,100615380738087),(1984,91276150149420264703877134),(1988,846779545893945483),(1989,9335043388333347782801),(1990,10470162497),(1991,8117490716677812420753),(1993,8080633257327412322444),(1995,166029410197518),(1998,1558296054712647739),(1999,4612194984015327617083),(2001,138548129792015),(2002,7674552679528794251400),(2004,1835164),(2008,1612345298024849446),(2009,1121530463137374361),(2012,1080962878159519856),(2013,111829881506892948957519927),(2017,297137952068374072137322389544),(2018,104584701487576381735501911),(2019,15704342625),(2020,1026919682966642856),(2026,15705309290),(2027,1396214296614469687),(2029,14630527066),(2030,981883686357368922),(2031,1080990361923018823),(2036,1135026965348057115),(2038,15034171482),(2041,1000289707586574404256400736290),(2043,2129900615736198756450881027457048),(2047,827018908129600988872463540271),(2048,1139534415481471184),(2053,6789226061979496546439),(2055,103371644061172647422779414),(2057,842273747645841542),(2058,16107044961),(2060,11142315338119512449041),(2062,12322934004627232448526),(2068,16644833400),(2071,13356005721448725102683),(2074,14631010394),(2075,11437526317883373985814),(2076,16913268860),(2079,1121514516997619865),(2089,7969961800084342595720),(2090,6457018031068129837153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21043a28fd715a5 0xcc44ee8191128a 0x371c24c8945092a 0x1e2401684711232) (w 0x6460db81bd0376 0x6460c886611399 0x177428387e70f71 0x6142b289d5116a)) (q (w 0x19843fe8b43066a 0xa04543880713ba 0x2d4c42c8b130322 0x371c2e185bd1082) (w 0x11c40dd81bd036e 0x19742054191805a 0x5d417641c78756 0x71c3fe81cb0eda))) (q (q (w 0x159429f816b00aa 0xdbc4af88d90282 0x16b43a2835b06c2 0x24644a284951082) (w 0x25c139802d08e2 0x6f40db8dc70322 0x285c18141c78376 0x126c148850701f2)) (q (w 0x16f459b89111072 0x11b41d685c3036e 0x5c414885848503 0x1e2424d84cf15a6) (w 0x3d408e84e50a0e 0x2f4182814b0062 0x257c127836110c2 0xe9c0c288b50502)))) (q (q (q (w 0x11c448c83ad0756 0x371c0c8809704e6 0x2ad40e381bd036e 0x7b43d588411632) (w 0x3504211853d08da 0x27740dd802d0a7e 0x3b0461b8788817b 0x6ec3fe80bd150e)) (q (w 0x210455a81bd036e 0x2f6016853d08da 0x6f41578e5502cd 0xe240b54331875a) (w 0x12a44ee8b430502 0x24646e385bf0662 0x6ec0db802d08e2 0x15405e4281837a))) (q (q (w 0xb429e853f0502 0x210458c81c70322 0xc14018900a817b 0x52c0c28861116a) (w 0x1c40a0813b12be 0x6ec1d3807302ae 0x1a82038c3ad0756 0x864109873b0542)) (q (w 0x4c16183190522 0xd8443085850d72 0x50409d895f0296 0xeac2e183a70b7a) (w 0x262c48085b3075a 0x6ec0db84711232 0x2d0c0908273037a 0x6f40db8dc713ba))))) (q (q (q (q (w 0x64404b802d0376 0xe22009c1ed0f56 0x2cd41578ccf0282 0xeb42e180710026) (w 0x9cc01684711232 0x6dc6e38191012e 0x1eac0e381bb037a 0x4fc5a1401383da)) (q (w 0x159401680bd0026 0x2dfa009c02d1686 0x19742cd89d10882 0x9cc238891913aa) (w 0x6f40db8dc7012e 0xb45a185650376 0x36c40c880130cb2 0xb613b87b68027))) (q (q (w 0x133a038c0130f19 0x167456b40738c72 0x15402f8166817b 0x17e23682d680ab) (w 0x1ca0a5c3e915d5 0x1547d4419189ca 0x6ee35f8b94836f 0x26020dec18911e5)) (q (w 0x7a0e3c8a9056e 0xea42b68273893a 0xa8600983ae8503 0x2872157c0131489) (w 0x4c56242b78026 0xcc60098b468633 0x2e9a19ac0131701 0x4c62943618026)))) (q (q (q (w 0xe9e0098b8286df 0x32007c013001d 0x4c004400d8026 0xeae0098bdc8013) (w 0x28321d6c01314b9 0x4c19d43af8026 0xfa60098cee8677 0x1582205c0130a25)) (q (w 0x4c3e044238026 0x12560098ba288e3 0x37da24cc0131689 0x4c49644a98026) (w 0x15860098e6e8a27 0x3a122bac0131d01 0x4c1ee45b38026 0x16f60098b7487bb))) (q (q (w 0x3c722dfc0131709 0x4c79545c18026 0x18060098f048b87 0x19a33ec01316c9) (w 0x4c3e140678026 0x1a960098bcc8d47 0x39aa363c0131715 0x4c6ad46dd8026)) (q (w 0x1c2e00987868df3 0x24ca386c0131c21 0x4c5e947138026 0x1c96009892a8e3b) (w 0x20ea0b1c01302c5 0x4c369472b8026 0x1cc600987308da7 0x3f223acc0131c79)))))) (q (q (q (q (q (w 0x4c42347758026 0x1e1e0098ae28f07 0x29f23c4c0131ce1 0x4c25b478d8026) (w 0x161e0098586896f 0x2bd23ccc01312fd 0x4c51a47a58026 0x1f0e0098afc8f83)) (q (w 0x147a3edc0131609 0x4c1ec451f8026 0x656009819487b3 0x140a403c0131e31) (w 0x4c23a45038026 0x200e009880288eb 0x28aa0d4c0130351 0x4c794481b8026))) (q (q (w 0x18ee009863a9077 0x15ca3fbc0130fed 0x4c14245738026 0x211e0098f02850b) (w 0x2dba43cc013152d 0x3440b240138026 0x1ac607086b0916b 0xd6c1c78fd706a5)) (q (w 0x23663a88bd691a3 0x22c228fc56b0a3d 0x311414884cf08da 0x15ae07085c70bc6) (w 0x1342458c0ed0bc5 0x14b46f7843301de 0x31142c684470c3a 0x10f2219c5c70fe6)))) (q (q (q (w 0x16cc2ca48eb92ce 0x25a0dcc1b9064a 0x16ce1ce83991012 0x1f44756480992aa) (w 0xe641cb89018b8e 0x3b416b491f812e 0x26240c6896c924f 0xe6c1cc82da9257)) (q (w 0xe74355862285b7 0x15dc16d492d8736 0x72c49c85ce85b7 0x19644c6865b1242) (w 0x2622490c39d072e 0x6240c688870f86 0x23d2100c96d0402 0x24ce1cd8399072e))) (q (q (w 0x10e4333865f1345 0x2db454788270b92 0xe641cb884116a6 0x26444c6891f073a) (w 0x110480046679242 0xe5c50384391312 0x198433349218732 0x1ed426c4667923e)) (q (w 0x19644ca8aab1322 0xe642a185630aca 0x199c49e896d073a 0x4fc00c47b5931e) (w 0x1845d988089273 0x24f43da89390a7e 0x1ed632e898f0cce 0xad453581410031))))) (q (q (q (q (w 0x199c49e85b312aa 0x19843da865d131e 0x1c418d88aa8b67 0x113427288870dce) (w 0x13644ca89210872 0x28443e88b4f10aa 0x5b42ee88171022 0x25b41ce8399072e)) (q (w 0x268a18dc65b1322 0x26542b18a230c4e 0x263c1ce839909b2 0x263c18d899310d2) (w 0x16cc4c6865b1322 0x264a18dc91f0cbe 0x13b43a788ab159a 0x1f347038ab509de))) (q (q (w 0xe641cb8a070896 0x2614333893d0736 0xc6e18d892a89df 0x2f3a2d9c9331309) (w 0x2c223dac39b0732 0xb6c4aa48118b62 0xc6c2d9898685b7 0x202432b898e8b67)) (q (w 0xad4544465b8cb6 0x152c09088cf0cb6 0x171c3f985290a5e 0xc6c4c3839b0732) (w 0x152e4c48667127a 0x261c2a587b51329 0x140c2a5c9890636 0xd8462a47b58b66)))) (q (q (q (w 0x1b5452c801f0da2 0x196c15a8657020e 0x19642d9854b0f6a 0xd8618d8667127a) (w 0x364570815b0689 0xe641cb82d7096a 0x261c333893d0736 0x16ac4c7415b8636)) (q (w 0x209c0b684d9131a 0x48429787f11472 0xe641cb83450d9e 0xd844c8839b073a) (w 0x264c333893d056a 0xc6c4c389950402 0x3e40c288aa8a97 0x25b40ad89850a96))) (q (q (w 0x17ea0adc667127a 0x24f407c80fd15ee 0x261207ec15b0cce 0xe6c1cb80fd05ae) (w 0x175c51340fd81b2 0x1e241bf84bc8a97 0x152c15c8b870f52 0xbf40fe815b03ca)) (q (w 0x24f407e8a27056a 0x1f9c4c442b98cce 0x1f442728a070872 0x5b42ee88171466) (w 0xe5c00f82b9131a 0x264c18d839d0732 0xc1451381c10402 0x24f415a80fd05fa))))))) (q (q (q (q (q (q (w 0x8061b089910cce 0x12f44c480511dad 0x30c1bd84ef14ae 0xd844c8831b0402) (w 0xad417e81fd02b6 0x199c49e80fd144e 0x3f618d898705b6 0x3f41cd839d0b25)) (q (w 0x1334281898482b7 0x28240b686d91322 0x24b46228b6d132a 0xe5c2e386231082) (w 0x3f4495839b073a 0x247a100c993131a 0x80610082b98cc2 0x1bbc06c85050e9d))) (q (q (w 0x28240e085db0606 0xa443548b6d0b9e 0x56c3118841188a 0xe5c15c898d0b8e) (w 0x24ac07e839b073a 0x3f6333893d0402 0x56e0dc867b0cf9 0x22942cd86d308d5)) (q (w 0x6e62bc8bb500e2 0x178c58e86a91695 0x2764352420197d6 0xb6e33d80088573) (w 0xc6e2e380891215 0x76c04b8a2701b2 0x2ccc16d80091022 0x40fc0c288a085b7)))) (q (q (q (w 0x79c4798bc11712 0xad409e81410272 0x87c1bc837d05b6 0x25ba10fc12114ae) (w 0x15942cf42db8fca 0x12143a6853c86c3 0xdfe254859e86f7 0x2b5c4de87db0bd1)) (q (w 0x33e24480ce872f 0xe662bf84af07b9 0x33621cdcaaf1da5 0x906120827504de) (w 0x3f404380810e65 0x1146768b248103 0x2ae45b485290a5e 0x3f423b84f109d2))) (q (q (w 0x6847d88904810f 0xfec4f5426f8336 0x121607e8c74873b 0x46a154c2a91dcd) (w 0x33428390530412 0x3adc0e7873e8413 0x3f40768bd705de 0x13be6018a62899b)) (q (w 0x270a281c09713da 0x3cc1ee454b817e 0x110413480aa87bb 0x96e1c9825a8aff) (w 0x23aa2c9c5251861 0x11042d5c5c70fa2 0x173e0e586b08b67 0x94c45d86011095))))) (q (q (q (q (w 0xe8c1f3875884a7 0x10682982090082 0x137a129c2530f3d 0x124c06545d781e6) (w 0x188e07e8a748bf7 0x1ce232dc0fd10e9 0x3f4001466781fa 0x19ee07e873e8007)) (q (w 0x156a358c0fd0e81 0x3f41d0455b81fa 0x1b3e07e87bc8743 0x1d7a368c0fd0f7d) (w 0x3f439946d581fa 0x1cce07e87368db3 0x29fa39bc0fd107d 0x3f46ab473981fa))) (q (q (w 0x1d0607e8d388e7f 0x2ee23a7c0fd109d 0x3f45cd475981fa 0x1e7e07e8ebe8ebf) (w 0x2c9a3d4c0fd1e1d 0x3f477c47b581fa 0x4de07e81368f7b 0x4d231bc0fd0c6d)) (q (w 0x3f449f413581fa 0x1f9607e88fa8f7f 0x1e8a3f3c0fd1051 0x3f434447a381fa) (w 0x1b7e07e86de8d13 0x13d2381c0fd0e05 0x3f40fc44f581fa 0xa6607e829883f3)))) (q (q (q (w 0x20b2024c0fd0091 0x3f457c47f181fa 0xae07e802a9013 0x178a07ec21f1765) (w 0x374210fca370562 0x15cc403427384e6 0x1434283854a8563 0x29944bb86c88a97)) (q (w 0x254c5d5893a8ae7 0x205e247853c9023 0x2272414c0311389 0x20040c486f906fe) (w 0x2bcc46085071306 0xdfe81c83a90746 0x20040c688471391 0x2bcc46082b71306))) (q (q (w 0x1a8a1bfca8b06fe 0x1a2c658482d827e 0x3845f885e30b8e 0x1a2c1754315862a) (w 0x388a175c3110dca 0x2212345cac10a32 0x1b964bc897d1196 0x21b461886a90d3d)) (q (w 0x20fe1fc8c408d3f 0x12e1a0804b0685 0x6144e186011175 0x25f455f884b031a) (w 0x213e45a82848687 0x1cea219c4331121 0x23482a48698db2 0xdc41c1809e90eb)))))) (q (q (q (q (q (w 0x2eac3bb409f8c2e 0x22861488b92910f 0x29c36180651c89 0x299443a8617030e) (w 0x1624532870d0b12 0x3a4c1c78340830f 0x21043d087450e96 0x150c5bb4617853a)) (q (w 0x21d606c82ee8d87 0x1b5636a87d508b1 0x5cc661858b16ed 0xee45b447d582ea) (w 0x25c40988952914b 0x3dc01882349157 0x232e7469028916b 0x30220c3c289030d))) (q (q (w 0x154402b48cf8d52 0x238a2a8c6d71d1a 0x1e3c47248e39b42 0xec404588968f1f) (w 0x2f943cb84e3035a 0x2ac220841d092a 0x142c15b806f0146 0x1ea4374441d8072)) (q (w 0x1ea607b8856892b 0x35e06b8b0f09bd 0x72439d87bd0929 0x98410c82130386) (w 0x8663d08abd04be 0xde28580f7006d 0x256a24ac4010d45 0x26fa277c9c109de)))) (q (q (q (w 0x1ddc3b684ef0cba 0x2a421480a290af 0x23ee3ed8768912f 0x242e00c8b0b0a0e) (w 0x2b5c5328829056d 0x1f845858a431216 0xcec2858ad68fc3 0x6458587e10dba)) (q (w 0x3ea43e2833a8dbb 0x4c2ce47e195ae 0x1f862cd80138fc2 0x189c3388e011cad) (w 0x33442d485370862 0x22338c027004a 0x195c14680c90646 0x3dc2d486710686))) (q (q (w 0x7b441b8027004a 0x334429b8431049a 0x143481487a1157a 0x23404b81410dba) (w 0x4c052807504d2 0x3ea415b806f0156 0x1f845328ad70062 0x3243408d2a8193)) (q (w 0x4c66885370862 0x1bc05280ab0a1a 0x2b5c0188fa9056e 0xdfa064c7e114ca) (w 0xe042fb8fd507a6 0xffe1ad8fa907fe 0x13bc1f78dbd2029 0x171c5df87d10d46))))) (q (q (q (q (w 0x2414683ff1822 0x2c0c0b580d10496 0x23413480970192 0x1bc05280ab00ea) (w 0x143428582b72052 0xc47d480130dba 0x4e3f08ad714ca 0x5ac101824b0011)) (q (w 0xf0c58f40c98156 0x1bc03682a10012 0xffe79e80a48787 0x46408e80d30786) (w 0x3dc0188013116a 0x1f8456b8fa914ca 0x167c3e286f88027 0xffa29bc7ad14ca))) (q (q (w 0x1da42cf86f90066 0xda019c53715ae 0xde2cf86f902be 0x47408c80d30785) (w 0xdc5328031116a 0xce01980bd01ee 0x1b2407b803101ad 0xce0038033137a)) (q (w 0xc8c3d4833302dd 0xa2c146800901a2 0xc4055850d01ee 0x29947d482b700de) (w 0x32201bc0330a0e 0x142ea8301029a 0x2ac1478025000e 0x3ea403780a5011a)))) (q (q (q (w 0x32ac66440bd94ca 0x2af4126865314c6 0x10343d086970862 0x20c432e85d91faa) (w 0x34ac05e8777183e 0x33443cb8281006e 0x3dc0098007000a 0x9c01280750a1a)) (q (w 0x23404b80ab04d2 0xadc0378031014a 0xcc2838a651f52 0xce47d89bc8027) (w 0x4e009803795ae 0x1b2428386f90b31 0x4c1f3876914ca 0x2b5c5bd84a8811b))) (q (q (w 0x8400e808d0062 0x9cc6a3401d8026 0x34c2cc85650df2 0x141c07b8119000e) (w 0x141c06b801d0066 0x74003803301ee 0x1a741a88c068043 0x3f5428486251616)) (q (w 0x1438b837f16fe 0x10a44e28adb0882 0x92c3ba8269084e 0x22d408e82030012) (w 0x3cf43e282a1112e 0x464069870d0686 0x3ea456b801d01ee 0xa040108a650026)))))))) (q (q (q (q (q (q (q (w 0x1c3e28adb0542 0x7407b811901a6 0x2360108fa915ae 0x225c41882691091) (w 0x742208027078e 0xd0c15b850d2052 0x2b5c04685010e1a 0x9e009802114ca)) (q (w 0x2f60108cf315ad 0x1564064c39312e5 0x35e2ee872d111a 0x40a4272844106fe) (w 0x140438683430a1a 0x845328ad7011a 0xfd47ed41198026 0x17642d08a711d4e))) (q (q (w 0x6cc03a80250c06 0x18a46088389112e 0x19740b38fd501a2 0x3ea400e8441029a) (w 0xd0c214850d07c6 0xdfc53285010e1a 0x1c4408c8831000a 0x1c00983af084e)) (q (w 0x2b5c04682b7004e 0x19747ea40078042 0x290c013c3d3004b 0xdfc08c8831000e) (w 0x143481483af0e22 0xd0c15b8427055e 0x2b5c04685010e1a 0xd6c010801314ca)))) (q (q (q (w 0x7b442a86e0800f 0x77c2ec81198bb6 0x234286902909ca 0x138c34b802115ae) (w 0x2451f8831078e 0xb7468482bf070a 0x3dc7d480070d52 0xd0c286902909ca)) (q (w 0x2b5c04685010e1a 0x1e009802114ca 0x1f4413a8de312e1 0x25c03a85c716fe) (w 0x77c3308fd5005e 0x35c41883c70cba 0x40a4272801d0882 0x299438683430a1a))) (q (q (w 0x140415783af1cfa 0xe041bf8013011a 0xdf40048ad701ee 0x847d4800706f2) (w 0x171c3f989fc800f 0x11b432e8fd507ea 0x35c41883c709c6 0x1c5c73e837f1fda)) (q (w 0x40a427280f70882 0xd0c21382af0a1a 0x1c53285010e1a 0x4c15b8429075e) (w 0x8456b808d1f52 0x1ddc52382d8803b 0x16a405e81e508da 0x1b8441885db078e))))) (q (q (q (q (w 0x21545e486ab01ae 0x1f8c38c81ed06fe 0x34400e8c071486 0x109c1a1800702de) (w 0x40a438682af0852 0xebc2868501056e 0x3ea4532808d09ca 0x4c220802115ae)) (q (w 0x4ec29d4005800a 0x37f454940078922 0x1e7d48005000e 0xb241c98219012d) (w 0x84438385f113ce 0x3604431817302e2 0xd8c14e81ed0b0a 0x3ea447e89bb12e6))) (q (q (w 0x20c2009ca651992 0x1db4531801d804a 0x2ac04b807504d2 0x1943868187014a) (w 0xec7d480051526 0x2d22010ca6515ae 0x9a421e86730762 0xbe05280ab00ea)) (q (w 0x2363b68a9f0039 0x1d7c270825910e9 0x2f613a88f112ea 0x1e5405e80890119) (w 0xd6c427408d8f42 0x279c10880530682 0xbc1ed808d012e 0x1d2c01090150896)))) (q (q (q (w 0x1e8441b87d1157a 0xa7400981ed0b8e 0x1454980651992 0x299456b803b1f52) (w 0x2fc27780968027 0x1d4045826916e2 0x2ac122824d0516 0x341e0832b014a)) (q (w 0x34fc270811d14e6 0x4c3bb80f90646 0x15b415b85690a86 0x2b5c19d803b00ca) (w 0x4fc003814714ca 0x4e7d480051526 0x33419d82b71c09 0x15b4009802181e6))) (q (q (w 0x29947d48ad7000e 0x4ec0c9837e800f 0x40e2009cfa90922 0x4c549813f1b32) (w 0x1e7d48005000e 0x86c017c0890efd 0x11041348285012e 0xa8401d80a50146)) (q (w 0x100406880d31faa 0x1940db840500b6 0x4c81c8a930ade 0x29947d48ad7000a) (w 0x4e00383ef1992 0x1e6c0b580d11821 0xf6c298808d80ca 0xa8401d80a50146)))))) (q (q (q (q (q (w 0x16c2008f93056e 0x29947d48ad700ca 0x15b401040bd8df6 0x5a4167824e8043) (w 0x33424880cb0042 0x2b5c00280bd1526 0x8637d8a651f52 0x8409f813b1525)) (q (w 0x147d480070026 0x4e283871a800f 0x1447981850dd6 0x4e00980068043) (w 0x59c06a84b315b1 0x37fc009876900ca 0x1c2b28021027e 0x26f440186c88027))) (q (q (w 0x4e00380130043 0x12444de85070bad 0x2f42b28d16817b 0x1e00380130922) (w 0x2af421e857f04c1 0x4e2e387a10fa2 0x166400f8a850df1 0x1f6c4de40bd866a)) (q (w 0x35674f8baa8197 0x52c51787770ede 0x1c43ed801901be 0x27fa065c0070196) (w 0x82471940b38166 0x141c00280f320a6 0x460de801081ef 0x141c09dcbaf08d5)))) (q (q (q (w 0xe3c2f8414794e6 0x3642bd814b9756 0x6244418131028e 0x1b4c2838007129a) (w 0x51e06587690d92 0x9cc1ed889909b9 0x389c5d7859908d6 0x51c455888500f2)) (q (w 0x3dc3698507000e 0x3de06587690d92 0x1ddc07c8a730275 0x1b2428386d301ee) (w 0x1272065c0cb0ed2 0xea421284290e1e 0xe141c1800c81ef 0x3dc063849c828f))) (q (q (w 0x536325802481ef 0xf2c7f684410762 0x1c06583db000a 0x3f541cf804882bf) (w 0x1eac41b8863104e 0x16ec35b86b50cd2 0x7b45a985570cba 0xc4451b87270b5a)) (q (w 0x2b5c286902909ca 0x198404b418786c6 0x18a4098879d0367 0x3fb432e8fd507ea) (w 0xd0c06b88312072 0x40a4272903906c6 0x28da06bcad70a1a 0x15620dec311167e))))) (q (q (q (q (w 0x152c4468a150726 0x13940028831017e 0x77e56b850d2052 0x77c38b8ceb028d) (w 0x2a4c06b81bd0eee 0x1427180f70926 0x40a42728fa90882 0x299438683af0a1a)) (q (w 0x2b5c15b84270a02 0x16b4134861881af 0x59c188835b147a 0x3cc08687770292) (w 0x1c06b811101f2 0x40a40af8cc91f52 0xadc21483af0a1a 0x136a06bc0cb15ae))) (q (q (w 0x143c0a540f7890e 0x138426d80d9095e 0x1c340dec0d301ee 0x19456b8ce70eee) (w 0x25a0efca651f52 0x144413481e584ce 0xd6c51e805d0b5a 0x7b43d5814902ce)) (q (w 0xd7c0e487b48413 0xe5404b85b703e6 0x10c13482850ab2 0x3f5432e836a848b) (w 0x1d40458de3012e 0x34408482450146 0x332456b83430412 0x29947d480651fda)))) (q (q (q (w 0x171c3e881ed0f56 0xc4417681c10bc6 0x1e543bb80d92052 0x38fa104c4410f42) (w 0x28614280a101fe 0x99c1fa802503d5 0x59c090805d0a5e 0x28405180390212)) (q (w 0x3ea40328ad70116 0x216c04b405d94ca 0x1d243f9820900ba 0x2b5c6738fed0b8e) (w 0x33240028a9303be 0x9cc23684e101b2 0x57c06580d709b6 0x2a4c03281bd000e))) (q (q (w 0x33245328fa9000a 0x57c06b8ce70eee 0x138202ec0cb15ae 0x57c06b805d01e6) (w 0x59a02ec0cb15ae 0x27415084251c5a 0x33407990531c0a 0xf2c36d8760813b)) (q (w 0x17422080050762 0x138c0658ad70a16 0xebc2148167018e 0x3cc066809d056e) (w 0x32c5328fa915ae 0x21243d7801c813b 0x9a414280970112 0x3440898a3d0c32))))))) (q (q (q (q (q (q (w 0x332456b8149149a 0x29947d480651fda 0x19742bb82d0803b 0x8e462487b48143) (w 0x15640fa82e50e92 0x1ddc2e385850d72 0x20c405f85dd111a 0x27c30c40a3a052)) (q (w 0x152404b80752072 0x4346438bf30dd2 0x11b427180d90222 0x28c32e80a11faa) (w 0x3324220801d06b6 0x22ac4ba89731fda 0x174386897d000e 0x27454980650086))) (q (q (w 0x13945328fa9000a 0x2b5c2869029075e 0x5347f6401d8196 0x142c00e83b10796) (w 0x32c0038ad70882 0x7c4177401d800a 0x192c16387950446 0x2aec2f8823b0f42)) (q (w 0x1ddc408829d0636 0x127426f80d901f2 0x27600388ab12ea 0x1fcc0448ad105a1) (w 0x1c45585c70dd2 0x11b427080d900ba 0x760af801d09b6 0x3ea400580c10291)))) (q (q (q (w 0x1224198409f800e 0x20441ad809f1526 0x22ac00283cb19ce 0x14041d483a5000e) (w 0x27e7d48ad701a6 0x11f427c8c491571 0x14b42c8902901b2 0x8c1d683991f3a)) (q (w 0x2a343a48fed0a86 0x137c07c88108143 0x332456b8f9d08da 0xe414686188147) (w 0x28c2a49039028e 0x5240b3835b147a 0x22ac4b98fed15ae 0x145498065000e))) (q (q (w 0x171a05fca651f52 0x25cc66480bf0142 0x1c455897511e2 0xea404f88e90aee) (w 0x2b5c0698501093e 0xd6c467409f9f52 0x23a40a490390982 0x27c00f8091090e)) (q (w 0xea428080d308d2 0x1744b9801d074a 0x32c56b8fa91fda 0x1d4200ec441000e) (w 0xb0202ec3051cc6 0x25ca048c037003a 0x27e35589d7162a 0x2242c781c50f45))))) (q (q (q (q (w 0x23bc6c340a192e6 0xc443bb80f9017f 0x1432f80970142 0x282c04f86ab1062) (w 0xdc51f85dd1e46 0x7b443188551fda 0x20c44208b6d000e 0x27e04890290d56)) (q (w 0x1aac4eb8b390e09 0x27c32b83428143 0x1b8a04fc0912072 0xce43ac8c0900ba) (w 0x1a442398291052e 0x18bc318831f11ee 0x2d3c7ea84f70b46 0x40a435584b5165a))) (q (q (w 0x40a443180a1013e 0x20c40f688552072 0x24466480071fda 0x1d0c368405d806e) (w 0x248c34886af0d5a 0xed46738777053a 0x18ac316816d0762 0x2db42ee8a0b0b46)) (q (w 0xfd430785b91082 0x380c4b9409f8b46 0x215a065c5dd182a 0x216c13a80d9017e) (w 0x332400289730112 0x171c3a480071fda 0xaa05fc0970122 0x7fc225877706d6)))) (q (q (q (w 0x25c06585b9017e 0x53c66480050cbe 0x1bec0f688371f52 0x40a42ee8a0b00ba) (w 0x244418884116da 0x40a47f6809f1faa 0x20c425a8b2d169e 0x1c01b80911992)) (q (w 0x2f1a04fc0910bee 0x195c7ea831f0436 0x20c425a8b4f1fda 0x103414280a6817f) (w 0x388421883831482 0x183c10d8627012e 0x3f542d183f5063e 0x29940378fed1992))) (q (q (w 0x190c51640cb9f52 0x142c15b84710196 0x17405f809f0a02 0x332441884b5169e) (w 0x7400380911f52 0x3cc0b0405d806e 0x22340648e008123 0x18fc81c83430e5a)) (q (w 0x100c21886270c86 0x27e81481ed106e 0xadc04f8b8d1fa9 0x20c42e387f309ca) (w 0x23204fca6500ca 0x80c51e800d1f16 0x47405580a5046a 0x27c27083cb07c2)))))) (q (q (q (q (q (w 0x7c00e8b6708da 0x1940038fed1992 0x1401b80911526 0x27e532805d0032) (w 0xa1403a876d012d 0x42405580a504d2 0x19b205fc06501a2 0x18fc4e18a15086a)) (q (w 0x10c42a486e90c4e 0x18741fa8fd50542 0x3fb423684870a5e 0x7b441b85c70fe6) (w 0x44454a40c9a072 0xe401d81470192 0x1540908a3d014a 0x1ddc05f816702de))) (q (q (w 0x19404f80d901f2 0x1453288311526 0x1c00f8019003a 0x15601b805d0122) (w 0x7c02a85070b3d 0x74003803700ba 0xc142f8877680ab 0xbe437b80d901f2)) (q (w 0xec524887917ce 0x7c060874d0746 0x14345328fa9000a 0x2a0202ec27f15ae) (w 0x17c418283eb1c5e 0xbe406c80f90eee 0x118204fc50d000a 0x3344748b671c0a)))) (q (q (q (w 0x3ea4002809f01e6 0x27e56b850d14ca 0x137c15080c71f1d 0x30607980cd11d2) (w 0x15413f809f1991 0x29a04fc007003a 0x5243cd8c11147a 0x2fc3bb40c980ca)) (q (w 0x28f404640bf81f2 0xf84065c0ab014a 0x32405f84e10796 0x2fa40488a9300ca) (w 0x1402e809f0416 0x33245328fa9000e 0x9fc56b850d1062 0x32a02ac055003a))) (q (q (w 0x2dc47ea405d80ca 0xb54007824716b6 0xe423680c702ca 0x3cc82984df0236) (w 0x2460038fed019a 0x27e27281190d05 0x2fe27281870a55 0x2fc1a18289013d)) (q (w 0x1aac2a18d830eee 0x3fda04fd0292072 0x23c404486e10432 0x90c1b2836310aa) (w 0x3a340f682690b72 0x24c0538bc90e3e 0x1aac541809f012e 0x244272850d2052))))) (q (q (q (q (w 0x1bc215841f003e 0xa846649039081e 0x1c00286f908e2 0x3cc0058105003a) (w 0x2462a1805511d2 0x120205fc50b1c09 0x14b4297860f0946 0x171c25a87f3169e)) (q (w 0x10341fa84310c4e 0x2c2e284bf1faa 0x32e7f68121015a 0x24c81c86490409) (w 0x1ddc5648ac30142 0x189c1288bab096a 0x221a06bc35b000a 0xfbc48080971586))) (q (q (w 0xec406580d70862 0x33247f6902909c6 0x48406380c506b6 0x59c0b785070a1a) (w 0xa84048806f0182 0x7400384c3017e 0x15447480f30016 0x141c0204091819a)) (q (w 0x3cc002809114ca 0x1672020c0f308ba 0x232c81c4091803a 0x1bdc2c18a5e817f) (w 0x1ddc07c8ce70656 0x332405f86591756 0x299c23885430082 0x3ea402a8007003e)))) (q (q (q (w 0xd8c7f681310122 0x299c23890391992 0x3ea402a8007003e 0x2d440bc40bf8122) (w 0x1874042874908da 0x25cc81482e70b8e 0x1892060c97511e2 0x136c1f786270ba2)) (q (w 0x11b47ea852d0cda 0x3e7c10887f3106e 0x2aec2e381ed0c3a 0x204c2ed8b230eee) (w 0x30432c901515ce 0x40e405f89731156 0x150c00f8a6708e2 0x1c7f68cc91f52))) (q (q (w 0x27205fc0550122 0xd6c1d8816f01a6 0x1fcc23680a309b6 0x3fb466485c70c3a) (w 0x10454980650086 0x2fc5328fa9000a 0x25cc57380071156 0xdc404b409d8122)) (q (w 0x28f4068802b014e 0x274526816f0a92 0x25d4455881106b6 0x332400e897311e2) (w 0x1940a780071fda 0x3ea400280411526 0x1ddc04880bf14ca 0x137c069849c8057))))))))) (q (q (q (q (q (q (q (q (w 0x52c1ad80d902de 0x1ddc01581311756 0x10454980651992 0x2fc5328fa9000a) (w 0xae04880071fda 0x52416a81470191 0x137c24e80d30236 0x7400380f91a7e)) (q (w 0x2445498a651f52 0x27605f80050082 0x196404e802b0685 0x135c07b402b80aa) (w 0x1e741448096813b 0x10c431386510147 0xb5408d809d0542 0x51c00683f505ba))) (q (q (w 0xe401d824b1faa 0xd6c05280a70cba 0x6dc0a48121147a 0x3fb4664801d02ce) (w 0x2a4c0328055000e 0x29947d480050082 0xae01580bf0122 0x140c277844b0f5d)) (q (w 0x25c32e828d1faa 0x9a41428075028e 0x42405580a500ba 0x1c7f68cc9003a) (w 0x104549806500aa 0x34405f8a65000a 0x1760488fa90056 0xe405582030239)))) (q (q (q (w 0x9444a080a6813b 0x2740a3800d1822 0x17427083c10542 0x2a4c0328055003a) (w 0x2fc53280050082 0x3ea401580d301a2 0x934710405d8122 0xe401d800d0542)) (q (w 0x293451e80a5014e 0xac06880d300ba 0x29945498065017e 0x1c00280911f52) (w 0x304a015c041003a 0x3ea4526816f147a 0x111c31b405d94ca 0x11cc4b986db0896))) (q (q (w 0xfd42dc83631592 0x1c7c74684b50c3a 0xec409080971202 0x4542718165013e) (w 0x103c53281110226 0x1404150842b0a86 0x142c23890390d56 0x141c28690291f52)) (q (w 0xb9c00d80128123 0x25cc47888ab0c2a 0x16e43a483630762 0x1c7c2e38e8d09c6) (w 0x28f404b8165021a 0x24405280750116 0x11c481c801f04e6 0x15400e805d0a86))))) (q (q (q (q (w 0x3fb4664850b0a02 0x1942869029000e 0x3ea400280411526 0x6e015850714ca) (w 0x150c2388b3b2071 0x2d347ea405d9f52 0x253c04686270c86 0x2d3c564805d0862)) (q (w 0x3ea40328cc9096a 0x9a439a405d94ca 0x10c44a78fd50c4e 0x25c02e801f0cba) (w 0x1d402d808b147a 0x3fb46648055003a 0x140428582a1000e 0x2a4c032850d2052))) (q (q (w 0x29947d480050082 0x6c1ad802b0a0e 0x189c05186528117 0x3f54090843107ea) (w 0x7c32e879b036e 0x29947d480651fda 0x189c59080a0811b 0x1940db84308123)) (q (w 0x25a04eca651f52 0x144c0ae809f00ba 0x40e40468091013a 0x44c08a824b028e) (w 0x29405380390222 0x103c00d835b0116 0x2a4c150902900ca 0x3ea45328cc91fda)))) (q (q (q (w 0x141c280850b0a1a 0x1c00280410056 0x1e01b8055003a 0xec500805b1f49) (w 0x2de41ee833b1526 0x504247881713de 0x29947d48ad7000a 0x7c0b5401b800e)) (q (w 0x1c09e8065003b 0x4e406685fa8057 0x1c0028a931206 0x354a01bcfa915ae) (w 0x1c7d48037027a 0xbbc07186668077 0x8941de87950ee2 0x4c3d08239033a))) (q (q (w 0x20c40e5876d0efa 0x18c32e809700ea 0x3ea4032804313ce 0x238a009c60514ca) (w 0x36432e84db125e 0x29404b8a7307b6 0x16c15b82a10cbe 0xa4400983ef0806)) (q (w 0x40e400680390076 0xac1c0837d06f2 0x6c7f68ad7066e 0x1ddc1188a6500ca) (w 0x3ea401b813d1426 0x7c0344013800e 0x6c56b801301a6 0x4e7d48037000e)))))) (q (q (q (q (q (w 0x1db43e083c11061 0x9a410382b70542 0x3f43bb80ab0862 0x34c03a89e7012e) (w 0xde4006803900d2 0x18c00f8a4d06fa 0xdc032813d0036 0x299456b80071f52)) (q (w 0x2b247b989728057 0x378c34787cb04ea 0x17dc329802b0882 0x25c0098fd51fda) (w 0xdf41ad807513ce 0x7c52683812072 0x19409e801b00c6 0x3ea40038a65006e))) (q (q (w 0x1c3414680aa8057 0x34c00680390056 0x2934034837d06f2 0x4f400d8ad7003e) (w 0x3ea401b8065000e 0xde40b2401f94ca 0xfd4017402b81a2 0x14c05282690882)) (q (w 0x16404b800d0072 0x3fb41088229045a 0xac0098fd50036 0xdc09e8a6500ca) (w 0xbe0038ad71f52 0xee01c84070149 0xec006837d0039 0xac017801f00b6)))) (q (q (q (w 0xdc09e80650026 0x3ea456b80070036 0x4f47c4401394ca 0x1b41be8a531526) (w 0x3ea456b8007000a 0xd54003401b94ca 0x3e40fd841c803b 0x4c56b8fa914ca)) (q (w 0xbe14686ec803f 0x275c5e4830f12e5 0x10bc7f6862709ca 0x17dc1e98fd5092a) (w 0xadc814801f005e 0x2c009850b0a1a 0x6c0068039027a 0x40e41ad8a6515ae))) (q (q (w 0x7e7d480070702 0x4f40058be30025 0x34fa005c0071f52 0x34005802f81f2) (w 0x7c56b8a650036 0x3ea409e802b003a 0x299a005c00715ae 0x72c81c88310cd6)) (q (w 0xbc3bb89a516fe 0x3ea456b800707c6 0x4e220801314ca 0x29341c08b7f2071) (w 0x34c00982a1084a 0x80c22087250bee 0x3f540528269051a 0x18402c8053012e))))) (q (q (q (q (w 0x2c108822d0462 0x4f4015800d0072 0x29947d48ad7000e 0x80c389400b8036) (w 0x59c00780391522 0x4e407980cd0056 0x1c002800b1526 0x6c5328fa915ae)) (q (w 0x3c15680ce8017 0x33470280390542 0xadc43c813901e6 0x2c032806f1526) (w 0x2b5c7d48a650036 0x1b8a002c007000a 0x414019400b95da 0x1f6c002400d800a))) (q (q (w 0x3416086ea801f 0x198424b4013800a 0x1d2422e816301b2 0x1b1c4b885c7024a) (w 0x2334283801308c6 0x1400686eb001e 0x1400686eb0b82 0x4e3d280bc801f)) (q (w 0x1b24283859d175e 0x1400686eb001e 0x1c4364400d800e 0x1c1cb81b9001f) (w 0x1bba00dc00d000a 0x5fc3c7836f0ba6 0x145c25484af0976 0x166431d86c9007a)))) (q (q (q (w 0x341cb85070b3a 0x2ebc009801b000a 0x1c1cb85070b3a 0x288a002c00d000a) (w 0x8fc38440078c86 0x19b433781ab0b1a 0x1ad443787410d9e 0x246c37e866c801b)) (q (w 0xc2c370800d08a6 0x2b2441b88550626 0x13b425a81ed0e4e 0x84c1718340801b) (w 0x1f94040873b039a 0xe4c1868307071e 0xa741774013957a 0x760fa88a28037))) (q (q (w 0xc6200fc227012d 0xae1058ae90be6 0xbe4558b7712e1 0x3d6417782910d19) (w 0x31246f740338396 0xee66189b6806f 0x1a9201ec56f11a9 0x2bba020c2b906fa)) (q (w 0xfec4ff40438736 0x8ca02ac9b713e2 0x1666f786b11c8e 0x1d1455a82eb099d) (w 0x19ec3b5405d90b2 0x18e50d89a880c3 0x1ccc03f812d0dd1 0xbbc18981d30ece))))))) (q (q (q (q (q (q (w 0x1e843ca829d1d26 0x2ad402e803a80d3 0x17655a89cf0077 0x25ea00dc0ed0035) (w 0x167a036c97107f6 0xb5c27281710d86 0x11dc2e38c45198a 0x362ee800c8103)) (q (w 0x2032045c6350d11 0x3ac2046c5a70d62 0x2e944ed40918726 0x27e09787ea813b) (w 0x2865f684351121 0xd8c2d68c0105d9 0x23f44b987510e66 0x1ba4624807f0142))) (q (q (w 0x1e54098877701da 0x12d457084370f42 0x40a42e38c450e92 0x22ba050c005115a) (w 0x25c481a81850da6 0xd0a052cfed0147 0x3b40a540ab8cb2 0x1fcc5c68024817b)) (q (w 0x33247f684770b8e 0x331205fc005115a 0x202c32d867b0776 0x18cc21b89310b4a) (w 0x1fcc35583fb1186 0x171c4b58753188a 0x220c45380710f42 0x11dc4ae88ed12d2)))) (q (q (q (w 0x230c165855c8183 0x1ac43fa880d0b4a 0x2e344d040c58db2 0x22b423b85c70fe6) (w 0x180445f40c9800a 0x13c06240cb8b02 0x3ac072825f14c6 0x25c13a831b02ea)) (q (w 0x104c06480cb0cc2 0x1fcc596852f0b9a 0x171c25a8b77157a 0x11dc0bf818d0f42) (w 0x2ac05f80c10262 0x144568189030a 0x180445740ab8b8a 0x2ac81a80c1929a))) (q (q (w 0x23aa055c0bf030a 0x22b422587d50a8a 0xb2c47540bf800a 0x202c0cc85a5089a) (w 0x3ac001867b0eae 0x11dc498808910b6 0x1e843a98437017e 0x311400288ad0fe6)) (q (w 0xedc3b085c70fa2 0x18142e3802f188a 0x25d447885c505b6 0x22b423b89531156) (w 0x37c0a78971000a 0x1964055898112fa 0x220c30088a68007 0xc00c8cc9005f))))) (q (q (q (q (w 0x6ca055c1850312 0x144568fd51432 0x180444d40c58262 0x3dfc76440c9917e) (w 0x1854038826101b2 0x6143f788b90112 0x198404b82751432 0x2af43a98343018a)) (q (w 0x4c432e87a10f62 0x1445686590156 0x3060608fec8157 0x61400180190156) (w 0x15740df8cfc8157 0x1ac4251880b0ff6 0x2e34050807f0cf6 0x10dc42d86e91892))) (q (q (w 0x18c47e8fd50aa6 0x3b400c814f1992 0x1e843a988ad0eee 0x2d3c2e387f3188a) (w 0x62050c005096a 0x2840c28189005e 0xc0c680ab0cba 0x12a42cd402f8b8a)) (q (w 0x31637885790143 0xbc098833d0dd1 0x14456877701da 0xc00c80c10156) (w 0x1214268402f830a 0x15142d5817500fe 0x112c27685470b22 0x1fcc21b81ed0ffe)))) (q (q (q (w 0x1e843a985c7188a 0x40ba055c005115a 0x3144068983037e 0x21403f88850d62) (w 0xb441fa84cb00f2 0x2ac4b9865d12f6 0x31143f98b4f086e 0x1e842e384b50ea6)) (q (w 0x23c400180190b8a 0x25f4455897112ea 0x22b401789810cb2 0x13544544003800a) (w 0x2ae33d8772805f 0x1212060c0711109 0x11b416b84cf09d2 0x48409681290a7a))) (q (q (w 0x171c62287490c2a 0x4842228866818b 0x1f443a48615018a 0xc44fb40c58b8e) (w 0x33e79a85728197 0x34e23686391b51 0x13ba030c06103a9 0x198404b808904ea)) (q (w 0x19740c686591386 0x4840c9903881af 0xeec0348bbd0fe2 0x36a4514846d08f6) (w 0x171c622829d01da 0x3c52034c005115a 0xeec27d81d5180a 0x9b41f983f90766)))))) (q (q (q (q (q (w 0x36f459786db04e2 0x2244be8ae714c6 0x13b403487610cb2 0x1f4455e8005115a) (w 0x25ec4b985c70f42 0x23c44ba89531302 0x197400185c501ae 0x38e10b834080d3)) (q (w 0x1d94000851103a5 0x9f448e873b0fba 0x7b43d585ad04f2 0x2432000c5c7188a) (w 0x182079c19b04ba 0x134409681290776 0xb1415140618c2a 0x5c45f98951047e))) (q (q (w 0x97c13181ef00c2 0x1e843a48c45157a 0x1445684ed0b8e 0x23c403485c50112) (w 0xb844b9898112ea 0x25ec4a987610436 0x156a030c65d01ae 0x103c1f785a109b2)) (q (w 0x2b3c5ea853916ba 0x25f464385430946 0x28a423683b30cb2 0x3ea40c084ed1b52) (w 0x31145a78005115a 0x1a429185c7096a 0x25ec4c089750006 0x18449d89730cba)))) (q (q (q (w 0x317443e406181ae 0x1a62b181a9096e 0x1e34605813f1c99 0x35e2b2859b0b32) (w 0x1a4002817f0f1e 0x3dc06b80de81ef 0x18432e80030cb2 0xd400440f7800a)) (q (w 0x4438b838502b2 0xa84290813f084e 0x60c550878d0952 0x2b3c002887d176a) (w 0x2952004c0190aca 0x9d422084a90112 0x198404b83430b36 0x2f1400480cf0312))) (q (q (w 0x18407b80190aca 0x29ba008c65d0006 0x209c43186b906ce 0x3aac0f681711626) (w 0x260c10d8089018a 0x26044bd876112fa 0x44478897512a6 0x15940678bc50012)) (q (w 0x1445680f70032 0x18432e80030b8a 0x252c18880b28013 0x2ce40188a68023) (w 0x1bc427280d31565 0x2cc44140c58306 0x223c1b180008167 0x14456884b113a))))) (q (q (q (q (w 0x3ac405982930142 0x21042f18745033e 0x3b429185c5178a 0x31400881850312) (w 0x3dc00c8565019e 0x18400288ad0eee 0x632e80090006 0x1cec37483bb0f79)) (q (w 0x7dc13d8079065a 0x12a45f08b6b110a 0x25d447880ed0882 0x2867558a8f1626) (w 0x260c4be81f90365 0x23c44ba895312f6 0x159406780c50002 0x22b43bb80f70032))) (q (q (w 0x19740308009000a 0x154c4d440018006 0x2638080968007 0x11dc61883b9010d) (w 0x5dc452406181ca 0x14fc23683ef05ae 0x48c46a856f1ca6 0x1842059c3b90242)) (q (w 0x1eca062c2170c62 0x1af419c86111e86 0xd7c3a1883310a2 0x33e4208b1906ba) (w 0x34e46d86d3116d 0x1f6c2548bb51795 0x26fa07bc57900e2 0x158c01e40f981a6)))) (q (q (q (w 0x22dc0388892807b 0x16e438240ff937e 0x3ac04341098b76 0x191c1dc843702f6) (w 0x1fcc62287d10e92 0x441880878b8e 0x6344dd88fd2052 0x4467f68005115a)) (q (w 0x44e4f4817b136d 0x5ec4ac83631011 0x44c27884e91442 0x403c27281831fd2) (w 0x5fc45681710cee 0x31140f68863031a 0x210458c899b0b8e 0x5d42d94115800a))) (q (q (w 0x10dc3238081094e 0x26dc1dc8b7702f6 0x1d24456891313d2 0x266c2e387f3188a) (w 0x46600288411632 0x236c08dc6011da5 0x4088817f016e 0x13c427486de8253)) (q (w 0x26e43558a3f1e46 0x253445789b300e2 0x9bc09480870146 0x215441b8185115a) (w 0x266c5b681ed10c6 0x46400288411632 0x4460008111022a 0x270403a83f51149)))))))) (q (q (q (q (w 0x3f52054c6570152 0x1c3448786c51682 0xa3401c80a90882 0x8c7338aa11722) (w 0x3fb400c8005115a 0x1faa054ca6515ae 0x21403f8aaf09e2 0x22b429788a502ea)) (q (w 0x13c461a4115800a 0x4542928c3105ae 0x311421b854f0a9a 0xee42e387f30e92) (w 0xa094c005115a 0x2a481c81290cae 0x6344dd88fd1fda 0xfc432d86ba8007))) (q (q (w 0x215430e852d08de 0x202c2e387f303da 0x164a054c805109a 0x2a467681150cb6) (w 0x1fcc62287d11016 0x1445683b90b8e 0xfd467681148153 0x1445683b91c1e)) (q (w 0x1cdc32d8556822b 0x2a41b1812910fe 0x5b408a85a71016 0xee400189c30bba) (w 0x23f47f68005115a 0x20dc3d5818d1376 0x1fcc3e881ed10c6 0xe4208b6d0b8e)))) (q (q (q (w 0x51e2ae83a10ff1 0x5e43f5801715f5 0x5e26384f1098a 0x223437e83931c01) (w 0x444001414990da 0x40a44ad80011062 0x22b2001c18d00c6 0x2a031c00506d2)) (q (w 0x19ba005c3170d6e 0x1c9c37083930dfa 0x2c02484f10bce 0xa445b1854f0a9a) (w 0x218c3a5836311ae 0x27943d5883710aa 0x28840f687a113d6 0x24144d780ff01a6))) (q (q (w 0x22b44b089e91396 0x5fc0c48001000a 0xc088818d030a 0x640c480c88017) (w 0x134a024c0030222 0x5cc1dc88a50a4e 0x311400588ad02e2 0x186a064c0050b8e)) (q (w 0xfdc0ba80eb00b2 0x1f441378115155e 0x21045b685c70fe6 0x16600288ad08f2) (w 0x139430e852d013a 0x119c79a859d0a86 0x1fcc0f688550ae6 0x9d8b8e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644890810),(1,1117015867521450049),(2,215),(3,9335174026811630264434),(4,792724803412148267),(5,1117012566838394945),(6,2535600816101920748825685241815074),(7,139103321686169),(8,5111781310923889586324894453801015),(9,71950834196081773324049005394702647314),(11,267913529807321380441515382235491006959470726808289290),(12,1278066),(13,11437499287489785290790),(14,1360118426701742121),(15,102815948431406),(16,15101288604),(17,139104395985117),(18,15503982698),(19,69823730787106338311643196),(20,75264524574524632911257745),(21,9335174024612539990130),(22,508963386433069073),(23,103368765932232590506852407),(25,886458763679773548573985464342),(26,824251650810216583),(27,47521929315602491972366651138880258070),(29,8539508527287539113596986302324758),(30,1139532216457232412),(31,1121499123834839191),(32,68613440133636077340803186),(33,1035911483085217814),(36,1117012566838542401),(37,1414163272303001611),(40,1139534413333717165),(41,792727552393306248),(42,76171477274744365570220119),(43,9150287690829002579996),(44,38217759332659835684786220670797832218),(46,8539508527291191690521321964757014),(47,116004315774998),(48,3858494481121468927643319268737605650643869702),(49,66528037380161),(51,616559730283776518244101374091),(52,1139539363686473843),(53,911200040096166724809433808943),(54,8634058079942031892544),(56,139103321661585),(57,48384350765078),(59,1360149213027319825),(61,12322906976431257280529),(64,8301971645119817506886),(67,36574249258405229039902754),(69,1393959929388077116456099580447658356863565858),(70,34458297014635613919461382),(71,66499000275189672045895722),(72,11437373174605322526758),(75,1425454),(78,5030634338326086026104000528211994),(79,2028466291749516060052333485318150),(80,306289359010066043716791960442793061965876),(81,132506252427354),(82,16175022170),(84,58987007631362442397546744291061415962),(85,1346594981489491974),(89,626465367804438666161540259867),(91,15436218470),(92,1121523313090437255),(93,1139547610023633080),(94,4243142985858865881114),(95,56831271429373138104386641749061419026),(96,1139534411051040784),(97,8338910223695779127410),(98,13356005718149585920045),(100,9150566947539393191963),(101,7859263319044351205511),(103,33067857354168633469377840186987115144480955891746),(106,8043483040905179914295),(107,8634089656823114342515),(109,8855473083357954695210),(111,12483526720),(113,11585037196439035723821),(116,16980353180),(121,11142914320168420458531),(123,9335169517713907490961),(124,8892366527523834789912),(126,842273747042017394),(128,824258247879999602),(131,15705358563),(132,208915598712892),(133,64986515114354248252702858),(136,1117012566838501441),(137,846825948758500339643409162262),(138,7018540703383674711209431246585882),(140,74961887331810686205321242),(141,8486515670143946506305),(143,126458870857830),(147,111230030490288337657004079),(148,309521583627868101537618477082),(153,846763051541692443),(154,14942272559708702466054),(155,222846737750257574251306500102),(157,8855450584058026328208),(162,986391134678147211),(163,307039356430458417006519058460),(164,7627097172625338603272880643571777),(165,4243043903368260173846),(173,9187320822454533054599),(176,1035946121862733938),(182,13208413754460270772294),(189,12618090917005437362198),(190,108203325485551235583762519),(193,139103322177693),(200,119302850756630),(201,139102919475354),(202,136905372737755),(209,1080966727188471920),(210,94018043199622),(211,98416089710726),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(217,1892398),(218,9335174029561080242357),(220,1139534413333504153),(221,76473745650164371560136818),(223,194621209362531),(227,9150269655536751869974),(230,64473683330876377718920003313610309666),(232,76473745650164369412464754),(235,100616656707630),(241,15704752234),(242,792727004046802990),(243,1022419930287661190),(244,1017933924591100018),(246,413),(252,309519165923802806174831992866),(255,1035928528602734689),(256,616528899539132577154924429334),(262,1121520016770629777),(271,63473070155292609173970966),(272,2028399432408039214169089823227920),(274,10994736881380184383498),(279,103371201177185291808202822),(281,13208332681419567013961),(288,307042075775556668590215520290),(292,463903200903553035),(297,16107970672),(298,7261716727097430492021553269448794),(301,777520040665282849765950103599),(302,11142342363015744405542),(311,196828017123363),(321,2271877482961575959455378239143952),(322,810745251450986635),(325,8892267487368790024328),(332,168799163856272483143475468774585410043938),(336,14228750536),(338,76171182126842491328790570),(340,6863017558367844589683),(341,100617462112370),(343,119311240405195),(344,136905372737693),(346,102816619585650),(349,950361788171845811),(350,1103481976277581939),(361,139102986346675),(363,47834259308566),(364,1116994974383554617),(365,8634058128870299140122),(367,131951059410991),(377,97318390079534),(379,11437373171306787553299),(383,1062978719843696715),(388,1360149214235320362),(394,4464630028179209642009),(397,3154329622),(398,842274297670320242),(399,13355960682153648021546),(400,2434136759790973803798492227059736),(401,6752323568832181616776),(413,121510733349021),(415,123709554401361),(417,1966192),(418,842273745968218226),(432,1013430327178821789),(438,8855473083357954695207),(439,75264635363109005894017224),(441,1035946675981140177),(442,2515266397298923014271456770277404),(443,76171477301774759091503164),(445,1035948325248606362),(451,1013430326775996573),(458,1441187618913452080),(462,76170812655968332265775191),(467,136904298930380),(469,1139544861982859464),(475,1540297598853333017),(479,8634112118189757825074),(482,1630361895557537869),(487,79724190720046),(489,4612231017211802509372),(492,76473413581746696365514897),(500,139104932864208),(502,563012083009683516),(509,563013182521303127),(510,12175328519691929477130),(516,61149599567608199656656304343408771119),(517,136903761952921),(528,130306826453197),(529,9187491979034602586227),(534,47832514355238),(537,20771641853318680032148778686391533594),(539,12766687287315840819219),(555,8080516178032161120403),(557,412439344547089440561368749610893110755334),(560,69521278381151396816289907),(562,1612345298024603689),(568,139103053611165),(570,9335174024612942643314),(575,563008783401017429),(577,1010262439420710375717817466898),(578,247614305093047990154204168202),(581,120410819158130),(586,8080597252170094690443),(588,98968060395688),(589,963886882650996851),(592,616567892599378012461369319538),(596,123709286916241),(602,416),(606,846779546564911218),(614,51509958133631061579194132508990128138),(620,13356005721448725102666),(631,70730425426523139070091278),(634,170160293181962034983775755310433935966214),(635,199027308847139),(637,2332724718724998253256490438705158),(638,136351656902713),(639,16980353243),(648,11806425149670160793647),(654,9150634522432981614804),(655,76473745564589931191795826),(665,9335174026812032729202),(666,1139527816330846322),(680,47152719195987749615919164),(688,842273747646120104),(691,819738700904136727),(693,626472919716927443170583044121),(696,37782879758955350617096239),(697,1974416),(698,6899906535768945041562),(706,32989308665882),(707,9335173996571838972018),(712,1585320401323098192),(714,1121499123901980838),(715,76171182126839185881825367),(722,194620672491619),(723,194621209395299),(725,247615514129584102970457473038),(726,35738154893360),(727,15436898419),(728,1859759),(734,9335169517714377220211),(735,9335174000970690699378),(736,123709823328401),(737,136904298856605),(739,428),(742,203417369329699),(743,93696215596118192817561625),(746,842273745229897842),(751,1360149214235320358),(753,30790016974870),(754,842269349062525062),(756,10201727041),(757,931039717331005828323848421448),(758,297137347494716228791800496162),(759,276899572657911084732245871725231149004965029429477410),(762,102816619323506),(763,16107962480),(767,916146359718113035512694964274),(768,123705595469969),(771,9335065914029274144883),(772,1085481871217631337),(778,157233317101590),(779,4243043903368260304918),(781,1504258906229702670),(782,50583642456090),(783,75264635300050911911919730),(784,8634112156672665083962),(785,264949393471234821048244518918),(793,563013732679770189),(800,8892389092256384262289),(802,91277847448039477437923375),(803,517970588104065111),(806,113643491678320666228826199),(807,9335151492319476555933),(810,1080994218401956012),(813,14942407690241203429452),(817,15532622434706970304559),(821,1139531115805499549),(823,1657386792527921200),(825,1657386792259289136),(826,1540347077950373975),(827,119859250954267),(828,3948067150367910387726),(829,1823976541990764550),(830,98967590625448),(831,100953940049993600305070094),(834,9298276008673821450354),(837,1135044009858662465),(841,1139531114798792861),(844,134705409581170),(845,119856431841345),(846,124808731189362),(847,7627032830268672713277070407041111),(848,134155586650226),(849,986399382491603098),(851,124258908258418),(856,1841990940500246534),(860,32989308600346),(862,921139219441970303187357696050),(863,139104933027954),(864,136905641074802),(868,1278096),(869,1139547610090717298),(870,247723820377620494),(872,1837523629186318408),(873,132506251927705),(874,277328795487568756363026300944),(876,1751918947952836614),(877,5369282607),(882,12323506031602050981952),(883,1693419987324829752),(884,1745010702),(886,8892253978219175354504),(888,9335133493865563725938),(892,123709890822301),(897,170161290326085189071339062072786997805090),(898,1711436585663037500),(900,1711436585126035516),(901,1121498023584948377),(910,8043744285425212391538),(912,563013732679901276),(913,76171477238698530349047922),(916,1139544861915750605),(917,8080516178031825715357),(919,563013732679901244),(920,9335174009766783688818),(924,247617025508246573941046968348),(925,14315123789751604543522),(926,2312442300355490579888528234397714),(927,1824007879146037254),(930,3449143),(931,1400676665629884454),(932,3514655),(933,3547451),(935,7626493056676983223126425174900808),(936,1117015865104793657),(937,3547423),(941,1085488471173906636),(942,14794739135668052885538),(945,1139547609419415666),(948,1245328),(950,463901001410535438),(951,102265050898490),(955,1490998),(958,463901001343385614),(960,34155991687194967395319822),(961,9187514500331140153544),(962,8634112174271494750222),(963,1121520015696437393),(964,98967590600871),(965,1697887849535553558),(967,9298276037809067155484),(968,117659959230487),(970,3547447),(972,9335174016363585175666),(975,1823983689890152463),(976,432),(978,123709756498077),(979,7708211984171665776226566818062434),(984,3547457),(985,58830449360938),(987,463901001410535441),(988,931042135182645058132087799873),(989,11142617126028152455182),(991,2535600816101810032318700593831970),(993,136904298438801),(996,109412398879118454434881627),(999,1558296054712582203),(1000,3514703),(1004,255045874817356928055368663046),(1007,1666466566462398514),(1011,1837530777085706321),(1013,2028466291749516060052333485178886),(1014,36271648796553706417479720),(1017,3514715),(1019,76471457997163812218822770),(1022,1035926881885814886),(1024,16912711804),(1025,123709756219537),(1027,136905372737756),(1031,130307229155533),(1033,9298280537015010918515),(1034,123155503390744),(1037,1121520016971473041),(1038,3837386685925720252463),(1040,3383659),(1041,8855486620552029077654),(1042,108207716328559133046915136),(1043,3481963),(1046,986399382491603083),(1047,15033630744),(1048,15436873830),(1050,1116972981198831736),(1052,13651153631026661179442),(1053,136904298856652),(1054,369),(1055,1630361895557357579),(1056,420),(1057,9150620989088540139584),(1058,70730646769448624687939643),(1059,123709554925713),(1065,1053941280395296874),(1068,3449209),(1070,117657945956491),(1071,2028471242300489109506482273075206),(1072,11806479192865622130736),(1074,9150666053128802877545),(1076,247603725516224686323537100806),(1077,76171182108771461058199608),(1080,846825948315481241548315213846),(1081,9298276030116244635762),(1085,1117014215837745266),(1087,1657393389933232205),(1088,1121520014421336178),(1093,7505115550092362133623752429551632),(1094,544997684231733304),(1096,4612231007314721300560),(1104,1032479775902142136430881038362),(1106,56630687907854),(1109,119859250200603),(1110,1753174),(1112,47832514355250),(1118,4169428079252425007121),(1119,16644243576),(1121,4612231017210795745367),(1122,103372345069028722682322966),(1123,481918149437308975),(1124,247615514129579597174357114895),(1128,93698650796019504145473591),(1131,11585118278275161350194),(1132,767597786022712930382746411058),(1136,4665404862538723675847114367557646),(1137,569520124632220564321810636822),(1139,2031736),(1141,6774572423133787505701352387002382),(1146,409875400350056518),(1151,1008886590141939808),(1153,842271545871089778),(1155,1035927974148694058),(1159,481941791085092944),(1160,1035943925054292115),(1162,124259646742642),(1164,1135006073687965820),(1165,544988887400505424),(1170,72544035498885959733739567),(1171,47834259308599),(1172,842266599142613106),(1176,190221619183627),(1178,8486322008206566809616),(1179,183632469254214),(1187,12618608874393092939858),(1189,1117024661197946937),(1190,14630912090),(1192,481917599077490714),(1195,9150548933144977547322),(1227,911196409776442062087251296303),(1228,6774572423133787505701353259548690),(1229,1666451723256750181),(1231,8486466127797655748697),(1234,26391433527334),(1242,113648177610738079072419930),(1246,1278104),(1250,923349533773119624),(1255,103371201321300479883870230),(1274,9298280537014675341427),(1275,959382729375531144),(1277,1053962721878720659),(1281,827016490278295077665666449422),(1282,94909310897861863928119343),(1285,196819561537571),(1287,76171181577315914944495658),(1290,9150621011627119288416),(1292,481935193746563098),(1295,100616656593031),(1297,1139547610761887858),(1298,13577312604387119996975),(1299,842273746773524594),(1300,48384350666807),(1308,3481959),(1309,517972787932479526),(1316,8043753311868605218931),(1317,1135035763588563019),(1318,1008927275427774604),(1319,828762947018973298),(1320,11142297321521979711530),(1323,846779546565165170),(1324,124259109585010),(1325,1121530461929537689),(1328,139103053758554),(1329,11142315338119512449038),(1330,1835152),(1332,79724190687278),(1333,8633918497494601515146),(1334,13577348635934796931113),(1340,12765664862997775466522),(1341,8117553798412569755763),(1346,981902930294153331),(1348,1139513522008596634),(1351,3481935),(1353,123155101335686),(1356,9003029041347177382002),(1357,8264992611671437213754),(1359,563012083009724464),(1360,1139531664151781490),(1361,136904298930332),(1362,986399381619105906),(1363,4612203994514123972650),(1364,8670983144970533838963),(1366,3481903),(1367,56630755123222),(1370,3449175),(1371,8080637785666051260531),(1373,517946396431958042),(1374,3547439),(1376,138548666662977),(1379,9150593984536427307062),(1380,3416445),(1381,1396214294466838550),(1383,990912325082046578),(1384,1925166),(1386,8634112177563386011744),(1387,1835160),(1390,1139547610090455154),(1391,111225787599529898595065903),(1392,3416411),(1394,109416273159245794571190314),(1395,131947905556544),(1396,1139547610493419634),(1399,1035876298645831702),(1400,2941271),(1403,139100906021016),(1405,13208413754460270542886),(1407,1121520564580032626),(1408,6899902034917157068915),(1411,7627097171416228316220263823319101),(1416,842274297670213779),(1419,94905289007702009469853725),(1420,3449203),(1421,1053962723422060682),(1422,517963990832963606),(1428,126455515504777),(1429,70730241085215083955568755),(1432,1117021357562339383),(1434,1121530462734835865),(1435,1099002566443196530),(1438,13208332681418425950255),(1447,3416427),(1449,424),(1450,1139547610761625714),(1451,626472622134709627167352127603),(1452,1139547610493157490),(1453,58830046847058),(1455,1080943079768596527),(1456,14020088508102268911676),(1462,3449191),(1467,517964540790104090),(1470,1139547609687883890),(1471,563012083009585200),(1476,8338910223695174844530),(1479,1053968764360220736),(1480,1008905284121591904),(1482,9187577558973267247304),(1483,623997044287575753677247668339),(1484,1914056233065988110),(1486,990912328303599755),(1488,517972787932512298),(1492,931005871798895159290219675704),(1493,517946946456313882),(1494,569508639911113083534869594227),(1495,15101264077),(1497,842273747041992818),(1499,6973707030560253460595),(1501,76473745650164369412382834),(1502,4243233054552609906714),(1504,623996740100554288130782445682),(1505,124255217016946),(1507,1974318),(1512,9335174026808475754610),(1514,1053963273782313164),(1515,1396163716999209010),(1516,13577366650333239771233),(1517,9298240005718076661856),(1519,76473745587107379573063794),(1520,563012083009781840),(1521,6899902032168378056819),(1524,1121515066619011186),(1527,14020088509751939129436),(1530,28723617905),(1531,1103484175300837491),(1532,13872514559911175979064),(1533,1121530463204606041),(1534,517973337956999210),(1535,9150593986729276547159),(1542,9187491977934889467927),(1543,13577312604388260847663),(1546,1657386792527921249),(1549,12322934004627232448586),(1550,1139540463198101692),(1552,522480784801194034),(1553,57181517660198),(1570,3514711),(1572,157231907782663),(1575,123617277192009961460531234),(1578,1121520017039089872),(1591,9335151511563212128460),(1597,8633923006042299809964),(1598,32040297801453765893636102),(1600,123708816728209),(1603,62128917282904),(1606,12987070831177098764368),(1620,11585118260682304167978),(1623,1121523315305160857),(1628,1121530463137489065),(1630,1288079522683576334),(1635,1558314196654506013),(1636,15033909306),(1643,114852565094406983399596124),(1656,222108463186019),(1661,15435874401),(1668,1135043461982617789),(1671,1396214294534086678),(1695,7969817691493336531089),(1710,122105197422654854925770786),(1711,1139531114798727325),(1715,120960977551507),(1721,103366643761299),(1728,562985691509047338),(1730,8633859946850014077069),(1731,569508639874179046496250413171),(1732,8855274904080005603375),(1736,11437499272096421175334),(1738,6369444173129812637842476311650351),(1744,8486511180284925698087),(1748,1540279456911474743),(1749,1008920677552586888),(1753,183623811153967),(1758,1504264404458881038),(1762,213862662881379),(1763,98967590600768),(1764,824256600088977543),(1765,126458199072832),(1774,224308023312483),(1777,1504261105521393678),(1779,968374537145409671),(1781,9298172442927037055132),(1784,9335151511563211866284),(1786,788223404620783751),(1788,9187577558973266985127),(1791,1058466873409249419),(1792,13577348635934797389872),(1795,3247018815225808371782),(1802,990912328639144093),(1805,13355929156955920621615),(1811,131955691233424),(1815,1049465171511795922),(1829,1135033558256771143),(1833,1139531116342124698),(1840,981870491076845706),(1843,1139543211641249949),(1850,837755302798958650),(1851,136903225057464),(1854,990912328102273181),(1861,968375087236792467),(1862,563016481593065532),(1867,1139513522210095258),(1875,1008926170479853643),(1878,183623408468015),(1879,1504258906229653551),(1880,1396163716999208998),(1890,1139514620849135674),(1892,96723363782084074471358512),(1896,109412398870107956040917039),(1897,126454038577217),(1901,136354475212865),(1907,6863017558368784269427),(1910,123617129618052973334986786),(1918,563012083009732650),(1942,4125806661722910743014263376384913609589063714),(1948,11585037196439035723823),(1952,9335174029561348661427),(1955,1121523314298642585),(1964,13208332681419566800943),(1969,166029410254886),(1972,6789108968389319221384),(1975,828762946549137542),(1980,109412398870107955571154991),(1984,91276150149420264703877134),(1990,10470162497),(1995,166029410197518),(1998,1558296054712647739),(2001,138548129792015),(2004,1835164),(2009,1121530463137374361),(2012,1080962878159519856),(2013,111829881506892948957519927),(2017,297137952068374072137322389544),(2018,104584701487576381735501911),(2019,15704342625),(2026,15705309290),(2030,981883686357368922),(2031,1080990361923018823),(2036,1135026965348057115),(2038,15034171482),(2041,1000289707586574404256400736290),(2047,827018908129600988872463540271),(2055,103371644061172647422779414),(2057,842273747645841542),(2060,11142315338119512449041),(2062,12322934004627232448526),(2068,16644833400),(2074,14631010394),(2075,11437526317883373985814),(2076,16913268860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563651 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c453807112d5 0x22341c9867281a7 0x60c2cd84e50882 0x169a07fc5dd0af2) (w 0x1fcc3e881150152 0x21045b68a0b0b8e 0x392c0b689df0153 0x22b41a185dd01fe)) (q (w 0x7b441b8019000a 0x235a07fc84116da 0x274c09483631142 0x1d2c25a8965121a) (w 0x32404e80ff0f42 0x444001800b0092 0x5c02c41158002 0x14456887f07ee))) (q (q (w 0x282c3a481ed106e 0x18744208b6d0bba 0x5e2e387f30a5a 0x124064809d01fe) (w 0x408880030016 0x27407f8129022a 0x282c08880030192 0x2c02481150bba)) (q (w 0x166000884116da 0x16ec2dc8b070211 0x20dc07f811500b2 0x2740f6886310aa) (w 0xc00580490192 0x522024c0010222 0x21fc3df8739094e 0x7b442a883700c6)))) (q (q (q (w 0x1c44dc80598bba 0x28c4a688af1366 0x25644db88f91356 0x6340c2817f0092) (w 0x22b2001c00b0006 0x1b52005c0050166 0x229427884e90822 0x22b402c8aaf0c36)) (q (w 0x40e42e387d1000a 0x6240b881730016 0x40a4418852302fe 0x2e0c689bb11fa) (w 0x1263a48615178d 0x27dc09f80311525 0x29ec29f8d670a72 0x3640ba88a507de))) (q (q (w 0x3ea456b85c70092 0xf44ad800b14ca 0x20c40c6800302fe 0x12600288ad0002) (w 0x22b4269846d0eb5 0x2ce3768c45000a 0x36ac29f8157022d 0x1ddc22083ef064e)) (q (w 0x5d4076861b114a 0xe414680b301b2 0x399c0248aa11722 0x3ea456b85c70fa2) (w 0xc0bf803d14ca 0x4418818d0772 0x1ee2024c005115a 0x1fc27d8687088a))))) (q (q (q (q (w 0x22b40bc8c4909a6 0x7b442a8837000a 0x18c2e38c450e92 0x14e40658a928167) (w 0x22941f78a7b1ace 0x37fc05980d902ea 0x29947d48ad715aa 0x5fc01e89bb11fa)) (q (w 0x2db40b685dd031a 0x22b441883b91082 0x18142d340b3800a 0x271432d8bd51016) (w 0x2a4c21c8031088a 0x64c29c813f07de 0x2abc269807508da 0x31143e8874902f2))) (q (q (w 0x5b45328ad70b8e 0x22b41dc884116da 0x1d67d48acf000a 0x202c35883f90b4d) (w 0x1a7c274865b0fce 0x39430d88a5088a 0x2cc03a817501d6 0x1244e1816d0b42)) (q (w 0x7b442a88ad0772 0x2db42e38c450fa2 0x40a441880051082 0x256c00589bb11fa) (w 0x6340bf803d0002 0x13ea01ed0390006 0x3124269807f09e2 0x1261dc8179155e)))) (q (q (q (w 0xfbc30586251fa9 0x189c0248175114a 0x1aac74687050836 0x218c00288ad0b5e) (w 0x171c622874903da 0x120a024c2111062 0x134c03f80b50d62 0x31143a481791892)) (q (w 0x1164306823280eb 0x1ac43e387d707fa 0x186c4528411009e 0x1d40ba80eb01ca) (w 0x22b41dc80590092 0x1f440bf8189000a 0x20c44208b6d0b8e 0x16140c689bb11fa))) (q (q (w 0x2c01e83630d72 0x148c0c6895b2052 0x2da005c0010006 0x2c01ec0210236) (w 0xd82024c0010006 0x122c26784a909ca 0x4840b8853d08da 0x1662b28005115a)) (q (w 0x11b41b089370a71 0x159426884d309ca 0x14e4272867480eb 0x229422083ef06c2) (w 0xee403a81750c36 0x31143e88005115a 0x12403ac5650b8e 0xe001800b0042)))))) (q (q (q (q (q (w 0x34fc25c851d041d 0xd4146832703b6 0xc414583231b8e 0x186c421844115ce) (w 0x1f4406c81750eee 0x25e42e38aaf1452 0x25cc2768a6515ae 0x146e588ad1302)) (q (w 0xc00080df0017 0x2a409480168093 0x2db44be88250bba 0x22ac0438841013a) (w 0x25d447888ad12e2 0x372c02489791302 0x5e00080050006 0x400b807512f1))) (q (q (w 0x6024800301be 0x582001c3830b0d 0x4fc24a401781f6 0x1b2c32f81068093) (w 0x2766c089ea80eb 0x11b463784210e21 0x2a634886950d52 0x245a059c5f30541)) (q (w 0x6740d089091dfa 0x3263608a5a816b 0x32e5318fc709dd 0xeec6d4841310bd) (w 0x31145148c870766 0x229a072c04d0b8e 0x5cc7c040fb862a 0x266427380e481ff)))) (q (q (q (w 0x1ba43e8812b1b7a 0x6a072c0ed0b8e 0x68404641118396 0x1400688ac811b) (w 0x3bc63e8fba801b 0x45e14c8b3c822b 0x46e7dd813519e1 0x173a08bc1171c35)) (q (w 0xb5a094c7e90f2a 0xbdc04680ef0066 0x72c1dc8f590492 0x2db43d087950c0a) (w 0xaec365408d9082 0x3f7c59e413595ba 0x220c6c487b68293 0x55e31382fe829b))) (q (q (w 0x25a20aec4e5155d 0x3ee456895701f6 0x25a0afc1e1012d 0x8b404b416183b2) (w 0x24e12b809282c7 0x25a0b3c287012d 0x16c404b416d84ca 0x5ce12b891082df)) (q (w 0x25a0bbc2571b0d 0x37d404b41799602 0x61e6e480968303 0x2eb20c9cde7012d) (w 0x95c59441a184ae 0x6de12b8a6a8353 0x25a0dec2571b09 0x115c04b410b8216))))) (q (q (q (q (w 0x74e12b8c7a838b 0x27ea0d1c1a3012d 0x51404b41d584ae 0x7663038096828b) (w 0x25a0edc685012d 0x95c3dd41df8fee 0x7ae2f2809683c3 0x25a0f7c285012d)) (q (w 0x1d404b40418082 0x25e00288ac80eb 0x7ee3aa8dc51845 0x26604d809904c1) (w 0x80204dc5f90541 0x150c643420188ee 0x1ee226807a8407 0x1662009c2f70025))) (q (q (w 0xba074c18301d2 0x1aac5d4402f9b96 0x1f7c717418392d6 0x1e62102c6f70de6) (w 0x1a103cbd117d2 0x1e103840b0afa 0x8262dd85b50d21 0x25e2105c0ef0db1)) (q (w 0x279210cc953011a 0x2bc05541498292 0x540ce823b044a 0x364417482ed008e) (w 0x2ae0e5876d14a2 0x36441ae81c31e59 0x2584482829d06be 0x2be13a85110156)))) (q (q (q (w 0x88e1a082131e59 0x102c182856b105d 0x25c5748b5909ca 0x25f4044901c844b) (w 0x171c3e8897912e6 0x9d40558510844f 0x303c0ab8c1a8157 0x82c39d415792b6)) (q (w 0xbdc109820905de 0xc341838157053a 0x11c0ce82110156 0x18140e5876d14a2) (w 0x88a023c2750b5e 0x2bc1c7830d060e 0x258448289cb053a 0x436b8605008e))) (q (q (w 0x3642023c0970df6 0x2594009c36d0026 0x89c023890d13a6 0x7b441b87ab05c2) (w 0x1e843a58795157a 0x210458c85c70fa2 0x2102023c09715a2 0x11c20abc0970cc6)) (q (w 0x189c1038a230a36 0x47c0cb8c0f102a 0x7b441b8157137e 0x14cc2d080970432) (w 0x16840a4800105c2 0x2db404b80470a66 0x41708ad11082 0x1da464089bc808f))))))) (q (q (q (q (q (q (w 0x3a408fc519074e 0x55e28282048293 0x22b445e80c10acd 0x3644177830502ae) (w 0xb844bc897d0396 0x210458c87a10f2a 0xc1405d40c1853a 0xfa4055814d0952)) (q (w 0x18144b0895312ca 0x2af40f687ab008e 0x456887a10f2a 0xbbc00a86d88157) (w 0x1cec0e5876d05ee 0xd040ce82131e5a 0xe3c18683070096 0x82404b8275015e))) (q (q (w 0x24340094015853a 0xa7410480c1002a 0x181417080970156 0x1eac02386fb0dae) (w 0x1d2c3ca8abd03da 0x2b444208b190f42 0xf941f440138002 0x1ca41d381bb15d2)) (q (w 0x402380130d7e 0x20c40888cc88027 0x2b443d08795012e 0x37c3e186e4802b) (w 0x260c5fa87d1012e 0x400a801312fa 0x2ae423889c808f 0x1dbc0c487c31105)))) (q (q (q (w 0x25c7f480bc815f 0x2f625486c88177 0x20ec2cc85650abe 0x3060028aa9074e) (w 0x3543e181310d35 0x30405d83631756 0x400a8013015e 0x2bc4a94013808e)) (q (w 0x3b404287d8802b 0x25d44b9897d203a 0x11e2e387d1012e 0x4c418808d1991) (w 0x2b42046cad1012e 0x2be04b80130432 0x3e743e7888f006d 0xf340c480ed0262))) (q (q (w 0x150c2b286f9129a 0x17a428c826f0b32 0x25c00c80150f86 0x171c3f987a10ea6) (w 0x4c057884116da 0x1bda009c001011a 0xde20580c90136 0x2582009c6570025)) (q (w 0x1974009408d9eb2 0x1d2c6ca88608027 0x26e1b187b10f2a 0x2be07781c905dd) (w 0x19ba060c1fd0f11 0xabc21140d584ea 0x1f0c2e185991c4e 0x4b40a540df8aca))))) (q (q (q (q (w 0x66c0f884cd0642 0x1e54076801b17ae 0xa7410480970f42 0x31435988411632) (w 0x1a4425a8b4f0d56 0x2c642d1869508f6 0x6e04b829d1082 0x6c81c84ff0151)) (q (w 0xa740828fbb1fda 0x20c46648ad70b46 0x210458c80971faa 0x1f244bd40a98026) (w 0x25e44c1897d12e2 0x4460a4800081df 0xb640c1412d8152 0x2154170801512d2))) (q (q (w 0x4c609680a903da 0x11ec0f981cf10d1 0x1a543598a3b0b92 0x21146e580c5107e) (w 0x25e44c1897b171e 0x2d3c5b682e111e2 0x2c6414e8209096a 0x1f0c44a40c59082)) (q (w 0x2aa0a6c1e30312 0x614010801b0d16 0x3140a6803d0312 0x2a40008005012e) (w 0xf6009812d0262 0x6141fd801b135d 0x25c06280bb029a 0x4c4054812d0002)))) (q (q (q (w 0x6e009803d000a 0x72c322838d1b21 0x86c04e829d118e 0x6cc00d403d853a) (w 0x39c3068114813b 0x2aec0a58a79009e 0x17347dd85c70fe6 0x210458c809708ee)) (q (w 0x332400a8000809f 0x6243e1889c802b 0x1aa404740a99002 0xd6c466856f0e2a) (w 0x231c0918a051306 0xa740fc821b177a 0x23c44ba897d12f6 0x2743d0874b12a6))) (q (q (w 0x674079408f8026 0x12cc066849a8157 0x2ee2b78e5302d2 0x3842cc88c501f5) (w 0x220c069854300e2 0x256403d847716b6 0x258c4b28cc900d2 0x142e38c450fa2)) (q (w 0x27400986fb012e 0x39c0e1886880f7 0x185c12e835d06be 0x2ef44638045808a) (w 0x2af47ea80cb0436 0x2bc4208b190412 0x4c3d08795053a 0x13a062c275012e)))))) (q (q (q (q (q (w 0x210458c89b10236 0x114531404f812e 0x13c10d8bbd118e 0x2af413a80c500d2) (w 0x2bc4208b190412 0x4c3d08795053a 0xe4407f4045812e 0x1144f68bbd118e)) (q (w 0x23c055807b053a 0x1e8455e801b0b8a 0x167200dc013013a 0x1162e18e750a32) (w 0x335c53684170e05 0x3324022896905b2 0x9d456f86290882 0x25744b1896512d6))) (q (q (w 0x7b4431883705c2 0x2af404780ab0036 0x11604e80130f42 0x3f54062821b141d) (w 0x2af404780ab0036 0xa7404e80130f42 0x534008404f808a 0x7b43d582e11d92)) (q (w 0x114047801b0026 0x3fc4634011809e 0x1e8455e8011177a 0x96c04e8045053a) (w 0x1e543a5808f008a 0x4d2008c09d0f42 0x4c1708add1e82 0x40b7801b8022)))) (q (q (q (w 0x15f42f98224808b 0x3ecc7628b7d08e2 0x9dc80c404f8d7e 0x1394015897080f7) (w 0x25f44b98c8707ea 0xe5417189a48057 0x67c149802b0482 0x2d542a1835b1e72)) (q (w 0x386c31384151446 0x1ecc3d5874b169e 0x86c0f687a1096a 0x168408380451faa) (w 0x4c37d80010036 0x882015c0150022 0xfb42f0836506ce 0x163c2c58be116fe))) (q (q (w 0x23c6e58a28811f 0x25d447880150316 0x25cc4c1897b12fa 0x4c0158005012e) (w 0xd9c2f6409d92f2 0x162c27583ed06ca 0x15543f640c5812e 0x7dc0628a290b22)) (q (w 0x2b9c54f8bd9191a 0x23c400086d7002a 0x25cc4c1897b12fa 0x7b441b87ff012e) (w 0x2742e280130056 0x25d447881f8813b 0x4c4bd897d002a 0x27604e802b1306))))) (q (q (q (q (w 0x3166ae829b0f3d 0x22c183829317ad 0x26ec4e18bdb1392 0x1e843ca818d11fa) (w 0x436b80971faa 0x4c00880150056 0x7e44c1402b813a 0x23c44ba897d12f6)) (q (w 0x1ee03d8884813b 0x1c22066ce770275 0x2842cc83650a86 0x18a43b48e270a32) (w 0x25ec4c185c30f86 0x178a050c343012e 0xb241498599181a 0x1c24397808b0a86))) (q (q (w 0x5341b186290212 0xd0c05a80a10152 0x12d456480010dae 0x5400882e10032) (w 0x4c02280050056 0xfa4254807a808b 0x5400886f10002 0x2af44bd897d0056)) (q (w 0x27400980450f42 0x1ee0098045002a 0x289428a86270755 0xfa4083844108ea) (w 0x44000801b0d7e 0xac0f6883700f6 0x461a18013008a 0x9d405485710299)))) (q (q (q (w 0x4c008802b002a 0x6e000807b008a 0x2c5c45d88031365 0x2d7c3e188df031e) (w 0x6c4fc89ed0ae2 0x443d0874b0002 0x54015804500f6 0x565e380118026)) (q (w 0x6e10a826b14a1 0x168c06780e30bdd 0x2d3c5b687a10e96 0x2c6414e8209096a) (w 0x45a015c30d1082 0x25e45c7821b0396 0x2d3c5b688f112f6 0x2c6414e8209096a))) (q (q (w 0x90c1a040459082 0x21343ae821717fa 0x2e3c16486bd08ca 0x23c44bd83bf12f2) (w 0x8245b687a10e96 0x25a03dc8411632 0x22e664829d1162 0xd040ce802b1061)) (q (w 0xa74045807b071e 0x19943d0874b1992 0x436b86fb0022 0xae08880131faa) (w 0xb34169851f17bd 0x2b7409a861f095a 0x41c01586bf0d96 0x14000801305c2)))))))) (q (q (q (q (q (q (q (w 0x386a015c0110cb2 0x2e3c02288c70dfe 0x12d45a7897b077e 0x18840464045853a) (w 0x54009884116da 0xbdc36c407b812e 0xd8c0e581cd0096 0x24244f989e30136)) (q (w 0x11410480af007a 0x5404b807b053a 0x2af43ca874b1632 0x4c01587a11082) (w 0x86c1708906807b 0x4c7ea8953002a 0x1df40cf80c4808b 0x4242b88d811952))) (q (q (w 0x218c81c883106c6 0x86c3d0874b03da 0x3f540228cc9002a 0x2009c0130056) (w 0xf400880190562 0x4600886590026 0x3d1c65c864f0005 0xcac35f85bf0e62)) (q (w 0x2d4c51c817c8007 0x44c4cf900e8027 0x2f7a00ac8710772 0x2b444bd402b8de2) (w 0x25c27d83f3007b 0x116042807f12ea 0x1d481c808f0079 0xb5c275846d008a)))) (q (q (q (w 0x407460d8175155e 0x332404a897512e6 0x28e41378a8f0772 0xf604b883116a6) (w 0x3645fb8bfb155d 0xc0417d82a90bb6 0x28ec2d181c10b92 0x2b5c1958ad11faa)) (q (w 0x20c45a98a390772 0x443bb8001012e 0x3d40af8300808b 0x2eec03383008097) (w 0x1ddc19581d10ec6 0x7bc00440678022 0xbec14882ab1b02 0x1cbc3548df9079e))) (q (q (w 0xf3c033903906c6 0xcac0258cc91526 0x1ddc5688fd515ae 0xf40228a4f0022) (w 0x443bb8ad70656 0x4fc2a040098002 0xb5c7f6846d080a 0x5dc54980d902f6)) (q (w 0xee47d480110eee 0x25c41885c7188a 0x287c19181a0807b 0x443bb80f50062) (w 0x40e45db80ba808b 0x3fb455381c1027e 0x3f540bd821b1476 0x5dc549803d01b2))))) (q (q (q (q (w 0xcac6648fa9000a 0xee4008877715ae 0x25c41885c7188a 0x3c40d48f68807b) (w 0x3ea4022803d0552 0x443bb8ad70656 0x1b6a01ec0090002 0x3fb2022c97315ce)) (q (w 0x161409085270a82 0x11b43b1903906c6 0xa4455782d709ca 0xcac18082fb01b2) (w 0xfbc04b83b915ae 0x11475785df0382 0x2ab45478009007a 0x332441883b916a6))) (q (q (w 0x40088777012e 0x170425d820c8013 0x1f0c4de8519166a 0x1ddc0008009007b) (w 0xcac06640098022 0x1b243b485c30a32 0x443bb800114ca 0xd0c0d98008808b)) (q (w 0x19740044067808a 0x254203ac343008a 0x6c414880650266 0x3b9c17d82a901a2) (w 0x86c7b181c1176e 0x2405c80751faa 0xcac6648fa9008a 0x19c008877715ae)))) (q (q (q (w 0x41a18b53155a 0xcec2f984a080f7 0x5945268a05021a 0x3ce4090835b06c6) (w 0x386c415874b068e 0x40e42d0869d0d32 0x1ddc56b8fa90006 0x33247ea821b0022)) (q (w 0x20dc204407f8522 0x176c7f68f791042 0xf2415085d90092 0x19403f8f470192) (w 0xc0417d80f1034e 0x19c1958cc9000a 0x1d47ea86290172 0x3ea403d80032072))) (q (q (w 0x2b5c02283430012 0x12600080110eee 0x150c37a86a917dd 0x20b429f85f30a36) (w 0xfbc0f48a93027e 0x3de430985a11fda 0x1de45a78ac91da2 0x18a402481c11ec6)) (q (w 0x2e403a8fd50436 0x40e4033832b1992 0x247d4807b0006 0x1ddc56b80450686) (w 0x11401e80010022 0xe00887770002 0x18242e44009978e 0x32c2d18e1b04d2)))))) (q (q (q (q (q (w 0xf666480031faa 0x110401e86570005 0x1f4441883b90c36 0x28e425a8b4f0b8e) (w 0x25c3d08abd16a6 0x28a004c0090112 0x6542a1867716ee 0x15cc00488070f86)) (q (w 0x196404b80010006 0x15cc00140098006 0x20b40188092807b 0x9a47f686ed014e) (w 0x195c7ea80cb07ea 0x2f1c0448eaf07de 0x1e845a98abd151e 0xe8c66480971062))) (q (q (w 0xcac01b845f00de 0x1ddc00c82b115ae 0xf400180090022 0x600186590002) (w 0x403a001c1ff11fd 0x2ada004c5c7188a 0x28ea008c54102e6 0xc64f589f31c96)) (q (w 0x3ea201bc3370001 0x27fa01ec0011abe 0x2fe2022c9e9154e 0x27c44f988651662) (w 0x1260f688551292 0x2032c2a70001 0x8ac000406786f2 0x1d6118800080df)))) (q (q (q (w 0x203dc9030001 0x504000407f8286 0x22e1a78000810b 0x2046c34b0001) (w 0x4e4000408f827a 0x26e1a880008127 0x204ec3550001 0xd4c00040a186ae)) (q (w 0x29e1c080008147 0x2057c3590001 0x7c00040b5856a 0x2e60b18000803f) (w 0x2062c2b30001 0xdf400040c98692 0x3361a680008197 0x2067c0371535))) (q (q (w 0x289c00040d19622 0x386552800081a7 0x2071c9290001 0x2bfc00040e79ae6) (w 0x3fe0bc800081f7 0x2084ce150001 0x1584000410d9abe 0x44e2ba80008223)) (q (w 0x208acb370001 0xc74000411794ae 0x48e74b80008237 0x4da096c03706e9) (w 0x19040004131806e 0x4d639180008267 0x209bcbc10001 0x79c0004139973a))))) (q (q (q (q (w 0x4f625e80008277 0x209fc1b70001 0x2ecc00041419cfa 0x52e39580008287) (w 0x20abc1c50001 0x68c000416383a6 0x5a60ea800082cb 0x20a2c1450001)) (q (w 0x165400041738d26 0xfe01f800082ef 0x20bcc3450001 0xdc39e418397c6) (w 0x63e2ea80008317 0x2028c0510001 0x2bdc00041958f4a 0x30e0618000832f))) (q (q (w 0x20cdc1d90001 0x76c00041a18f4e 0x69e0ef80008347 0x20d8c1eb0001) (w 0x234400041b7870e 0x71680980008377 0x20adc15b0001 0x10400041b98372)) (q (w 0x3f607e80008083 0x20e6c66b0001 0x2a2400041cf8bea 0xde01b804e8003) (w 0x2a9c1f781cd2071 0x3f547d488311742 0x13e56882110686 0x40e404285a30341)))) (q (q (q (w 0xd0c7ea8fa91062 0x218c413804f007a 0xf656881ed16a6 0x1afc56e80c91be1) (w 0x2c6c076805e809f 0x6441880850772 0x1ddc04b803d0172 0xc442f1405f95a2)) (q (w 0x2bc07682910016 0x17c8148019010a 0x2e3bb8097007a 0x6942fe8161041d) (w 0x184c1f780e10d46 0xe43148b53104e 0xd0c042870b02ce 0x40e400c8ad714ca))) (q (q (w 0x7c05c867d009e 0x13e07d8fd50422 0x40c09c840b0239 0xe40c0854300f6) (w 0x32c24c83ed065e 0x27405780e306b6 0xd0c042810d2072 0x13c00c8ad714ca)) (q (w 0x147ea800b01f6 0x2e5688107007a 0xe619481d702ed 0x92c0af818f03c9) (w 0xf4c0d1403d835e 0x5cc051903906b6 0x40a47d4808502ca 0x13c0be80b4809f))))))) (q (q (q (q (q (q (w 0x28e47ea81652052 0x2c418809716a6 0x12c0d8404f95a2 0xe4195814b01a2) (w 0x2c56b8fa9009e 0xc41a400b978e 0x26c15e8df08007 0x139426f404b81ce)) (q (w 0x17e12a89b2809f 0x11a03dc47715a2 0x6344188fed11e2 0x2322023c00b0eee) (w 0x229447a83d5088a 0x3a9c1dc890f155e 0x25c0768ad11382 0x26fc4dd88fd1352))) (q (q (w 0x2c02389431386 0x5f48144047978e 0x59404b8fd51062 0x11c5e38b531472) (w 0x69c68440d195a2 0xc0d8813d01fa 0x45452c8193002e 0x41c06880b50186)) (q (w 0xe023800b15a2 0x5e00f815b0361 0xee423b83f511e9 0x25c7ea88311fda) (w 0x102068c00b15a2 0x3ea406181870276 0x34405a800515ae 0x2c02380030072)))) (q (q (q (w 0x2e68486a08007 0x25ea020c0c916ad 0x2a9c4d8404795ca 0x3264d989af1372) (w 0xbba005c00b0135 0x2f42ce40d18e8e 0x139405ec00501ae 0x2c6c236848d128e)) (q (w 0x1400180ff1656 0x2b442e38c45012e 0x32418f839c81af 0x13940748bc70092) (w 0xc02380ed0076 0x209c4208777012e 0x38606b8ad116a6 0x12c053800f032d))) (q (q (w 0x2b44001819b178e 0x26ba007c0e10422 0x1241a18013073a 0x2b440078013812e) (w 0x3e5e388e701ae 0x4a024c0850041 0x4644a384e501d2 0x4845e3804900f6)) (q (w 0x2d4c6228a39001e 0x25c00280030b8e 0xf643b4400f95a2 0x10a009c1b9014e) (w 0x25c423860109ca 0x2dc0ae85988087 0x25c076804310f6 0xc021c0190eee))))) (q (q (q (q (w 0x11841b9400f801e 0x12c41b7404b950a 0x141454283730096 0x204c1ef8a488097) (w 0x12c3c18c55074a 0xe744f1404b8a0a 0x2e5206bc0c902f6 0x38625484630d82)) (q (w 0x16642af8ad10179 0xfb205ec1951546 0x5340548b7f0722 0x209c0a4834301de) (w 0x150c2ce844116a6 0x2b445e380e38b32 0x39e001800f017a 0x139428c87910011))) (q (q (w 0xc00780e7017a 0x62004c005012e 0x1c840a640e7832a 0x253433f86e51f46) (w 0x245454c86a90686 0x166422080e10a86 0x1401580970b3a 0x5bc07385c70fa2)) (q (w 0x2408f800315a2 0x26001800f178e 0x2462007c02f1301 0x1ff44298fb90f92) (w 0xbc45cb402b9fba 0x38608880ae805f 0x8207fc1870a41 0x4560018103832a)))) (q (q (q (w 0x10603280410169 0x47e0cb80711f19 0x30c5a98827008e 0x433e81d70216) (w 0xc02080a30246 0x4545688009020e 0x605c801f0422 0x1124525808709e9)) (q (w 0x3ac3c2852f0232 0x35c23b817502e2 0x171c3f98c45012e 0x3245a9882709ee) (w 0x1064208b191336 0x1e12023c88b1111 0x10203cc079089a 0x1d240648097086e))) (q (q (w 0x1062e387f3188a 0x84400080050186 0x59456881070006 0xa000c1150012) (w 0x17fc051c0a7023e 0x2740578291000a 0x50c4208b19022a 0x32656880090002)) (q (w 0x44c2a88031134d 0xd6c0a181c103ae 0xbcc0884031813a 0xf3c0e2411382ce) (w 0x44c01881e514d2 0x2bc1488079008e 0x2c64064800500be 0x239c5a988411472)))))) (q (q (q (q (q (w 0x2b4408a80010286 0x25a000c00902ca 0x3640ab8c4501ae 0xc940da82fd0b8e) (w 0x5c33e8111039e 0xe45688211003e 0x208c4fa40178012 0x792018c50506f6)) (q (w 0x2adc595805b005e 0x444028824b0062 0x27405780c5007e 0x382017c1430072) (w 0x1e1c44f403180a2 0x62428a851910ee 0xc071818502fe 0x209c077803f95a2))) (q (q (w 0x50c017803116a6 0xc0008039002e 0x65e38ad10012 0xe8c1d480ff101d) (w 0x30740d886550326 0x7c568800900fe 0xc00080cd0116 0x64c7458f6e803f)) (q (w 0xc60098e60805f 0x2e4018816d0605 0x456880090116 0x27c200fc01f0006) (w 0x13c4354031808a 0x6c418282f5018e 0x240c9810b005e 0x104000808b0172)))) (q (q (q (w 0x84400181150062 0x7c568800902ca 0x4d45e18136805f 0x41c004801f005e) (w 0x2f1c00080b915a2 0x1940468b56803f 0x2b440348002805f 0x1405182da8063)) (q (w 0x484017809b0062 0x144568801f0002 0x62017c0030012 0x2400f802f01fa) (w 0x60401a8768805f 0x19c065802b035a 0x24c568800902b2 0x1e3c04d8001011e))) (q (q (w 0x7c08a80ef02fe 0x2b445a98827005e 0x46441c8a4a8057 0x12402f807b14f2) (w 0xac1488005012e 0x21043f98a391632 0x48400185c716a6 0xae0178ad10002)) (q (w 0xac05a8a590015 0x2b440838009005e 0x5c005cbc7003e 0x7e01f82da802f) (w 0x2b440018005017a 0xae00580010242 0x37aa017c03d022d 0xbc0a280c30a0a))))) (q (q (q (q (w 0x296407e8bc30716 0xac08b80fb15ba 0xc0008ad1020e 0x5e00b80090016) (w 0xc00580bd0169 0x7a015c0170012 0x444028802b0096 0x4845688017016a)) (q (w 0x2c01c80030002 0x249a000cbc70012 0x8bc5ff8ac708ee 0xe2e38c45115a) (w 0x2252000c1b30001 0x23644a1400987f6 0x5e03689828017 0x7e1b6894b1d61))) (q (q (w 0x2d4c556830901b5 0xae1088001120e 0x26040e58dcb15f5 0x7c5a98a3912f2) (w 0x1db2017c8410e8a 0x282018c2750112 0x178c1ad80358522 0xc44f483110b5a)) (q (w 0x9d43bb809701da 0x25c3bb801f005e 0xac4208745000a 0x1e7c7f9401f8002) (w 0x2ab43be89a5003a 0x2ba00ec1cb16a6 0xa5400e802b8422 0x3ac41778291053e)))) (q (q (q (w 0x25e447889750396 0x7607688410e8a 0x24d46d087c311b5 0xaa017c0010396) (w 0xbc177825d0522 0x740c6817f0312 0x2ab43bb809701da 0x4420874516a6)) (q (w 0x5347ea401d8686 0x7600e801e8057 0x2b5c00fc0a70175 0xbe00281491f52) (w 0xa0a018c2110069 0xe4c0fa823912ea 0x254044876d0efa 0x67c17686650ae6))) (q (q (w 0x21043a282ef052a 0x40e5809701da 0x61407c40358eee 0xe64bc8cfb02fe) (w 0x2e645a94035806a 0x7601a801c807b 0x2dc4bc80711da5 0xcc26940359062)) (q (w 0x67407988f0807f 0x5ac0de809c8083 0xd6c2a1815500ae 0x25f4093837719ae) (w 0x260c090898112f6 0xca40ee8176808b 0x70404481e0808f 0x12600081770f86))))))))) (q (q (q (q (q (q (q (w 0x16dc2dc80d513a5 0x13e27288468097 0x52401780851f51 0x2adc0568130805f) (w 0x1b6c1f7804d0776 0x25cc0a7844b1b7a 0x23c404b80051f52 0x2722026c1210a46)) (q (w 0x48401840518152 0x22430a8201007a 0x5247d48fed019e 0x171c3a480ed0df6) (w 0x1f0c4a64031812e 0x21400f4057a06a 0x16f40ca89bc803f 0x25f4026861480b7))) (q (q (w 0x171c3e887490112 0x17e3198484809b 0x16ac16b84450909 0x13a423b8437025e) (w 0x25f402e89710c2a 0x3b404488f11302 0x171c3f98c450e92 0x1764208b191336)) (q (w 0x13a424284450b55 0x10dc04482d71262 0x27fc48b8477163a 0x31143a489b913f2) (w 0x2b5a032c5c70fe6 0x1402d8fa9003e 0x16e0dd85ac803f 0x70c01e823b0259)))) (q (q (q (w 0x3ac413a8511052a 0x1d444e180890016 0x6343bb86fb01d2 0x2ac3ca87b102fe) (w 0x20dc02587a1157a 0x17a033c09703da 0x13a430a8437025e 0xc1a18fed0d56)) (q (w 0x31143a480051db6 0x2af405585c70fe6 0x139403380650f42 0x20dc02588410076) (w 0x25c3bb80ed03da 0x9d4188805a8007 0x25c00089b3136e 0x10ea02dc7a10f2a))) (q (q (w 0xeec27a8529067e 0x11dc21b82d707a2 0x22430a812100b6 0x1fcc62287d10e92) (w 0x1e8455e80ab0b8e 0x40f688370096 0x3b4420803b09ca 0x19c0328003012e)) (q (w 0x206c4de400389ca 0x1344c1812701be 0x7b441b802f12f6 0x25c3bb80ed0002) (w 0x11430a405b8cba 0x1d243bb80ed003e 0x7b443188370b8e 0x197402d8001012e))))) (q (q (q (q (w 0x25cc2c78de2808b 0x25ec4b889cf0292 0x25c00280170112 0x26e409288e480b7) (w 0x23741fd88d280bf 0x54c5b089b080cb 0x17c032812502a2 0x171c3a485970c2a)) (q (w 0x17e04b81ed10c6 0x1f443bb80ed00b5 0x25c32e85c7188a 0x11402e80450002) (w 0x404b8777000a 0x7e017801e808b 0xf410881690305 0x40c7d48089010a))) (q (q (w 0x1974022834304ea 0xfec7f6402f8002 0x14456f84410b86 0xac13a803100be) (w 0x7b441b80ed0686 0xc60c68001012e 0xbc01880030075 0x210441b80450096)) (q (w 0x3b4000865d03da 0x19642e280970eee 0x2140108fa88007 0x1ddc076831a8043) (w 0x740908001012e 0x80c29f40038006 0x36f436d83ef0992 0x3ea44b9808515ce)))) (q (q (q (w 0x1f444be8089009a 0x408180970b8e 0xd6c0138eda803b 0x8440a5809d008e) (w 0x40e40448275007a 0x40c0c68fa91386 0xc00f801d0042 0x139c7e2401d8002)) (q (w 0x25c57380bf11d6 0x331c4c1401f92fa 0x26f436488cd00e2 0x52432e8016804f) (w 0x3ac58e4017812e 0x18cc405867b0cb6 0xfec35588c30b4a 0xedc45481b91306))) (q (q (w 0x25cc01380171302 0x11dc21b8931003e 0x1714044897d12e2 0x1fcc62287d10e92) (w 0x1e8455e80410b8e 0x44208b191336 0x5e002801d012e 0x51a00fc32b02ed)) (q (w 0x187461083f10956 0x26c09082910a5e 0x1fcc37d80a7013a 0x92017c4770b8e) (w 0x18c017903907f6 0x8440e0801f1db6 0x22413a803d04c2 0x3ea456b8fed1386)))))) (q (q (q (q (q (w 0x2c644cd87a1157a 0x63400280971082 0xfec015402582fe 0x15c0a4865d00a2) (w 0x5c012818d012e 0xae0008003003a 0x3e344de80710f1d 0x1974009402f82fe)) (q (w 0x26d41fd88b88027 0x2532018c097000a 0x1aac01886010012 0x180444e4009812e) (w 0x197402a80091582 0x62404b81ed10aa 0xac0178013030a 0x400e8017004a))) (q (q (w 0x42004c6590006 0x21404488a507de 0x25c00288311f52 0x400480030206) (w 0x7c0d4811c8023 0x40a406c84e50656 0x3fb4043817b0c8e 0x171c622883115ae)) (q (w 0x25c4208b191336 0x29842cd4013800a 0x186c27284410c8e 0x5e04b803501d2) (w 0x14642cc84bb1bd5 0x11dc013802f166a 0x7604b89bd206a 0x1f0c024832b0ed1)))) (q (q (q (w 0x184457401f8686 0x5406e80eb116e 0x1fcc62287d1117e 0x210458c899b0b8e) (w 0x280a00ac005012e 0x180405b8fff010e 0x210458c899b0686 0x7400f8015000a)) (q (w 0x1fcc3e88089002e 0x2af402080130b8e 0x400880970f42 0x4a00ac0030012) (w 0x2af42208f970102 0x4405287a10db6 0x5401c83b90112 0x25c00080030012))) (q (q (w 0x261dc803e8007 0xf2008c2df0079 0x14d407b401384ea 0xc00c8769032e) (w 0x25e4094800e802b 0x13c268400f9152 0xee41768793188a 0x22fc0078ed30396)) (q (w 0x1da43c887c309fa 0x1404b80190eee 0xc000865d15ae 0x372c06e81c6801f) (w 0x25c002865d1152 0x1da400180190f86 0x4c45d401795ae 0x8440008089030a))))) (q (q (q (q (w 0x6400b800301fa 0x3e001800f0cae 0x87c622846d076d 0xc45484f30b8e) (w 0x12140df83c48027 0x4bc21f80179016 0x11fc1fa873f1bc6 0x16475888af0392)) (q (w 0x31143ca8b4f0162 0x19e437485e30fa2 0x22e42e387a1096a 0x4c0c288b31182) (w 0x13f400a88bf0d9a 0x1da43c887c30112 0x1404b80190eee 0x2b5c000800f0006))) (q (q (w 0x5e442e813e8027 0x5600180b50002 0x22a44b780dd0635 0x1400a81210002) (w 0x22ba00ec00f0026 0x61401088b91432 0x540908001012e 0x740078013000a)) (q (w 0x1e545b68032801f 0x1b04059401385ae 0x5600186f30dee 0x1a004c0090001) (w 0x381a003c00f0006 0x11b41f78ae71b96 0x15bc08481cd0cae 0x25c4b984ed000a)))) (q (q (q (w 0xc00c80072052 0x7e3c586e6803b 0x20640c587531979 0x20342d385cb01a2) (w 0x8618583131dda 0x19343a784a51b51 0x113c3bd8859156a 0x9b43c0826108a6)) (q (w 0x177400f80030042 0x3b427680010396 0x172c5788da88043 0x20343cf85a708f2) (w 0xc4c0018eed0356 0x40e5801f0616 0x116c528401f81da 0x3804339823d0832))) (q (q (w 0x1f400f826d107a 0x3b42ee80210106 0x1c5a00fc00109da 0x3fb2010c63d0046) (w 0x1974418801d003e 0x1814478897512e6 0x1c81486fb012e 0x6405380210bee)) (q (w 0x285440e401d8006 0x634188865d1062 0x40a404b8777003a 0x29c01085f7000e) (w 0x1e00080030032 0x25c573808901c9 0x764b9897511e2 0x110c22383bb013d))))))) (q (q (q (q (q (q (w 0x10cc4488a2900e6 0x13b44ba88f101da 0x2db401f401f812e 0x4c3e64021956a) (w 0x2246e5901d0fa6 0x25cc04b80050002 0x197404b80ed1062 0x2fa46e340138eee)) (q (w 0x8e00780030052 0x4cc01184e515dd 0xc00c80130bee 0x1ddc04b80ed14ca) (w 0x342fb40138cba 0x25d447880072072 0x40a432b877712e6 0x1e32e88310026))) (q (q (w 0x9843bd87450041 0x404b80890772 0x1ddc04b80ed04ea 0x20c4003818d1b42) (w 0x2e42006c0010cba 0x3c001802917d2 0x342fb813302ba 0x3b453280030032)) (q (w 0x1c0c68777012e 0x10b2006c65d1062 0x19746d0800d0ea2 0x1ddc0008007031a) (w 0x3d40d24007812e 0x302006c00f01e2 0x3406982fd0202 0x2d407e807500de)))) (q (q (q (w 0x2382009c00f0006 0x22416f89250882 0x432e87c30b86 0x4c00386d3012e) (w 0x860018019001e 0x72c2ee81fb0331 0x25f44bc8981005a 0x3c08280030002)) (q (w 0x16b409081ba8047 0x22413a87450dd2 0x27a44f283111082 0x4011809701da) (w 0x3c36980210cba 0x4c3bb80070b12 0x18140018019029e 0x1db43a28090804b))) (q (q (w 0x72c04b80891082 0x19740008023004a 0x162400786d30042 0x53c0098777000e) (w 0x1e30280030032 0x4e053856f16f9 0x14d401b810717bd 0x3c0018013014e)) (q (w 0x7dc7e14013800a 0x2a7c6de86db191a 0x25c0448ae7182a 0x7b441b87ff12e6) (w 0x3f5432c85f70c52 0x2d4c54790390dae 0x1ddc00180190026 0x20c2010c0070002))))) (q (q (q (q (w 0x3b401080098012 0x21045b68ab50e8a 0x178a010c0970eee 0x17b409883070162) (w 0x85410e81c90386 0x22430a803d04c2 0x2ab40c688fd01da 0x25c2e3874916a6)) (q (w 0x1ac13a8adf07ae 0x53c2e286590bee 0x40e40f688370dae 0x64010818d0026) (w 0x1ddc0038fd50006 0x3b400485230002 0x21045b68ab50e8a 0x1212004c0970eee))) (q (q (w 0x10dc2228ead043a 0x3f5475382a508fe 0x2b8481c88fd1376 0x2a3c4208ab5096a) (w 0x25c2e3874916a6 0x17dc56f85f71fda 0x40e40f688370cb2 0x840c680131faa)) (q (w 0x1c00080030032 0x62a009c0090eee 0xb0c1868b89015a 0x238c00d8eb10522) (w 0x4c08388311b42 0x2d4c3a28aad0012 0x6344dd88fd1082 0x3f5400280ed0042)))) (q (q (q (w 0x25c3bb80070002 0x6f408640098006 0x4053856f149a 0x640428a65000e) (w 0x1ad42f540138006 0x854776881f0da2 0x16843d984d9078a 0x42e2821f10e6)) (q (w 0x6e0f688550006 0x20c435381cb1595 0x246c1e6801b020e 0x150c2b4833b07de) (w 0x36a423681090a82 0x23c44ba897309da 0x3b400490291faa 0x2ad43a284b5169e))) (q (q (w 0x1ddc00380011082 0xc00c8085012e 0xf1200dc0132072 0x14443818c4f1bba) (w 0x17dc5ed827515be 0x12d45a78fd50006 0x40f688370f56 0x40a41889039000e)) (q (w 0x23f44dd87770012 0x70c0e58da10cb2 0x6c0c683111d62 0x1d1400490290026) (w 0x25c3bb80011082 0x3fb400e85f68027 0x19643bb80010026 0x7611b81628037)))))) (q (q (q (q (q (w 0xbbc18582910316 0x20c40e590371d62 0x13b46d484790036 0x40a4478897512e6) (w 0x2ad43a280ed0012 0x1ddc00380011082 0x29c0098fed012e 0x4b200dc0030032)) (q (w 0x428882c5003a 0x23f44dd81ed0f56 0x19642fb401d8522 0x3ac40e18da1003a) (w 0x6c0c683110016 0x640a786fb014e 0x1d1400490290006 0x1ddc00380011082))) (q (q (w 0x7c7f6400b812e 0x25cc00590390026 0x6e3bb80092052 0x3ab4097873f002d) (w 0x286423f84371bc6 0x25c00180891d4e 0x12d45a78ae11faa 0x2d4c5478841156a)) (q (w 0x1c00085c70e92 0x72c47e89bb1fda 0x6341888eb10392 0x4c00590390036) (w 0x1ddc00088410e8a 0x260049029012e 0x46c08780530019 0xf40e0826901a6)))) (q (q (q (w 0x3c001800104c6 0x2e5a98aad0422 0x299400480fd0112 0x2600180010032) (w 0x8443a28d0f0141 0x210409080cb060a 0x1ba438e8015007a 0x2246578baf05be)) (q (w 0x146444087c301ce 0x3c00c86d3000a 0x1ddc07680010012 0x36ca002c003012e) (w 0x2a3c27283610882 0x11b41f78b5300e6 0x25c2b281b70282 0x400480030032))) (q (q (w 0x4e300800e801b 0x167c0e487eb0321 0x26422a8451043a 0x22144cb80770882) (w 0x25c44be801310f6 0x20dc4ba897b1306 0x2d4c556804103da 0x6e40768005001a)) (q (w 0x1b4c3bb8097000e 0x2400780030032 0x72431140138002 0x984598830d060e) (w 0x94c13a851104be 0x2d4c55687ab0256 0x7b441b80130096 0x1c00086d30dd2))))) (q (q (q (w 0x25c3bb80ed000a 0xc004800f0032 0x26cc1888510800f 0x4840dd8007136e) (w 0x1d140f687ab0dd2 0x3b4002800d1082 0x643698777012e 0x4004800f0006)) (q (w 0x1600080890026 0x22405b82df0ed9 0x1b4c3bb80010f86 0x2400780030032) (w 0xc0028043000a 0x2c00840058012 0x3f41088001000a 0x404480190da6))) (w 0x240028003001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2563651 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1000 82),Z1887,Z2697⟩,⟨⟨(R u39 Z316 39),Z3901,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1203,Z2088,Z2898⟩,⟨⟨(R Z560 u79 79),Z4002,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1392 u95 95) u123 123),Z2253,Z3197⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4077 u96 96),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,Z1536,Z2377,Z3543⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3801,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,(R u98 Z1937 98),(R u119 Z2738 119)⟩,⟨⟨Z398,Z3921,Z398,Z398⟩,Z1254,(R u34 Z2119 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1420,Z2273,(R u63 Z3266 63)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4119,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),Z2488,Z3596⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3831,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),Z2011,Z2783⟩,⟨⟨(R u65 Z446 65),Z3939,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2166,Z2994⟩,⟨⟨Z654,Z4040,Z654,Z654⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3327⟩,⟨⟨Z917,Z4136,Z917,Z917⟩,Z1780,(R u98 (R u82 Z2586 82) 98),Z3651⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),Z2054,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,Z1341,(R (R Z2221 u111 111) u123 123),(R Z3092 u59 59)⟩,⟨⟨Z716,Z4059,Z716,Z716⟩,Z1503,Z2357,Z3495⟩,⟨⟨Z960,Z4152,Z960,Z960⟩,(R u98 Z1829 98),Z2654,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R (R Z1900 u97 97) u103 103),Z2707⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3907,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1218,Z2094,Z2921⟩,⟨⟨Z593,Z4007,Z593,Z593⟩,Z1397,Z2257,(R Z3201 u61 61)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4085,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,(R Z1548 u96 96),Z2435,Z3559⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3808,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,(R u98 Z1944 98),Z2755⟩,⟨⟨(R Z404 u80 80),(R Z3925 u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1264,(R u34 Z2131 34),Z2965⟩,⟨⟨(R u15 Z630 15),Z4026,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1429,(R (R Z2297 u47 47) u61 61),(R u63 Z3270 63)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4124,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1739 98),Z2513,Z3613⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3839,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R u39 Z2017 39),Z2793⟩,⟨⟨(R u65 Z452 65),Z3944,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2179,Z3001⟩,⟨⟨(R Z667 u79 79),Z4045,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1478,Z2332,Z3337⟩,⟨⟨Z934,Z4140,Z934,Z934⟩,(R (R Z1794 u97 97) u103 103),(R (R Z2615 u55 55) u59 59),Z3680⟩⟩,⟨⟨⟨Z282,Z3880,Z282,Z282⟩,Z1182,(R Z2058 u103 103),Z2872⟩,⟨⟨(R u15 Z529 15),Z3982,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1363 u31 31) u59 59),Z2226,Z3111⟩,⟨⟨(R Z720 u80 80),Z4063,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1510,Z2362,Z3501⟩,⟨⟨Z966,Z4156,Z966,Z966⟩,(R u98 Z1839 98),Z2665,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3786,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3911,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1235,Z2103,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z600,Z4012,Z600,Z600⟩,Z1401,Z2262,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u16 Z791 16),Z4095,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u16 Z1620 16),(R Z2456 u47 47),Z3577⟩⟩,⟨⟨⟨Z172,Z3816,Z172,Z172⟩,Z1069,Z1955,Z2762⟩,⟨⟨(R u1 Z423 1),Z3931,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,(R u98 Z2151 98),Z2971⟩,⟨⟨(R u15 Z634 15),Z4030,(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1441 u96 96),Z2307,(R u63 Z3274 63)⟩,⟨⟨(R u82 Z903 82),Z4128,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1746,(R Z2539 u97 97),Z3619⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3849,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),Z2027,Z2800⟩,⟨⟨Z497,Z3950,Z497,Z497⟩,(R u82 Z1322 82),(R (R Z2195 u47 47) u59 59),Z3015⟩,⟨⟨(R u16 Z674 16),Z4049,(R u16 Z674 16),(R u16 Z674 16)⟩,(R (R Z1495 u95 95) u125 125),Z2339,Z3465⟩,⟨⟨Z938,Z4144,Z938,Z938⟩,(R u34 Z1801 34),Z2623,Z3686⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3884,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1189,Z2067,(R Z2883 u55 55)⟩,⟨⟨Z541,(R Z3987 u96 96),Z541,Z541⟩,Z1369,Z2231,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u16 (R u15 Z725 15) 16),(R Z4069 u96 96),(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,Z1519,Z2367,Z3521⟩,⟨⟨(R u18 Z972 18),Z4160,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u39 Z1854 39),Z2678,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3792,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1037,(R u34 Z1917 34),(R u119 Z2729 119)⟩,⟨⟨(R u16 Z362 16),Z3915,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1245,(R Z2112 u97 97),Z2947⟩,⟨⟨(R Z613 u80 80),Z4016,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1412,Z2268,(R Z3228 u125 125)⟩,⟨⟨(R u16 Z803 16),Z4115,(R u16 Z803 16),(R u16 Z803 16)⟩,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3589⟩⟩,⟨⟨⟨Z184,Z3827,Z184,Z184⟩,(R u18 Z1077 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2778⟩,⟨⟨(R u65 Z437 65),Z3935,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,(R u98 Z2158 98),Z2989⟩,⟨⟨Z650,Z4034,Z650,Z650⟩,Z1452,(R (R Z2323 u111 111) u125 125),Z3321⟩,⟨⟨(R u82 Z910 82),Z4132,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u39 Z1763 39),(R u34 (R u18 Z2560 18) 34),Z3635⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,Z2037,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,(R u82 Z1329 82),Z2211,Z3085⟩,⟨⟨Z703,Z4055,Z703,Z703⟩,(R (R Z1499 u95 95) u125 125),Z2351,Z3488⟩,⟨⟨Z949,Z4148,Z949,Z949⟩,(R u34 Z1813 34),(R Z2644 u123 123),Z3697⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z3896,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1197,Z2077,(R u119 Z2889 119)⟩,⟨⟨Z548,Z3997,Z548,Z548⟩,(R Z1388 u95 95),Z2240,(R Z3123 u128 128)⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z4073 u96 96),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,Z1532,Z2371,Z3538⟩,⟨⟨(R u18 Z985 18),Z4164,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u39 Z1868 39),Z2690,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3763,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),Z1888,Z2699⟩,⟨⟨(R u15 Z317 15),Z3902,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1208,Z2089,(R Z2911 u128 128)⟩,⟨⟨(R Z564 u79 79),Z4004,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1393 u95 95) u123 123),Z2254,(R Z3198 u61 61)⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z4078 u96 96),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,Z1545,Z2378,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3803,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1046,(R u98 Z1938 98),(R u119 Z2739 119)⟩,⟨⟨(R Z400 u80 80),Z3922,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1259,(R u34 Z2122 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u15 Z621 15),Z4023,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1423,Z2276,(R u63 Z3267 63)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4120,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1735 98),Z2499,Z3602⟩⟩,⟨⟨⟨Z194,Z3832,Z194,Z194⟩,(R u18 Z1094 18),(R u39 Z2013 39),Z2787⟩,⟨⟨(R u65 Z447 65),Z3941,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2170,Z2995⟩,⟨⟨Z663,Z4041,Z663,Z663⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3328⟩,⟨⟨Z922,Z4137,Z922,Z922⟩,Z1781,(R u98 (R u82 Z2587 82) 98),Z3665⟩⟩,⟨⟨⟨Z244,Z3873,Z244,Z244⟩,(R (R Z1155 u31 31) u55 55),Z2055,(R u119 (R Z2855 u103 103) 119)⟩,⟨⟨(R u15 Z524 15),Z3959,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1343,(R (R Z2222 u111 111) u123 123),(R Z3093 u59 59)⟩,⟨⟨Z717,Z4060,Z717,Z717⟩,Z1504,Z2358,Z3496⟩,⟨⟨Z961,Z4153,Z961,Z961⟩,(R u98 Z1836 98),Z2655,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R (R Z1901 u97 97) u103 103),Z2710⟩,⟨⟨Z329,Z3908,Z329,Z329⟩,Z1224,Z2096,Z2922⟩,⟨⟨Z594,Z4008,Z594,Z594⟩,Z1398,Z2258,Z3220⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4088,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,(R Z1552 u96 96),(R u16 Z2448 16),Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3809,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,(R u98 Z1948 98),Z2756⟩,⟨⟨(R Z405 u80 80),Z3926,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1265,(R u34 Z2134 34),Z2966⟩,⟨⟨(R u15 Z631 15),Z4027,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1430,(R (R Z2299 u47 47) u61 61),(R u63 Z3271 63)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4125,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1740 98),Z2525,Z3614⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3841,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u39 Z2019 39),Z2794⟩,⟨⟨Z455,Z3945,Z455,Z455⟩,(R u18 Z1306 18),Z2185,Z3003⟩,⟨⟨(R Z668 u79 79),Z4046,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1479,Z2333,Z3339⟩,⟨⟨Z935,Z4141,Z935,Z935⟩,(R (R Z1795 u97 97) u103 103),(R (R Z2616 u55 55) u59 59),Z3682⟩⟩,⟨⟨⟨Z283,Z3881,Z283,Z283⟩,Z1184,(R Z2060 u103 103),Z2878⟩,⟨⟨(R u15 Z530 15),Z3984,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1364 u31 31) u59 59),Z2228,Z3112⟩,⟨⟨(R Z721 u80 80),Z4064,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1513,Z2363,Z3505⟩,⟨⟨Z967,Z4157,Z967,Z967⟩,(R u98 Z1840 98),Z2670,Z3733⟩⟩⟩,⟨⟨⟨⟨Z88,Z3787,Z88,Z88⟩,Z1025,(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3912,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1236,Z2106,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z606,Z4013,Z606,Z606⟩,Z1403,Z2265,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u16 Z793 16),Z4099,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u16 Z1623 16),Z2472,Z3578⟩⟩,⟨⟨⟨Z174,Z3817,Z174,Z174⟩,Z1070,(R u39 Z1959 39),Z2767⟩,⟨⟨(R u1 Z424 1),Z3932,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,(R u98 Z2152 98),Z2972⟩,⟨⟨Z637,Z4031,Z637,Z637⟩,(R Z1442 u96 96),Z2309,Z3317⟩,⟨⟨(R u82 Z906 82),Z4129,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u39 Z1751 39),Z2541,Z3620⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2028,Z2801⟩,⟨⟨Z498,Z3951,Z498,Z498⟩,(R u82 Z1323 82),(R (R Z2196 u47 47) u59 59),Z3016⟩,⟨⟨(R u16 Z675 16),(R Z4050 u96 96),(R u16 Z675 16),(R u16 Z675 16)⟩,(R (R Z1496 u95 95) u125 125),Z2341,Z3467⟩,⟨⟨Z940,Z4145,Z940,Z940⟩,(R u34 Z1802 34),(R u119 Z2626 119),Z3688⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3885,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1190,Z2070,(R Z2884 u55 55)⟩,⟨⟨Z542,(R Z3988 u96 96),Z542,Z542⟩,Z1370,Z2233,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u16 (R u15 Z726 15) 16),(R Z4070 u96 96),(R u16 (R u15 Z726 15) 16),(R u16 (R u15 Z726 15) 16)⟩,Z1521,Z2368,Z3524⟩,⟨⟨(R u18 Z974 18),Z4161,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u39 Z1855 39),Z2681,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u34 Z1922 34),(R u119 Z2730 119)⟩,⟨⟨(R u16 Z373 16),Z3916,(R u16 Z373 16),(R u16 Z373 16)⟩,Z1247,(R Z2114 u97 97),Z2948⟩,⟨⟨(R Z614 u80 80),Z4017,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1413,Z2269,(R Z3229 u128 128)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4116,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3591⟩⟩,⟨⟨⟨Z185,Z3828,Z185,Z185⟩,(R u18 Z1081 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2779⟩,⟨⟨(R u65 Z440 65),Z3936,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u98 Z2160 98),Z2990⟩,⟨⟨Z651,(R Z4035 u96 96),Z651,Z651⟩,Z1453,(R Z2324 u111 111),Z3323⟩,⟨⟨(R u82 Z912 82),Z4133,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u39 Z1764 39),(R u34 (R u18 Z2561 18) 34),Z3637⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1141,Z2051,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u15 Z518 15),Z3955,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3086⟩,⟨⟨Z706,Z4056,Z706,Z706⟩,Z1500,Z2354,Z3489⟩,⟨⟨Z951,Z4149,Z951,Z951⟩,(R u98 Z1826 98),Z2647,Z3704⟩⟩,⟨⟨⟨(R u39 Z310 39),Z3898,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1198,Z2080,(R u119 Z2891 119)⟩,⟨⟨Z554,Z3998,Z554,Z554⟩,(R (R Z1389 u95 95) u123 123),Z2242,Z3177⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4074 u96 96),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,Z1533,Z2374,Z3539⟩,⟨⟨(R u82 Z997 82),Z4165,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1872,Z2691,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),Z1898,Z2700⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z3903 u96 96),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1211,Z2091,Z2912⟩,⟨⟨Z565,Z4005,Z565,Z565⟩,Z1394,Z2255,(R Z3199 u61 61)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4081,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,Z1546,Z2379,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3805,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1048,(R u98 Z1942 98),(R Z2751 u125 125)⟩,⟨⟨(R Z401 u80 80),Z3923,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1260,(R u34 Z2125 34),(R Z2963 u125 125)⟩,⟨⟨(R u15 Z622 15),Z4024,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1424,Z2281,(R u63 Z3268 63)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4122,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1736 98),Z2511,Z3603⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3835,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R u39 Z2014 39),Z2788⟩,⟨⟨(R u65 Z449 65),Z3942,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),Z2172,Z2997⟩,⟨⟨Z664,Z4043,Z664,Z664⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3333⟩,⟨⟨Z924,Z4138,Z924,Z924⟩,Z1782,Z2594,Z3668⟩⟩,⟨⟨⟨Z275,Z3874,Z275,Z275⟩,(R u119 Z1168 119),Z2056,Z2859⟩,⟨⟨(R u15 Z525 15),Z3960,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1344,Z2223,(R Z3094 u59 59)⟩,⟨⟨(R Z718 u80 80),Z4061,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1507,Z2359,Z3498⟩,⟨⟨Z963,Z4154,Z963,Z963⟩,(R u98 Z1837 98),Z2656,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R (R Z1904 u97 97) u103 103),Z2719⟩,⟨⟨Z332,Z3909,Z332,Z332⟩,Z1227,Z2097,Z2932⟩,⟨⟨Z595,Z4009,Z595,Z595⟩,Z1399,Z2259,Z3222⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4091,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,Z1617,(R u16 Z2450 16),Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,(R u98 Z1949 98),Z2757⟩,⟨⟨Z406,Z3929,Z406,Z406⟩,Z1267,(R u98 Z2145 98),Z2968⟩,⟨⟨(R u15 Z632 15),Z4028,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1436,(R (R Z2300 u47 47) u61 61),(R u63 Z3272 63)⟩,⟨⟨(R u82 Z901 82),Z4126,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1742 98),(R Z2537 u97 97),Z3615⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3847,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R u39 Z2021 39),Z2795⟩,⟨⟨Z486,(R Z3946 u96 96),Z486,Z486⟩,(R u82 Z1316 82),(R (R Z2191 u47 47) u59 59),Z3004⟩,⟨⟨(R Z670 u79 79),Z4047,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1481,Z2335,Z3341⟩,⟨⟨Z936,Z4142,Z936,Z936⟩,Z1799,(R (R Z2619 u55 55) u59 59),Z3683⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,Z1186,Z2064,(R Z2880 u55 55)⟩,⟨⟨(R u15 Z531 15),Z3985,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1366 u31 31) u59 59),Z2229,Z3113⟩,⟨⟨Z722,(R Z4065 u96 96),Z722,Z722⟩,Z1515,Z2364,Z3506⟩,⟨⟨Z970,Z4158,Z970,Z970⟩,Z1850,Z2671,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3789,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z353,Z3913,Z353,Z353⟩,Z1239,Z2109,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z611,Z4014,Z611,Z611⟩,Z1404,Z2266,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u16 Z794 16),Z4101,(R u16 Z794 16),(R u16 Z794 16)⟩,(R Z1628 u31 31),(R (R Z2482 u111 111) u128 128),Z3579⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,Z1072,(R u39 Z1962 39),Z2768⟩,⟨⟨(R u1 Z426 1),Z3933,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R u98 Z2154 98),Z2977⟩,⟨⟨Z638,Z4032,Z638,Z638⟩,(R Z1446 u96 96),Z2311,Z3318⟩,⟨⟨(R u82 Z907 82),Z4130,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u39 Z1752 39),(R u34 (R u18 Z2551 18) 34),Z3632⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,Z2030,Z2802⟩,⟨⟨(R Z509 u66 66),Z3952,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),Z2200,Z3017⟩,⟨⟨Z681,Z4051,Z681,Z681⟩,(R (R Z1497 u95 95) u125 125),Z2343,Z3469⟩,⟨⟨Z941,Z4146,Z941,Z941⟩,(R u34 Z1810 34),Z2630,Z3690⟩⟩,⟨⟨⟨Z300,Z3886,Z300,Z300⟩,Z1191,Z2074,(R u119 Z2886 119)⟩,⟨⟨Z546,Z3991,Z546,Z546⟩,Z1375,Z2235,(R Z3121 u123 123)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4071 u96 96),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,Z1525,Z2369,Z3525⟩,⟨⟨(R u18 Z981 18),Z4162,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u39 Z1866 39),Z2682,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R u98 Z1932 98),Z2732⟩,⟨⟨Z392,Z3917,Z392,Z392⟩,Z1248,(R Z2115 u97 97),Z2958⟩,⟨⟨(R Z616 u80 80),Z4018,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1414,Z2270,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4117,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3594⟩⟩,⟨⟨⟨Z186,Z3829,Z186,Z186⟩,(R u18 Z1083 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2781⟩,⟨⟨(R u65 Z441 65),Z3937,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,(R u98 Z2161 98),Z2991⟩,⟨⟨Z652,Z4036,Z652,Z652⟩,Z1455,(R (R Z2325 u111 111) u125 125),Z3324⟩,⟨⟨(R u82 Z914 82),Z4134,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u39 Z1765 39),(R u98 (R u82 Z2577 82) 98),Z3639⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),Z2052,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u15 Z519 15),Z3956,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u82 Z1332 82),(R Z2218 u111 111),Z3087⟩,⟨⟨Z707,Z4057,Z707,Z707⟩,Z1501,Z2355,Z3491⟩,⟨⟨Z952,Z4150,Z952,Z952⟩,(R u98 Z1827 98),Z2652,Z3706⟩⟩,⟨⟨⟨(R u15 Z314 15),Z3899,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1200,Z2083,(R u119 Z2892 119)⟩,⟨⟨Z558,Z3999,Z558,Z558⟩,(R (R Z1390 u95 95) u123 123),Z2250,Z3194⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4075 u96 96),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,Z1534,Z2375,Z3540⟩,⟨⟨(R u82 Z998 82),Z4166,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1877,Z2693,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R (R Z1899 u97 97) u103 103),Z2706⟩,⟨⟨(R u39 Z319 39),Z3904,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1214,Z2093,Z2920⟩,⟨⟨(R u16 Z571 16),Z4006,(R u16 Z571 16),(R u16 Z571 16)⟩,Z1395,Z2256,(R Z3200 u61 61)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4083,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,(R Z1547 u96 96),Z2380,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3806,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R u98 Z1943 98),Z2753⟩,⟨⟨(R Z403 u80 80),Z3924,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1262,(R u34 Z2128 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,Z1428,Z2294,(R u63 Z3269 63)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4123,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1737 98),Z2512,Z3604⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3837,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),(R u39 Z2016 39),Z2789⟩,⟨⟨(R u65 Z450 65),Z3943,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),Z2174,Z2998⟩,⟨⟨(R Z666 u79 79),Z4044,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3335⟩,⟨⟨Z926,Z4139,Z926,Z926⟩,Z1792,Z2610,Z3670⟩⟩,⟨⟨⟨Z277,Z3875,Z277,Z277⟩,(R Z1176 u95 95),Z2057,Z2871⟩,⟨⟨Z528,Z3981,Z528,Z528⟩,Z1355,Z2224,(R Z3096 u59 59)⟩,⟨⟨(R Z719 u80 80),Z4062,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1509,Z2361,Z3500⟩,⟨⟨Z964,Z4155,Z964,Z964⟩,(R u98 Z1838 98),Z2664,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,Z1905,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3910,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R Z1230 u96 96),Z2102,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z599,Z4010,Z599,Z599⟩,Z1400,Z2261,Z3223⟩,⟨⟨(R u16 Z789 16),Z4093,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u16 Z1618 16),(R u16 Z2453 16),Z3575⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,Z1064,(R u98 Z1950 98),Z2761⟩,⟨⟨(R u1 Z420 1),Z3930,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,(R u98 Z2148 98),Z2969⟩,⟨⟨(R u15 Z633 15),Z4029,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1440,(R (R Z2302 u47 47) u61 61),(R u63 Z3273 63)⟩,⟨⟨(R u82 Z902 82),Z4127,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2538 u97 97),Z3617⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),Z2025,Z2799⟩,⟨⟨Z489,Z3947,Z489,Z489⟩,(R u82 Z1319 82),(R (R Z2193 u47 47) u59 59),Z3013⟩,⟨⟨Z671,Z4048,Z671,Z671⟩,Z1490,Z2337,Z3445⟩,⟨⟨Z937,Z4143,Z937,Z937⟩,(R u34 Z1800 34),(R (R Z2620 u55 55) u59 59),Z3684⟩⟩,⟨⟨⟨Z288,Z3883,Z288,Z288⟩,Z1187,Z2065,(R Z2881 u55 55)⟩,⟨⟨Z532,Z3986,Z532,Z532⟩,(R (R Z1367 u31 31) u59 59),Z2230,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z723 u80 80),(R Z4068 u96 96),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1516,Z2365,Z3517⟩,⟨⟨(R u18 Z971 18),Z4159,(R u18 Z971 18),(R u18 Z971 18)⟩,Z1852,Z2673,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3791,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,(R u34 Z1916 34),(R u119 Z2727 119)⟩,⟨⟨(R u16 Z361 16),Z3914,(R u16 Z361 16),(R u16 Z361 16)⟩,Z1242,(R Z2111 u97 97),Z2946⟩,⟨⟨(R Z612 u80 80),Z4015,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1407,Z2267,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u16 Z796 16),Z4114,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2483 u80 80) u111 111),Z3582⟩⟩,⟨⟨⟨Z176,Z3826,Z176,Z176⟩,Z1076,(R u39 Z1971 39),Z2776⟩,⟨⟨(R u65 Z434 65),Z3934,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,(R u98 Z2157 98),Z2978⟩,⟨⟨Z643,Z4033,Z643,Z643⟩,Z1447,Z2320,Z3319⟩,⟨⟨(R u82 Z909 82),Z4131,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1754,(R u34 (R u18 Z2557 18) 34),Z3633⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,Z2031,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R Z510 u66 66),Z3953,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),Z2205,Z3071⟩,⟨⟨Z702,Z4054,Z702,Z702⟩,(R Z1498 u125 125),Z2348,Z3472⟩,⟨⟨Z948,Z4147,Z948,Z948⟩,(R u34 Z1811 34),(R u119 Z2633 119),Z3696⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3895,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1192,Z2076,(R u119 Z2888 119)⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,Z1381,Z2239,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z735 15),(R Z4072 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,Z1526,Z2370,Z3536⟩,⟨⟨(R u18 Z983 18),Z4163,(R u18 Z983 18),(R u18 Z983 18)⟩,(R u39 Z1867 39),Z2683,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R u98 Z1936 98),Z2733⟩,⟨⟨Z395,Z3918,Z395,Z395⟩,Z1251,Z2117,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z617 u80 80),(R Z4019 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1415,Z2271,(R u63 Z3265 63)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4118,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 Z1719 34),(R (R Z2487 u80 80) u128 128),Z3595⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3830,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1087 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2782⟩,⟨⟨(R u65 Z443 65),Z3938,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,(R u98 Z2163 98),Z2992⟩,⟨⟨Z653,Z4039,Z653,Z653⟩,Z1464,(R (R Z2326 u111 111) u125 125),Z3325⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4135,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1770,(R u98 (R u82 Z2583 82) 98),Z3641⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),Z2053,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z521,Z3957,Z521,Z521⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3091⟩,⟨⟨Z715,Z4058,Z715,Z715⟩,Z1502,Z2356,Z3493⟩,⟨⟨Z953,Z4151,Z953,Z953⟩,(R u98 Z1828 98),Z2653,Z3716⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z3900,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1202,Z2086,Z2897⟩,⟨⟨(R Z559 u79 79),Z4000,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1391 u123 123),Z2252,Z3195⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4076 u96 96),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,Z1535,Z2376,Z3542⟩,⟨⟨(R u82 Z999 82),Z4167,(R u82 Z999 82),(R u82 Z999 82)⟩,Z1886,Z2696,Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
