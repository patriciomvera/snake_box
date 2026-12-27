import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3342709) (lf 548871) (lf 548871)) (lf 1368103) (lf 14564270217) (lf 66527500754985)) (node (node (lf 918828891648401546) (lf 100066027552796) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 102158438020455122562727954) (lf 139104664576181)) (node (node (lf 47832447049751) (lf 868398) (lf 47832447049751) (lf 47832447049751)) (lf 12416622741) (lf 66526963769417) (lf 3162391)) (node (node (lf 837755303000948874) (lf 16241279077) (lf 837755303000948874) (lf 837755303000948874)) (lf 68723570860085) (lf 139103053766813) (lf 3211591))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 7315497035) (lf 8389501035)) (node (node (lf 79724190736521) (lf 12214255646) (lf 79724190736521) (lf 79724190736521)) (lf 3288719401) (lf 6241820755) (lf 136905641238745)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 101167352135830) (lf 136903762026649) (lf 3227941)) (node (lf 121506572230805) (lf 851282596235411612) (lf 6376054815) (lf 3211609))) (node (node (node (lf 110511187370119) (lf 117657408552976) (lf 110511187370119) (lf 110511187370119)) (lf 15637881001) (lf 15906480269) (lf 202317387923504)) (node (node (lf 5570256915) (lf 12215148598) (lf 5570256915) (lf 5570256915)) (lf 63225475784723) (lf 9003002018649834406036) (lf 139104664395965)) (node (node (lf 119307280490633) (lf 868419) (lf 119307280490633) (lf 119307280490633)) (lf 8120639513) (lf 12765570287955625000986) (lf 3162419)) (node (lf 1288046537603203086) (lf 1679561) (lf 123709823778976) (lf 3309923))) (node (node (node (lf 10403029131) (lf 102264782405656) (lf 10403029131) (lf 10403029131)) (lf 102266058326154) (lf 14027432081) (lf 133605831098546)) (node (node (lf 99516339658901) (lf 1335402) (lf 99516339658901) (lf 99516339658901)) (lf 8929043885775664726162) (lf 118761685926086) (lf 3350935)) (node (node (lf 50031738724379) (lf 14630568026) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001642) (lf 68725718605853) (lf 3277117)) (node (lf 811043) (lf 1646665) (lf 1908965) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (lf 30239724199943) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 25839664226311) (lf 119857237147676) (lf 25839664226311) (lf 25839664226311)) (lf 26941189349415) (lf 133605361361107) (lf 9150688575524852891828)) (node (node (lf 100615582834835) (lf 102266795671606) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 103972048106303450790821912) (lf 3244315)) (node (node (lf 51129237069837) (lf 16912449637) (lf 51129237069837) (lf 51129237069837)) (lf 8389107765) (lf 123709890863261) (lf 3244363))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 7315628109) (lf 8389501005)) (node (node (lf 6493974569610265067656) (lf 14630469662) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702993) (lf 7852499029) (lf 136905574121656)) (node (node (lf 10330573028832560988180) (lf 12483076154) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1515577) (lf 136903761928345) (lf 3162407)) (node (lf 121508719763613) (lf 175925887434800) (lf 53332555800657) (lf 3244381))) (node (node (node (lf 900812294652502150) (lf 15369109520) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026571307) (lf 1712327) (lf 64329148424243)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 48934106587159) (lf 139104060407996)) (node (node (lf 7969714099905612644488) (lf 119861129461846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 121510733439131) (lf 3359031)) (node (lf 10551960965571011592206) (lf 1876181) (lf 63229100089443) (lf 3424615))) (node (node (node (lf 11476787339) (lf 123155503644696) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 123709085556881) (lf 66528306159669)) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 118211594469526) (lf 3514795)) (node (node (lf 50029859659787) (lf 138553095848026) (lf 50029859659787) (lf 50029859659787)) (lf 103916399648939) (lf 53332555702301) (lf 3408193)) (node (lf 1859747) (lf 5973352521) (lf 57731273482279) (lf 3457393)))) (node (node (node (node (lf 89070240874630) (lf 3187075) (lf 89070240874630) (lf 89070240874630)) (lf 88858040197222780681601030) (lf 14698520779) (lf 59930565173291)) (node (node (lf 9961448974183116652550) (lf 10469818396) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1360113478899417126) (lf 133605092909203) (lf 66528306077785)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501828646) (lf 123709622509769) (lf 3359007)) (node (node (lf 10478164998020038606860) (lf 16643981414) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3162451))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 14832738507) (lf 138554371768524)) (node (node (lf 7674638256168252850312) (lf 835614) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 401425) (lf 16443416787) (lf 2072701)) (node (node (lf 119307280507029) (lf 133053390143546) (lf 119307280507029) (lf 119307280507029)) (lf 3825655833) (lf 9150593986187708924056) (lf 3244331)) (node (lf 8117288054694580748428) (lf 581699) (lf 1585320401457315920) (lf 3375457))) (node (node (node (lf 5033271307) (lf 136349106503696) (lf 5033271307) (lf 5033271307)) (lf 58827026554891) (lf 1630351) (lf 1666395090623021106)) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 12617996333166656897094) (lf 3162371)) (node (node (lf 7969822190145161560200) (lf 14362132566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 833265998702641304) (lf 120960977617050) (lf 3506487)) (node (lf 123705863905425) (lf 56630687883271) (lf 15302680738) (lf 3359083))) (node (node (node (lf 13624500363) (lf 10201415704) (lf 13624500363) (lf 13624500363)) (lf 7315234829) (lf 50033618231379) (lf 68727597867061)) (node (node (lf 30238650343447) (lf 12482723886) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 53332287348809) (lf 3227913)) (node (node (lf 85232590957988797898440714) (lf 15033253984) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103366643826842) (lf 123709890978005) (lf 3522881)) (node (lf 1482915) (lf 14027399367) (lf 1612345848116297766) (lf 3359091)))) (node (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (lf 100066833784994) (lf 119860459298954) (lf 1630362445917470762)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 1089990970819895442) (lf 1693419988130267224)) (node (node (lf 963853893275631750) (lf 12214681654) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107957911) (lf 119311441666201) (lf 3490079)) (node (node (lf 103914654638235) (lf 16912449642) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021037) (lf 6510338135) (lf 3359063))) (node (node (node (lf 9740205152083657170950) (lf 9664053264) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 15906513101) (lf 7315529777)) (node (node (lf 1812127763) (lf 16912449566) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 14564368533) (lf 1711436585663037500)) (node (node (lf 101715094462601) (lf 14630469699) (lf 101715094462601) (lf 101715094462601)) (lf 3825639449) (lf 51133398278171) (lf 3440943)) (node (lf 8117414157133615890572) (lf 598083) (lf 123709622460577) (lf 3490145))) (node (node (node (lf 2885902347) (lf 10200834072) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 6510223433) (lf 134156727894194)) (node (node (lf 46731190509587) (lf 1876131) (lf 46731190509587) (lf 46731190509587)) (lf 133603213631667) (lf 119311441748167) (lf 3260675)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 33539064487979) (lf 53332555817045) (lf 3391803)) (node (lf 1335331) (lf 13490512007) (lf 860261) (lf 3539307))) (node (node (node (lf 86321394720907) (lf 10469228572) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 63227757748243) (lf 139104933028083)) (node (node (lf 47830836371475) (lf 15033172014) (lf 47830836371475) (lf 47830836371475)) (lf 12685058227) (lf 66526426882073) (lf 3326223)) (node (node (lf 120407060603019) (lf 835685) (lf 120407060603019) (lf 120407060603019)) (lf 4094124085) (lf 139103053766869) (lf 3227973)) (node (lf 1482925) (lf 14564335817) (lf 8121032807) (lf 3506547))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3252619) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724216359) (lf 15638012041) (lf 8121032777)) (node (node (lf 918828892453707914) (lf 102265050841116) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 120410953392339) (lf 139104933028053)) (node (node (lf 47832446984199) (lf 16241279022) (lf 47832446984199) (lf 47832446984199)) (lf 16443187381) (lf 53332287234073) (lf 3211543)) (node (node (lf 981870491076804746) (lf 16242221170) (lf 981870491076804746) (lf 981870491076804746)) (lf 68723570860077) (lf 139103322218709) (lf 3342663))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 2751782921) (lf 5167996941) (lf 7315742797)) (node (node (lf 97316511015053) (lf 12482723870) (lf 97316511015053) (lf 97316511015053)) (lf 3288719377) (lf 7852433491) (lf 136905641238713)) (node (node (lf 48929945346057) (lf 117660227125306) (lf 48929945346057) (lf 48929945346057)) (lf 828762948696850582) (lf 136904298930377) (lf 3260709)) (node (lf 103914386186381) (lf 1135011022429913260) (lf 12913153249393756520478) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 119856431841296) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 8707854109071898132620) (lf 202317119488048)) (node (node (lf 5570453523) (lf 12482723875) (lf 5570453523) (lf 5570453523)) (lf 32439284424723) (lf 1761367) (lf 139104597410012)) (node (node (lf 119309428072601) (lf 16241279043) (lf 119309428072601) (lf 119309428072601)) (lf 94300641405253634983526424) (lf 12765570287955624935450) (lf 3277107)) (node (lf 1288081172555055126) (lf 1745097) (lf 123709555343520) (lf 3342691))) (node (node (node (lf 11476770955) (lf 10201096216) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 15101206729) (lf 2007157)) (node (node (lf 117108525703317) (lf 16241279011) (lf 117108525703317) (lf 117108525703317)) (lf 8929061900174174208146) (lf 118761685926038) (lf 3416479)) (node (node (lf 32437673615379) (lf 14630600794) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001626) (lf 68725987057749) (lf 3309885)) (node (lf 1368227) (lf 5436416071) (lf 1941733) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (lf 56628540203047) (lf 58829979607051) (lf 136355080077512)) (node (node (lf 25840603766799) (lf 123155772080156) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349391) (lf 120410819158163) (lf 9298262528114529304756)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 31339772796967) (lf 123709622509781) (lf 3375389)) (node (node (lf 51131384569883) (lf 16913309820) (lf 51131384569883) (lf 51131384569883)) (lf 4094009373) (lf 139103322218653) (lf 3342667))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (lf 3825541129) (lf 6241755149) (lf 8389500973)) (node (node (lf 7674566190327676371080) (lf 15033171998) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 401453) (lf 7852433429) (lf 136905573990584)) (node (node (lf 10330573028832560988168) (lf 15369453626) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 3825655861) (lf 9150593986187843240136) (lf 3211559)) (node (lf 121506572181645) (lf 21475328056) (lf 12986944728738600517712) (lf 3342685))) (node (node (node (lf 900812294652559497) (lf 9664512016) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831877675) (lf 1712271) (lf 1666395641519816786)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 52232775721031) (lf 1139544861982818492)) (node (node (lf 7969822190145161576596) (lf 123159664394326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 121510733373595) (lf 3408183)) (node (lf 88521223381137) (lf 125358554317000) (lf 106993846205060452603936802) (lf 3457383))) (node (node (node (lf 13624270987) (lf 10201374744) (lf 13624270987) (lf 13624270987)) (lf 4094042157) (lf 123709085524113) (lf 68727329415253)) (node (node (lf 17044108140563) (lf 16912449571) (lf 17044108140563) (lf 17044108140563)) (lf 3557187605) (lf 1777753) (lf 3547567)) (node (node (lf 50031738740763) (lf 15033213024) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 68725987057693) (lf 3440961)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 57731273252903) (lf 3482023)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 13758980235) (lf 59930564976683)) (node (node (lf 9731956875) (lf 10469851164) (lf 9731956875) (lf 9731956875)) (lf 1360113478899417102) (lf 133605361344659) (lf 66528306077753)) (node (node (lf 118209782145171) (lf 12214640694) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501828630) (lf 136904298930391) (lf 3408159)) (node (node (lf 10478164998020038557708) (lf 16912449638) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 103916399665309) (lf 9298154428528259072156) (lf 3277139))) (node (node (node (lf 13355901063) (lf 9663922192) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 15906480331) (lf 130307430383788)) (node (node (lf 7674638256168252833928) (lf 868382) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879678120) (lf 14295916693) (lf 68727329366077)) (node (node (lf 88520954929289) (lf 136351925076026) (lf 88520954929289) (lf 88520954929289)) (lf 8120639543) (lf 1794139) (lf 3309867)) (node (lf 8117414157133615939732) (lf 614467) (lf 1585320401323098192) (lf 3408225))) (node (node (node (lf 1812062219) (lf 138548129792016) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 114362766901390) (lf 134706483716275)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 133602945179827) (lf 12617996333166656897046) (lf 3187075)) (node (node (lf 1269787) (lf 14362165334) (lf 1269787) (lf 1269787)) (lf 1116994424628740264) (lf 120960977551514) (lf 3522871)) (node (lf 88521156264080) (lf 12027664485213765386246) (lf 133056209641634) (lf 3391851))) (node (node (node (lf 7453250302387237781643) (lf 133051108442136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 63227757764691) (lf 112434528969722038816768052)) (node (node (lf 47830836387863) (lf 548910) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 66526963769431) (lf 3244301)) (node (node (lf 102814874558611) (lf 133055940280416) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 123709890977997) (lf 3547567)) (node (lf 1417385) (lf 14564270279) (lf 1612345848116068390) (lf 3391859)))) (node (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (lf 92370185240710) (lf 1679437) (lf 1630362445917274154)) (node (node (lf 10035389090457605750796) (lf 286750) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288719405) (lf 1089990970954113170) (lf 1693419988130267192)) (node (node (lf 963870386017198226) (lf 133053121708086) (lf 963870386017198226) (lf 963870386017198226)) (lf 100617327796375) (lf 136903762043033) (lf 3522847)) (node (node (lf 121506840682651) (lf 136355683172466) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021021) (lf 6510338079) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 100065222246416) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 14027432077) (lf 7047094321)) (node (node (lf 3422740499) (lf 376867) (lf 3422740499) (lf 3422740499)) (lf 32439284441139) (lf 16443482325) (lf 1711436585662906428)) (node (node (lf 119307280507017) (lf 15033172035) (lf 119307280507017) (lf 119307280507017)) (lf 8120639541) (lf 51133398212635) (lf 3457327)) (node (lf 17044242358287) (lf 630851) (lf 123709823844560) (lf 3514795))) (node (node (node (lf 5033385995) (lf 10939990040) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 6510223377) (lf 134156727763122)) (node (node (lf 46731190542357) (lf 835619) (lf 46731190542357) (lf 46731190542357)) (lf 133602945163411) (lf 119311441748119) (lf 3285391)) (node (node (lf 50029859676187) (lf 123159932829786) (lf 50029859676187) (lf 50029859676187)) (lf 33539064487963) (lf 53332555817037) (lf 3473723)) (node (lf 319523) (lf 118210990497927) (lf 893029) (lf 3244397))) (node (node (node (lf 112709673787531) (lf 10469269532) (lf 112709673787531) (lf 112709673787531)) (lf 12685025453) (lf 63228026183699) (lf 136905641320661)) (node (node (lf 47832446984211) (lf 827438) (lf 47832446984211) (lf 47832446984211)) (lf 12148170901) (lf 66526963769429) (lf 3490065)) (node (node (lf 120409073885339) (lf 1876070) (lf 120409073885339) (lf 120409073885339)) (lf 4094124077) (lf 121510733455517) (lf 3293509)) (node (lf 1876141) (lf 15638077641) (lf 7047274569) (lf 3539315))))) (node (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (lf 56628003282983) (lf 8560262142083443769480) (lf 8121032745)) (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 133605092925651) (lf 139104933028021)) (node (node (lf 84023517438318590189256710) (lf 16643981358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12685058197) (lf 66526963769369) (lf 3277079)) (node (node (lf 981886983751221386) (lf 16643981413) (lf 981886983751221386) (lf 981886983751221386)) (lf 68723570860061) (lf 123709890928797) (lf 3162443))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 6241787981) (lf 7315742765)) (node (node (lf 114910844559503) (lf 548894) (lf 114910844559503) (lf 114910844559503)) (lf 401455) (lf 6241853525) (lf 136905641107641)) (node (node (lf 48932092846103) (lf 119859250413626) (lf 48932092846103) (lf 48932092846103)) (lf 101167352037526) (lf 123709622395033) (lf 3309861)) (node (lf 121506572230797) (lf 1135011022027194524) (lf 1843297) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 123154966773776) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 14027415751) (lf 1990771)) (node (node (lf 82814444134824463330082835) (lf 12483584058) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225878470707) (lf 52232775721043) (lf 139104597409980)) (node (node (lf 119309428007049) (lf 16643981379) (lf 119309428007049) (lf 119309428007049)) (lf 136901614297269) (lf 12765570287405265141786) (lf 3309875)) (node (lf 1288081172555055118) (lf 1876169) (lf 1013430876934635680) (lf 3359079))) (node (node (node (lf 13624254603) (lf 117657945423896) (lf 13624254603) (lf 13624254603)) (lf 3288703019) (lf 14027399313) (lf 68727597867123)) (node (node (lf 954862087250813074) (lf 16241680498) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 972895731106496662) (lf 3449251)) (node (node (lf 50029859659795) (lf 133055537627226) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272302936090) (lf 53332555767837) (lf 3350935)) (node (lf 1400995) (lf 5973286983) (lf 2007269) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (lf 56628003266567) (lf 12175256454401242972170) (lf 136355080077480)) (node (node (lf 25840603750411) (lf 10469810204) (lf 25840603750411) (lf 25840603750411)) (lf 26941189316623) (lf 133605361377491) (lf 9298276040562678857908)) (node (node (lf 100615582834823) (lf 117659958689846) (lf 100615582834823) (lf 100615582834823)) (lf 31339772796951) (lf 136903762043093) (lf 3391773)) (node (node (lf 10478164980977407000588) (lf 868454) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8389107757) (lf 139103053717661) (lf 3244369))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 7315496973) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 827422) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 88520954929301) (lf 12483084346) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813337) (lf 8265118743802991411352) (lf 3309863)) (node (lf 121508719730837) (lf 21475328048) (lf 1585320401457348696) (lf 3244383))) (node (node (node (lf 1138699) (lf 9664544784) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 1663175) (lf 1666395641519816754)) (node (node (lf 10403111059) (lf 14630469667) (lf 10403111059) (lf 10403111059)) (lf 92487031301390908245950482) (lf 48934106488855) (lf 1139544861982818492)) (node (node (lf 7969822186296669536392) (lf 14362124374) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 120410684874907) (lf 3424567)) (node (lf 123705863938201) (lf 1630279) (lf 106994141352965631956762658) (lf 3539303))) (node (node (node (lf 11476885643) (lf 15369175064) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 1008921229187940496) (lf 68727329415221)) (node (node (lf 47830433718291) (lf 16912769148) (lf 47830433718291) (lf 47830433718291)) (lf 7852171315) (lf 53332287348821) (lf 3383707)) (node (node (lf 50031738707987) (lf 15369764960) (lf 50031738707987) (lf 50031738707987)) (lf 846779546229620890) (lf 105180088500219139439820828) (lf 3473729)) (node (lf 1384611) (lf 7047159881) (lf 56631493189671) (lf 3506545)))) (node (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (lf 88859811120682653817520134) (lf 120410282221707) (lf 58830516477995)) (node (node (lf 9731956871) (lf 133051376877596) (lf 9731956871) (lf 9731956871)) (lf 1360113478899384334) (lf 981902380739747986) (lf 66528305946681)) (node (node (lf 118209782145159) (lf 15369420854) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501730326) (lf 123709622509721) (lf 3440927)) (node (node (lf 88521223397525) (lf 16241279082) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021045) (lf 9298167940976408625308) (lf 3293523))) (node (node (node (lf 13356032135) (lf 9663963152) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 13758980237) (lf 7315726417)) (node (node (lf 1204243) (lf 16241279006) (lf 1204243) (lf 1204243)) (lf 11879678096) (lf 14832836821) (lf 68726792364093)) (node (node (lf 101715631349911) (lf 138550948364346) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136297) (lf 52233044189259) (lf 3359023)) (node (lf 8117414157133615939724) (lf 680003) (lf 123709890961617) (lf 3440993))) (node (node (node (lf 2885804043) (lf 85772107743256) (lf 2885804043) (lf 2885804043)) (lf 90067113590792198824411146) (lf 1712209) (lf 134706483585203)) (node (node (lf 14161240211) (lf 1876003) (lf 14161240211) (lf 14161240211)) (lf 102816485367955) (lf 12617996333166656798742) (lf 3195139)) (node (node (lf 17044376608787) (lf 133055269191766) (lf 17044376608787) (lf 17044376608787)) (lf 1116994424494424216) (lf 120410617757850) (lf 3211577)) (node (lf 123156108116120) (lf 12027736542807803314182) (lf 1876069) (lf 3441003))) (node (node (node (lf 1155085) (lf 136349643374616) (lf 1155085) (lf 1155085)) (lf 12684992683) (lf 63228026216531) (lf 112434676543674628493180980)) (node (node (lf 47832447000599) (lf 14362001454) (lf 47832447000599) (lf 47832447000599)) (lf 7852236853) (lf 53332287348761) (lf 3326221)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 102816283967642) (lf 139103322218715) (lf 3178821)) (node (lf 1482921) (lf 15638012103) (lf 1612345298024710182) (lf 3424627)))) (node (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 5436448843) (lf 1630361895557480490)) (node (node (lf 10035389090457605750792) (lf 1335326) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288719405) (lf 1744981) (lf 1693419988130136120)) (node (node (lf 963870386017198214) (lf 136351656640566) (lf 963870386017198214) (lf 963870386017198214)) (lf 828762948696850582) (lf 136904298930389) (lf 3178789)) (node (node (lf 86322065875085) (lf 138554706460786) (lf 86322065875085) (lf 86322065875085)) (lf 139100905971869) (lf 6376087639) (lf 3490135))) (node (node (node (lf 110510650499207) (lf 102264245534736) (lf 110510650499207) (lf 110510650499207)) (lf 15637815465) (lf 15906611405) (lf 202317388120144)) (node (node (lf 5570224147) (lf 1335342) (lf 5570224147) (lf 5570224147)) (lf 63225610018867) (lf 14832803989) (lf 1711436585126035516)) (node (node (lf 119309428007063) (lf 1876035) (lf 119309428007063) (lf 119309428007063)) (lf 3825541145) (lf 50033349713947) (lf 3506479)) (node (lf 52228882915351) (lf 630857) (lf 1013430876934635680) (lf 3539297))) (node (node (node (lf 5033517067) (lf 10200924184) (lf 5033517067) (lf 5033517067)) (lf 102266125508770) (lf 12396644407632368042000) (lf 1099011914909499570)) (node (node (lf 46732801187861) (lf 1335398) (lf 46732801187861) (lf 46732801187861)) (lf 133603213598867) (lf 119311441649815) (lf 3293443)) (node (node (lf 32437539397651) (lf 14630559834) (lf 32437539397651) (lf 32437539397651)) (lf 33539064422427) (lf 68725987057755) (lf 3506491)) (node (lf 352291) (lf 14430036103) (lf 958565) (lf 3309933))) (node (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 102157552558725185994768402) (lf 136905641320629)) (node (node (lf 30238650327047) (lf 1876014) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 53332287332377) (lf 3522833)) (node (node (lf 120409073868947) (lf 868453) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 139103053766861) (lf 3342661)) (node (lf 1876149) (lf 14027399305) (lf 7047274537) (lf 3277173))))) (node (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 1663051) (lf 108807751456828358694338600)) (node (node (lf 17043571204107) (lf 117658213859356) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 118211795902611) (lf 136905641074869)) (node (node (lf 84023517546404981246148614) (lf 16912449582) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443220149) (lf 66526426767385) (lf 3375385)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 139103322218701) (lf 3195211))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 7315529805) (lf 68726792478765)) (node (node (lf 114908697043081) (lf 14362001438) (lf 114908697043081) (lf 114908697043081)) (lf 3288719377) (lf 7852466261) (lf 136905574121688)) (node (node (lf 48932092846089) (lf 123157785346106) (lf 48932092846089) (lf 48932092846089)) (lf 100617260679318) (lf 136904298930329) (lf 3326245)) (node (lf 121506840682645) (lf 4094107697) (lf 53332690018385) (lf 3490139))) (node (node (node (lf 900803498022609030) (lf 9664503824) (lf 900803498022609030) (lf 900803498022609030)) (lf 1400875) (lf 1712331) (lf 64329148555315)) (node (node (lf 10403094675) (lf 1335363) (lf 10403094675) (lf 10403094675)) (lf 63225610002451) (lf 48934106587207) (lf 139104597278908)) (node (node (lf 6789122479188201341064) (lf 16912449603) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 121510733439179) (lf 3326259)) (node (lf 1288081172555022350) (lf 1745101) (lf 1859683) (lf 3408231))) (node (node (node (lf 10403045515) (lf 119856968712216) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 15101206673) (lf 66528306159701)) (node (node (lf 954862087519248530) (lf 16643981347) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639475) (lf 118761685827734) (lf 3482023)) (node (node (lf 32437673615371) (lf 136354072559706) (lf 32437673615371) (lf 32437673615371)) (lf 1414162721943142426) (lf 68725987057741) (lf 3375425)) (node (lf 1466531) (lf 7047028807) (lf 57731273482311) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 12175328511995280900106) (lf 128108407095464)) (node (node (lf 25840603750407) (lf 15369207836) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 120410953375891) (lf 2039929)) (node (node (lf 118207768879239) (lf 119858981978166) (lf 118207768879239) (lf 118207768879239)) (lf 31339772698647) (lf 119311441764505) (lf 3522845)) (node (node (lf 10478164998020038606868) (lf 16241279078) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8389107741) (lf 139103053652125) (lf 3342673))) (node (node (node (lf 13355835527) (lf 83572547584016) (lf 13355835527) (lf 13355835527)) (lf 7046766601) (lf 14027432139) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 1875998) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 401449) (lf 14832804051) (lf 136904768684216)) (node (node (lf 84122774184073) (lf 12483117114) (lf 84122774184073) (lf 84122774184073)) (lf 3825655849) (lf 9150562459341049888920) (lf 3162411)) (node (lf 6936696433977169445004) (lf 21475295280) (lf 1585320401457348688) (lf 3318163))) (node (node (node (lf 1812045835) (lf 133050571571216) (lf 1812045835) (lf 1812045835)) (lf 58827831894059) (lf 1663119) (lf 1666395641519685682)) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (lf 92487031319405306755432466) (lf 52232641470535) (lf 3129438)) (node (node (lf 7969822190145161576584) (lf 15369683030) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 120960977617098) (lf 3473719)) (node (lf 123705863938193) (lf 56630687899719) (lf 106994141370980030466244642) (lf 3342697))) (node (node (node (lf 13624369291) (lf 10201382936) (lf 13624369291) (lf 13624369291)) (lf 7315365933) (lf 1728595) (lf 68727597867093)) (node (node (lf 17044108140551) (lf 12214255662) (lf 17044108140551) (lf 17044108140551)) (lf 4094107701) (lf 66526426882133) (lf 3211529)) (node (node (lf 50031738707979) (lf 15033221216) (lf 50031738707979) (lf 50031738707979)) (lf 103366643826858) (lf 105181121517887267174711324) (lf 3506497)) (node (lf 1417379) (lf 5973286921) (lf 1612345848116297798) (lf 3539313)))) (node (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 14698504331) (lf 1630362445917470794)) (node (node (lf 79174434898054) (lf 136349911810076) (lf 79174434898054) (lf 79174434898054)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 66527500640313)) (node (node (lf 819738705199775878) (lf 12214648886) (lf 819738705199775878) (lf 819738705199775878)) (lf 1396146124410372118) (lf 136903762043081) (lf 3473695)) (node (node (lf 88521223397517) (lf 16643981418) (lf 88521223397517) (lf 88521223397517)) (lf 103916399599773) (lf 6510338139) (lf 3342675))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 14832771277) (lf 7315726385)) (node (node (lf 1812111379) (lf 16643981342) (lf 1812111379) (lf 1812111379)) (lf 11879645328) (lf 16443449557) (lf 1711436585663037532)) (node (node (lf 119307817394327) (lf 14362001475) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136281) (lf 51133398278219) (lf 3408175)) (node (lf 8117414155484147122316) (lf 811075) (lf 123709890896033) (lf 3473761))) (node (node (node (lf 5033287691) (lf 10200793112) (lf 5033287691) (lf 5033287691)) (lf 90068884478223274941366282) (lf 6510223437) (lf 134156727894226)) (node (node (lf 14161436819) (lf 1335397) (lf 14161436819) (lf 14161436819)) (lf 102816619585683) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 17044376608779) (lf 136353804124246) (lf 17044376608779) (lf 17044376608779)) (lf 1531963) (lf 1810525) (lf 3359035)) (node (lf 123156108116112) (lf 14430052551) (lf 827491) (lf 3457387))) (node (node (node (lf 9887797121271134789642) (lf 138548666662936) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11611234445) (lf 50033618214931) (lf 112434676557187076642734132)) (node (node (lf 30238650327059) (lf 14630469678) (lf 30238650327059) (lf 30238650327059)) (lf 12416622771) (lf 66526426882121) (lf 3244303)) (node (node (lf 102814874558603) (lf 138553498501216) (lf 102814874558603) (lf 102814874558603)) (lf 1548349) (lf 123709890977949) (lf 3195205)) (node (lf 1876137) (lf 13490512009) (lf 1908841) (lf 3473779)))) (node (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 6241755211) (lf 1941613)) (node (node (lf 10035389090457605734408) (lf 376862) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288719401) (lf 5973385299) (lf 1693419987324829752)) (node (node (lf 963870385950048390) (lf 138550679928886) (lf 963870385950048390) (lf 963870385950048390)) (lf 101167352135846) (lf 123709622493337) (lf 3195173)) (node (node (lf 103914386186389) (lf 138555109113976) (lf 103914386186389) (lf 103914386186389)) (lf 139100905906333) (lf 6376087583) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 9664225296) (lf 92919001325703) (lf 92919001325703)) (lf 12416524425) (lf 14832738445) (lf 202317388120112)) (node (node (lf 3422773267) (lf 12214255651) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 16443416725) (lf 139104664527069)) (node (node (lf 101715631349909) (lf 835651) (lf 101715631349909) (lf 101715631349909)) (lf 8120639529) (lf 12765570287955625001034) (lf 3522863)) (node (lf 52228882915343) (lf 11953940565911115726914) (lf 123709823844512) (lf 3162467))) (node (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (lf 94569476931722) (lf 15101206733) (lf 1099011914909499570)) (node (node (lf 86321931657363) (lf 868387) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3326211)) (node (node (lf 32437539397643) (lf 15369715802) (lf 32437539397643) (lf 32437539397643)) (lf 32439015923739) (lf 53332555816989) (lf 3522875)) (node (lf 417827) (lf 117661167575174) (lf 1876195) (lf 3342701))) (node (node (node (lf 112710479126669) (lf 10469359644) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 102158438002440724053245970) (lf 139104664576213)) (node (node (lf 47830836371463) (lf 835630) (lf 47830836371463) (lf 47830836371463)) (lf 12685090997) (lf 66526426865689) (lf 3490067)) (node (node (lf 120409073868939) (lf 1876074) (lf 120409073868939) (lf 120409073868939)) (lf 8389107771) (lf 121510733389981) (lf 3162439)) (node (lf 1026919682631073954) (lf 15638143177) (lf 66527500755017) (lf 3309941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e24d0c48d09c1 0x18b24d1c845054e 0xa9441c49a58bb6 0xedc2f749a78562) (w 0x7842f849a98762 0xfe41e549ab83b6 0x26be1e684e0935b 0xa4a4d8c9a70c85)) (q (w 0x208c3e249b38116 0x1c464118710936b 0x17e44ba49b78ece 0x141443749b992de) (w 0x1d9a4dec5f91377 0x5ac0e149bf9046 0x22dc49985971383 0x1a404b49c392ce))) (q (q (w 0x271e0668370938b 0xebc3b8c6eb0ee1 0x26444dd896e9393 0xebc374876e9377) (w 0x54c1b849cb8e32 0x273e4058808939b 0x202c3f349d18ed6 0xac41d749d39012)) (q (w 0x275e0b5892693ab 0x203a4ecc3f90a61 0x276e38d869d0dd6 0x1cd24eec5190795) (w 0x1c4440249df9046 0x202440587b493c3 0x16c24f2c5b113c7 0x17e434c49e78b36)))) (q (q (q (w 0x27ae38887b093d3 0x1ba44f6c82b0d9d 0x27c60e389ef8e32 0x27ce37688210d9d) (w 0x208c40249f5900a 0x1b94404869c93ef 0x1ec441188209013 0x27ee2d889f98d9e)) (q (w 0x27a42f789b51009 0x208c3ab49fd8bf2 0x280622d884a93ff 0x1c92501c45b1065) (w 0xefc0f5877b0f5e 0x281e4fa869c940b 0x17d4504c6e70f95 0x283611983209417))) (q (q (w 0x1cd2507c9f513d1 0x27dc3a44a11937e 0x284e194832093ef 0x26b250ac48d0a9d) (w 0x208c3f14a17885e 0x1b3c32188211433 0x11941e54a1b8bf2 0xb6c1904a1d88c2)) (q (w 0x1bac38d4a1f8212 0x1de440187da8e37 0x1bea316c3bf0c5a 0x1f6e3f686fb8f76) (w 0xc82510c20b0521 0x277c3f14a2385b2 0x289e16c836e944b 0x20b2514c2a5075d))))) (q (q (q (q (w 0x1c5a515c6cf0dd6 0xc82516c73b0fd6 0x8041934a2f81d2 0x116c2d84a318bea) (w 0x209e41386ce9467 0x139a51ac7c90dca 0x5ac0e24a37821e 0x17c15b82869473)) (q (w 0x340ff80690126 0x26c62fc89b09477 0x28f62cb859b1151 0x28f44ad859f1155) (w 0x28fe1278292947b 0x190a520c89f1146 0xebc2d88a438d2e 0x29163b387b10fc6))) (q (q (w 0x291e0f382dd0021 0x1c743a0c8110e81 0xc42524c1eb059a 0xdfc1d44a4b8666) (w 0x293e181868c949b 0x139a528c0270091 0x1f12529c3f107f2 0x295631e87c59432)) (q (w 0x295e34f89d30c7d 0x71252cc6210bf2 0xddc4e64a5b945a 0x297617b82de939b) (w 0x297e13a82790d89 0xd84530c9ff0ecd 0x17042568a1694c7 0x285e2a985510b7e)))) (q (q (q (w 0x1ea4532c8030ef1 0x1aba533c56d077e 0x149c3574a698a36 0x29b633c865a94d7) (w 0x29be1d689b7038d 0x29c640b88190f65 0x2052539c8cb0021 0xd1c0a34a758dda)) (q (w 0x29e63dd87b894ef 0x29f62d78a7b8ede 0x16ba53fc6e50e99 0x20643b44a8193d6) (w 0x16744544a83902e 0x5d40bc8010950b 0x1e8e41187a2950f 0x1ba43ae4a898f62))) (q (q (w 0x2a3640c87589517 0x2492545ca8b0f4d 0x42543c8c5150e 0x5cc0bb88cf919e) (w 0x42543ca8702f6 0x234c0084a8f91da 0x231646280109523 0x1c9c1df86e10ef9)) (q (w 0x2a5623183ca9527 0x16fc2e185870b06 0x2a562b98a94952f 0x161c54cc45f0b81) (w 0x2a5c292851f0796 0x28ae51587529537 0x2a762c385830795 0x2a7e2be84110aa5)))))) (q (q (q (q (q (w 0x1cea4eec50f13b9 0x2a8e14a8aa18dce 0x1cd414a4aa58eda 0xca418a47358dda) (w 0x2aa622f83ca954f 0x2aae45c85a112b1 0x1d2246cc8d90021 0x27dc18a4aad9046)) (q (w 0x2ac64e8869c955f 0x1d9a559c7710759 0x2ade18a8ab5955a 0x2ae62eb85db0c2d) (w 0x1d424edc9db0381 0x1c6418a87518dd2 0x178c2f286c29577 0x1e6e405879a957b))) (q (q (w 0x208c3cc4abf8e2a 0x1c52560c8050f33 0x23040084ac394fe 0x1cec3f588289183) (w 0x2b1614a873b8d9e 0x255a39fc6eb0e7d 0xf2a563c90d0666 0x13cc48e4ac98afa)) (q (w 0x205a565c911121a 0x1ba438c4acd9032 0x2b4628d86aa959f 0x2b4e488833312e9) (w 0x7ac3aa88130e3d 0xa54374873c8eab 0x1b6c3a146e98e32 0x7fa36dc723059e)))) (q (q (q (w 0xefa38cc94f1196 0x179436248cb8eea 0x23b40ff4ad58bc6 0x1b8439348ed9316) (w 0x105c2a946e183d6 0x2b5e33c86aa8e4f 0x16644554ad98a4e 0x179432c4adb8b42)) (q (w 0x1b41b74add8bbe 0x277c3d84adf86e2 0x29ec1d64ae1852a 0x2b8e24784e294f7) (w 0x2b960f181e7064d 0x16ca573ca8d0e95 0x19e432c4a7194e2 0x2bae55283ac95d3))) (q (q (w 0x702576c8190f49 0x19e43534aef9586 0x1ba637481c095e3 0xc1425e81ad01cd) (w 0x227c2d088f4835b 0x22bc2d0894e95e7 0x2a1654288a695eb 0x2a142d0859f1291)) (q (w 0x2bde20b854e950b 0x226257cc47512c1 0x208257dc37f06fa 0x26fe36783ad137e) (w 0xdf44484afd871e 0xe3c4834aff925a 0xe3c4cc4b0190fe 0x167c4b34b039126))))) (q (q (q (q (w 0x17e42f94b05916e 0x22dc2d08956960f 0x272e4e581c69613 0xd0a585c7c50c85) (w 0x1d564c283438eaa 0x4245ec8bd0021 0x6840734ae595ca 0x229a063c0c7097a)) (q (w 0x2c3656d894b0b36 0x2c3e4b7859b1161 0x22d4588c5c91165 0x2c562e489709627) (w 0x2c5e589859b12e6 0x25b217dc2fb01cd 0x227258cc8af0b36 0x256a469c8d30b36))) (q (q (w 0x195a58dc88b02b6 0x71a58ec5df0bca 0x86a58fc295145a 0x1eec415421b83c6) (w 0x17842f286a89057 0x42416b83209643 0x2c9637387e89647 0x2c9e47a84f31209)) (q (w 0x222c4bb856112b5 0xf0c1e3846c9653 0x2cb641187d09657 0x274c34f4b2f900a) (w 0x93c1b24b318c7a 0xa8c1d74b33870a 0xa8c55283ae966b 0x2896512863e966f)))) (q (q (q (w 0x1f4259cc80b0fe9 0x286631f87d19432 0x86259dc8230fe1 0xf7401b4b3d8466) (w 0x1aec54183aa967f 0x2d0e2b58b41871e 0x2d16487820b12c1 0x205259bc20b166d)) (q (w 0x1f8a5a3c617165a 0x20643a54b499676 0x29d43f84b4b8fe6 0x201434f4a758d76) (w 0x18842fc8b30969b 0xbdc17f83709663 0x2d463b383aa969f 0x1b425a9ca6106c5))) (q (q (w 0xc38e8b559022 0x9241288b5783d6 0x2d6e282869c96b3 0x1fca5aec665116d) (w 0x2cec4024b5f9032 0x1fcc40c87c696c3 0x2d8e3b383ac8fe7 0x22e25b2c333132d)) (q (w 0x101c30b4b5d96ba 0xa4c50883ac96cf 0x80415c831c96d3 0x1b4c368800296d7) (w 0x1b4e56687e48da3 0x1a7a5b6c6650c9d 0x1cda4fbc31513ee 0x2dc63ac8b6f9032))))))) (q (q (q (q (q (q (w 0x21d25b9c4af0b29 0xd925bac3310666 0x78c10c4a6194c2 0x2cfc1fe804a8433) (w 0x93c48242198432 0xccc4774b779266 0x2dee162836696f3 0x1d7a5bec20b052d)) (q (w 0x199435d46eb8dd6 0x2d6e19b8b5a8ebf 0x174a5bfc20b0be9 0x20522e9c1e90bbe) (w 0xdd44934b8193fe 0x2e1619983ae9707 0x190a5a6c5f91699 0x1a7a5c3c45b054e))) (q (q (w 0x1b9c3b64b898bf2 0x2e3633186c29717 0xebc5c5cb8b0fd1 0x198c1bb86c6971f) (w 0x215c2cd88689723 0x24442cd88a09727 0x2b262bc8ac8972b 0x28941494b978a9e)) (q (w 0x42512c8f91346 0x12dc34448d391a6 0x3c457783129733 0x187c5c64aef866e) (w 0x166c44f4b9b8c96 0x22c4224b9d91f2 0xf5c5644b9f9156 0x22ca5d1c54f1743)))) (q (q (q (w 0xd825d2c9710b36 0x1fac3eb4ae795ce 0x1a225d4c75b174f 0x2eae36486c3060e) (w 0x1f4a5d6c2c506c5 0x2ea430c4baf9032 0x12c424b4ba986ca 0xddc3ac83649763)) (q (w 0x202c3ea4bb38dc6 0x1fd6325861d0fea 0x2e1a5dac6eb06c1 0x2dbc3e94bb7964a) (w 0x2dbe30e82930fa7 0x1e123c8c8110f21 0xefc20687751022 0x2a562b88a948f0b))) (q (q (w 0x1af25dcc5bf0b86 0x142c1e54bbb8c42 0x2ef627484e307ae 0x14445dfc3d709cd) (w 0x2f0e24685549783 0x1f225e2c6210c81 0x283410d47c99016 0x28362b983ca9017)) (q (w 0x138c5e3c4b50795 0x114a5e4c43714a6 0x138a5e5c02d006a 0x10c42a84bcd87e6) (w 0x17c4308863e979f 0x12dc1e54bd18522 0x142c28883ca97a7 0x2f5e1ee84e897ab))))) (q (q (q (q (w 0xc9a5ecc5230795 0x7cc1aa4bdb8572 0x1a745b0864e97bb 0x1fc43254bdf8cca) (w 0xf2a3f8c5c90dda 0xc0c3454be1895e 0x18625f1c6a70d5e 0x1f5c31f82910bd2)) (q (w 0x1b8c37387e30e6e 0x1d5c3ac875b0dda 0x93c1c2862106ca 0x1d5e2b88a0c8dc7) (w 0xad615b81f30569 0x193a15bc2b906e9 0x1d6e162838514ea 0x185a3ebc44509c1))) (q (q (w 0x198c3534a759736 0x18fc35b8b9b8bee 0x1aba5f2c7e3102a 0x2f425f3c3290bee) (w 0x1b9c3f187390f96 0x1d343a786ed0dca 0xcdc2fc83150e92 0x90430746e58416)) (q (w 0x1b92373c6a70d56 0x2d1c35e46ed854e 0x1d362f4863e8e93 0xa4a3e5c4631551) (w 0x8cc10d4aa99542 0x2f464058326968f 0x1dd242dc85b0021 0x1dd61df800316aa)))) (q (q (q (w 0x2d5615d82c316ad 0x17e41058b0b0be1 0x1b04183868c9617 0x7b60f6801097d3) (w 0x2fae35385e517c5 0xc9a5f6c24f1751 0x10dc2df4bef85b2 0x18cc3614bf18b86)) (q (w 0xdd25f9c3cb096e 0xfe42df4bf585b2 0x12dc3614bf78b82 0x23d42ce88f697f3) (w 0x21942ce886697f7 0x23bc198885c97fb 0x1b0418383a497ff 0x17462ef85d09803))) (q (q (w 0x1fb253dca7b0b59 0x12342714c038f76 0x28de4ee8a36980b 0x1544603c4bb0cad) (w 0x2d4c1d64c098912 0x302e2ba86c696a7 0x90635382410d55 0xeba5e6cbcd09d1)) (q (w 0x20ea55ac313156a 0x241a606c8ef0116 0x1b6c0f54c0f8d8e 0x10dc21f80ac8db7) (w 0x10b41388a049823 0x1af419d833f0956 0xeac0c781910d76 0x63e3b3870b102a)))))) (q (q (q (q (q (w 0x155c0e189eb0b59 0x12345e1854f02a6 0x10b65e785548323 0x12ae2d080f30385) (w 0x1c4a385c2d90cc1 0x19945034bcf9032 0x27e64fc85ac9827 0x63a60acaed1049)) (q (w 0x71a0c7c38f02b6 0xeaa561c3131586 0x19543444c17871e 0x2ac41d54c1985fa) (w 0x18741af86509563 0x307631086169837 0xa601483f70091 0x1e325e7cbcf0f49))) (q (q (w 0x11743c6c3bf14ca 0x11dc238877494cb 0x20a641486ce88ef 0x147c1e547eb8fd6) (w 0x14745ec4c1f8a4a 0x30864f585b097b3 0x1a7a611c1590385 0x27962fc850513ca)) (q (w 0x309623982bd1409 0x1b3a613c55d0a85 0x2a242d64c29904a 0x1d943c54a898a82) (w 0x103e001840f0dbe 0x1ee24fac9f50d3d 0xabc31f47b99806 0x1ebc39281eb0bfa)))) (q (q (q (w 0xbd41c683bf0ef6 0x205435b86bd094e 0xb6432c4c038fc6 0x17ec22c863c9857) (w 0x7ac2538a92985b 0x28ae51583129527 0x1d4618987510f39 0xdca617c9ef0385)) (q (w 0x30840e14c3186ee 0x30ce2ab89f89843 0x30a261ac2310435 0x30e640b8c379032) (w 0x20ae367882b0f39 0x27e261dc9ef1381 0xe6c43f4c3d8ad6 0x15742af8907187f))) (q (q (w 0x303e2ae8c0f1883 0x27e2621cc390d6d 0x155c6074c458aba 0x205c40c8824981f) (w 0x1df63be83be902f 0x28d62fc8a350bdd 0x1fa252aca550bdd 0x1fae31e87e98fd6)) (q (w 0x1af23cec7bb0f39 0x23fa40bc6cf102e 0x1bac4164a35946a 0x18f2623c6cf06ce) (w 0x305a624c9e913a6 0x1dcc3a94c4b8ee2 0x31361c2887e8ea7 0x227a627c4550c79))))) (q (q (q (q (w 0xcc2714c5182b6 0xe141b14c5389c2 0x315e27584e098ab 0x227a62cc5130dcd) (w 0x144c2dd4c5b8b3e 0x317e079889e98bb 0x86a630c16b113d 0xc7c1908c638062)) (q (w 0xc840fa8c6298cb 0x1f242f74c63863e 0x31a625886e698cf 0x16ea635c1010385) (w 0x31a2636c43d0872 0x1a7a634c3cb17b2 0x208441188050682 0x17e42f74c6f8d9e))) (q (q (w 0x1ed43cd84d298e3 0x31ce59389f88f6b 0xefa63ac0d10641 0x1b4c35b47798ef2) (w 0x1d6661b875898ef 0xc1c1b84c3786ca 0x31ee33c86c298f3 0x139263ec16b06cd)) (q (w 0x1ec42d74c7f879a 0x208641088231903 0x8dc30748238d9e 0xefa642c3251907) (w 0x167c367477b8ef6 0x198417e868c990f 0x1fa44d84c898cae 0x18b6136862c9917)))) (q (q (q (w 0x2172646c9e30d31 0x13ac28284e30216 0x324627589f8991f 0x5ac0ad8c3f11e1) (w 0x1e9e3dd87a6987f 0xc4a649c17f0aa9 0x283c47f4c958202 0x322e64588fe992f)) (q (w 0x23da3acc75906c5 0x160c3614c9998b6 0x15744108c869937 0x1b3c60a85409043) (w 0x170425a85c2982b 0x327654e86c2990f 0x1e94628cc510a81 0x155c36788251032))) (q (q (w 0xeba3d2c58910fe 0x325c48248258662 0xc84018831e993f 0x294611a8a509943) (w 0x1742064c0c905f5 0x79c17142fb83d2 0x17462f2868885c7 0xb82344c5e50d15)) (q (w 0x79412e42e183ce 0x97e0f2825e84bb 0x293a16fc1e705bd 0x1794346468b8bca) (w 0x9860f282608d1b 0x1832319c5e30c65 0x1784305460d8bc2 0x183e2f0860e8c17)))))))) (q (q (q (q (q (q (q (w 0x2972318c5e30c61 0x78c59e4a4f83ce 0x2cf62f28b9894bb 0x2fa25ccc5e51831) (w 0x77412b4be98976 0x19d62ee867484af 0x962206c3b30819 0x1764303425983ba)) (q (w 0x19de2ee86768c0f 0xb3a339c5dd0ce5 0x77c16642cf83be 0xb2e0ef82ca859b) (w 0x1202108c1db0421 0xed423e4481876a 0x11fe1da847e88fb 0x85212ac1dd04a9))) (q (q (w 0x76c109421583b6 0xf561d883d48427 0x17321e9c3b107a5 0x7842e545cd83c2) (w 0x173e0f085ce8b97 0x309a4e0c59f1381 0x77c5244c198b2e 0x1d5647387549493)) (q (w 0x2d62207c3b3081d 0x165c6224b5983ba 0x11de1da8476984f 0x2a22610c59b1841) (w 0x166c4104a898b2e 0x30961da8c249043 0xa36ec6dd0005 0x1b5400146df8dbe)))) (q (q (q (w 0x1b5e36b80028dab 0x312001c6d90005 0x1c740f540c58dfe 0x1bfe38f81ea8db3) (w 0x7aa38ec72103d5 0x1c940f5471f8e46 0xefe3bb83be83d7 0x1b3a2d1c7ad0b45)) (q (w 0x206438646cf905a 0x3163dd80c48e1b 0x1c3a37ec7730df9 0x20443df470f8ee6) (w 0x1c8e408877e8e43 0x1ca2380c8110e01 0x204439747259022 0x1cbe40987868e53))) (q (q (w 0x1bfa36ac8130da9 0x204c1df46ff9026 0x1bc640186f0877f 0x1c7236bc8030dad) (w 0x200c3bc471d9006 0xe3f080028ee7 0x1e5238fc7e10e3d 0x1ebc36e47778f5e)) (q (w 0x1de63d7877a8dbb 0x1be237ac7650de9 0x1d943a346f98eca 0x1b7e3b286de8e8f) (w 0x420f1c1e30021 0x7a400841f183e2 0x7660ec801083d3 0x420f2c1e50021))))) (q (q (q (q (w 0x7bc00841e783ce 0x1d96463801083df 0x423bdc8d70021 0x2374008477f913a) (w 0x1e5647280108f0f 0x423d6c87d0021 0x238400847af91d2 0x4641b80108f77)) (q (w 0x7fa004c00903fd 0x3c0ff400d801a 0x7fe1db85cc801f 0x173a2e5c3b70b95) (w 0x175c0ff45cd876e 0x172e2eb85ca83ff 0x2e622e6c5d70b99 0x17945f445cf8962))) (q (q (w 0x1f862d08c6a8f7f 0x1de2401c1df1849 0x322a408c4f709de 0x204e5fd845508ce) (w 0x204c40cc44909c1 0x19ec25d85bb120a 0x204e17d8657096e 0x187c3108c9d120d)) (q (w 0x240447e85f90c7a 0x2c946348905105b 0x23f41e584b11052 0x2fec2dd845511fe) (w 0x204c2578485095a 0x3152409c8fd0796 0xbec32b483782c2 0x22761d3869a90fb)))) (q (q (q (w 0x2b34402863f0d72 0x20a461489f3164a 0x314c2fc8af3118f 0x241c48281e70c42) (w 0x12dc33f867b082e 0x195c069854f0cc6 0x122460485710cc2 0xbec47e83cb1026)) (q (w 0x86a409c90111fe 0x240f348d7804e 0x5ac25548dd801a 0x23860e6885d113e) (w 0x1704416c4551059 0x2a3441b887f0b12 0x23964148c29164a 0xcdc51580f1113d))) (q (q (w 0xae416c88e991de 0x327421c85c09733 0x23c447289070b0e 0x145442e8c991732) (w 0xae447b88fd17e2 0x23961e380d7092a 0x2c9441687a50b75 0x1e962378c5b1052)) (q (w 0x2145ccc40708a5 0x2fa60b581c50a8a 0x227a5f8c37d0755 0x23a416c88f117d2) (w 0xae44f68acf0f4e 0x14542dc885d18b6 0x125447287a509b2 0xf1c17d865901ae)))))) (q (q (q (q (q (w 0x11bc47f88f71026 0x58443f45b990fa 0x1e962ab85890a82 0x2a622dcc5b91209) (w 0x20dc43f858911c2 0x27b46148acf151a 0x238647e86e6906f 0x134c07a8bd111dd)) (q (w 0x34406b89ed0f3a 0x2fec24a885d000e 0x13ac289852711ea 0x16e443e846f11c2) (w 0x19622dcc813078e 0x16ea470c49501ae 0x32242c388e588be 0x2812474c3c711fa))) (q (q (w 0xbec4744a9987d2 0xd041d748e99026 0x23dc62d8c9697d3 0x24143318c2589d6) (w 0x27ca474c5b911d2 0x23dc622c81518b6 0x31541c786ba98ab 0x198c2ab858910fe)) (q (w 0x16e44748679120e 0x315640988e51026 0x7ac20586270c2d 0x17b41e7877908ee) (w 0x11c4110832d041e 0x134c515831709aa 0x1d4c16c88ef01ea 0x1b3c4788baf0f3a)))) (q (q (q (w 0x217441b8c2913da 0x144c29388f517f6 0x198415c8c5509d6 0xbec45d88f311f6) (w 0x23dc409841b11fe 0x23a433c89071202 0x313435d44718b72 0x97a23bc5570b12)) (q (w 0xdc41b781f900da 0x20de54e87bf0d1a 0x23a600380d117a1 0x31361b8827504bd) (w 0x2c06a8c5586ea 0x328e4f9876698d7 0x114a41bc8fd106d 0x311423b4ca5879a))) (q (q (w 0x2a74483883711e2 0x198c47b83c711fa 0x16e423888e50caa 0x27342a048379026) (w 0x30a440a8aed0d76 0x241c23788f713e6 0x273647b8c5b0aae 0x20543d18c5b0f49)) (q (w 0x23dc4e688f108ee 0x190223bc90708de 0x11dc47247a58fd2 0x198c40988370cf2) (w 0x11de2dc84710caa 0x198c23b8c251209 0x23a447747e98b72 0x27b43ce84d301ea))))) (q (q (q (q (w 0x23d45fd849510ba 0x13ac3f485130a4e 0x11c4237865508ee 0x11c62dc8813078e) (w 0x153a23bc6dd0e89 0x154a2dcc5730822 0x1d442694415882a 0x2de4275889f0202)) (q (w 0xb64477845f0b76 0x11bc40985730572 0x2414238848d11ea 0x1a7456084d28ea3) (w 0xc844778b790202 0x14bc0a18137113e 0x117c2e085bb09d6 0xbec3a886590cc6))) (q (q (w 0x23d42378573078e 0x11c440985b9091a 0x16e42468af3120a 0xd8a3a8c4711026) (w 0x20de1be87e982b2 0x14bc0e6889f10fe 0x20b415c85c10b76 0x15cc1e382fb0cb2)) (q (w 0x2a344f987e3120a 0x12343a888f11852 0x23fc23888130b72 0x11542348c8a8ea3) (w 0x13ac64b482d8b76 0x15cc3a88663105a 0x2bcc482881308e2 0x11c440985b9091a)))) (q (q (q (w 0x20b62b988e48ea3 0x23964158c5f09a5 0x13ac293885d15e6 0x123447a8751105a) (w 0x204c23885b908de 0x16e63a9831288e3 0x301a3a8c15b0fc1 0x12c43304813895e)) (q (w 0x71444f482d8cb2 0x30745d38828939b 0xa0c3194ac19202 0x326c5fdc6c716f3) (w 0x3fc07c86de980f 0xe343704c25838e 0x317e65183ae988b 0x97a645c0d10929))) (q (q (w 0x73c2e04c9b95be 0x1ae2653c58908d2 0x274434f46d38da6 0x1b7c3cb49d1875e) (w 0x3c00488bc8f2f 0x92c5024ca9801a 0x240431088169957 0x32b615c8a12902f)) (q (w 0x26fa3d2c6210f49 0x19c04b4caf934e 0x32c621986c8812f 0x32ce08981151179) (w 0x21fc1bf817b11e1 0x305e1a08c170756 0x313616c8c4d17e9 0x155c5808c390d75))))))) (q (q (q (q (q (q (w 0x11c448186650b0a 0x23f41e58583120e 0xf2c2b888f718b6 0x305262dc90511fa) (w 0x23d444f847502b6 0x12ec25a86e6996b 0x316e62d88fd0796 0x1b1a65bcca30755)) (q (w 0x3a46174cb98962 0x32f60e1889e9977 0x23fa65fc377137d 0x16ec22a84671362) (w 0x24144f987e318b6 0x28be15c8a2e9983 0x147c42e84eb11c9 0xf2c28588f508ea))) (q (q (w 0x3304238890311fa 0x33161bb8cb69987 0x3072663c6630c95 0x19942e489e9165e) (w 0x305e6518c16965f 0x138c62980cd1179 0x153c2a8806f1993 0x30ba666c4831997)) (q (w 0x33146054ccf81e6 0x15441a08c17120e 0x12b428f84b710ba 0xf2c66188f71982) (w 0x305e4828c5b11fa 0x330664c8ccd15e5 0x305c660850b15e5 0x305e62d88fd0796)))) (q (q (q (w 0x330631586291409 0x31a62238c690a9d 0x269c1d78be70c85 0x2f9e4f987670fc6) (w 0x330e36f878307a9 0x16ec233845517cd 0xf2c60b851d18b6 0x2fec3614be791fa)) (q (w 0x154a666c683198b 0x334e2038cd182a6 0xf2c28e8c690b75 0x11bc203854e98d3) (w 0x335e23784e299ab 0x1aec19486630d55 0x336e1bf89be99b3 0xebc66ecb8b0c85))) (q (q (w 0x337666e83ac99bf 0x2f9c64c88fd18d1 0x15025f3cc5b182e 0x23a260bc15b0ac2) (w 0x2fa442e48e981ae 0x17425f4c1cd134e 0x73c5f44c5b860e 0x31a615c837097d3)) (q (w 0x1b22670c02f09d1 0x32a262dc6c318b6 0x31043644ca991fa 0x14dc3254c418aae) (w 0x16342c783ca99c7 0x30fc43f86c919cb 0x2fe2673c8fd02b6 0x324447c4bf9896a))))) (q (q (q (q (w 0x2fe65fc8c5a9923 0x1ada674cc1b0a89 0x11bc2704ceb8c42 0x1384068849899db) (w 0xbc433a4cef89ce 0x121432b4cf18d3e 0x33c434c4cf38cfe 0x33d608884e699e3)) (q (w 0x2172340c6810cb1 0xcfc0f54cf78396 0x135405e848099f3 0xc341654cfb89a2) (w 0x1dcc3d4856e99fb 0x192c061847c8adf 0x3a465e447d8c9a 0x190c214862c8f53))) (q (q (w 0x185a316c5f90c7a 0x332a20fc429083e 0x1b843e74cbd891a 0x332e0bc85948f9f) (w 0x193423e80c30f2d 0x134348820f0c96 0x22f447785ef0bea 0x13846298111079a)) (q (w 0x22ec4798c8f09c6 0x217427d84f309d6 0x199467540c38a0a 0x323e064814c8f2f) (w 0x33fe1ba839904bd 0x3406363865506e1 0x318a3dac7b50b59 0x29ea631c68d0d16)))) (q (q (q (w 0x15ac2d64d0386fa 0xdcc17c82e09a0b 0xf6c1e54d0786ea 0x2a0654081c29a13) (w 0xeba685c2b90625 0x42c45e4d0d8ece 0x35424b4d0f821e 0x31842a24d118aa6)) (q (w 0x345634a86ba9a27 0x31aa0c7c561031d 0xabc1d44c6b81ae 0x19c43378cc1067e) (w 0x18f2337c6bd0d76 0x3a466b46718c52 0x198c1bb8c0a9a2f 0x1dc41a08a070756))) (q (q (w 0xb6418f4d198d9e 0x3a41948a229a37 0x1d440e183af11de 0xe64654475182b6) (w 0x281c5c883aa9447 0x347637088009723 0x347e2bf857b0795 0x1cc638e873104ad)) (q (w 0x154c237840714e9 0x4d43554a758aa2 0xc9417b82e29a43 0xca41d74d23864e) (w 0x145c28683ca9a4b 0x14a429083ca9a4f 0x34a625d8be28a43 0x34ae25a84371359)))))) (q (q (q (q (q (w 0x71a688cd110a9d 0xeaa696c09d0246 0x5d42a84d2f86fe 0x34ce1bf83ac9a63) (w 0x34d634283450d51 0x2f8a69bc5f70c79 0x344269cc3c307f6 0x1b7c3c54d3b880e)) (q (w 0x1b6439482549a7b 0x209c59c864a84ab 0x350616b83269a7f 0x13926a1c3450d55) (w 0xc1c34444e588de 0x35160a98c2e860f 0x53a6a3c3490d5d 0xf1c5f34d498086))) (q (q (w 0x10c462e4d4b8786 0x2a2c2a0442f885e 0x183c0fa86889517 0xe741cf8ca89a9b) (w 0x94c23d86de873b 0x31043be88f119d2 0x23cc47d855b0ab2 0x185c30f861d1176)) (q (w 0x32a62fb8bea9883 0x23d442e847511c9 0x350a472c5130a4e 0x124c3304ce98cfa) (w 0x353e14186c69a87 0x354621e84330a9d 0x349a6a9c57d18f5 0xf2a6aac48d1aa2)))) (q (q (q (w 0x13d42d84d57886e 0xdc26acc34b10ba 0x27e447c4d5b85b2 0x349c6aa8d529abb) (w 0xc6451588ee9aa7 0x288a6aac2b901d2 0x238432b4a2385fe 0x1e1602e878491c3)) (q (w 0x357e35b86190cd6 0x34424e6c0851399 0x87c5024d618822 0x99c335866d1ac7) (w 0x18fc616863d083a 0x2b042f886190d6e 0x23fc40b85c90c42 0x20543e48baf1202))) (q (q (w 0x27cc4138c290fc6 0x240c45d88f311f6 0x24026b2c9070bee 0x27cc40a86b70c42) (w 0x35943538663120e 0xf0c34186e69acb 0x35a631d83ae9acf 0x1abc1948d6b8b5e)) (q (w 0x33bc1e685ef0bee 0x240447f85c91ace 0x209c3b387b10f92 0x240c29988fd13e6) (w 0x359647c8c911aca 0x35b604a80931179 0x1b442fb83d10bdd 0x194433180bf0d4e))))) (q (q (q (q (w 0x19da6b7c5c90c96 0x35c6325865105da 0x23fc2048d6f1195 0x14fc2a0805b1202) (w 0x13b43d387c91672 0x27e44f6882709e2 0x11d445d88f311f6 0x23e46b288f51206)) (q (w 0xabc3704d659922 0x333666683ca9adf 0x23ec56086211abd 0x2ebc4f9881511e6) (w 0x27e26afc9011852 0x1e0432583bf094e 0x8c27083d308de 0x23ec2f785f1079a))) (q (q (w 0x2ce43e488f511e6 0x2e8c2704d73904e 0x198c203864b08de 0x17dc31a86a70c2e) (w 0x11646af89071ae6 0x2ce45d785af08ae 0x27cc4138c290f62 0x23f447a89010b92)) (q (w 0xeb25d1c90311ee 0x1b1431c8d7386ee 0x35d630f87671902 0x1a9c6bbc41d1a6d) (w 0x1adc61686631abe 0x1f8c2e48ac10c42 0x240447f89f3102a 0x27e426689f09af3)))) (q (q (q (w 0xf342298085113e 0x35d64f98d74899b 0xc7c47782071005 0x1a8c325864d0572) (w 0x188c3128d750cc6 0x80426684070c2e 0x17dc2f785f1079e 0x2ce43e485c911f6)) (q (w 0x240c6148baf104e 0x1ec43b38d6a9aeb 0x13342f7832913e6 0x27e2266c8270f92) (w 0x35644774d6b898e 0x17bc2fe86351006 0x188c31283e11ad6 0x101c20886170796))) (q (q (w 0x198c325864d099a 0x359c6ba86a70d5e 0x23ec47e8d79120e 0x1f244f987b10b92) (w 0x30a45d788271672 0x23dc47f8ba31202 0x11542d744cd9206 0x35944f987b1099a)) (q (w 0x1ab2266cc9111f2 0x2732401c6630652 0x347c2a949cd82a6 0x134401083d49747) (w 0xf5c67743d589a6 0x11142a74c918786 0x278e4f185ac9ab3 0x12c444f8c3f0d8d))))))))) (q (q (q (q (q (q (q (q (w 0x139c27087a9095e 0x1e5c1e6890719de 0x27cc40a85c9146a 0x240c47f89ed159e) (w 0x138a6b2c4eb11ee 0x35944fc47a98f52 0x115c1df4d65920a 0x8c2d783d30f02)) (q (w 0x192c34885ef0be2 0x140427d80c308de 0x23ec6b2853313f2 0x27cc3d885c911e6) (w 0x23fc4138b390f92 0x30e2618903120a 0x189431f82650c31 0x17c43bc822103d6))) (q (q (w 0x115c33386690d3e 0x23ec64b85f908b2 0x1f8c2e488bb11e6 0x209c3e489f3100a) (w 0x359647f8c29175e 0x30e48080c318e5 0x23e2639c3bf0f01 0x35ba061c4cd0186)) (q (w 0x81c2f844cd8556 0x4040e346018c02 0x35be1738a489ad7 0x35d63bc87ff0ce5) (w 0x31ea6bcc431178d 0x19e4208854717f6 0x105c0c8889e97f7 0x23820c8c0e91966)))) (q (q (q (w 0x129c6ba4cb38cc6 0x44c2714d7b85ea 0x19ec32b4d7d8922 0x1af46bd86b69aff) (w 0x17f4135871e9af7 0x19cc31e86410ffa 0x35ec25382f508ae 0x1f8c40a8c2d0d6e)) (q (w 0x240431089f3102e 0x23cc47d890711fe 0x30c32288f91176 0x14fc47b4d819aba) (w 0x35b4229840717f6 0x32043d3845b1072 0x35c23789f313da 0xfd41fd86570cb2))) (q (q (w 0x19e435386e705f6 0x23e447e89051b02 0x2fee6ae84eb0186 0x1f8c31e84571805) (w 0x241c480862113e6 0x140445d88f311f6 0x23e46ae88ff0bf2 0x8c1e94c0397f6)) (q (w 0x83c0484c818be2 0x23bc02685f3038e 0x44468783cd113e 0x343e27184e101d2) (w 0x30fc673843d1a01 0xf2c630889f11e2 0x54c203845307ae 0x12442a0853f1ada))))) (q (q (q (q (w 0x1df437c8d0f08de 0x115422d84571072 0x23cc47d88fd1046 0x23fc17d8cf30bf2) (w 0x1e9c567850109f6 0x217441387c913da 0x13ac3478b270a0a 0x26845d08cbc98c3)) (q (w 0x318447b4ba191fa 0x1a3c5938c031742 0x23e46ae84eb17f6 0x2fc36840c38186) (w 0xf1c2954ba18db2 0x4044e04bfb8782 0x318617c82de9807 0xb2a5f0c43117c1))) (q (q (w 0xae432842cb8e86 0x339e3bc87fe8e87 0x2c9430c8c2d0f09 0x30a44148ac1175e) (w 0x188447988fb0b92 0x159c2b188ff1202 0x240c47c80c30aba 0x32ec5eb4785920e)) (q (w 0x54c0ba889f117a 0x155c2468af70aa2 0x23dc3c2856b10fe 0x23e406189070aba) (w 0x34062498d309977 0xf40798cf70161 0x302423783cb09a6 0x24267bc8fd0aa2)))) (q (q (q (w 0x33dc0a981c500aa 0x227c2f3863f0532 0x1044560861b117a 0xf442298407082e) (w 0x1be43c88cfb079a 0x20e43be88cb1ada 0x23ec3108a3308b2 0x19142b3856311e6)) (q (w 0x155c2b5887f1a02 0x1e7456787e305f6 0x11546148baf13da 0x24044f987b10b62) (w 0x30c2ae88f70f0a 0x32ec47a88ff120e 0x11944d346f991f2 0x1f8c69b8641080a))) (q (q (w 0xf6402089f30c42 0x122448088bd0796 0x154c2a884170822 0xb3241cc90711fa) (w 0x1541b383650702 0x40407c81c50dbe 0x30a46178acf151a 0x227c009874713da)) (q (w 0x5ec0bc88f1117a 0x1df442e883902a6 0x13ac2d484f109ea 0x32ec47a8d010df2) (w 0x23dc43f87850c8a 0x15742b585630ace 0x22ec47988fb120e 0x1be6061855711f2)))))) (q (q (q (q (q (w 0x17ba3a3c4ad0931 0x310431a85f10046 0x35946b885370c2e 0x1e9c47f86b10b92) (w 0x30a45af8baf13da 0x1de43ff88270f92 0x156447988fb08b2 0x240406188f90ab6)) (q (w 0x1be44f987b10b62 0x14de47b890311f2 0x18b62d485010c59 0x192c23785390f51) (w 0x24142fb86a70cc6 0x13ac0618a350bde 0x2d7c4f68acf0b92 0x23fc41387c91852))) (q (q (w 0x17e46768d708f0b 0x1ffc1e980230be2 0xf9446587790e46 0x23cc47d8785079a) (w 0x15642ad86f90d62 0x13ac47a88f90186 0x1f246148b5f0b92 0x14dc48088ff104e)) (q (w 0x344a3c2c8f71206 0x1a623d4c9ed0f4e 0x32342d84839900a 0x30a45af8d70917b) (w 0x1ffc47f89010b92 0x14dc27984f10ef2 0x156c2ac878508ea 0x23e447988fb11ee)))) (q (q (q (w 0x240c37c86b10186 0x1e161be83648a6f 0x18e4620cd730d91 0x153c20386170c3e) (w 0x32362e4855708de 0x192c2548ce71ae1 0x107c6b28459191a 0x1ec45d78b5f0b62)) (q (w 0x17244f98c290ece 0x23e447988fb1202 0x14dc37c86b10186 0x3322646c90311fe) (w 0x10e41e54cbb95ee 0x320664085ee9993 0xf5c51a86e71209 0x192c2298663079a))) (q (q (w 0x23f465d846f0a9a 0x18dc69286ae99db 0x185c26385ef0bee 0x34443ff84071ae2) (w 0x13cc2788d670ef2 0x23ec47e88f5164e 0x172427586b111e6 0x2de2263c8ff1206)) (q (w 0x198c36386c30872 0x32ec676846f0c96 0x107c53a89cd098e 0x2b3c5d78b5f0f92) (w 0x27b461488270ece 0x129448085c913e6 0x14dc47f8c8d09d6 0x30c2ab88f91206))))) (q (q (q (q (w 0x99c37044c78df2 0x198c33c8c9e8a6f 0x1f8c4da8c8096f3 0x1404279862d0b9a) (w 0xcec370462d8bf2 0xe74331821d0d36 0x187c31286c90d86 0x27cc4e787e30c7a)) (q (w 0x22ec2fc862d104e 0x131c32286b10aae 0x16a42af887f0df2 0x1c8c39088ff0efa) (w 0x23ec47985011196 0x30c47c855b0ab2 0x136c64286a88c5b 0xd8a640c2410692))) (q (q (w 0x30a43d48a8d0a76 0xddc478846f0572 0x1b1c60786570cb2 0x30c37c84c70aae) (w 0x241229dc2fb11f2 0x1be433c8b790c5a 0xf1c319462d898e 0x23dc316853a8f53)) (q (w 0x16c46b4869e8a77 0x27cc53c89cf0ece 0x2d6a316c9ed104e 0x227c47781c313c2) (w 0xf5c27480e90322 0x33cc32b85310cc6 0x54c4ee885d05f6 0x153c2a889050822)))) (q (q (q (w 0x32f424684eb1aa6 0x30c2ab88f911fa 0x64629d86f9098e 0x190a4e6c9ef1399) (w 0x116c51987b98f72 0x288c14183a093c3 0x2174363839d069a 0x19e463d82410d56)) (q (w 0x23d42758b2709ea 0xdac3ac88f0873b 0xae43198a9f02a6 0x1b1c32c83770506) (w 0xe7417d8b790d86 0x1be4263853b0322 0x30e061855711f2 0x13420c8c47509a5))) (q (q (w 0x199464b439d88ea 0xf5c24884e0898f 0x1be64f98b4c8a77 0xf3c33580ed0ee9) (w 0xe7432584d30042 0x149c47a885d08ea 0x23cc47d84eb0a26 0xf8c6b140ed9176)) (q (w 0x18fc17a82670cd6 0x1adc31e85ef0be2 0x2fac2ab85f7102e 0x102430c80ed0b76) (w 0x2ebc5668b250816 0x2b043ce87c91672 0x27b44138c291052 0x23cc47d89030b92))))))) (q (q (q (q (q (q (w 0x30c6a587cb1176 0x240431088ff11fa 0x356c5ff40ed920e 0x1dc41bf83af11e2) (w 0x6a44d386cf102e 0x164c0e781cd0336 0x148c2e185bb0aae 0x1f2c07684710782)) (q (w 0x241c47e80c31a96 0x338c56040ed91ee 0x23dc2e486650f2e 0x30a456688271672) (w 0x240447f80ed120a 0x32cc64b419b920e 0xbec6a584eb0a22 0x240c23880ed120a))) (q (q (w 0x164a204c0c30336 0x10242e185bb17d2 0x66c48184710782 0x3b448286cf0ee2) (w 0x23f40618d4b0f96 0x144c2b98d1081db 0x131c482419b97b2 0x352c47e84eb0336)) (q (w 0x2b0420380ed0186 0x240447f89030b92 0x35dc6af419b920e 0x2f9c48283e117d6) (w 0x16ec2ab85730f2e 0x2b045668b250336 0x240c2e48c291052 0x23f40618d4b0f96)))) (q (q (q (w 0x241c480862111fe 0x31ba0cdc0ed0a66 0x1494482885d0bf2 0x11c447f84eb0a46) (w 0x13820cdc0c30336 0x205a204c48d07ae 0x16ec2ab85771602 0x1f2c48380ed0336)) (q (w 0x3b647e80c31a96 0x66e27588e50185 0x714263c08508a5 0x1b1c44f8433187e) (w 0x1f2c5f38a9d1756 0x30c07688fd1a96 0xc7a40bc6cf0e36 0xcdc32888ef0572))) (q (q (w 0x149447a885d08ea 0x80419488170a22 0x28d42f8869f079a 0x273c2e485f90cc6) (w 0x23fc64b87c91672 0x66c48288271202 0x13ac47b89030186 0x23dc6488cb48337)) (q (w 0x21fc4818a9d0aae 0x1f2c0cd85bb0b16 0x3b406188fd1a96 0xbec5bc88e08337) (w 0x3b46a584eb0a22 0x205e061819b08e2 0x19641948d551781 0x352c33c86ab11c2))))) (q (q (q (q (w 0x30c0cd847101da 0x314245dc2fb102e 0x23961eb84e108de 0x269c1be875111e1) (w 0x21740e8889f195e 0x23d44708b7909f2 0x1dc438d87a711ca 0x22ec48286cf13da)) (q (w 0x155c2c5887f05f6 0x1f2c40b85c30b76 0x3b447b88fd1a96 0x66e061819b08e2) (w 0x7e414185d11815 0x15d45ec8c5b0c66 0x13644e684528ea3 0x104454f8d110a9e))) (q (q (w 0x66c2ba85bb0ea2 0x23f46a587cb01da 0x13ac68c47518186 0x149442e8523120a) (w 0x15d42dd875108e2 0x23f46a587cb0336 0x1a9a061c0c301da 0x2a72076c6c31a56)) (q (w 0x66e2e185c10a46 0x2f623a8c0d7092d 0x12dc344481788be 0x1a6a44fc6a910bb) (w 0xf7427348bb95a6 0x1b64394825891cb 0x247c1cd888091ef 0x139a47cc55d0abe)))) (q (q (q (w 0x27cc52249cd8a2a 0x288e1be89be93df 0x7aa51ac3411239 0x2b06137833f05de) (w 0x29f62ae8a7d1a65 0x3302580c3850d79 0x2f12593c6030c0a 0x9b435e4b4d9716)) (q (w 0xcec1c483aa96f3 0xeac17886ba9717 0xa7c36c4bab8712 0x29846994be98536) (w 0x16141e54bff86fe 0x30fe2dd8c0f8b12 0x7aa628c55f1a05 0x2302637c29b053e))) (q (q (w 0x321648a800f001a 0x3212646c33f0dc1 0x12b432b4c858012 0xa8c53e4c97896e) (w 0x32be2568494993f 0x103a659c2f90d8d 0x12d4506440f80ae 0x154c06a854e941b)) (q (w 0x322e2568c8a996b 0x321265dcce719e1 0x329c60f4c85922a 0x2bc11d8028997b) (w 0x17e44e840298156 0x27a2671c2a513a3 0x24c4604ce7939e 0x291c6a14ced812a)))))) (q (q (q (q (q (w 0x34c1b74cf19182 0xa040404cf786e6 0x712040c1b10366 0x234a681c15b0b3e) (w 0x146c4344d0f80ce 0x22e2689c33115a6 0x2e2268cc8b7165e 0x187c30b87d5139e)) (q (w 0x19142e48d1917f2 0x2e942a5840709d6 0x2e4c69388b7066e 0x2c3451e841113ba) (w 0x16e268cc59b1632 0x2d6c5eb880f01d2 0xae4069866311a6 0x346445a86610cae))) (q (q (w 0xcdc2a6841705f6 0x27745c98d27116e 0x2c645868a3d0822 0x16e62cd88b10b36) (w 0xd9c5edcbdb1729 0x2e945ce824f16f6 0x51411f804a96f7 0x5166b9836e8097)) (q (w 0x146c10c81f505c2 0x2c2c14888b7048e 0x12c1928b950416 0x1c59f8b7b1146) (w 0x2c5c45a83dd09ce 0x2c3451e8bd7091a 0x54c2258455161e 0x1dc45ce8833054e)))) (q (q (q (w 0x2f12025c6eb0e7e 0x1b243fb88b9164a 0x51415c836b0ca2 0xa44123824f1146) (w 0x1dc439f804b0402 0x2c5c5d288b508de 0x2c3c51e8bd7091a 0xf742738d2b08aa)) (q (w 0x20cc1538b19161a 0x2e3445c404b973a 0x1fbc3fd8bc50c96 0x20cc153804b028b) (w 0x34ac23084390aa6 0xf742738b1908aa 0x2e945ce88b508de 0x28f45eb848d162e))) (q (q (w 0x12e1e08b0f161a 0x1d40a286fd0135 0x2e5203ac45b0886 0x82c5ed4219864e) (w 0x1cfc59d82950ca2 0x1d2225c7ef0fc6 0x190445c861f1592 0x116c153844b178a)) (q (w 0x2f2c04280951066 0x2c641e0804b08a6 0x22d423783dd1156 0x123458b8ba5173a) (w 0x2c3c5868a3d17ae 0xa9c2258b868097 0x2f2c04280951066 0x22dc4ec85f908a6))))) (q (q (q (q (w 0x2c5c0258d2713ba 0x22ac58c8b0f173a 0x120c23783dd09ce 0x28f45eb848d116a) (w 0xddc1b2404b961a 0x1d60a286c90dd6 0x5162748bc91ab1 0x120c2a784b51031)) (q (w 0x2c645868a3d0796 0x234c08a8b9493b3 0x34ac2a880cd0b72 0x276420b844509c2) (w 0xf2c24188ab028a 0x119451e8b0d1632 0x334469414588c2 0x276625d86e6888b))) (q (q (w 0x2d744fe85a714a9 0x169e45b85f90b92 0x2fb25bdc54f1479 0xac2294b8d870a) (w 0x2e325e4c3dd17ae 0x34c4518661162e 0x2f6e0a98a3d02fa 0xe145998b811775)) (q (w 0x234c0bf88a317db 0x28f431082fb17b6 0x2e945edc153161e 0x155c68f88790aaa) (w 0x2e5c45c8b9d16f6 0x5145e48a3d1632 0x11142aa4b7b961a 0xf5c27484530126)))) (q (q (q (w 0x28f45868bc916f6 0x2ce46634b7b828a 0x331e1bb87d50d8e 0x2e345d486191172) (w 0x228c43c861f049e 0x15240bf81790886 0x319a68cc46f02a6 0x18645f587d50bee)) (q (w 0x91c45c86210b4e 0x1ec68c8073153e 0xf2c5ce8ba5162e 0x114c1e683d709b2) (w 0x2c3c4558b190126 0x123445a8483028a 0x2fae5868a3d16f6 0x319e1ee809508a5))) (q (q (w 0x2c3451e848f16f5 0x2dec5f588d296f7 0x2dee0a28b0d18ce 0x2d7419083291685) (w 0x2b242a84b439172 0xf2c25a855097d7 0x34de10082949a63 0x2e741058aaf1711)) (q (w 0x13ac557c337161e 0x349c45b84e901d2 0x2dec2088b0d09c2 0x234a6a5cb19147a) (w 0x354e5868113022a 0x2e4c6a98d4b1729 0x105c27084e90a32 0x2c341eb8a3d16f6)))))))) (q (q (q (q (q (q (q (w 0x2ebc5af8a748a33 0x101469388b694eb 0x2e526a5c5f70bf2 0x82c59f8d559aa6) (w 0x1f1c6a585f10402 0x2c3c5ce8b1714ea 0x234c45a8095007a 0x123c2a6848d0a8e)) (q (w 0x2c3458c83d70a32 0x28f420b8411028a 0x355228ccb7b174a 0x2c3427084e90b72) (w 0x2e226aaca3d082e 0x17bc4da88051426 0xbec6798b170bf2 0x2c3424184e309d6))) (q (q (w 0x2e544588a13947a 0x138c28685b9116e 0xf7446980cd01a6 0x120c2a88d55079a) (w 0x2c6428c83cb1592 0x105c20888ab161a 0x22d2286ca3d16f6 0x138c3308d270b4e)) (q (w 0x22e431080cd01a6 0xe3c43c4519891e 0x15442ab8d1f0e92 0x123c28c8c09162e) (w 0x2c3c17d88d30796 0x2c641e683dd07ae 0x104420388ab161a 0x22e43108a3d082e)))) (q (q (q (w 0x14665bd8ba50a1a 0x22dc59786611169 0x13a42758d27019e 0x32222d3c48f09c2) (w 0x2cbc45a848d1812 0x356645c88b70a0a 0x35763ea87c90be1 0x2e546a58c1d0416)) (q (w 0x354c0128b170796 0x138427389a10906 0x2e4c5ce8d591a4e 0xbec2d388d3146e) (w 0x5144558b0d1632 0x28f420b8411080e 0x143445c8b7b174a 0x15346aa41458a32))) (q (q (w 0x2dec28c8b0f028a 0x2cc20a2c8ab147a 0xdc4451450d88b6 0x2e5419b850c8a33) (w 0x51441988ab1aa6 0x13a42758ba51172 0x27745c98d27116e 0x143658c8b0d09c2)) (q (w 0x153c2aa84b51995 0x138451e850d082e 0x2f2404b450d961a 0x153c2aa8d2b08a6) (w 0x1434208809789c2 0x51451e8b0d1632 0x116c5388bba8a1b 0x29c669486a68b4f))))) (q (q (q (q (w 0x155c68f8bdb10f1 0x2c642a78555173a 0xf745d288b9147a 0x2cc6586850d07ae) (w 0x1d241bb83850a31 0x2c5c06788b90c42 0x12d4409887909c6 0x2e942ab854b1a3e)) (q (w 0x10441e5840705f6 0x105c4698b1907ae 0x14341ee8a3d1662 0x2d0c5ca4519961a) (w 0x20b469385b9116a 0x334069887909c6 0x22ac28c855102ea 0xf5c20883cb05f6))) (q (q (w 0x2cc420b88d31632 0x2c3428683dd147a 0x2f8c6a686e68a1b 0x1d265a4863c8a33) (w 0x22dc5ae85f90c96 0x1fce3f9864a9663 0x192a5a1c6630d59 0x1dc459d89d51006)) (q (w 0xac45e287ef0fc6 0x116c1e58d2707f6 0xe142b585a69007 0x5fc0bc88a310f2) (w 0x13ac26d804b11a6 0x104421b85530a32 0x22ac58c88030782 0x11bc45c81451066)))) (q (q (q (w 0x123445a8483091e 0x34da2d3cb0d147a 0x1fbc22588038e7e 0x2e7426d82a7178a) (w 0x104422980850a32 0x12342378b190782 0x2d2651e8b0d0906 0x2e7410282490dc1)) (q (w 0x8c33683d30f06 0x2cec2f886190c96 0x18f43f189b5165a 0x22b444d8adb14aa) (w 0x22ac0a2883308b6 0x349c1f08ca90c42 0x2c642d38b490796 0x20cc22d8b310906))) (q (q (w 0x22e431088ab028a 0x123445a8b17174a 0x14342378b0d147a 0xf5c26c85188b4f) (w 0x116c3108b310b4e 0x123424188b5162e 0x2c645d2850d08de 0x20cc4558a3d161a)) (q (w 0x2a4a286c8b9028a 0x188c31282ed045e 0x194404e85b3170e 0x29e43f186190c96) (w 0x277c5d78b5f0df6 0x226c52087370e7a 0xa9c22d88ad114a 0x3122d3c8a3049e)))))) (q (q (q (q (q (w 0x1dcc06c815d0592 0x1fe420687890dae 0x3b4331864b0fea 0x19042fc8623116e) (w 0x22b4452889b170e 0x36612782a708b6 0xbb4076c71d0f11 0x8143118625081a)) (q (w 0x186430e864b0ca2 0x1cfc5968b3b0522 0x294a336c7ef0fc6 0x19b41fd80d901d2) (w 0x169c042808908a6 0x22b444d88a3049e 0xb82044c3e1054e 0x1b0434283710632))) (q (q (w 0x349c35386af09ce 0x3662fb85f9116e 0x91c2d3c2b70ca1 0x2e1c3f1866d1676) (w 0x22d4456889b01b2 0x19b432040d9854e 0x224127866d8c3e 0x160443c80d91146)) (q (w 0x155c2a48ac90afa 0x11bc456889b0a66 0x116c24688b5091e 0x19b403a4089854e) (w 0x54c0bf88a3049e 0x14cc02680890aa6 0x22d423788ad1136 0x226153845b091a)))) (q (q (q (w 0xca43258b4b0629 0x36635386af0cc6 0x17dc5c387c50be1 0x82c37688b701b2) (w 0x3a426d8b93172a 0x234c025810f022a 0x22ac58c8b9d0112 0x11bc5d281451066)) (q (w 0x123458b88b5091e 0x12e2868b0d147a 0x115421c82a700e9 0x1840a9846f1a32) (w 0x154c0bf88a3049e 0x22d45d281451066 0xf74469848d162e 0xf2c2868ac9091e))) (q (q (w 0x2c34241804b07ae 0x12e5ce8b19147a 0xa9c320861f1881 0x29d43b487e508b6) (w 0x12c2a68547173a 0x2c3424688b5162e 0x28f40a288331156 0x138a025c50d174a)) (q (w 0x35542dc83dd088a 0x2c3457b854f0aa2 0x284c45b4075947a 0x234c66683cb01a6) (w 0xf341ee83d71aa6 0x1d42088d55172a 0x2c6457b854f0aa2 0x143451e88ab161a))))) (q (q (q (q (w 0x2edc3db40758096 0x34ac20085b31a96 0x15f41eb84e109d6 0x116c03a85571592) (w 0x22ac51e8b0d1632 0x12c28681451066 0x2752025c8b1173a 0x5f446940758ee2)) (q (w 0x222c5f6892702fe 0x25dc0a985571a3e 0x11345cb85550a9e 0x2c642748bd707ae) (w 0x12c2cd8a3d161a 0x314a044cba5173a 0x5fc4698bc91a56 0x2c3458c854b019a))) (q (q (w 0x2e4a0a2c089147a 0x2774222c975155e 0x13845ca84eb1a4e 0x155420b844d1aa6) (w 0x28f45868b19085a 0x224074804b0b36 0x143604988d2889b 0x34ac04b84531792)) (q (w 0x3345868b1909ba 0x113451e854b0112 0x222c5f68976812f 0x13841eb8d1f1592) (w 0x155c0a28927012e 0x166c51e8b0d1632 0x54c5d28b9d0096 0x349c2224097889a)))) (q (q (q (w 0x2e54629810f09d6 0x153c6a988d30822 0x1134066809715ee 0x2c3458c808901d2) (w 0x226025859b147a 0x187c3108bf912ed 0x27a45b0864a812f 0x268c225863e828b)) (q (w 0x114c5e58c67010a 0x1b1c14186330872 0x198c332897718b6 0x25d44dc8097028a) (w 0x166c4b9848308de 0x136c26c84eb0096 0x2c5c5d28b9d0a9a 0x2c3451e8089091a))) (q (q (w 0x2cdc5ca4145961e 0xca417f80090692 0x112c31f85f70d52 0x319c04288451346) (w 0x10e431784531796 0x11bc36186c70c3e 0x153426d84d912e6 0x2242468b17173a)) (q (w 0x2c646938b0f147a 0x2c340a2804b0b36 0x3ac16080c4888b 0x1dcc38e86d701b6) (w 0x10340bd87891116 0x93c1288249124e 0x24ec29986170c32 0x25cc23788d112d6))))))) (q (q (q (q (q (w 0x2e740a9804b0b36 0x2242468b17174a 0x1fe45878b0d147a 0x3102062c7f7174e) (w 0x17ec062861f0c6e 0x1fec3b88b0f0bfa 0x82c1928b9481b7 0x282406d85f10402)) (q (w 0x198c352864b0fee 0x136c4b9846f088a 0x2242468b17173a 0x106c0098b0f147a) (w 0x12c2cd8b191a4e 0x2c340a2851b1726 0x17c4144861881b7 0x2c945048ba70c7e))) (q (q (w 0x8041058218888b 0x319a10ccb9d161e 0x18fc31e89a308aa 0x8642f889b50fc6) (w 0x11143fb86510572 0x12c2cd897308de 0x123458b8ba5173a 0x2c3c5868a3d0112)) (q (w 0x18643e982908897 0x1df4370829d0492 0xae4176866b0432 0x17ec06286510c96) (w 0x25dc310844b0bfa 0x146c20d8b9301b6 0x2c6400981451a4e 0x11bc468896b1276)))) (q (q (q (w 0x136c025859b12e6 0x2c5c5d28b9d0a9a 0x2c3451e8089091a 0x2ecc36440c5961e) (w 0x1b8c14989770e6e 0x118442289a30116 0xfe412783cb0872 0x5e422989271116)) (q (w 0x314469806702fe 0x2c645878b9d174a 0x120c247804b0b36 0x15340a98b0d09b2) (w 0x154a062ca3d0112 0x36e0628a3d089e 0xdc30b82011ab9 0x234c20089b9012e))) (q (q (w 0x104420b83cb1a4e 0x2c5c06d8553080e 0x2c640628ba5161e 0x1234247804b0b36) (w 0x136c26c8a3d0906 0x25da04bc089161a 0xddc30f86630d8a 0xd9430c864b178a)) (q (w 0x2a345d78b5f0fc6 0x93c149873713be 0x224246897308de 0x12c2cd8b0d147a) (w 0x2c2c06c8974818b 0x5fc6a98b950416 0x268c04580c5124e 0x11541fd8465108a))))) (q (q (q (q (w 0x224246897308de 0x2e74025859b147a 0xf5c27380e902a6 0xac68740db961a) (w 0x139c06d814588a6 0x28f4044848f07ae 0x137c0a240db961a 0x2c3451e8089091e)) (q (w 0x2ea46638976828b 0x187c1278b8d0c32 0x5e422189271116 0xf74469806102fe) (w 0x123c237814509ce 0xf2c0a98b9d12e6 0x2e942468b1701b6 0x120c04b8553161e))) (q (q (w 0x2c6451e8b0d0112 0x1ba20a2c04b0b36 0x5fc6a98b950416 0x3a404580c5124e) (w 0x118427388451346 0xf2c0a284550892 0x2e940a98b1701b6 0x2c642a98b0f173a)) (q (w 0x120c246804b0b36 0x25c51e8b0d0112 0x25da06dc447018b 0x2ebc53a8145983a) (w 0x2c5c10585f10f8e 0x10142fb8b0f173a 0x354c0128b9501b6 0xf2c46983d709ce)))) (q (w 0x104420b854d174a 0x2c6404b80c5080e 0x12344b98483091e 0x166c5868a3d0112) (w 0x978096 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(20,62871485144761566481203340),(37,15033163806),(58,29058596881),(64,544755278406032920444406988938),(68,15034105951),(75,15034187871),(97,770094),(99,121508115734677),(100,116560246309013),(108,5050894460773731803735194545209366),(118,12212194965348715659298),(162,109417084843002236905455690),(199,68457777383735339923533166140278956061),(200,103367400751576146292432918),(205,9335174022963675136160),(214,121508719665298),(236,80273610948643),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,194621209362531),(264,10846928735012546469894),(265,10847144907794660253702),(266,10847144912192706764806),(268,1008904183132971047),(269,11275657350),(288,136905573990569),(298,2028384577127457100133599765872650),(299,10994736874783114616842),(300,10994736881380184383498),(302,12483657899),(303,11544125578),(304,12483649674),(346,1450128),(347,102815746965555),(357,14757656497436332810258),(358,11289920813158069854226),(359,11289920815357093109778),(367,837769598330101906),(368,1089971177462849682),(369,1089973376486105234),(381,227),(387,1135041812513849533),(417,2434136757675242939008448914014232),(462,103367400751576146292432966),(479,14499591248083033849922),(489,1468220762355195910),(490,846849518089057878094811643976),(516,1094495120471548105),(518,1486237360156401674),(519,32039338462675541940101126),(522,990912328303329419),(527,1630361895557636173),(534,120410617782426),(535,1121520016703463627),(546,128452353312716612721983535),(568,133605763907630),(571,11326598117525976858630),(574,916177787583101432530488442964),(575,12470512451469814947858),(576,12470512453668838203410),(597,1288077324264357913),(611,114362766901263),(614,1842027226665984034),(626,972895730300797011),(646,8264798950291665895519),(652,76171514204266814009671880),(656,1121521666105114777),(667,123616354679158742481960994),(669,1094493471136882835),(695,2515266406971510306941989988876316),(721,14610253704175035269150),(723,111832538162333372799270994),(741,194620672491619),(742,194621209395299),(743,136355885244595),(744,1117027414004367540),(745,1982691),(768,13208413748962376736809),(771,13282196222757367775272),(773,16644907208),(774,16644907176),(775,15638003880),(790,544988887534731320),(792,16913375436),(793,15906472108),(823,63144820480378256014618095235520495650),(824,1657393389329055821),(825,13724918087124272185396),(826,13724936101522781667380),(827,13724936103172250435636),(832,1139544311555596466),(836,1135041812513849524),(837,1135043461982617785),(838,1135043461982617780),(871,3539038),(872,14351864145614343323654),(873,1661896989761962044),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(882,299613832073013721411117850646),(883,1121530462936432840),(885,3547451),(886,299613832073013720859885617169),(888,3252489),(890,3350797),(892,544992186069614648),(893,3514641),(894,3547409),(895,14499591230488700059682),(896,3186967),(901,1094498968359362743),(902,3416349),(903,3547421),(904,3383583),(908,963869287847886934),(909,3547423),(911,14794739135668052885538),(912,3187043),(913,3187015),(914,3186983),(915,120960977158283),(916,3186987),(919,3219787),(920,2150183021712667094620374800023562),(922,1860013037537509390),(925,2482270),(927,3547439),(928,3186995),(929,1666430276136091730),(931,1089990971155439762),(932,203966655561808),(934,13577290083641479004199),(936,1089988771796639923),(937,3547447),(938,614054529363309102598229131288),(939,1026944424931451080),(940,423371354281492506),(941,309520072913279406173699104797),(943,14020088512500852293692),(946,80273610948675),(952,3547457),(953,14647165200672710262850),(954,2028448957264014187361744988487686),(955,3318099),(956,14942313105852063088706),(957,80273610948709),(958,15052993570294320398402),(959,80273610948638),(962,1414162721406165018),(963,80273610948710),(966,12433555911827564068930),(968,3187027),(970,1089951383434608754),(971,14020088512500852416604),(972,3383639),(973,3449175),(974,3514711),(977,3383643),(978,563008783602286640),(979,3514715),(980,15906545836),(982,702641815480746012),(983,1116972981198831736),(986,29319919527920164951179286),(988,194070782279728),(989,80273610948714),(991,136355885326525),(994,3023207),(996,3449191),(997,125359426797777),(999,13318999609771288756258),(1000,3023211),(1003,972895731106586827),(1005,3023121),(1008,1288077325875011610),(1012,11584825526706189361181),(1013,59380607991888),(1016,15237533085669964701778),(1017,1616856045618741330),(1025,1950150451093954574),(1028,1896081971361808440),(1029,824256599552082054),(1032,122408203798455938494070850),(1033,133605831188693),(1035,1121521666642092241),(1036,118761685926097),(1040,563003285842821151),(1041,53332622934096),(1042,175925551824921),(1043,3440734),(1044,3473502),(1045,2809950),(1046,133605831123122),(1051,1414162721943052317),(1052,1855549574715605080),(1069,684627416971264024),(1070,1135041812513890484),(1086,16376553682),(1102,13872496542763148877873),(1103,76171514204269013099806900),(1117,931005871208383140415272714336),(1118,36574286156395327020269648),(1120,819735405792378934),(1122,837749804301860922),(1123,4612231017761222754398),(1125,14315123807345938333762),(1127,981864992377716826),(1131,11275657353),(1132,125903880405126),(1134,8412526043962317013138),(1136,9003105606939157643476),(1138,118761685434503),(1140,14161469587),(1142,1135006073687965820),(1147,2150183023526277184971203076702218),(1148,57128644878783260614418486),(1232,1094495120471548102),(1233,123154966773809),(1234,13429788191944845393964),(1235,1179697),(1236,196819561537603),(1237,196819561537571),(1238,1026940026280878284),(1239,118761685925959),(1240,1657403835830558800),(1241,11142049619144025038865),(1242,3383655),(1243,2629919),(1244,136354475090016),(1245,1117015863091576921),(1246,684613670861021273),(1247,6308724784),(1248,1288079525166702614),(1249,86447346669393527331102742),(1250,94017909022854),(1251,846779546229465235),(1252,29058596912),(1253,3468240113826888073230),(1254,1013428126947156118),(1255,3449209),(1256,544992185666699312),(1257,3088753),(1258,21475295249),(1259,8264979067335235330075),(1260,9187505490932929306824),(1261,299616551602710026367843614734),(1262,1026940026482163865),(1263,3383599),(1264,3837359668178394152977),(1265,1697910392141611096),(1266,36573806509522562973106201),(1267,1585320401054597151),(1268,1693419988130259032),(1269,2892063),(1270,3506270),(1271,544988887534665776),(1272,51679127060494),(1273,3383390),(1274,544992735825428536),(1275,36573843362457421347078166),(1276,53332622934104),(1277,53332622901328),(1278,4464634540025912688710),(1279,3383611),(1280,79171683098705),(1281,79171347423262),(1282,2028448957264014187371642338213922),(1283,544999332895195192),(1284,3481959),(1285,1914086473058533414),(1286,8412728729038447386824),(1287,544999333499224152),(1288,2629935),(1290,1094495670428688586),(1291,8412728728488691105946),(1292,199568609050672),(1293,544992186069549104),(1294,125358554357905),(1295,1094475876802961555),(1296,11142297321521979711530),(1297,51681006321693),(1298,67705159047158402937864206),(1299,1094478076094898346),(1300,21475295279),(1301,423369154989801494),(1302,2482463),(1303,101167351095319),(1304,108205613165563492789141574),(1305,1585320401457315857),(1306,1116992766971658265),(1307,8412683683694915035271),(1308,10551960998558575091726),(1309,71335035919336430130815115),(1310,15034171487),(1311,11142315338119512449038),(1312,11142671148878353645582),(1313,13577348622738778431536),(1314,15200662105624205197360),(1315,1094477525801844870),(1316,282280554095039643588122443794),(1317,1396182408629731366),(1318,1441220604195176496),(1319,837771247731761298),(1320,109962371203209),(1321,118211527385238),(1323,4464598511777978187824),(1324,37783396456964790304571440),(1325,1364642366220353550),(1326,12416630951),(1327,139104596893867),(1328,1445688469694529562),(1329,1445688469694595114),(1330,247617025176164643819313709072),(1331,2028478672963555933725056765018140),(1332,1121523864993988761),(1333,1121523865665077401),(1334,1139547611231568050),(1335,3468258128225397555214),(1336,76171514204269013838307544),(1337,963850593868234838),(1339,55314591967526261657600136),(1340,3514721),(1341,3579091739248066789424),(1342,37782510954695859483664432),(1343,3449143),(1344,29319919527915763146113046),(1345,3121473),(1346,14631485535),(1347,707150362641645626),(1348,3579082731499056414746),(1349,11621872155385632800794),(1350,3416379),(1351,1134987379708313724),(1352,1008886590141939808),(1354,1026944424931451089),(1355,1139536065151565984),(1356,16617155289764583561958767352223170594),(1357,1139536065151107225),(1358,1139536065151606984),(1359,139102919434394),(1360,3481903),(1361,1914056233065955342),(1362,1445681871819423758),(1363,1396217593001721878),(1364,1914056233065988110),(1365,138552827412575),(1366,3383607),(1368,544999332492312632),(1369,29058629680),(1370,252231819058348054),(1371,1445686270402805782),(1372,199018786103370),(1373,1292563883072208918),(1374,16980418780),(1375,2810143),(1376,122105972384090723415695394),(1377,28411823044005510452002830),(1378,423364756406321166),(1379,1117010367546572857),(1380,1139536064883155144),(1381,9150593984536427307062),(1382,3416445),(1383,3514655),(1384,1121530462063755417),(1385,1117015865104793657),(1386,16980418748),(1387,1139547611231617208),(1388,9335174031210012147865),(1389,15033163863),(1390,16309330098),(1391,103366643826827),(1392,1589797059895279630),(1393,986407080079573139),(1394,824241204979908742),(1395,1400652473420890154),(1396,1139547611231699122),(1397,270242369075724302),(1398,3416411),(1399,36572035410387666129330190),(1400,1139547611231748312),(1401,14362075182),(1402,15369683039),(1403,120960977617035),(1404,981847947531182163),(1405,138548934582331),(1406,68725785362461),(1407,102265051201597),(1408,14020088505352482938909),(1409,138548934950973),(1410,136354072559711),(1411,1612355193964904486),(1412,136353804124255),(1414,15034138719),(1415,15033221215),(1416,63228831621150),(1417,133047819984926),(1418,1008869545362612320),(1419,1089994262038995039),(1420,15369764959),(1421,8265123215508995563547),(1422,16309330130),(1423,28411527860064937010446350),(1424,16711983288),(1425,842274297670213779),(1426,3481969),(1427,2535600814893068716180202670424098),(1428,9298167939323382202461),(1429,123159598211216),(1430,3383659),(1431,37783396492995787353686090),(1433,94905289007684416478355482),(1434,175925618925585),(1435,3800281511003024400398),(1436,3449203),(1437,3383667),(1438,1117027414004408500),(1439,7932847631706153353351),(1440,563013731270197277),(1441,1121523865061097589),(1442,981884780365078567),(1443,12416508038),(1446,1445724207043969072),(1447,102816753819802),(1448,27649343544),(1449,270248416591085594),(1450,16616688732438838669006218255830958086),(1451,2028404384168011861222355525255174),(1452,2170465435547780508135207559380998),(1453,13872496542762679066649),(1454,1135043453391888414),(1455,3416435),(1457,27649343536),(1458,136346555850807),(1459,1630414672786972770),(1460,270242369075757070),(1461,828762946816860199),(1462,13651153631026661179442),(1463,32342381569822541354450958),(1464,2580783),(1465,9298167940976341516444),(1466,136349642858551),(1467,1116994970223206443),(1468,14020088496554242351149),(1470,11142297321521912561678),(1471,13208332681418425950255),(1472,3121467),(1473,8264943079224374984762),(1474,175929981067312),(1475,1657381843986931729),(1476,1693419987257720888),(1477,175930250043445),(1478,309517654766519280688571850778),(1479,24763629616),(1480,96723400612530075793555512),(1482,123157516902454),(1483,9335079442422691348680),(1484,114362498007115),(1485,136903694131305),(1486,15033163822),(1487,1008885487811026959),(1488,16616688715106468934918845048620662790),(1489,8412701696994047139994),(1490,15033253983),(1491,3481963),(1493,1711543788650594357),(1494,11585073225236054728730),(1495,3416427),(1496,1103514963975757970),(1498,1950091627960090666),(1500,1026944424797208736),(1501,1711436585058926652),(1502,8412728725739308417174),(1503,118761685852310),(1504,123709488177302),(1505,1094495120404332698),(1506,1657393389530382384),(1507,1026942225639637192),(1509,114362766647431),(1510,118211594494102),(1511,2842911),(1512,100617260548230),(1513,1103507267595632840),(1514,1026944424662982860),(1515,118211594076295),(1516,1121521666642092236),(1518,1116994424494465176),(1519,37783396492985340583673906),(1520,1026942225236975816),(1522,124528546871701758588715056),(1523,123708749971502),(1524,14315123789751940145186),(1525,9335079442422691332250),(1526,37782879880552540019073050),(1527,1094477526070509718),(1528,175925820325917),(1529,76472970796834135580672172),(1530,1094477526070542490),(1531,123709823721632),(1532,9335169527061367455961),(1533,1117015867454570701),(1534,981902376712265752),(1535,562982392235900954),(1536,1103503417425625244),(1537,10551947485560669921311),(1538,1094495120471548054),(1539,9335151503315935338700),(1540,1094498968963555482),(1541,1139544861244612796),(1542,819734300642762767),(1543,1026944424931295389),(1544,8154384215269987958920),(1545,4612231017210527285304),(1546,423388948615282714),(1547,104576695506072249255059485),(1548,12765709902292852490266),(1549,7505387856700126030729720984199195),(1550,1630371791766306890),(1551,1026944424662892697),(1552,3579064711049407315990),(1553,10551960980964509982742),(1554,8296213658008971232580548327227402),(1555,68725987041368),(1556,3407966),(1557,1099011914909311159),(1558,1657384043413250121),(1559,51679127093270),(1560,102815746965565),(1561,121502545199192),(1562,11879637126),(1563,423371354281426970),(1564,3121246),(1565,423388396711567382),(1566,563003286044213277),(1567,8412728726288929980573),(1569,563013732344250460),(1570,123617277192007761833295906),(1571,423370803921633306),(1572,36574286174413574424428624),(1573,238052656480285),(1574,1094477526070411402),(1575,202324166148200),(1576,29319919523416563444482077),(1577,118761685926023),(1578,102816283836554),(1579,118211594469465),(1580,9187577552375861928136),(1581,9335169527061367455956),(1582,1121520017039089872),(1583,6308692016),(1584,851282596369686674),(1585,9298276040561604878514),(1586,101167352135848),(1587,968388282651123847),(1588,103366643630131),(1589,14161502355),(1590,130307229155533),(1591,14905419600110645796898),(1592,1612355193965133894),(1593,12064621030353373036610),(1594,950360688727310483),(1595,1661896989761962076),(1596,1103484725191131290),(1597,1139547611231781084),(1598,11584965138294637936671),(1599,972895731106103367),(1600,616567892451799556822761136297),(1601,128108407095463),(1602,819754099772031030),(1603,123709354016928),(1604,76171477315282266889027794),(1605,981904030141407383),(1606,123617129618052973133660194),(1607,534854176828931903333271257224),(1608,1089990971088363721),(1609,986403780672577675),(1610,11437373169657520209951),(1611,133605831155925),(1612,14630510638),(1613,846779546229637291),(1614,9335151509363786260680),(1615,309514329740868480890179018769),(1616,101167352135815),(1617,2629726),(1618,114362766442567),(1619,123708816728209),(1621,145657470096019569166547312004427082432546),(1622,100615380738099),(1623,981904030141407378),(1624,1139531665762771132),(1625,1139544860908757171),(1626,120960977551507),(1627,6308724792),(1628,1139531666299707580),(1629,511805285337479959051515661745160391819330),(1630,8412728726835262857361),(1631,12684345392),(1632,2535571101611267883558907536539682),(1633,252561531298705554139634548742),(1634,139104597278924),(1636,1067478470241165512),(1638,9335174022963339559112),(1639,423386195809222681),(1640,120960977551387),(1641,120960976511003),(1642,120960976576587),(1643,118761685434451),(1644,114857140314784724117061689),(1645,68725785452592),(1646,57179973845040),(1647,57179973812272),(1648,968389378673074311),(1649,544992185666699311),(1650,1139536064882999453),(1651,1896081971361931352),(1652,1121529912375042229),(1653,1711436585663029340),(1654,819735406262214710),(1655,8929206035155875692742),(1656,601707171482019217629267410998),(1657,1139544311555875029),(1658,972895730301067417),(1659,103366643761299),(1660,122105972343534686665277474),(1661,6937420966373282454330931436748870),(1662,92484965279565451658190866),(1663,9334903784442889977994),(1664,1094495670428213395),(1665,1288079523287638030),(1666,12987070831177568550941),(1667,8929066404872709161106),(1668,8412683688093364576391),(1669,1396214294534086678),(1670,27649310768),(1672,8929215044004330766538),(1673,67707852753721205614649399),(1674,114852565094394337404878905),(1675,118761684885527),(1677,1094477526137757862),(1678,13761721467540317995042),(1679,1026942225773822109),(1680,9187577545774496686231),(1681,8929061901822569136274),(1682,21476352048),(1683,1121521666105204940),(1685,125359158403281),(1686,47525417897482564647499574857294815246),(1687,175930249535544),(1688,68916852369334729294020762),(1689,175930249535536),(1690,1139547610493149365),(1692,76171514204266814009647305),(1693,8929215044004330766411),(1694,12212041833064035336198),(1695,522480785271013458),(1696,842273746773524627),(1697,1094498968963268755),(1698,85218459639830),(1699,1121523865061089449),(1700,65288783422205408773849233),(1703,1139544862049927341),(1704,130306826453197),(1705,1008906931979501663),(1707,1026942225304133832),(1709,1094478076094898330),(1712,8929215044004330766541),(1715,1139547610224984277),(1717,10551960996359283400718),(1718,80274080784430),(1719,282280554205729115229634494482),(1722,2434178864865468816033824912195636),(1724,1026942225639629000),(1725,517249969341432039186687935647780430217282),(1726,1094493471136735379),(1727,1121529913046376658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e741278d07124d 0x1234247804b0b36 0x22404b8549161a 0x1a9a062c247147a) (w 0x198c2fb89b91a4e 0x2d7c3e4864b0be2 0x2145be87370e72 0x2a7c56483d708a6)) (q (w 0x12344b9846f1632 0x82c025859b0a92 0x25c2a38b0f173a 0x36e5868a3d0112) (w 0xa5c2fa80851949 0x1f643ea873f0f92 0x36c4bb86210c32 0x12c2cd8309018a))) (q (q (w 0x151c5878b9d0416 0x25c451e8089012e 0x28ea062c04b0b36 0xd246a986bf0d82) (w 0x34d435784e70d4e 0x2a7c2fb89b91a4e 0x2b241eb80890a92 0x2c3404b8b19147a)) (q (w 0x2e0a06dc04b0b36 0x1944123824f0572 0x1cfc5af82970803 0x11bc2f887cd0f8e) (w 0x2e9404b854912e6 0x1234025859b162e 0x2c3c5868a3d0112 0x268c51f89268897)))) (q (q (q (w 0x354c034809306ea 0x2d7c32882b90432 0x11bc3e687c70e7e 0x2e9404b854912e6) (w 0x28f4044848d162e 0x166c0428b0f161a 0x1fea10ccb9d0096 0xb041bb86511566)) (q (w 0x249c37086d506e6 0x93c12482510512 0x23444b5893b048e 0x2e942a4897308de) (w 0x2c34044848d162e 0x12c2cd8097147a 0xb06587820d040a 0x22424780950a19))) (q (q (w 0x632226cb0d147a 0x1c3402d805101ba 0x1cdc20683bf0dc2 0xa4c5b784210c4a) (w 0xb0422689a3144a 0xf4c3c087830e5e 0x81410682190bde 0x2145ce80db0896)) (q (w 0xf841eb888b08a6 0x2b6c58c8ac90b02 0x23444b5893b0a66 0x3145ca8ba50aae) (w 0x1234025859b162e 0x22404b8547161e 0x249a028cb0d147a 0x91c12787f70b4e))))) (q (q (q (q (w 0x25cc2378a25088a 0x2c5c5d280970a92 0x224246804b0b36 0x2e745878b0d147a) (w 0x1fea02dc44d010a 0xae419486511896 0x320206dc327064a 0x2f2c10d81f50d12)) (q (w 0x145c2bf888b01b6 0x26e453884db1a4e 0x11bc58c805b0bee 0x3145ca89730906) (w 0x1884587848d162e 0x151c5d2805112ee 0x2245868a3d012e 0x207202dc04b0b36))) (q (q (w 0x18843cb80c5888a 0x136428c89751372 0x2e7402d845307ae 0x155c4b984831632) (w 0x2c3c2468b17174a 0x28f404480970a8e 0x166c0288977161a 0x1d43fd40518096)) (q (w 0x1a9c19486630c96 0x11bc32189b90d5e 0xfec695845512e6 0x2c5c23288451346) (w 0x10dc1e58b0f091a 0x224241809700a2 0x12c2cd8b19147a 0x1004149405b961a)))) (q (q (q (w 0x1fbc3f1873f1676 0x2c3c5d28b1700b6 0x11bc5ce89a30116 0x21142a4848d12e6) (w 0x25c21b83cb08ca 0x28f458680890906 0x12c2cd80511632 0x14653083ac8097)) (q (w 0x9ec02dc2f90749 0x2261988ab480eb 0x79a04bcab7075d 0x12bc6ab40db819e) (w 0xb7a06ec5550aa6 0x636330865705fa 0x198210cc6270d71 0xbf433042c1891a))) (q (q (w 0x2d5a200c48d0cae 0xb7c330444b84ce 0x34c2226c48d0802 0x13a4271842d07e6) (w 0xac45a68d32889f 0x25e19880968a1b 0xeb22d3cb7106c9 0x344c48845b386fa)) (q (w 0x2f5c25684e68b73 0xb8c190462787ba 0x348c10d81f50466 0x1b8e4f489748cdb) (w 0x836106820516ad 0x1b1c362843d0b21 0x1c362e4864a8dd3 0xada38ec2a71079)))))) (q (q (q (q (q (w 0xade1488317048e 0x17dc33186d30c7d 0x261a369c6af0d56 0x1ca436c472f9642) (w 0xec463983d28e6f 0x1f1e5af864e8e73 0xc423e6c73f0521 0xa9441247d3858a)) (q (w 0x1fd650882908fb3 0x1fe61db85d716ad 0x139a40ecd3d0819 0xc1a412c3ff07ea) (w 0xa1403948d38d82 0xb46914a1184f2 0x199434d4a138cda 0x28f629884e2944b))) (q (q (w 0x1ca52ac2a31a65 0x33fc1b84a61848e 0x2a4e22a864094eb 0x324c24b84af0aa5) (w 0x2ace2578496955f 0x219255ac20b12dd 0x12245f54adb8682 0x32e45f54b0b8796)) (q (w 0xa42586c3c30af2 0x12dc3544b0f8402 0xaec1c08360962f 0x170c2c287ca8703) (w 0x2cc631786c89633 0x12c2df88170b81 0x2d2e1fa83de9693 0x8525a6c6210d71)))) (q (q (q (w 0xf7a5b0c6d50e56 0x13e44e84b6f87e6 0x172432649d18682 0x2dee33c8c2a96e3) (w 0x244239dc73b052d 0x2ed43674ab5956a 0x1e525c9c37f1707 0x2e564c1800d0012)) (q (w 0x2e762a484af0931 0x22bc004800d0efd 0x17425d2c8af001e 0x2ea636486c50976) (w 0x1a2e32c882d0d15 0x12524f1c9e30d39 0x353c3614bb3895e 0x15742af8898976b))) (q (q (w 0x259c2828866976f 0x279622d89e49793 0x28f2243c4870795 0x28f61e083c70932) (w 0x2edc444856b12d1 0x2f8e332899497b7 0x31064298665109d 0x245a639c06906e5)) (q (w 0x10f43194c818b92 0xf041e185929953 0x2ca65ed8b28998f 0x1b1a665c6211165) (w 0x45a654c6c51952 0xf2a67fc4e318a6 0x1642234c46908d6 0x339421b8a9d1592))))) (q (q (q (q (w 0xffc6414d0f8976 0x1aba689c6a90d56 0x1a2425b83c31906 0x109454c4d199a26) (w 0x18f4135822505de 0x2a6631f86b90d6e 0x5e1f780170071 0x34a604980950efd)) (q (w 0xa94698c5f90c7d 0x174e32985d29a6f 0x194e17380bb19f9 0x1b2267ec7230db1) (w 0x602687c6c51a1e 0x2ce43284d3d80de 0x169402589f89a97 0x30a45d786189a9b))) (q (q (w 0x354e58988b09a9f 0x15426aac2991391 0x1fcc2f74d5782f6 0x1fae31087ea8fe7) (w 0x22a26acc24f0c31 0x200433a4d5d8aba 0x358e1988c5e9abf 0x282e2e48a0b1051)) (q (w 0x359627984f910d1 0x359443a84f512e9 0x252c28288649acb 0x195406b82e29ad3) (w 0x35a44ab4d7185fa 0x13d44b94d699aca 0xbec3304d7390e6 0xc7c06782e29aef)))) (q (q (q (w 0x11542dd4d81864a 0x160c31986cc9b07 0xfd435746cd878e 0xb541b84d8589c2) (w 0x13ac3578d6885ab 0x285e2bb8a169b0f 0x5426c4cbd50b85 0x23436f4d8b81c2)) (q (w 0xd346c54d8d8efa 0x136c6454d8f8a42 0x234e25d88d29917 0x320a5cec0d51739) (w 0x88c00b4c838bc2 0x88e00788dc802f 0x305a0c8c59d0321 0x167c51c48dd8b3e))) (q (q (w 0x305e2d08d6a9473 0x1fe26b5c59b13d9 0x145c6c247f983c2 0x322658e8c889b0b) (w 0x35d26b3c3c91acd 0xf245864d758bba 0x344e5908d12961b 0x363a64fc597193d)) (q (w 0x176c6604d8f83fa 0x29f62cb8a7c9983 0x832593c5d9164d 0x1684612420d83b6) (w 0x333e2d08cce984b 0x46e08d80070239 0x324208ec59d0739 0x165c628439d8a2e))))))) (q (q (q (q (q (q (w 0x167613c86328a2f 0x24636b86f70121 0x1bde037854b0831 0x3146416868d0cb1) (w 0x602670c02b19c1 0x248a6c8c005000e 0x21840a98ccf07ae 0x1542667c8a303a2)) (q (w 0x9bc5024d938aae 0x365e2e485f09b2b 0x86a6ccc6231409 0x19826cdc2e3000e) (w 0x17e44cf4d9d81aa 0x2b2420a4d9f9326 0x1cac10844159616 0x181e3e786069617))) (q (q (w 0x266a3e7cc770c7d 0x265a63bc98f0bf2 0x1eba6d0c98d0bf2 0x261c004800d001e) (w 0x256c0c8894a9b47 0x19944ac4da592e6 0x19726d4c9551b4f 0x444190465d8cc6)) (q (w 0x36b616c868a9b57 0x262a325c4750c95 0x36be4c389830cca 0x1ebc54786651729) (w 0x36bc004800d001e 0x1f6e3ed809c9b63 0x24006800f03d1 0xb441114db38bbe)))) (q (q (q (w 0x36de00781e29b6b 0x9526dcc4b10d11 0x1c7c3b0425584ce 0x10445ec85ba8ec3) (w 0x246c332891c9b77 0xdcc03781829b7b 0x3cc0c84dbf99ee 0x370e25d85189b83)) (q (w 0x195a6e2c5f90d35 0x12346294dc7891a 0x55c0aa86de9b93 0x372e0bd855282af) (w 0xdca6e6c38f1775 0x373e1ba8db5072e 0xc826e8c0330649 0x374e16c8d1b0062))) (q (q (w 0xc410b8db50641 0x375e266877c9bab 0xac06680670efd 0x173c5ce86c69bb3) (w 0x13a41f98bc69bb7 0x13e40c84bc789c6 0x2ea43d485d09bbb 0x152c6df47a99952)) (q (w 0x354e6a9864c8a97 0x377e016802b0649 0x37861fd83f90d5d 0x4626f1c3d908a5) (w 0x1a226f2c5130a4e 0xdd2344c2d905a2 0x3341904de7819a 0x215a6f4c2d706da))))) (q (q (q (q (w 0xa9c4194deb8222 0x37be37f8b0a9bdb 0x364a6f8c4070aa9 0x30e43af4d9388de) (w 0x2c4c2fc85f08ebf 0x37ce08a83249873 0x330459384f70d31 0x17e406286b89beb)) (q (w 0x27da062c6210cca 0x27de19b84f901ea 0xdc26fbc2c50625 0x31e46154df9872a) (w 0x21942d0885698f3 0x12c2b98d889bf7 0x37fe04981d29bfb 0x151c229802b10b6))) (q (q (w 0x37f45e084e101a2 0xf2c6fd8bd507ae 0x21b42bb85710ae6 0x2dd459b4dfd8096) (w 0x219c2cf8856966f 0x33726fecdfd1c03 0x21d42fc838f0562 0x2ff443b8c5910aa)) (q (w 0x2a7425d8585105e 0x118c3e58467152a 0x21b44378dfd08aa 0x2a941d44bfd8096) (w 0x3c00481e4954b 0x37f60ac888899bb 0x37f2701c6790d51 0x3c44324dfd82d6)))) (q (q (q (w 0x93c48c4e058202 0x157c4674e079212 0x2a42704c7ad1522 0x2a46006800f0012) (w 0x382e0b0816b10f1 0x248a706c15b1105 0x383e43088a301e6 0x381442f80f31219)) (q (w 0x82c078886e9c23 0xa4c5168a389c27 0x38560068010945b 0x1e1a548c96d1521) (w 0x25ec006800f0012 0x2e560078b949c2f 0x1b3a516c08b1459 0x82c4c847cd8f9a))) (q (q (w 0x12342274e19923a 0xfc41fc89a0889f 0x211415183ac87e3 0x387608083149c37) (w 0xa5414880550895 0x38864d2863e9c3f 0x2e3e1528b8f1a6d 0xeb2711c7f50751)) (q (w 0xcc41d54e25854a 0x38a66ea83249c4f 0x7aa715c2c3062d 0x38b62ee822105e2) (w 0x272a6d2c79d1b49 0x1b1a717c2a30116 0x25644a488870b02 0x17942f086a69c63)))))) (q (q (q (q (q (w 0x38d611c82b29c67 0xaca71bc6211ab1 0x38e605780ab0476 0x2f7262fc33318bd) (w 0x22c0e24bdd83f2 0x93c5164e3b82d6 0x210404588a6945b 0x38fe2b187789c7b)) (q (w 0x3112720c3410755 0x115c3384c458712 0x390e26688008ce3 0x1df2722c05504b1) (w 0x19ca723c5670ac6 0xa52721c2f11c86 0x38fa722c2911c8a 0x4341924e3f8ace))) (q (q (w 0x392e15288f49c93 0x7fa726c6451b01 0x6c10a4e4f8f82 0xb52728c2910526) (w 0x7c10942d582e6 0xdec1bc8c8c8427 0x323615283ad1452 0x29ca729c17314e5)) (q (w 0x1c9472842d585aa 0x12a44f44e558db2 0x13ec39289f91ca2 0x1b3c3be86d90e7e) (w 0xeb41278c8d06f6 0x3236514833f0676 0x3302728cba70c31 0x187272bc4fb0a02)))) (q (q (q (w 0x27fc596836519a6 0x39660b386d099a7 0x221a72dc5270d55 0x18846a74e5d82b2) (w 0x397e2cd8cb69a9f 0xd8a730c41d0ef9 0x170a0decdf7037a 0xac44204e6388ce)) (q (w 0x32f665e8e629ccb 0x170c2df858508d1 0x39a60e88e629ccf 0xb1455689ff0379) (w 0x30ba0deccb716a2 0x1252735c759061a 0x3582736c661105a 0x1b426b0c3c70ae6))) (q (q (w 0x117c60f4e6f81fa 0x39ce2df8e718b82 0x307a6ebc4571bad 0x1f2c2dd4e758872) (w 0x39e60e68a9a9cef 0x1b6273dc4a30ced 0x74473247258e4a 0x30a41d6804b1536)) (q (w 0x27fc3b38a8d129e 0xb14453815906c6 0x39961be890d12aa 0x39f602585751509) (w 0x2b661948ad9158d 0x6e273fc4690b89 0x12dc3634e818972 0x3a1622d86409d07))))) (q (q (q (q (w 0x16fc2e0851f08d1 0x3a1e33c86c68a3f 0x71a744c2c50eb1 0x59c368808f01fa) (w 0x39ac5f48acf02c6 0x39ae72f89bf1ad6 0x39ae735832b1cbd 0x2564745c2a519b5)) (q (w 0x254a746c92311ea 0x3a461488e8f849e 0x3a44749c20b12a1 0xa94699876713be) (w 0x256447a890d1246 0x17d412785cc9d23 0x41400c8021052e 0xb0c5f487210e02))) (q (q (w 0xc4418a87d30576 0x2b9c18840218416 0xa5c0dd8316820b 0x1c060b18e588b9b) (w 0x1b62573c6210c7d 0xe0c10482030e02 0x311c1b083810b9a 0x1b3c37587530e7e)) (q (w 0x396607b8e6e8b9b 0x170a5c1c24f1705 0x16245ec4e6f97b2 0xea274ac5c10b86) (w 0x1d4c3e48e410042 0x1b3c41387710e7e 0x24dc4ab8ac71cd6 0x252c02588c9129a)))) (q (q (q (w 0xae45c14e41921a 0x17c42e38ae912a6 0x82c33c86a90bee 0x171e48688270f92) (w 0x25541628b8312a5 0x1dc41d583290b8e 0x3904486804b0d9e 0x171e74888f51246)) (q (w 0x39063268e7b0ca1 0x1b8439088010b96 0x171c4a84e6b8db2 0x27e425486748b8f) (w 0x2004010850516b6 0xa7c5aa86e1011a 0xd6414b82910032 0x1f2452583150fa6))) (q (q (w 0x209c39f8753139e 0xde41bd820b0d9e 0x171c4ab8ac712a2 0x3a44358804b1296) (w 0x2324491890d11ea 0x2382010c937129a 0x3a1c2c6858105f6 0x12a4544458d8cf2)) (q (w 0x198c33b8e31094e 0x6436e80bd0c9e 0xa54400824d06ba 0xe9c0f586e10522) (w 0xb143e98317065e 0x1cfc3a9858d12aa 0x82c61486cf16be 0x1ac4464894d126e)))))))) (q (q (q (q (q (q (q (w 0xdec1bb894b0096 0x1a3c1be888706f2 0x248c2e3802112a2 0x8674888f5121a) (w 0x7ac2e586690c99 0x204c666424d8f82 0x1b722c6c3c3078e 0xb7a2e3c08f011a)) (q (w 0x171c4534b5b81ae 0x2d42718c8c9126e 0x31bc7188b7d13be 0xb0c4a9824f1c46) (w 0x82c464894d0576 0x2d44747810496a3 0x277c68641058416 0x82c1ac82a50522))) (q (q (w 0x6fc4534105820a 0x254c127836716fa 0x1d4c5508a8d0d9e 0x414525874f0e96) (w 0x255c56389510416 0x416491890d11ea 0x229a3a5c58b0d91 0x129c6af474f9c22)) (q (w 0x39d45fc4b518dc2 0x2df62ba85c10b7e 0x2a96151808b1549 0x389a6afc5271cd1) (w 0x357c4328e11156e 0x229c4868aa51082 0x3a1c2c58886954b 0x2a9255bc37706fa)))) (q (q (q (w 0x2a9655b890d1d26 0x24341988ad910c9 0x253c73c4aa5954a 0x3844152808895b3) (w 0xdf44438ad910ca 0x243416288a7037a 0x73473288868113 0xcc4432894f1536)) (q (w 0x248c55289550112 0x8474888f5121a 0x12c7454021820a 0x2264ac892311ea) (w 0x4161df87a10a11 0x35ba0dec24f06c1 0xefe1b28361017e 0x142668982fd1a31))) (q (q (w 0x29ca3d0c5c90ca1 0xffc6724aa58212 0x2b6656b8e031d0e 0x1a1430783ff0d55) (w 0xbe46544d359a6a 0x28a26afc1f90d0a 0x8041914ca39946 0x1a0616986808647)) (q (w 0x1a6c34f84a70ce9 0x115c22c8c8c8ceb 0x72c0da4c8d948a 0x388e15289be9adf) (w 0x27cc3b388051919 0xa9465f4c8d854a 0xb244008e409c4f 0x15c10686e11c63))))) (q (q (q (q (w 0x187451f82910442 0x2ebc5af8aa1075e 0x27cc61488290ece 0x253449b89550b92) (w 0x2382732c24f1192 0x19e42c68e870b02 0xdf41bc88871cca 0x254417d89bf06f6)) (q (w 0xa9434786b1129e 0x1a14654458d92a6 0x30a45d7861c9ccb 0x24dc6464e758b92) (w 0x8418488c9129a 0x248c4ab894b0096 0x23d2646c95311ea 0x39e61bb804b1c46))) (q (q (w 0x23d473c858d1245 0x226044804b191a 0xbe617c82ff063d 0x32361a081cd10c9) (w 0x3a5273ccc1f0b75 0x1ae273dc467039e 0xdf44434b9b9736 0x17e444e8d309d1f)) (q (w 0x1a163428d80913b 0xeb454d81cd1d1d 0x1fbc1a0877110ca 0xa944a78d37171e) (w 0x1a0c5ec8e769d1f 0x31ec3618e919ac2 0x39da749c575129e 0x2f642df4e979ace)))) (q (q (q (w 0x6fc3b985a29d33 0x12a41f5842517fe 0x93c51f86b90c7e 0x254c3108bbb178a) (w 0x277c5668b2511ea 0x34cc3b387690eda 0xdfc2d2894d126e 0x3a347258a850a66)) (q (w 0x6fe044892312b2 0xddc443861f0e95 0x254474789bf1446 0x6fc04488f512ae) (w 0x32fc2c645a39246 0x147e0e8851e8b1b 0x23d22d1ce4b0b45 0x168c0df89230b1a))) (q (q (w 0x8141df458d9c96 0x273c14885c90d36 0x1dac4ef89ff19a6 0xddc33183ad0ece) (w 0x187c31286c90d86 0x25344a885f91d1e 0x23d412780210612 0x16344a98a850aea)) (q (w 0x168e4918089037e 0x334c592874d0521 0xeb43b3876d13be 0x3a44605474b849e) (w 0x1d2c1bb8ab70e9b 0x23d44a889530c3e 0x255c2ba894f1d26 0x2244918a850b46)))))) (q (q (q (q (q (w 0x226725858d037e 0x6fe12785a7147d 0x163644a86651131 0xb3a2d1c3331101) (w 0x309c454447788ee 0x1b5c38481708b4f 0xec41da84d682e3 0x77c05f84768e13)) (q (w 0x1d2e21386b688ef 0xcbc3b9c2ad075d 0x1d863b08390956f 0x53265fc08b14dd) (w 0xcac36c4cd38086 0x32fe1518cbe9d1b 0x2142747c08b1061 0x116c2d74e9189e6))) (q (q (w 0x227e44f86ae9d27 0x1a22748c08b1d21 0x234c3554e9b8976 0x27cc3b38b349d3b) (w 0x12d41ff852c966b 0xf2a25ac6ab0d52 0x28d442f4e9f80fe 0x3d442b4a3596ea)) (q (w 0x337207ac4c31c22 0x13242a04b75801a 0x82c56244c98f4e 0x10740478d8c958b) (w 0x150c681847b093e 0x2bb41f4871b0a82 0x30a441186cf13f2 0x30ba66ec15b0abe)))) (q (q (q (w 0x13264fc89ed0992 0x30bc3ce853909a5 0x1dd229cc9ed13f2 0x326c1b74d8d88ae) (w 0x2e564c18b949937 0x3a8642883331075 0x1dfa0f1c1e3063d 0x12fc0644ea3985e)) (q (w 0x35766ae88b89d4b 0x1df2753c0670305 0xc922b2c5690aca 0x5ac26445699006) (w 0x2b3c1458a389007 0xdfc4f68cdb186e 0x176434c4ea982d6 0x1bc43794eab8bba))) (q (q (w 0x1bce19483248de3 0xd741494ead8402 0xa5475683ae9d5f 0xeb414583649d5b) (w 0x1502758c76f0eba 0x5943ba4eb38b52 0x208c0b28d8c9d6b 0x363627684f10992)) (q (w 0x27ea75bc3291451 0x2aa75cc4f108b2 0x3aee290846100fe 0x208c576841d0a85) (w 0x221a75ec55b1852 0x2534464894919ba 0x394a75fc955126e 0x11540554e5382ee))))) (q (q (q (q (w 0x3b0e03e80aa9d83 0x60a762c07d0369 0x28a2763c005000e 0x36d46fc4ec98ee2) (w 0x31147234db5801a 0x240078e149d97 0x140038184801f 0x3856613891e830b)) (q (w 0x1aaa766c16b1211 0xe7c7624ecf8d06 0x3b1607181b0873f 0x78a516c2a31459) (w 0x8d419241e383ce 0x3b4e2ad8a049da3 0x352276acb77132d 0x1c0c0834d49868e))) (q (q (w 0x7740ed82968e07 0x35d61f58d749daf 0x2aa76cc2a518bd 0x1a243554edb80f2) (w 0x169e2d388b88d13 0xc9476ec2010f99 0x4243bf4edf848e 0x19f43554ee1821a)) (q (w 0x15744c9434d869a 0x3b961c987189dc7 0x368a2d1c5a3112d 0x1b22642cc850666) (w 0x24e45024ee78b02 0x1df2774c95d119a 0x8d446b4eeb8ab2 0xe8c14081b091af)))) (q (q (q (w 0x148403d80a88747 0x9fc054407b8276 0x5be0b786dc8277 0x5ba768ced1029d) (w 0x36344fc416d82da 0x20ae415819082df 0x6ec36f8ebd0ef9 0x28fa6c6c08d011e)) (q (w 0x31f2776c7171542 0x13ac2724c7d849e 0x5a4205854489cb 0x3bc61398b749ddf) (w 0x2132779c20b1b2d 0x38ee49788b31c76 0x3bd64968dc51265 0x225c45b81591665))) (q (q (w 0x36aa599c933133e 0x248a647c111191e 0x38ec4b14e5d9cba 0x342e0808d0a9c77) (w 0x14e627a80f30a71 0xa5430281db16c1 0x24ca5b0c2a70c86 0x1bf46964ef78a0a)) (q (w 0x21240074d2d8e36 0x2126045883c801f 0x3be643b8505133d 0x225a77bcef710c1) (w 0x10646f14efb8ad6 0x21dc27a89589dfb 0x3bee77d899e9dff 0x6bc0da84bd01c9))))))) (q (q (q (q (q (q (w 0x3c0e1118ae89e03 0x14b2782c3ff0c1d 0x380c56b8c970c12 0x32ee2548cba9e0f) (w 0x2afe0c88abf1381 0x1d42784c02b17dd 0x16046ab8371161a 0x325c644475182f6)) (q (w 0x24d40b58968961b 0x210c0b5883c9e17 0x3c360e381c30116 0x2242599cb33132d) (w 0x2662787c58d13d2 0x19b2788c935049e 0x3c4e4748d23006a 0x27a278ac3770365))) (q (q (w 0x3c5e4288a011882 0x36de00680091b6d 0x19e456b8c8b0cad 0x13a41f985309e33) (w 0xbf4171453189c6 0x115c22c8cba9e37 0x27ec4fc8a0f100a 0xc7a65dc5f913e6)) (q (w 0x56c4924edd9dba 0x7c5b04f1d9106 0x2c8468c8d8096c3 0x2e1e2fc8b869e3f) (w 0x366e6328d9b1b01 0x2d325f1c62117c5 0x264c4c7898d0cca 0x59c0b18b60969b)))) (q (q (q (w 0x116c4f881c5052a 0x27b4567808b054e 0x1b3c3f1873f170e 0xa9c4f04b6193e6) (w 0x308c4e088889e43 0x3c963108c429e47 0x214252dca5b0525 0x105c0f14e859d0a)) (q (w 0x218427a89229e4f 0x215427a88869e53 0x3cb679088529e57 0x3cbe41784f51081) (w 0x283a796cd9f1e59 0xff40244f318cca 0x1bda799c0a9015e 0x76c71646f78862))) (q (q (w 0x3d618480f49c5b 0x271a777c59f1ddd 0xb4463c49c7819e 0x301e2c18c0698f3) (w 0x181a69cc3c51a71 0x77412a46078bb2 0x32f60e58cbc84ab 0x2d522cdc59b1501)) (q (w 0x16647494a8183be 0x1d461cd87508b33 0x34622a5c54b06e5 0x17240624b559642) (w 0x14265908508818b 0x301a2cbc59719b9 0xfe469c4c078cfe 0x1ee09b807a99bb))))) (q (q (q (q (w 0x213268cc45b1e2d 0x278269cc63f0c42 0x24cc41e82a70bf2 0x3c9c2a949e1925a) (w 0x3c5e139825e9d27 0x20ba79ac62112e1 0x238279bc85109f2 0xa9c4264f398aea)) (q (w 0x321c2974f3b849e 0x304c6cf4f3d8b86 0x3a042df4f3f93ea 0x2fe42df45858b0a) (w 0x1c2449b4e818aea 0x5860b08bec8e13 0x2af27a0c5750b81 0x3ce62f283c91e72))) (q (q (w 0x274e69889d313d1 0x249a7a1c2d703cd 0xb2a7a2c92309e6 0x3cfc63b42cb8006) (w 0x2a6434d49f593ea 0x25dc27989589e7f 0x3d2665d89929e8f 0x88402e82ef04a9)) (q (w 0x185c30c86b90d36 0x2cb456689cf0be2 0x1f8c3f287e7136a 0x18842e486650c7e) (w 0x23fc48189010bf2 0x3d2e47d8905120e 0x22c27a6c2a71095 0x1e0c1e94c399872)))) (q (q (q (w 0x141422d882e8f07 0x3d466608a989e9f 0x5823f4c3850fd1 0x22cc43c88a90ac2) (w 0x13ac66b41619146 0x2584698896699af 0x290652088b29ea7 0x2a42224c4490b75)) (q (w 0x2a4638c8da309e6 0x274a6d1c2011871 0x3d144994f558c3e 0x382c6fe88a89e8b) (w 0xba410f82549c17 0x19342f8861900ba 0x18842e48b2f0d72 0x17e447d8f4b1202))) (q (q (w 0x201459d8b2d136a 0x23fc4f48807159a 0x17648289030cca 0x267c4cb86211d09) (w 0x273c68c89fa84ab 0x3cc44984807904e 0x289247dc935125a 0x3be440288730bf2)) (q (w 0x27d44f985051376 0x196c25b853091ff 0x12446be82db0226 0x24060898ae28a63) (w 0x216c68cc34119c5 0x1e40ea4d7d8f0e 0x86a742c0b1015a 0x3cc44394235846a)))))) (q (q (q (q (q (w 0x3d2e1a0887710de 0x3d5e2d28d6913ea 0xb6417d8c7918a1 0xb644058bee98f3) (w 0x2c0668c4c9eb3 0x3d6e7ab8f590232 0x3cb41528cdb13c1 0x3a2c49249e18186)) (q (w 0x251c7a44f2d984e 0x20147558f2d1e93 0x30cc2a94f2d93e6 0x35a43228f2d082e) (w 0x3d5c7ad80c30b4a 0x115401484529867 0x3cb40bc81d513f6 0x19142d28d6913c2))) (q (q (w 0x1bc03080670186 0xa67ab8f5b1866 0x35f416d84931aed 0x19140618f2d0052) (w 0x16946b48f571eb6 0x16947a588fe8053 0xb5c0898bd093c3 0x21c43108a989867)) (q (w 0x3be44d489ab10d6 0x1a5428284fb1376 0x1f8c40a87c90d2e 0x27cc41388ff13c2) (w 0x70c2d348ff8b4a 0x2f6c2d687bd0e36 0x31e40a9817f02ee 0x351463c45a79afa)))) (q (q (q (w 0x30c2d3850510ae 0xb642988bd101d2 0x169e01485a511fe 0x15442a7806f1af9) (w 0x3cb42ab848d0a62 0x23fc32285a513f2 0xa62d380c30052 0x1df466d8b8b0999)) (q (w 0x27cc59287670ce2 0x21ac42c88631052 0x140477b8ef9137a 0x169c014850509f6) (w 0x1e1c7988a8e8053 0x2d1c6a045318f2a 0x1e46b745a79646 0x30f46138f0f150e))) (q (q (w 0x27e42ab89f3100a 0x23fe4a38a048ce3 0x283c69886670c4a 0x23ac4c9899d1332) (w 0x11641bb8eab0ce2 0x201419f833b08ae 0x27ec71188070fc6 0xa941ab89f313ea)) (q (w 0x4242d346718186 0x169c33885308b4f 0x250466045318052 0x23fa338cf2511be) (w 0x9bc338880791d6 0x1a5419f863f0bb6 0xbbc2d484570d2e 0xa947118a451452))))) (q (q (q (q (w 0x1d9c061850109f6 0x14c629889f30fc6 0x19c60f48dad03c5 0x5fc47fc2fb1cd9) (w 0x4443388c7913c3 0x14c416c8f590b4e 0x199c3bc45318052 0x11641bd81eb141e)) (q (w 0x251c4c9899d08ae 0x3a2c4fd8e2311d6 0x27d4755833f0676 0x27cc40280c311f6) (w 0x230c66046718a62 0x9bc403837f1242 0x291431f84570bb6 0x388c34b833f0676))) (q (q (w 0x27cc3f187671452 0x201e152850109f6 0x4442738f1309c5 0x19c427584f30112) (w 0x24b2014c5310052 0x3d2474586b51a6e 0x27e43f188051d56 0x30c32289f31c46)) (q (w 0x2e8a014c5310052 0x201c061467182f2 0x3502014c5310052 0x154a298c2d71016) (w 0x1c46158e6d0d82 0x201e1b8837505f6 0x202e1b983991b69 0x201a47dc417155d)))) (q (q (q (w 0x1194229480785b2 0x15542a984df1592 0x3ad2543c093082e 0x199c2ad8459011e) (w 0x27e44fd89f1185e 0xd1c6694a99941e 0x202c12d8db49647 0x3c841a0882e9017)) (q (w 0x201a5a3c5f919c6 0xd0471748078016 0x2d1c437884b1162 0x2e8e38881c6968f) (w 0x21644358a9910e5 0x1b2a54cc86710c6 0x155c1bb8d370c3e 0x27e44df87e30cc6))) (q (q (w 0xa945edc9f3141e 0x21bc1a08ca29983 0x334e01480c31982 0x2154433859710e5) (w 0x21ac42c886310ae 0x25842cb898e9a83 0x24fc4bc88b11122 0x1ce42f7459791b6)) (q (w 0x1f2404785c908ae 0x209c4f88871148a 0x21ac152887313e6 0x389c1b8473990ae) (w 0x1414279873905b2 0x1ce6074850109f6 0x20bc522808b1745 0x2e8e28282a51e9e))))))))) (q (q (q (q (q (q (q (q (w 0x289c388837716c5 0x5fc03681c31a82 0x215c39c815302ee 0x1ce628282a501d2) (w 0x12bc1b9859d0d95 0x28f46a084990736 0x2a7c1e5459d8b4a 0x2d8e2418a3d87ae)) (q (w 0x138c282886d0b3a 0x13ac2d28d6909ce 0x5dc0bf8d408b3b 0x138c5e885cf0b3a) (w 0x30cc42d87391eb2 0x14146b489bb137a 0xa42d28cd309d6 0x20ac454459d8186))) (q (q (w 0x1ea239cc8b5114e 0xdcc1b8825b05a2 0x4447138029100e 0xdca415c0c30b3a) (w 0x334e71389bd9dbe 0x35061528ce30652 0x25ec405834719a5 0x20ac06182a51a82)) (q (w 0xdd2415c0290b3a 0x334e08481e501b6 0x35061b882d715c9 0xe6c53d85a71c11) (w 0xa942d28d4106ee 0x792669ccd30186 0x35061b9837105ae 0x338c19485a703c5)))) (q (q (q (w 0x169c63587868b4f 0xddc53d85570aa2 0xa44158cd31a82 0x20ae2ce80c3054a) (w 0x23fa39ccc2f0e71 0x3a4088873905b2 0x33042cb47398016 0x5dc0bf87391eb2)) (q (w 0x54c2ce80290186 0x42475147399056 0x165a47fc15301d2 0x3d642d3878702e6) (w 0x1e1a2d3c0c311fe 0x1ce42d3817d17b6 0x30c15280291056 0x7cc3d445a78b3a))) (q (q (w 0x3afc405839b03ea 0x44440388a7129e 0xca465147398186 0x20ae71382a5137a) (w 0x167406180290e72 0x23ea39cc5a709e6 0x23ee0058111100e 0xd1c7688b2303ad)) (q (w 0x1ce447d882a91ff 0x1ce62ce80290186 0x2c3a415c1111549 0xd1c3b3831d13be) (w 0xe641238b75075a 0xdd46fc894f06ee 0x2b9416b8c331a82 0xa9401487391056))))) (q (q (q (q (w 0x169c279859d0186 0x44461788a6863b 0x3afc453473981d2 0x86c3798b8e91f7) (w 0x12cc36588ff0c3e 0xdac24c8b9d0b9e 0x165c47d8bd109c6 0x5dc0bf87391eb2)) (q (w 0x54c06185a50016 0x5f40b988fa8b2f 0x20ac7ac8ae51866 0x13ac279831d0b2e) (w 0x167406180290b4e 0x165e3fa83ac863b 0xd0443588631975 0x2bfc711459d99c6))) (q (q (w 0x191454c88568b4f 0x1bce671859d0682 0x24b44588c3b12c1 0x2f2461d88568e73) (w 0x1ce437985051dee 0xd044368a868de7 0x1fd60748b4719c6 0x21b442b8a871745)) (q (w 0x2a1a47dc0e90a0a 0x23ec5a387f512f6 0xa435881190de6 0x134005831d0186) (w 0x330439c47f581d2 0x155c3da473989e6 0x1ed62aa855308de 0x2242798739082e)))) (q (q (q (w 0xa407487f50222 0x3baa39cc31d0186 0x16b436f87f588b2 0x23ee28280eb0b62) (w 0x72c03c839f1c71 0x26f6322866c91ff 0x167606186b10b3a 0x11bc52287a71d65)) (q (w 0x138c0b589f313da 0x3bdc6b48bc910ae 0x16942ce84eb0a0a 0x23ea2cec0c3054a) (w 0x1dbc53c89e708ae 0x25841a080ef1452 0x25e44dd886f1162 0x1bcc2ce88db127e))) (q (q (w 0x2c06186b10b4a 0x176c6ca40ef809a 0x26a44d5833f0676 0x1f245148d3708ae) (w 0x388c3b387e3148a 0x17e415289f3104e 0x330427d85010b3b 0x115404988fe8de7)) (q (w 0x27e44fd884b0aae 0x23fe49f80c316c2 0x38e40228ce5073d 0x72c03c839f8156) (w 0x25ec22a8a010126 0x145c47f8890950f 0x6fa28bc0c3054a 0x2bfc4c687a71d62)))))) (q (q (q (q (q (w 0x24b42d48a870a82 0x23fe15289ee837f 0x224271846f037e 0x5ac28b84eb09e6) (w 0x1bcc49688b112c2 0x30c18482a501de 0x3be014831d0e72 0x2242718b6309cd)) (q (w 0x30a0dfc4eb09e6 0x2bfc53d45178de6 0x1c9c379c5570b02 0x145c4bd81bf054a) (w 0x30c014873901de 0x3b141e540ef863a 0xe7c232846119ca 0x16c20dfc0790126))) (q (q (w 0x41c27988030fea 0x23ec36f80030e0a 0x2b3c51c808f011a 0x27cc4f68ebd0f62) (w 0x2b8a083c16b1876 0x199c507439f8222 0x16742ed84fb1976 0x1f2422c8d371352)) (q (w 0x27cc4138a1b0fc6 0x22c22cec5f9054a 0x24fc46d8309020e 0x258405a892d12f2) (w 0xd040e5886e820f 0x2bfc5008a290366 0x388c4fd876706ee 0x1bcc2a880cb13e6)))) (q (q (q (w 0xe7c04446f3854a 0x1bcc27584f31376 0x145c3c385a5020e 0x30c077831d0052) (w 0x13cc271808881df 0x33e4514410789d6 0xde42ac84590ef2 0x27ec75e876706f6)) (q (w 0xe7e4f98e2313f2 0x24fc46d815312c2 0x3bc2ce892d12f2 0xc7401486b10186) (w 0x145c0bc85a68a2f 0x30c18e80ef0b3a 0x258228bc0290d62 0x173c6e383671516))) (q (q (w 0x2f44336824f0572 0x138c23782fb131a 0x23fc04481110b52 0x145c27584f31376) (w 0x1ac42d2859d125a 0xc7407781530186 0x2b228bc00b0052 0xe7a11acc35046a)) (q (w 0x24b44bc893f11b6 0xe7e35880c30b3a 0xe7c4b081750b4d 0x1e1c06680d5020e) (w 0x3bc0a986b10b3a 0x145c0618029063a 0x3be0e581be8053 0x1542083c4850cb5))))) (q (q (q (q (w 0x160439341bf8b02 0xe7e05d86d0863b 0x298228bc0450155 0x307430c8093080e) (w 0x265c03c86210b92 0x1f8c5d7889704aa 0x266c4f98c2915fa 0xa944c8899f18f2)) (q (w 0x39043128d1c84ab 0x266c4cb85c90c32 0xbbc15c82d9048e 0xddc514837106e6) (w 0x388c3b38baf16be 0x261447389f31852 0x954358880b043a 0x9564828991130e))) (q (q (w 0xdb419482471db9 0x388c3b383771452 0x9543d782d713e6 0x267a12ac905054a) (w 0x17ec769436d9d16 0x190c41184a50bfa 0x1f8c3d8845b1466 0x83470f459d93e6)) (q (w 0x3bc43a80eb067a 0x22dc4e18a39011e 0x261c4c2894511ce 0xdec0268905054a) (w 0x21444b3893306f2 0x251447389670b3a 0x1cfc4f68acf130a 0x388c1bc837b0d9e)))) (q (q (q (w 0xa944998a23112e 0x24144f987671452 0xa945118897063a 0x26441b68933120a) (w 0xa412a8933120a 0x17f45bb8e2081df 0x8343ee81eb0522 0x28e475e808d0b8e)) (q (w 0x251447388b702d6 0x1f8c74580b5130a 0x1cfc4f68acf13e6 0x388c1bc837b0d9e) (w 0xc7648282a51266 0x266c4cb8ed51ce9 0x160465a8d01080e 0x225c4cf831d12ce))) (q (q (w 0x24141528a231d16 0x95407787af1266 0x1d52077c0291322 0xdec37042558bfa) (w 0xdb62c08896863b 0x15022cec2db1a85 0x27b43d389f919ae 0x30bc07f816e8b4f)) (q (w 0x26144a288e712ae 0x30bc07485a682df 0x259c2af816f0b4f 0x5dc0bf88b7112e) (w 0x3bc02681530052 0x16a62d388b682df 0xdec1bc80bb0419 0xa947118c7d0f9a))))))) (q (q (q (q (q (q (w 0x26144a289051daa 0x24cc36786eb1876 0x5bc0268991132e 0x1bce0148967116e) (w 0x397c3ac80e91959 0x225c1be88b7185e 0x1bcc0bc87059266 0x3bc0a9802902de)) (q (w 0x1326264895682df 0x225c4b3855f0b52 0x54c0b9817d116e 0x3bc014816f0f5e) (w 0x16a61bc82cc82e7 0x151461b8c4708ea 0x1d1436f805700aa 0x3fc2ac87790efa))) (q (q (w 0x22dc4e184c91472 0x3af475c8acf0f4e 0x2514473895713da 0x24cc05a8153130a) (w 0x363451c44c992ce 0x30ec567855908b2 0x24144f685a713f6 0x54c4c2894511ce)) (q (w 0x138c27588b7016a 0xc2426480cd01aa 0x5bc3d7893312ce 0x132607781730052) (w 0x5cc26481750e09 0x54c014816f0f5e 0x156c3be402981de 0x77c0f0865081df)))) (q (q (q (w 0x5ce23a87a082df 0x19820bac33f0ee5 0x24d2264c2db11d2 0x1d9c5c845a7984e) (w 0x35c63a46f393e6 0x1c1617e8cb281af 0x1ef239cc2651491 0x34c6ce47559aaa)) (q (w 0xc8e19483228ee7 0x93c5ff874d1171 0x73c41982a31166 0x2bd402585771692) (w 0x2ffc12788b28e9b 0xa8c3a68e871556 0x15dc5a481cf1066 0x2d223a6c04b15ea))) (q (q (w 0x2bcc2bb874d0332 0x12c57a88a31b22 0x1f2c5e5474d82a6 0x1984193882d0a9a) (w 0x19642f2804b05f6 0x168404447a185f6 0x1f2c229474d8e9a 0x20b42a6802b0066)) (q (w 0x2bd416c870b0f42 0x1e863a6804b05f6 0x1db45668b9b0889 0xe3c31083ad0ed2) (w 0x39f474b47dd854a 0x1f723facaf50096 0x22c443c88b31626 0x23fe2e487dc91f7))))) (q (q (q (q (w 0x2544443895312aa 0x12a47dc8fb0b42 0x23ec55549bb9772 0x1e846b08bd90fea) (w 0x1d340bd8af515e6 0x31b4687474d8096 0x1e8602583cb0a32 0xc9a4f7c0071a45)) (q (w 0x38cc3d089ef06d6 0x120c01a83db18ba 0x138c6e484e70a92 0x12c3a681150a26) (w 0x31623d0ca850e9b 0x6145f784990962 0x139c719803507b6 0x1e8408a851309c6))) (q (q (w 0x1d3602580070e9a 0xc9c4ff82b90379 0x165c1d682010ece 0x16844a947a1849e) (w 0x10445ec49ef9166 0x12c6dd85529403 0x248c5f6888694c3 0x64a491c5a11cba)) (q (w 0xb3420682eb0846 0x1d143c481bd0c36 0x1b5c38786eb165a 0x57c40f88150dba) (w 0x93c3108bbb02ba 0x21e4451838517da 0x2aac49188a51136 0x29842ab85750aee)))) (q (q (q (w 0x4c3228c090f96 0x57657a85330096 0x15dc2a984470b75 0x2f643fa8aab11f6) (w 0x27bc0ae815f9ac2 0x2bd43a6830905f6 0x28620aec04b15e6 0x14320c9ce370c42)) (q (w 0x228c2dd883308aa 0x23ec2d08577039e 0x2aac4f78af30112 0x12c57a8bd91376) (w 0x2bcc626815e85d7 0x12c002815d15ea 0x15cc2a9415d8e9a 0x120c1ed83cb085e))) (q (q (w 0x144c27184e71c66 0x1d34025815d022a 0x144c472415d950a 0x12c0ae815f822a) (w 0x7344e8885682bb 0x1f2a36bc5a10096 0x12c4dd85c1192e 0x2bd415286d70e1f)) (q (w 0x215a3a6c04b0aee 0x16843d089d1021a 0xdf44f78789854a 0x2bcc0ae8b0910f2) (w 0x2242d088b11146 0x1e8417d874c8f43 0x16840ae8b091162 0x2c223a6caf30112)))))) (q (q (q (q (q (w 0x1e261be815d0f12 0x13ac30f834114ad 0x2df454b8e8110ae 0x64c43c88b90dae) (w 0x172415285f90f12 0x2c2457a804b1162 0x27bc2d088b502ba 0x2242d088a30e9a)) (q (w 0x198c7aa419395e6 0x125a36bc6c70d92 0x132c3f9474d895a 0x50c29744c5898a) (w 0x1f2c3878de30b76 0x313441685490a9a 0x12c6e982d90e16 0x64c57a815d000a))) (q (q (w 0x26d46d183248287 0x26c466f87e30652 0x74460f85bb08aa 0x12c4e88857021a) (w 0x132e2d088b10bf2 0x13ac5f983990dad 0x39f426589bb17ee 0x35840ae8b0915ea)) (q (w 0x168415288b10096 0x274a265caf30326 0x2aac5ae8621098a 0x17e445a8b130996) (w 0x2c242d088b1054a 0x132e57989ef02ba 0x13ac60f8adb19c5 0x22c08685688f13)))) (q (q (q (w 0x21040e987ef0652 0x115423389b119be 0x17e473e87510b76 0x229c3c489bb054a) (w 0x2c2457981931ac2 0x15a657a804b02ba 0xe3c5c78c8d110d 0x15a455580c50c42)) (q (w 0x25444aa87891376 0x12c0a18d610996 0x27bc0ae8b0915ea 0x2aaa062c2fb15e6) (w 0x25442b48b8f0c42 0x27bc0ae8b090996 0xac5f78ddf0652 0x3145798193005a))) (q (q (w 0x50e5ae84c4818b 0x31408a848d17ad 0x104450984528327 0x189c3e583cb0997) (w 0x4540038bc107ba 0x12c2ba8abd018a 0x111440645698326 0x17e44f485c90c42)) (q (w 0x25fc4c1898b1b5e 0x2f545f3898712f6 0x132a3c4c4eb0096 0x574003878908be) (w 0x139c0258bc10326 0x132e062811507ba 0x314c27384831a11 0x215a3d0c04b17aa))))) (q (q (q (q (w 0x15a426547f39a32 0x5ec63381d28997 0x10cc28a85c10aa6 0xf1c62d8c6d0872) (w 0x12c2ba8abd0f42 0x64c062811502ba 0x184432845698996 0x296452b8293133a)) (q (w 0x2cec407873f0bf2 0x2dc23d0cb89100a 0x1e84153884f1882 0x1e865c488051676) (w 0x1e844ca8b6d1331 0x1e865c488051676 0x264a02ec05d120d 0x1e863d0898f17be))) (q (q (w 0x307412880eb1039 0x1c6c5d382930382 0x19443fd87f70e7e 0x21d445b82a70b92) (w 0x26444cf89971336 0x1e84473894510a2 0xc9c19482b900ba 0x2f2c0a980851bbe)) (q (w 0x10442a98c6708a6 0x1e2420d857308be 0x64c299815d0026 0x2f042b484cb06ae) (w 0x2f5c237804b139a 0x4541ee84e709d6 0x2bec5a940c5818a 0xc9e0628a848327)))) (q (q (q (w 0x314c27384851a11 0x22c2265c04b17aa 0x22e22b4c9610b3e 0x219a3d0c9690b3e) (w 0x1fce3f9859f1a32 0x15a40ae8b0508e2 0x273426583c1018a 0xf7427384eb0096)) (q (w 0x2f5c24c8327022a 0x4540628627000e 0x167c4af415d864e 0x3140ae8327915e) (w 0x189c24c8bd6818b 0x4dc387415d800e 0x11c60258525141a 0x93c1be8a630b65))) (q (q (w 0xa942d088a310f2 0x132e02581cd0112 0xae426584711375 0x46457a8d1b063e) (w 0x2a5c34544cb818a 0xd2c18c813d026a 0x16ec2ba8c50827b 0x20b43e584710d5e)) (q (w 0xc6c0fa82370096 0x46409e84cb0436 0x2bd4062804b0992 0x4f617d89ef15e6) (w 0x8de5478ceb0f75 0x1f2c2298b6f0b75 0x2bdc2a9848900ce 0x11c620b8af50096)))))))) (q (q (q (q (q (q (q (w 0xe145808b8106c1 0x228c43c8621049e 0x15d42bb8aab1246 0xae40f384710aae) (w 0x2bcc7ac84c917a2 0xbec4f780c50096 0x36141e5413d827a 0x15d42b985711912)) (q (w 0x12c18c8f270a9e 0x19842ce8b1d018a 0x15cc57b4385891a 0x12c1c28bbd03ce) (w 0x19842ce8b1d018a 0x4f609e82fb091a 0xe163bf859f119d 0xd5471a823f0159))) (q (q (w 0x74c11a831f17ba 0x114a035c06b00ca 0x162c03582359bfe 0x2ba43408a970b76) (w 0x44c1c281110096 0x1794062813d150a 0x11c63048d4680d7 0x73c15a8287001a)) (q (w 0x2f8431885930352 0x10be217807100ca 0x30fc31884711475 0x24c0e985890352) (w 0x33a42e1842f08a6 0x1f2c0358c6318ba 0x20b42f28c8b09be 0x44402586590cc2)))) (q (q (q (w 0x4f45428113070a 0x912035c2fb018a 0x18bc4e9800d0532 0x24c22180470c3e) (w 0x195c229866300be 0x2f54645860b0826 0x16ec275851109ba 0x33cc0258abd0f96)) (q (w 0x322c58e400d9e32 0x26a43c6404797aa 0x176c21389b508ba 0x2e3c66f84ff0ece) (w 0xa9404c8ce31452 0xf8454b81d30682 0x161c5fe8a9d008e 0x2c142fc800d0b16))) (q (q (w 0x1a0418d83191e32 0x169417d806b1932 0x44c1c285690222 0x4f45428327018a) (w 0x19fc083400d8096 0x142c6458c88808f 0x121473b41078a26 0x1124025442f8096)) (q (w 0x24946fe81928893 0xa943d081610b3e 0x10bc22484e082c3 0x2a14193804b020e) (w 0x337a0c9c00d027a 0x64a217c5f90682 0x2704459419385f6 0x18843888963125e))))) (q (q (q (q (w 0xd041d78b8f0ece 0x19543558b05054a 0x326403582d90632 0x444700856901d2) (w 0x12c00681070f42 0x3262035c13d150a 0xae41eb8c3f02c2 0x1ac330870b09c2)) (q (w 0x12c08388130f96 0x4f4542800d064e 0x3162006c2fb0326 0x346464c406b8cf6) (w 0x144c28a8b051c02 0x2a142b4804b09d6 0x2a742dd4107827a 0xae40b041938096))) (q (q (w 0x3d645e88c9902c3 0x41c0c98c3f018a 0x340258bc1064e 0x2ef2083c13d150a) (w 0x112622f87cb090a 0x2a140068327020e 0x32a2006c04b027a 0x2cbc45a41078742)) (q (w 0x2cbc4aa413d9162 0x4f42d0895108e3 0x101c2ba8aab0993 0x33406885550aa2) (w 0x307c5ec81191612 0x12c6b08af509d6 0x16843bf44cb950a 0x1684458450b94e6)))) (q (q (q (w 0x18845c745b392a2 0x2c24313c3410c17 0x2aac0848bfd0b66 0x33406885510aea) (w 0x27bc542804b0a16 0x27bc26588fb018a 0x15d45558577001a 0x142c06680d10aa2)) (q (w 0x2bcc542804b018a 0x4f42fc8142819b 0x2c2445388b51626 0x101c55582eb1246) (w 0x15542ab85750aee 0x23a429880d30aa2 0x35840628af317a2 0x16cc542804b001a))) (q (q (w 0x133c3f8410993de 0x13144f489fd100a 0x17e445a8b1316ba 0x29d209ecb090b42) (w 0x3cfa0a1c17d05ae 0x2cb44e787e3102a 0x2cbc60e84ff0faa 0x13162e486210bf2)) (q (w 0x31428580cd0211 0x2bdc5d88cc4819b 0x2a140258d611cfa 0x5fc55741098016) (w 0x105c04484cb8016 0x133e0068a85019a 0xbac09ec13d13dd 0x12c6b08109099e)))))) (q (q (q (q (q (w 0x2a1420b84cb0b66 0x78a066c0cd001a 0x7b40f8811106aa 0x3140668ae5018a) (w 0x359c3e58c5c8213 0x2af406681090a26 0x2ef2084c04b0aea 0x44c2478cb50822)) (q (w 0x3342ba8abd0212 0xd045c741098096 0x2fe4700861f03e3 0x326447484e30a2a) (w 0x44c5e08a9d0ad2 0xbae582804b064e 0xd565e084871779 0x3174066800d05d5))) (q (q (w 0x2f0454e835508be 0x42419383850226 0x42606680c50096 0x153c24184db1ced) (w 0x11bc62b42eb8096 0x31c43868699079a 0x206c4da8b3b139e 0x121e2fc85c9102a)) (q (w 0xbac42d84070989 0x1dec0ec88d90222 0x2b9433280c50eca 0x199424382370aae) (w 0x8de06287bb151e 0x120c262c7d70a9d 0x144c62e84cf8f96 0x1f746b644ff8096)))) (q (q (q (w 0x4442a381d308a6 0x2f0423184e11376 0x29c428c87ad07ea 0x144c27f85710aee) (w 0x2a3c2e482370f5e 0x1e543c388d90f76 0x33400680c50096 0x2cbc4c342378212)) (q (w 0x25ec4c1897f1316 0x142e203841106aa 0x142c65a85730f11 0x240427585130a22) (w 0x3402582370226 0x326211bc109019a 0x145470085690c4e 0x44c1aa845f0b76))) (q (q (w 0x3343d0804b064e 0x258c2cf88b28a17 0x2f4429881608c4f 0x189c28585891932) (w 0x314025832706aa 0xe1408480cd0226 0x14620b0c237018a 0xf1c0b08b050a26)) (q (w 0xe140898bc106aa 0x12c0848237064e 0x426066800d018a 0xbac2a9817f0cd9) (w 0x2af400580c5082e 0x334006804b0aea 0x2e3447e41138212 0x24ac44785c90c42))))) (q (q (q (q (w 0x25ec4c1897f1316 0x19b42a9815305d6 0x3142a9817f02f2 0x44c00580cd001a) (w 0x3bb2062c109082e 0x214c0ac81c1054e 0x24d445c8899120e 0x8d61eb823482c3)) (q (w 0x1f2c1e58bd50b86 0x33408881090096 0xbae2438796846f 0x25fc4c58daf130e) (w 0x8dc1aac97b1306 0x8de2ab80cd001a 0x1f2c1e582351375 0x44c11b85131c66))) (q (q (w 0x15c42b98109082e 0x44402580c50aee 0x121c35b4109819a 0x18844c18daf130e) (w 0x144c71942359316 0x25ec4bf8235046f 0x15c40848bc10796 0x12c06285570ae6)) (q (w 0x31608980cd001a 0x1fca084c66505d5 0x32642b484eb0a2a 0x2c1402580cd0227) (w 0xddc65c4235818a 0x1dc408883ad177a 0x26c421787ef1c02 0x119c22f87cb134e)))) (q (q (q (w 0x15a411a85bb08aa 0x2c1402580cd064e 0x144464842eb818a 0xc9c54e82ea870b) (w 0x3406680c5070a 0x167c43c42eb8096 0x38041c781cd1112 0x1dc44d3842f075a)) (q (w 0x1154233863d0fde 0x17e402585bb0b7e 0x15a458282350c42 0x31431382eb0f42) (w 0x25942cf88b4846b 0x1e842ab8108885f 0x33458282eb046a 0x189c006842f0ad2))) (q (q (w 0x1f2c0c94235818a 0x31720c9c04b1ace 0x146425d84b11032 0x8d42898c590326) (w 0x12c0668385064e 0x3122006c00d018a 0x25fc4c58daf0c42 0x1f4431e40c58bf2)) (q (w 0x1d2438640cd8c2e 0x2cf460542358c42 0x15d45fc81f90506 0x35842ba8bf90c66) (w 0xd0451442eb8096 0x14c6152863e8a17 0x144c5ea843917f1 0x19b62088bd48c63))))))) (q (q (q (w 0x19fe4588aef10dd 0x276a340c0f110e1 0x3144bd468b81e2 0x14442088788818b) (w 0x34c45a6470f8096 0x1db476a8acd164a 0xdfc6998bff0ed2 0x2cdc483474986ae)) (q (w 0x1d2448f899310a6 0x65c22189a70c3e 0x341ab8181194e 0x65e02585c102a6) (w 0x329c07889a70dc9 0x24b4497893310c2 0x12c0c089091146 0xa9c4e94443801a))) (q (q (w 0x245c676883b0c42 0x1a2a372c9191b7a 0x263c4378665066e 0x1a040e0468b9162) (w 0x26d459d8c390e1a 0x27a440788050e36 0x213a340c68b0cca 0x1e540788c670dda)) (q (w 0x1a0443988b5132a 0x34372868b0416 0xa9c5514681810a 0x319c0e088510e2e) (w 0x21d43d78e1901e2 0x1a2e006891d116e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1499231),(7,810742502202146832),(8,657604719695413264),(11,1188999232510689289),(16,117660227911766),(20,1116993321895207006),(35,1139544310817661106),(37,1835103),(40,270248416456818714),(45,1135011021960085660),(46,9298276038904014913582),(53,75264598415574913496293576),(58,1135011021960126620),(61,5050884557557899726109563908374667),(64,544755278406032920444406988938),(68,14362820694),(72,163421989087055435124835434502),(75,247724370334785558),(97,770094),(98,76171477310779209970024528),(99,121508115734677),(100,116560246309013),(102,3984978662262573760586),(107,116010826260627),(108,5050894460773731803735194545209366),(109,98416425255046),(110,8412701700842472407194),(118,12212194965348715659298),(119,1010189298781447905145468289090),(122,83568722632727),(130,2434136767347830231678982132613144),(131,9335151481872773906588),(132,64984375035303529540280412),(137,8302016737199506006111),(141,117659959230615),(142,12618090910408166268998),(157,71635238106271946609098888),(158,76171477310770962424914007),(161,9335038892432046579850),(162,109417084843002236905455690),(171,123615100178952994481725446),(174,1089990971020722311),(175,1121520016703283335),(176,623978000606476476326405652494),(182,122407096840672632358789126),(183,203417369329699),(184,1825580289944514897476308764278790),(185,111829881547431942942285874),(186,175929980952593),(194,119859250946183),(198,8966135548799832473746),(199,68457777383735339923533166140278956061),(200,12618090910408166268950),(201,9335174022963071090783),(203,188591443229050699182726499496151126567273925175631886),(205,9335174022963675136160),(214,121508719665298),(222,11585037196439035723823),(223,1139531116342124698),(236,80273610948643),(241,828762946549137542),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,544994935452327961),(255,194621209362531),(262,2089335797133173826439968242941962),(264,10846928735012546469894),(265,10847144907794660253719),(266,10847144912192706764806),(268,14020088509751536091181),(269,11275657350),(273,1026919683100868776),(282,309520072913346972265690579024),(283,136904567431383),(288,136905573990569),(294,549957784193497929607120731413282958934050),(298,5030334719053145807302963176505368),(299,10994736874783114616842),(300,10994736881380184383498),(302,12483657899),(303,11544125578),(304,12483649674),(346,1450128),(347,6288294749438710112992674367979542),(352,1094498968963571890),(357,1338782651207984607975840436797446),(358,11289920813158069854226),(359,11289920815357093109778),(362,529895163227562166648887623766),(367,837769598330101906),(368,1089971177462849682),(369,1089973376486105234),(373,76473708765677376149045343),(380,103916131229862),(381,227),(387,1135041812513849533),(398,123616354679162591376637986),(401,824256598410469415),(403,15369715807),(417,2434136757675242939008448914014232),(422,1121529912375025817),(426,9298276038913478549596),(438,9335169515515353694236),(448,11585118260682304167978),(450,1089994819513278665),(462,1121529362753708233),(463,117570471157442691138142214),(465,5111711970866114490478215791067284),(479,52174511276858908223245567086349860904),(489,1468220762355195910),(490,846849518089057878094811643976),(504,1094495120404390089),(512,1094498968963571893),(516,1094495120471548105),(518,1486237360156401674),(519,32039338462675541940101126),(522,76473524235186243129000075),(527,1630361895557636173),(534,120410617782426),(535,133055537627231),(545,41210226223861686750594257024176308271),(546,128452353312716612721983535),(548,8966144564247370801302),(549,16616688737389691836617105506075492358),(550,73450582456316567458594962),(551,8966144560948835467414),(564,1026944424327389329),(568,4908873000203914842317681941200970),(571,282270278373146871828672757766),(574,916177787583101432530488442964),(575,12470512451469814947858),(576,12470512453668838203410),(579,115158116963244458302595175),(597,1288077324264357913),(602,75264635291046463315312792),(610,8117553799512282775761),(611,114362766901263),(612,599227661157704448524570787914),(613,8929210537655118815371),(614,1842027226665984034),(615,68917073743779361298505937),(626,968382781602865235),(639,9187505490383374835807),(644,9298280542510085726375),(645,175929981001753),(646,563008782662590481),(651,62871558931738411075223692),(652,76171514204266814009671880),(655,1026944424863801489),(656,1121521666105114777),(664,202317388120111),(667,123616354679158742481960994),(668,3579091738698243629081),(669,1094493471136882835),(677,8154375214670621786268),(690,123314123386407213708361757),(692,14630568031),(695,2515266406971510306941989988876316),(706,8301994203254759858316),(710,9298248970029465772060),(715,270242369075757094),(716,1585320401323089937),(717,3579082725447916797974),(718,1094498968963309715),(721,1116992773615460380),(723,9297996736012726501434),(724,92487031332919954129707026),(729,14362132575),(732,8265118744350733107257),(739,122406174417886809864421391),(741,194620672491619),(742,170157800717126471842226497721177003540511),(743,136355885244595),(744,1117027414004367540),(745,16443531443),(768,13208413748962376736809),(771,297137347494716228791800496162),(773,4612231012813084491823),(774,16644907176),(775,15638003880),(787,14630600799),(790,544988887534731320),(792,626470808303217832652583919825),(793,15906472108),(805,13651113095330339184727),(809,1378133375638200343),(814,1094498968359288949),(822,8412728727938801524939),(823,63144820480378256014618095235520495650),(824,8412701696994047139979),(825,13724918087124272185396),(826,931043344219167655751412285492),(827,13724936103172250435636),(831,45943645716819148267536398),(832,12455253459591834827118373061357083195234948456043054075600922),(834,626472924550667999259517182118),(836,623997043402050974995499638963),(837,2765585082017374590154660727908795122740051982),(838,1135043461982617780),(870,9335151503315465371820),(871,3539038),(872,14351864145614343323654),(873,75263602093181566812913712),(874,14499438098204019736582),(875,76472675504760984814944304),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,113648177637705797478383704),(883,1121530462936432840),(884,76473561110659443088392348),(885,3547451),(886,299613832073013720859885617169),(888,2203913),(889,9335043359741817061432),(890,3350797),(891,14832722075),(892,544992186069614648),(893,3514641),(894,3547409),(895,14499591230488700059682),(896,117570471193471488694116358),(897,118477903405421912725274630),(898,139102986346675),(900,1540348726613663766),(901,1094498968359362743),(903,623996742129858304863249195103),(904,3383583),(908,963869287847886934),(909,3547423),(910,837748699420827695),(911,14794739135668052885538),(912,3187043),(913,3187015),(914,10884029392041627942946),(915,120960977158283),(916,3186987),(919,15369437304),(920,2150183021712667094620374800023562),(922,1860013037537509390),(923,11031603344631304355874),(924,2312442299146564760276648040136722),(925,423364206314962958),(927,3547439),(928,3186995),(929,1666430276136091730),(931,1089990971155439762),(933,14020088509750529630285),(934,1089990421198299282),(935,963870386016665623),(936,9335142492817742848157),(937,3547447),(938,23690879032),(939,1026944424931451080),(940,423371354281492506),(941,309520072913279406173699104797),(943,4612231017210527318076),(944,2515266397298923014271456770277404),(952,3547457),(953,133605830647955),(954,2028448957264014187361744988487686),(955,3318099),(956,14942313105852063088706),(957,80273610948709),(958,15052993570294320398402),(959,80273610948638),(961,1837515931799576582),(962,1414162721406165018),(963,80273610948710),(964,623996742129849296563744604255),(968,3187027),(970,1089951383434608754),(972,3383639),(973,3449175),(974,3514711),(976,138553095848031),(977,3383643),(978,563008783602286640),(979,3514715),(980,9335169527058145902764),(986,542278793642921174728488706070),(988,194070782279728),(989,80273610948714),(991,136355885326525),(994,3023207),(995,1878064824006098994),(996,3449191),(997,125359426797777),(998,423364756406353958),(999,4612208495364770857008),(1001,11437499272096421175334),(1004,175925551816729),(1005,13614057440757258764296),(1008,1288077325875011610),(1012,11585118260681968443421),(1013,563008784273490000),(1020,29922832695026112912244742),(1025,29319919527921814218432543),(1027,76473524172118255018918027),(1028,1896081971361808440),(1029,76472970648196653763477643),(1032,122408203798455938494070850),(1033,133605831188693),(1035,1121521666642092241),(1036,118761685926097),(1040,563003285842821151),(1041,53332622934096),(1042,128107534688406),(1043,3440734),(1044,3473502),(1045,6752197464743073595478),(1046,133605831123122),(1051,1414162721943052317),(1052,1855549574715605080),(1060,6862837345655286128655),(1070,1135041812513890484),(1086,16376553682),(1102,113652604392412726487212093),(1103,9298280542513306992820),(1117,931005871208383140415272714336),(1118,36574286156395327020269648),(1120,819735405792378934),(1122,837749804301860922),(1123,4612231017761222754398),(1125,14315123807345938333762),(1127,981864992377716826),(1129,134706416558269),(1131,1368201),(1132,125903880405126),(1134,12765709898993713274909),(1136,9003105606939157643476),(1138,118761685434503),(1142,1135006073687965820),(1147,2150183023526277184971203076702218),(1148,57128644878783260614418486),(1149,616567287546163357897913524271),(1151,616559426170582558090518192157),(1152,986407080079843475),(1232,1094495120471548102),(1233,123154966773809),(1234,13429788191944845393964),(1235,1179697),(1236,196819561537603),(1237,196819561537571),(1238,1026940026280878284),(1239,118761685925959),(1241,11142049619144025038865),(1242,3383655),(1243,2629919),(1244,136354475090016),(1246,6863013036624933077107),(1247,6308724784),(1248,1288079525166702614),(1249,86447346669393527331102742),(1250,94017909022854),(1251,103366643605651),(1252,29058596912),(1253,3468240113826888073230),(1254,1013428126947156118),(1255,3449209),(1258,21475295249),(1259,8264979067335235330075),(1260,9187505490932929306824),(1262,1026940026482163865),(1263,3383599),(1264,73450139590323267307716747),(1265,36574286124868480227016760),(1266,36573806509522561362239505),(1267,1585320401054597151),(1268,1693419988130259032),(1269,2892063),(1270,3506270),(1271,14362165343),(1272,51679127060494),(1273,3383390),(1274,76171477310719834530185272),(1275,4464580488031405129753),(1276,53332622934104),(1277,53332622901328),(1279,3383611),(1280,9187505493132153921739),(1281,79171347423262),(1282,2028448957264014187371642338213922),(1283,544999332895195192),(1284,3481959),(1285,4243233078744483151910),(1286,8412728729038447386824),(1287,544999333499224152),(1288,8744666513181148037259),(1290,1094495670428688586),(1291,8412728727934975844506),(1293,544992186069549104),(1294,125358554357905),(1295,1094475876802961555),(1296,11142297321521979711530),(1297,51681006321693),(1298,13872514559911175979064),(1299,1094478076094898346),(1300,21475295279),(1301,423369154989801494),(1302,3948013091778682150929),(1303,101167351095319),(1304,108205613165563492789141574),(1305,1585320401457315857),(1306,136351656902713),(1307,8412683683694915035271),(1308,1288079525166702606),(1309,71335035919336430130815115),(1310,76472970792329436978536602),(1311,11142315338119512449038),(1312,1360189345268744206),(1313,13577348622738778431536),(1314,15200662105624205197360),(1315,1094477525801844870),(1316,282280554095039643588122443794),(1317,1396182408629731366),(1318,1441220604195176496),(1319,837771247731761298),(1320,109962371203209),(1321,118211527385238),(1322,1441220604195102737),(1325,28411527860067136033734670),(1326,12416630951),(1327,139104596893867),(1330,247617025176164643819313709072),(1331,2028478672963555933725056765018140),(1332,1121523864993988761),(1333,1121523865665077401),(1334,1139547611231568050),(1335,3468258128225397555214),(1337,963850593868234838),(1339,55314591967526261657600136),(1340,3514721),(1341,3579091739248066789424),(1342,4612122917624391098416),(1343,3449143),(1344,2028404386284037923462673126735878),(1345,3121473),(1346,14631485535),(1348,3579082731499056414746),(1350,3416379),(1351,1134987379708313724),(1352,74961665921321318558793817),(1353,202324166148144),(1354,1026944424931451089),(1355,1139536065151565984),(1357,1139536065151107225),(1358,1139536065151606984),(1359,139102919434394),(1360,3481903),(1363,1396217593001721878),(1364,1914056233065988110),(1365,138552827412575),(1366,3383607),(1368,544999332492312632),(1369,1089992620221554834),(1370,1008906378531954727),(1371,175925551767569),(1372,199018786103370),(1373,1292563883072208918),(1374,16980418780),(1375,34759975017706603835285526),(1376,122105972384090723415695394),(1377,28411823044005510452002830),(1378,3800452647788931833870),(1379,1117010367546572857),(1380,1139536064883155144),(1381,9150593984536427307062),(1382,3416445),(1383,3514655),(1384,1121530462063755417),(1385,1117015865104793657),(1386,16980418748),(1387,1139547611231617208),(1388,76473745663674069051441309),(1390,16309330098),(1391,103366643826827),(1392,1589797059895279630),(1395,1657393389530578992),(1396,1139547611231699122),(1397,270242369075724302),(1398,3416411),(1400,1139547611231748312),(1401,14362075182),(1402,15369683039),(1403,120960977617035),(1404,981847947531182163),(1405,138548934582331),(1406,68725785362461),(1407,102265051201597),(1409,138548934950973),(1410,136354072559711),(1411,1612355193964904486),(1412,136353804124255),(1413,14462490573459618586630),(1414,9298276039463033053394),(1416,63228831621150),(1417,133047819984926),(1418,1008869545362612320),(1419,1121523865128444088),(1420,8412728729038245593245),(1421,8265123215508995563547),(1422,16309330130),(1423,28411527860064937010446350),(1424,16711983288),(1426,3481969),(1427,309521583849251543470790049826),(1428,1135030266030686301),(1429,123159598211216),(1430,3383659),(1432,1139531665762648237),(1433,94909975115756512467681327),(1434,51680804986897),(1436,3449203),(1438,1117027414004408500),(1439,7932847631706153353351),(1440,563013731270197277),(1441,1121523865061097589),(1442,981884780365078567),(1444,1121521666306080863),(1445,128107467563142),(1447,102816753819802),(1448,2515308503280075520234416035397666),(1450,9298280542510085734567),(1451,2028404384168011861222355525255174),(1452,2170465435547780508135207559380998),(1453,950361788171845811),(1454,1135043453391888414),(1455,3416435),(1458,136346555850807),(1459,1630414672786972770),(1460,270242369075757070),(1461,828762946816860199),(1462,13651153631026661179442),(1463,119311374540934),(1464,13651113095330943262770),(1465,9298167940976341516444),(1466,1026919682631098536),(1467,1116994970223206443),(1468,14020088496554242351149),(1469,9335174031210079281335),(1471,13208332681418425950255),(1473,3948026603128125538351),(1474,175929981067312),(1475,13577348630436500594705),(1476,1693419987257720888),(1477,175930250043445),(1479,544994935452401711),(1481,563001634427650090),(1482,1089970077414260850),(1483,9335079442422691348680),(1484,114362498007115),(1487,1008885487811026959),(1488,16616688715106468934918845048620662790),(1490,98967590600734),(1491,3481963),(1492,9335169527061367193780),(1493,1711543788650594357),(1494,11585073225236054728730),(1495,3416427),(1496,1103514963975757970),(1497,995415378779332754),(1498,139104597278893),(1499,1134992874514653275),(1501,1711436585058926652),(1503,118761685852310),(1504,123709488177302),(1505,1094495120404332698),(1506,1657393389530382384),(1507,8412710711340798935190),(1508,9150566928848098377817),(1509,114362766647431),(1510,118211594494102),(1511,2842911),(1512,100617260548230),(1513,1103507267595632840),(1514,1026944424662982860),(1515,118211594076295),(1516,1121521666642092236),(1520,1026942225236975816),(1521,1089939837421527149),(1522,124528546871701758588715056),(1524,14315123789751940145186),(1525,9335079442422691332250),(1527,1094477526070509718),(1528,175925820325917),(1530,1094477526070542490),(1531,123709823721632),(1533,1117015867454570701),(1536,1103503417425625244),(1537,10551947485560669921311),(1538,1094495120471548054),(1539,1139544311488749772),(1540,1094498968963555482),(1541,1139544861244612796),(1542,819734300642762767),(1543,1026944424931295389),(1544,8154384215269987958920),(1545,4612231017210527285304),(1546,423388948615282714),(1547,1288077325875011598),(1548,12765709902292852490266),(1549,7505387856700126030729720984199195),(1550,1630371791766306890),(1551,1026944424662892697),(1552,3579064711049407315990),(1553,10551960980964509982742),(1554,1012721393541574235948121702410),(1555,68725987041368),(1556,3407966),(1557,1099011914909311159),(1558,1657384043413250121),(1559,51679127093270),(1560,102815746965565),(1561,968376736503980166),(1563,423371354281426970),(1565,423388396711567382),(1566,563003286044213277),(1568,9298248963432396005392),(1569,563013732344250460),(1570,15089999657227509891106),(1571,423370803921633306),(1573,238052656480285),(1574,1094477526070411402),(1575,202324166148200),(1576,9298276039463032750258),(1577,118761685926023),(1578,102816283836554),(1580,9187577552375861928136),(1582,1121520017039089872),(1583,66526762164272),(1584,851282596369686674),(1586,101167352135848),(1587,968388282651123847),(1588,103366643630131),(1591,14905419600110645796898),(1592,1612355193965133894),(1593,846779544618786955),(1595,136355683123305),(1597,1139547611231781084),(1598,94904624852840169098043423),(1599,972895731106103367),(1600,819718361281486902),(1601,15638003879),(1602,9150404814659709632569),(1603,123709354016928),(1604,9298276039463033012434),(1607,534855084556336815274632355976),(1608,1089990971088363721),(1609,986403780672577675),(1610,11437373169657520209951),(1611,133605831155925),(1612,14630510638),(1613,103366643826860),(1614,9335151509363786260680),(1615,37782510941179011878215697),(1616,101167352135815),(1618,114362766442567),(1619,123708816728209),(1620,139104597016748),(1621,145657470096019569166547312004427082432546),(1623,981904030141407378),(1624,1139531665762771132),(1626,120960977551507),(1627,6308724792),(1629,2515318406800500533305395754238018),(1630,1026944420635943057),(1631,3468258127675641741329),(1633,252561531298705554139634548742),(1634,139104597278924),(1635,1135028616763613340),(1636,1067478470241165512),(1637,8389500958),(1638,9335174022963339559112),(1639,557133773543498658208816439354),(1640,120960977551387),(1642,120960976576587),(1644,114857140314784724117061689),(1645,68725785452592),(1646,1135044011537080521),(1648,118211594018951),(1649,544992185666699311),(1650,1139536064882999453),(1651,1896081971361931352),(1653,1711436585663029340),(1654,819735406262214710),(1655,8929206035155875692742),(1656,601707171482019217629267410998),(1657,1139544311555875029),(1658,972895730301067417),(1659,103366643761299),(1661,6937420966373282454330931436748870),(1662,12064621012759039246370),(1663,7969961829223346929810),(1665,1288079523287638030),(1666,12987070831177568550941),(1667,8929066404872709161106),(1669,11437787517865735675935),(1670,27649310768),(1671,9335115476167445512380),(1672,8929215044004330766538),(1673,136905573728423),(1674,114852565094394337404878905),(1675,118761684885527),(1676,544992185666625561),(1677,1094477526137757862),(1679,1026942225773822109),(1680,9187577545774496686231),(1682,21476352048),(1683,1121521666105204940),(1684,80274080784414),(1685,125359158403281),(1686,8782516118010110126727959729545230),(1687,175930249535544),(1688,1657391190574424112),(1689,175930249535536),(1690,9335173998771600531624),(1691,1657391190574424111),(1692,13577452225323027791888),(1693,8929215044004330766411),(1694,914332989407846546),(1695,522480785271013458),(1700,65288746528717261354746001),(1701,1896078671618916402),(1702,6510313560),(1703,563008783870836778),(1704,130306826453197),(1705,13651680549434284195870),(1707,990912328639144093),(1708,13355929156955920621615),(1709,1094478076094898330),(1710,1135026959375114270),(1711,139104932503731),(1712,1089994819580379341),(1713,51680737886233),(1714,1117015863091470423),(1715,139104932790485),(1716,1117015867252736089),(1717,28723388447),(1718,80274080784430),(1720,134704335896755),(1721,8929233021562488823895),(1722,2434178864865653283477311055216692),(1723,16309174450),(1724,1026942225639629000),(1725,517249969341432039186687935647780430217282),(1726,45944568216195855804989487),(1727,1121529913046376658),(1728,8929061902373466046630),(1729,123709823844433),(1731,8560298174177856389209),(1732,8412728725739174199456),(1733,65288783476248604570755208),(1735,75263159357832243644145800),(1737,120406858768467),(1739,13208386729564038815782),(1740,18112901908010467452966108524538298402),(1741,8929061902373466046632),(1743,138555109113961),(1744,16643866729),(1746,1062225701984066208323351543830),(1747,9298122849998177460310),(1748,9298249001915302977622),(1749,968375087236792473),(1751,1135043461781430389),(1752,76171477310752275358351477),(1753,124806650757288),(1755,1026919682631073959),(1756,1135041812513841332),(1759,8043694750228364476572),(1760,103367400738063698075312153),(1761,623997044472097261801946415304),(1762,1693419988130259000),(1763,1099011914909573335),(1764,1094495120471548039),(1765,990912328102273181),(1766,1711436585058926621),(1767,68915671624569631903293594),(1768,896317493198766215),(1769,1094477526137757831),(1770,68915671629080378624761991),(1771,2028481146123219314910669719347234),(1772,85222285762590),(1773,76473708765672976156090523),(1774,103367622207080622914215958),(1775,101167351849095),(1776,136903225057464),(1777,936859786657513607),(1778,9187491977930661314694),(1779,842270998262898835),(1780,6936818046012461760659),(1781,968374535332282392),(1782,79168125919262),(1783,2028374673607142817089751238328326),(1784,120410617364555),(1785,968375087236694151),(1786,511805451490984385436834557390216818393122),(1787,11437499272096421175318),(1789,117657945497624),(1790,981870484633411611),(1793,1139547611231748280),(1794,963853886832238615),(1795,837769589873303595),(1797,119857236893723),(1798,6862891406993494630427),(1799,963872585039691799),(1800,963870386016215063),(1801,5608057922228349820951),(1802,9297978721614217019446),(1803,98967590600806),(1804,1116992771199459367),(1805,11806925092661924167727),(1806,11437373169657520111647),(1807,3367548648892260790728930442054176270729756678),(1809,6308724783),(1810,21475328047),(1812,68915671629080378624622727),(1813,11437247068317056942099),(1814,1819518574713471015),(1815,3468240113277132259345),(1816,8276139231400080858972935762116627),(1817,16711983320),(1818,12416589996),(1819,13356005718149585920047),(1820,7674620241769743368332),(1821,86446239720610825998417967),(1822,963849490866233359),(1823,122408351372412926619615298),(1824,921139219441970303187357696050),(1825,297140974715023048830978760738),(1826,747805852612901954708832616486),(1827,123315045737123898500644930),(1828,828762947891437703),(1829,14362001457),(1830,6863017558368784269427),(1831,222109000056931),(1832,1914089222441812010),(1833,7896048723000072126550),(1834,411078048925814595148352666896638757109794),(1835,2535600814892773518725530872250402),(1836,117570471175457090184601610),(1837,1121530462734844057),(1839,53330340937759),(1840,123314123327853821684154434),(1841,123709554950289),(1842,1139547607540342956),(1843,8412728726285708402833),(1844,123709554892945),(1845,4125806661722910743014263376384913609589063714),(1846,8966135553199758000274),(1847,9187505493131415617696),(1848,8412728728488556888217),(1849,1026944424863858841),(1850,4243233078744483184682),(1851,1026944424864317652),(1852,8412728728487953268889),(1853,1121521666641600657),(1855,68917073743777711762178193),(1857,1139531666568159420),(1858,554660008236408864685138469000),(1859,1139547611231649980),(1860,4243174508307478405146),(1861,68725785452591),(1862,117269494108169190139822114),(1863,5756032695184325312527),(1864,614061784394123961498654203919),(1865,66499000581471836478521478),(1866,9187505493131415257245),(1868,9187505493132220924064),(1869,9298262516566905512115),(1870,9187568541327712297144),(1871,8412670170694258139277),(1872,1116992772810154000),(1874,134702188167317),(1875,981870491076804751),(1876,4612109406824099602463),(1877,206716307021912),(1878,96725208226832052948164622),(1879,91276150149420264703877134),(1883,21476352047),(1885,5050884557557309448314703223832712),(1886,436900847008981018),(1888,5903611203607747166289),(1889,62870525914072482363588744),(1891,119857237680263),(1892,29058596911),(1893,2535548817784198423396314847182882),(1894,6863008500583537827867),(1895,1139547609419653304),(1898,136351925076011),(1899,166029410197518),(1900,66526762164271),(1901,62870046285209169762017416),(1904,824242854582894622),(1905,1134963187700703323),(1906,64684505060910222651138134),(1907,1139540462795194525),(1908,539769061058762446553242501160),(1911,12765628834200420605963),(1912,1026919682966642856),(1913,108203104088588605979025455),(1914,13873068538399537184824),(1916,9298275989428407902297),(1917,9298275991627162722397),(1918,65894131933376787627720839),(1919,9298122867041077305433),(1920,465519862336850895076083253388),(1921,626472924476817994559859818664),(1922,15638143144),(1923,5132066197314019215469570044534936),(1924,8965959893569615552647),(1925,9298140900131283918875),(1926,708167595791243879978815971350),(1928,1135009369000632363),(1930,8117288054694580748349),(1931,11879669898),(1932,76473745663672971553079447),(1933,1103514962096447634),(1934,8043618171433854951451),(1935,76171514204243722117767348),(1937,86446239585475346231975958),(1938,563013732277141596),(1939,8080588236176491692166),(1940,7896044216647773003834),(1941,7895909108658951888924),(1943,7895891089862395895824),(1945,435805674616520401644369838214),(1946,123153691811936),(1947,9150269686874108518416),(1948,9335147001915733975254),(1949,648550785223090219),(1950,74961702814824861019668632),(1952,1139534415481405600),(1953,842273747645841542),(1954,9150593984536695742522),(1955,9298167937122211668057),(1958,79171682705455),(1960,284383374490713565741235274140450503101979439223078946),(1961,13577920650811833794608),(1964,1094477526070378630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c463386ed10a5 0x247c4c98877151e 0x1a2c34088b91332 0x19c3c4819700ba) (w 0x13640a98453010a 0x32d42a7855308de 0x1454275800d0e1e 0x1760258c5d0a22)) (q (w 0x245c4c782c50cfd 0x24120cbc00d0dae 0x269c0cb467f8d16 0xd5c0c08ca70332) (w 0x74a0c0c1530096 0x110c478419782f6 0x35b46338d7c8887 0x19fc0c08443032e))) (q (q (w 0x54c229808500ce 0x32d42a7855309b2 0x2af42e0866d17aa 0x14542758c5d00ba) (w 0x17602585bb0096 0x3445085a11219 0x65e2d088b48303 0x13ac2d9813d08e1)) (q (w 0x2bd46b08bd91612 0x12c02e89ef1556 0x1322221c54f080e 0x110c2568d11080e) (w 0x35845ec8b0909d6 0x27bc5558af50096 0x35845ec82eb00ba 0x16ec02e8af50096)))) (q (q (q (w 0x3144c3405d8096 0x12c275851317aa 0x18842e480cc818b 0x117c06284c4819b) (w 0xbae025805d08aa 0x25fc4bd85f90469 0x262c4c189871b5e 0xbac23784830f96)) (q (w 0xbae025805d08aa 0x3141758e3309fd 0x12c02e845508be 0x2af431884ce818b) (w 0x316025805d018a 0x2aac6d48665032d 0xbae20b84ca832f 0x25540668cd50469))) (q (q (w 0x17422a813d0bf2 0x27bc58481971556 0x33606285b3018a 0x153a09ec8fb15e5) (w 0x110e02e8235888e 0x110c2458bb10dcd 0x17440b87cb08c6 0x12c06680c515ea)) (q (w 0x33142588234819b 0x33402e87cb08be 0x17602580c515ea 0x34450859f121d) (w 0x20342228c98818b 0x17e4310866513d2 0x33621785690b92 0x107c1f285351dd1))))) (q (q (q (q (w 0x2cb42f78601183a 0xe3434d8805136a 0x129435c83330712 0x17240668109090e) (w 0x2a1431085690bf2 0x10bc5828665018a 0x312066c05d0c4e 0x3343d042358666)) (q (w 0x12c440c40cd80ba 0x144c3e58cdd0dce 0x31740258327150a 0x174542804b019a) (w 0x17c41058c98819b 0x2e242fc8805136a 0x13ac11a85690b92 0x12c062842f0b76))) (q (q (w 0x317402e8b050c4e 0x110e02e8a850096 0x20144da89af18e1 0x331433184b10d36) (w 0x117c5ea82350f96 0x189c2e48327019a 0x2a142b485f9085e 0x1740258443160a)) (q (w 0x118c22f8bd50326 0x3341938a850886 0x16ea02ec05d0096 0x153c58e804b0cda) (w 0x1312066c05d091a 0x2c742a780cd0cda 0x33602e804b091a 0x2e3c0c9c3330301)))) (q (q (q (w 0x27bc2d9862115e6 0x3345558b09085f 0x19b426285ba819b 0x17455e848d0a9e) (w 0x2bca221c04b019a 0x11160c985b319c6 0x111207ac0f50e9d 0x2c2402585bb09d6)) (q (w 0x189450244438886 0x117c60387ca888b 0x33455e844308e3 0x3172066c05d0096) (w 0x12c2468513098a 0x37ec19881808887 0x2ab43b38a28890f 0x82c243848b862a))) (q (q (w 0x340c080f515e6 0x110c2dd85270b66 0x121e02580cd00ba 0x196c17b813f06a1) (w 0x19ec35582410982 0x121c3e588170912 0x3342218af51692 0x33602e800d0096)) (q (w 0x12c62e81131609 0x12c2dd80cd150a 0x1a6c15c865c8227 0x1d4c4e783330626) (w 0x17e431e87ef0fce 0xbec0358621160a 0x301c07487a10ad2 0x117c3e58449090a)))))) (q (q (q (q (q (w 0x189c089845508c6 0x2a1406283270096 0x246202ec05d019a 0x247c48d89170212) (w 0x15d42ab800d0666 0xf2a035c04b00ba 0x3362898511130e 0x245c48c88ff11dd)) (q (w 0x247c48d891d1102 0x38645754109801a 0x267c44b8905071e 0x1d6c4974113801a) (w 0x1f3c31089951126 0x4fc0b08998827f 0x1aac331830706e6 0x269c2fb81090226))) (q (q (w 0x74409989c5080a 0x114c042802b022e 0x11bc24785470a92 0xf5c5e084e101d2) (w 0x155c006872f0796 0x3342e185770aea 0x12c02e85730ae2 0x1ae194806b019b)) (q (w 0x15d42ab835517a9 0x12c289805d0ae6 0x44e71983548213 0x18fc0ac8be31269) (w 0x290434d81c10b1a 0x277c4e78b2506ea 0x1dac3b682e10e22 0x18341d781f50ece)))) (q (q (q (w 0x10144d3868f0bee 0x4d409989c5019a 0x214015811703a2 0x123c2a3854908a6) (w 0xf5c5e084e101d2 0x155c00681130796 0x15dc2b885730aea 0x17408485c300d6)) (q (w 0x10241e5406b8096 0x1ac2468b1d17aa 0x12c02e85710ae6 0x155c0898a9480d7) (w 0x17402585b50aea 0x2c741e540cd80d6 0x1ac066848d07e2 0x12c02e85710ae6))) (q (q (w 0x221c2d0887880d7 0x1ac02e804b0aee 0x155c0c98b40819b 0x15d40cb80cd1556) (w 0x426035805d0096 0x4245848bd90279 0x2bd42ba8aab0aee 0x1ac025805d0ae6)) (q (w 0x44e625881e8213 0x1742ba842f1555 0x4ce0358b090096 0xca433181130d6d) (w 0x2aac2ab86af0d4e 0x4cc5ec80cd0aea 0x12c02e8af50ae6 0x1cd45f240cd80d6))))) (q (q (q (q (w 0x1ac1528af28227 0x4fe2a38452827b 0x44c33180850cae 0x2bcc105813d0f9e) (w 0xbec06685f707ea 0x6042ab89ef0c42 0x2f642d985751556 0x15cc1e581090266)) (q (w 0x17457a8a950ae2 0x2a72035c06b0096 0x8d430540cd87ae 0x122a084c06b160a) (w 0x2a745e080e9046a 0x326410581090f42 0xc9c02e804b0ad2 0x189c5428b05018a))) (q (q (w 0x370c373410980d6 0x4ce15282948227 0x4f603580c50416 0x17cc2fb8eb70d5d) (w 0x4f40428453079a 0x10c43b8873f136a 0x1adc1e5881f102a 0x188433184bb0416)) (q (w 0x189c37385691932 0x2a1428980c50aae 0xc9c54e87a10212 0x316035804b00ba) (w 0x73409a8ad7198d 0x58620c8452827b 0x4f408b80050056 0xf5c648853b1782)))) (q (q (q (w 0x342e180c50782 0x12c084851300ba 0x1f2a006c06b150a 0x144c006846313b2) (w 0x1ac54283270212 0x20a006c04b00ba 0x2ac058804b84fa 0x1ae31086d280bb)) (q (w 0x7f40fb83511641 0x254c6e689588107 0x2f5454b40c5910e 0x53c18080e68213) (w 0x344f941818292 0xbc01584e68327 0x2454078886c805f 0x340b58540832f))) (q (q (w 0x8d605d8a488383 0x345217bc00d19b5 0x30a44fc8e5f159a 0x82c39d4301801a) (w 0x81c18a4307801a 0x38cc3734327866a 0x11ac0e885c2866b 0xfc614086c486ab)) (q (w 0x70a1edc3db146d 0x1b62217c00d1576 0xa941d444438676 0xb7c5278d8a88d7) (w 0x121e00689be85bf 0x3892245c00d196d 0x82c41d44bb9506 0x291c62a44c19096))))))) (q (q (q (q (q (q (w 0x13262378c7e898b 0x132e03c807d04bd 0x2eea267cf3512ed 0x3441344bb8976) (w 0x14d60068c5e89ff 0x3c0a2a0c00d1829 0x1b451345699b66 0x344f1406d9ab6)) (q (w 0x70e00681c28b1b 0x13420e3c00d038d 0x342d844d1801a 0x168600685ac8b3f) (w 0x7220e2c00d0389 0x3451941c9801a 0x150e00685428b5b 0x16ba29fc00d0a7d))) (q (q (w 0x342d545af801a 0x135600684d48b57 0x134a26bc00d09ad 0x342a244d3801a) (w 0x16c60068a448a8b 0x27c22d9c00d14dd 0x3458f45b5801a 0x183600689ca8c17)) (q (w 0x2b0a313c00d15f9 0x3453d4631801a 0x19b60068c128cbb 0x28aa33fc00d1845) (w 0x345034681801a 0x1b4e00688c68d17 0x30a2367c00d0d9d 0x344f646d7801a)))) (q (q (q (w 0x1b9e00688288dcb 0x33ea376c00d188d 0x34617470d801a 0x30e00680c28e1f) (w 0x27ea1eac00d07a9 0x345c94717801a 0x1cd600687ea8e5f 0x34fa39dc00d1415)) (q (w 0x3445e4749801a 0x1d6e00689e48e9f 0x288a3b2c00d1ac5 0x344114769801a) (w 0x1db60068a0e8ed7 0x1d7a3c4c00d1885 0x343ac475f801a 0x1e360068d4e8eb3))) (q (q (w 0x1e923cbc00d1705 0x3474547a1801a 0x173600685cc8f4b 0x1f323d6c00d1ce9) (w 0x3440147af801a 0x1f3e0068ac48f9b 0x30da3e8c00d1d79 0x3465f47d5801a)) (q (w 0x1f760068e2e8faf 0x3aa23f3c00d1a59 0x3429c47eb801a 0x1fc60068ed88a73) (w 0x3a223f9c00d1c45 0x3465d47f5801a 0x1fee0068e3a8fef 0x27d2401c00d14b5))))) (q (q (q (q (w 0x3437c480d801a 0x203e0068f248df3 0x3c3240cc00d1e45 0x34682481b801a) (w 0x207e0068c3c903b 0xa2384c00d0e11 0x3459a4029801a 0x18b6006862c9047)) (q (w 0x30ea413c00d1435 0x343da4829801a 0x3600686f28f6b 0x2282379c79d09a9) (w 0x374207ace1101ea 0x3a742dd485b806a 0x70c4e08e0c9113 0x231e203853e917b))) (q (q (w 0x6c2474c08b038d 0x140c3be48f180f2 0x10a432048fb89fa 0x115c3d887e30b5e) (w 0x239608a88e491fb 0x183a47fc5571775 0x5640e24825904a 0x241e0bd8dce920b)) (q (w 0x248e002800b0231 0x4dc220843d0371 0x1dd20dcc52d0796 0xa4221ec4a10182) (w 0x88422544418442 0xa4c05c8059003e 0x1cfc0e381c5052a 0x2692225c2ef0e36)))) (q (q (q (w 0x181a3bac24f1a66 0x110472a498f845a 0xebc22583ac934b 0x2dc0e149af8ee2) (w 0x3ab205bc0eb0252 0xc924d8c7710e7e 0x139c35783f51906 0x1ec24dac51b0696)) (q (w 0x1c6c36749bb8326 0x16fc0638148937f 0x1dc440a866e818f 0x19be1bf86cf0326) (w 0x1d9a4e2c0931db5 0x2b3436b49cb8326 0x274e0c987e293a3 0x1bb24ecc299090d))) (q (q (w 0x307c2e249db849e 0x27961c78e2493c7 0x26ca4f6c7f31205 0x9ac37049b3854e) (w 0x27c616b8de693df 0x154a47fc37711fd 0x201c73683a50352 0x6a66ad82d905f6)) (q (w 0x16dc37bc6f708a5 0x201e23a85408b6f 0x15124f9c79d0239 0x17244cb49f588ea) (w 0x15165e7854493f3 0x16fa4fdc53510a1 0x193a4fec58b039e 0x64c6864a059a2e)))))) (q (q (q (q (q (w 0x282e04581c4940f 0x17bc10585c91235 0x2142da4a0f8be6 0x286656486c69427) (w 0x249250dc1530e1d 0x26fc40cc819117a 0x1a8e3518c649447 0x1934515cb3909fd)) (q (w 0x25e07880969467 0x28de0468e590385 0x17ba522c9d30c85 0x3cc2694a4f879e) (w 0x2c945214a5789f2 0x1942521c6e7140e 0x1e7426b4a2b9456 0x296e3a986ce94b3))) (q (q (w 0x2cc2530c9d10d71 0x1e743724a638732 0x29c61528a0694df 0x18723e3c7c70dad) (w 0x122a53ac1dd03c2 0x38f40e24a7b8652 0x43453b4a83914e 0x29ec0a34a77807e)) (q (w 0xa6405489a694f7 0x70c3888767075a 0xfc53d80e90056 0xe4c0cf81a30e32) (w 0x54c4538377072e 0x15742d0419f9ca6 0x229c074870e8347 0x2b1c4ea439382a6)))) (q (q (q (w 0x252c65e85271082 0x1d9c4a784eb0346 0x311473049d58f62 0x255c27d85010b5e) (w 0x68c2ae8c190756 0x53c4a58329069e 0x1d9c3d889d5018e 0x2534389871115da)) (q (w 0x25240a989371192 0xfc10e81f502f6 0x31e1c980891ca6 0xe340f585c70185) (w 0x23244a683ab1716 0x255c4e580f7126e 0x8744868329069e 0x54c45381c50386))) (q (q (w 0x2a164a78e7094f7 0x7ac1c68b790759 0x1dc456686dd1756 0x30643de87b300ae) (w 0x2a144a581a30aba 0x68427589d50f46 0x3dc53d8147029e 0x253406381c50386)) (q (w 0x54c45389371192 0xfc10e890d0026 0x5ec4a483931ca6 0x3a0c29540c78112) (w 0x30a1f9c3f319ca 0x6740a44a7b9506 0x29ec65e80a907e6 0x253c0e28085006e))))) (q (q (q (q (w 0xfc0cf8153114e 0x8cc11c80891ca6 0x25641c989bf069e 0x16b44a54233818e) (w 0x1a721f9c4eb0a4e 0xfce1f98957158e 0x273c3d880951082 0x2140e287150e22)) (q (w 0x53c2758153114e 0x51c0d086c70cc6 0x394c01f83930466 0x2240cf80c712b2) (w 0x1ec440283f28d3b 0x1c4453d43f389d6 0x53c0a9884107e6 0x51c0d086c70cc6))) (q (q (w 0x394c01f83930466 0x2240638959033e 0x2ac1fc8cc887e7 0x684364869d07e6) (w 0x51c0a780e3033a 0xe4c06389590466 0x67c729894f007e 0x4ec38c403f8112)) (q (w 0xd4a063c0e1033a 0x2ca09dc6a50606 0x1c6413f862f135a 0x8ce4a780e1033a) (w 0x1c544ab8ac71011 0x3a40dc81c30a52 0x12dc09d8233028e 0x13ac0a9894f0cc6)))) (q (q (q (w 0xa6456389c88373 0x168405985210f7a 0x155c69581a50b1e 0xec4a781b90d8e) (w 0x6e6275894b1ca6 0x11fc10f86490621 0xca43c986d9075e 0xc72c84a3071a)) (q (w 0x2eac35e80c7028e 0x3a407b80570d6e 0x150c3b88acd010a 0x1ef43d981c50386) (w 0x2a243888aad0f46 0x25642ae89d50346 0x23244a684eb0372 0x25240a988a7126e))) (q (q (w 0x24340cf801302f6 0x224729803b007e 0x187c4a78cbd1296 0x3a406381488007) (w 0x54c0e281c3010a 0x54401580c68373 0x392c1d78329029e 0xc0dc87110ece)) (q (w 0x394c01d803f114e 0x3b042cd40038112 0x3b02063c0e90056 0x29e40e285af010a) (w 0xebc3b3876f0e22 0x1574063814f0652 0x6740d086c912b2 0xec0bd894902a6)))))))) (q (q (q (q (q (q (q (w 0x26dc0e140c79ca6 0xca407483af033b 0x54c06381510292 0x68a063ce530076) (w 0x1b143b7895914f2 0x13ac194813b075e 0x25640d286c88277 0x1c4422a89d50156)) (q (w 0x3a401581c31842 0x5ec4a48153114e 0x224729803b033e 0xc4a78cbd1296) (w 0xcbc36c41a589d6 0x15c1d781b99cb2 0x7140e18c190ee2 0x1c443d187bd0712))) (q (q (w 0x15744ea81a30cba 0x1c64364826312b2 0x6940a380e10342 0x253406384eb0276) (w 0x54c45389371192 0x24340cf817b1292 0x224729803b007e 0xc4a78cbd1296)) (q (w 0x253c65e40039c96 0x31e1cb8ee4807f 0x1df209dc1cb0005 0x140427d86650e96) (w 0x1d042d085af059e 0x1d8436c86e10aae 0xddc174826b0366 0x2b343b387b10756)))) (q (q (q (w 0x47c3898711016a 0x255c0e386310c1a 0xca41a780e90056 0x23244a681510292) (w 0x61c1ab890d126e 0x2144538021043a 0x23d43f88956828f 0x47c0cfc14f069e)) (q (w 0x4ec0a380df121a 0x72c01f894b0086 0x6862028e9e828f 0x24340a3802b033d) (w 0xdca0a3c0430396 0x2b1c316419f8996 0x69603f852112ae 0x13ac01f894b129e))) (q (q (w 0x389447a4233828e 0x6d43de83770ee2 0x2cc22a8d2b13ce 0x252c0e5894f0466) (w 0x13ac09d8043007e 0x6c2059c8a7028e 0x27142ab81ed01be 0x23d44d787bd0b42)) (q (w 0x2cc14c80a3014a 0x2140a384eb012a 0x72c49b88c9129a 0x4ec021803f1296) (w 0x69405540a3914e 0x72c4a7859f08aa 0x28c021803f1296 0x28a475d8ac6814b))))) (q (q (q (q (w 0x253c05287bd0ee2 0x23d405180430396 0x28a43578ac6814b 0x11540d080aa8167) (w 0x2cc3b78a790b3e 0x38c06f811f0066 0x23d40528151029e 0x72c4a78239047a)) (q (w 0x28c021803f1296 0xca42fb80b2814b 0x30c1528a290c86 0x1edc59287bd0ee2) (w 0xeaa059c45513ce 0xf2c56380e31e2a 0x2cc69583f90a42 0x1fc4f387bd0ee2))) (q (q (w 0x29405880a908aa 0xfc4a581cb129e 0x28c453813b0086 0x14c1748ba0814b) (w 0x71c18983150036 0x166c3de871b0ea6 0x9ac0d985570b5e 0x2a61d783ab06ee)) (q (w 0x2fc0b886df01dd 0xc542d7801b00a6 0x29e40e381c30626 0x1d9c3b78711155a) (w 0x140427d84550152 0x8e407489570162 0x5440a48329069e 0x243449b88c9129a)))) (q (q (q (w 0x252c0e5818706ae 0x84021821d007e 0x13ac05188a70276 0x253c50e40a9814a) (w 0x1012059c0a901c6 0x53c0f683cb0066 0x8e411e807900fe 0x37c05980b10156)) (q (w 0x29427580a901c6 0x10c0e5894f0146 0x28e2758d4c8087 0x114052ca1d0155) (w 0x96c03984310796 0x6d407180df14e6 0x31c4a7807d035e 0x72c00180210086))) (q (q (w 0x16843aa80b08153 0x2ce2ab84eb1a56 0x3840d7807905a9 0x31c0e580030e32) (w 0x2a605480210086 0x6bc03e8b4f0e31 0x10c06381cb0006 0x2b1c05940ef8042)) (q (w 0x1c646c780ef1b16 0x6cc0d7843f00fa 0x10c063894b129e 0x72c01f80030042) (w 0x292001c0a90076 0x38c070871900fa 0x72c021894f0006 0x1de2001c0a90076)))))) (q (q (q (q (q (w 0x9ac10f81eb08ae 0x13ec1d783ab062a 0x2b1c2d085af0a02 0x1c641728d8f12ae) (w 0x155c21f807d0142 0x1d9c3d881b3035e 0x1c5438880df14fe 0xac0e38e53023e)) (q (w 0x24dc464894d01d2 0xfc4a581cb121a 0x8402180c7114e 0x522052c003010a) (w 0x6bc2ab80a10146 0xfc4a581cb0366 0xc0108043018e 0x31cc539403f814a))) (q (q (w 0x4ec01f80df012a 0x8402180c70006 0x7d40fc82b28007 0xfe5d386e68043) (w 0x1b9a021c62114c1 0x28e2f880a19412 0x1d9204bc2a5012d 0x1d4c15b40a5854a)) (q (w 0xe1c0dc40a98e7e 0x1fcc3878a070716 0x148456b40b3854a 0x2cc0aa8b58818f) (w 0x23244a689530f5e 0xcac10582a5126e 0xc4438a71065e 0x2434105809710ca)))) (q (q (q (w 0x229c047808d1c7a 0xa943e7400391ea 0xe00188f5121a 0x15e41e383c31999) (w 0xe0018950812f 0xd52059c45b0b5d 0x147c54e80ef8a4a 0x51e17486da8277)) (q (w 0x16ec36386830f95 0x61e196847682e3 0x221c4ac856b0189 0x32a4131871e818b) (w 0x193472086630ffa 0x7e473241a18d62 0x198c30f889c834b 0x152406a84948373))) (q (q (w 0x274435e421f895e 0xa5c79d871c8467 0x10742064239852a 0x641258b56852f) (w 0x1c3c0e2836500aa 0x1b5c54686e5159e 0x13b4278877c856f 0xb5654686d6859f)) (q (w 0x2d5a181c56b0ed5 0x89c00a826b05e6 0x4ac1d780b70252 0xdfc1194015838e) (w 0x4a63328788816f 0xeac15482ad0885 0x34f42a8412b875a 0x541d542278a9e))))) (q (q (q (q (w 0xfe01f861c802b 0x1702119c3331265 0x7b415942a988ce 0x35e415441ed83de) (w 0x9f471a41ef8a4a 0x7bc73142a982a2 0x147c0778a0c83df 0x112c43c42f39cc6)) (q (w 0xa540ed8885111a 0x340c45c432d8e7e 0x281c196838f12d2 0x2a6c367871b090e) (w 0x21465e82f30532 0xec5b742f38186 0x10fc17980ab08a6 0x398c28f8515183e))) (q (q (w 0xfa0f7c1ef08ce 0xb1437642f3849e 0xd3e1528290865b 0x1c6c14981c71bd9) (w 0xfe423643538e7e 0x135c24f848086ab 0x12a4339436589aa 0x20541bf80b70d72)) (q (w 0x93c3d743938326 0x7aa1cbc931132a 0x26fc51c43f386f2 0xd8c1bc86d88887) (w 0x3a32225c1bb1cb2 0x112c38786810e02 0x112e36786eb1502 0x532236c0f11051)))) (q (q (q (w 0xac4549447f8082 0x162c0e685c08903 0x128e086882a893f 0x70a26ac0d31d4d) (w 0x22c305458f93d6 0x154c5b985548b37 0x183626d81128c17 0x1a762898e5b0231)) (q (w 0x183c1e183ff0d11 0x1a2616882d9113e 0x1b5c3878b5f1aa5 0x1ade58a896e8d4b) (w 0x1aaa35ece9b0969 0x36e424b8713895a 0x21e427a881e8e3b 0x1c3c42b88a71172))) (q (q (w 0x15440a98d5701d2 0xb6416b82d10e3a 0x3d0c08681150d7a 0x2c479747418632) (w 0x152c22385a11e2e 0x15542ab84b50d82 0x29e40a9808b0aa2 0x125c372870f0b6a)) (q (w 0x1d440ea8b21012e 0x281c19e81a08d83 0xa9459c8377070e 0x21e458984ff0fe6) (w 0x22b445a88571162 0x1d043a886c11136 0xb5c16c82b90d1e 0x43418c8ddf01d2))))))) (q (q (q (q (q (q (w 0x6867a18025022a 0x1e6c6a68d9309a5 0xa945e246c189fe 0x1af438e85508e83) (w 0xb4416b870f02a6 0x45416c831901d2 0x6847a1810d1156 0x1fcc1778a288d7b)) (q (w 0x2ce440086b71c82 0x1c3c27f876702ae 0x1ac43a8888b0326 0x3a415c868f0d7a) (w 0x22ac468893b0026 0x4540d082d912e6 0x190a0abc0c31e86 0x167c6c385f7054a))) (q (q (w 0x1b241bb8e248343 0x10c4219852d0a32 0x114c20c83c1078e 0x1dc459081a108aa) (w 0x29e43738b250d9e 0xcc0ab810d0dca 0xc647a18ddf022a 0x1adc32841a185b2)) (q (w 0x256c23a84ff1672 0xae40d089731296 0x3d0c16c8157022a 0x73c74c41578186) (w 0x18fa0d0cc0f194e 0x1c3c35ec8b91996 0xdcc0a981930fc6 0x8f40048ef104f6)))) (q (q (q (w 0x3d0c59080e90532 0xc6416c889f0bee 0x30436e427b85a2 0x2d7c02981eb0c9e) (w 0x16d41c486b3067a 0x121c50386d70e1e 0x265446f894110e2 0x18fc2ed86210c56)) (q (w 0x1ace15280c28713 0x97a1c4c9d30712 0xdcc13bc0ad04ee 0x190c1bb885308aa) (w 0x30c15287f30116 0xe2438785b502a6 0x4c07482b913a6 0x3d0c012810d1bbe))) (q (q (w 0xc6416c889f0bee 0x18fa13dc27b05a2 0x332c59283898d66 0x17dc13d88b90dce) (w 0xb4418c82d9113e 0x2a5c40b819a84f7 0x1f2c40b8d668337 0x15d42c384188e3b)) (q (w 0x88c4ec82448e97 0x1b0c1bb83990d42 0x16ec5ec84330d92 0x2c8438e84530e96) (w 0x1a862c38a62848b 0xc6c168824504f5 0x55c01980251bbe 0x4620abcf430632))))) (q (q (q (q (w 0x258a122cd270a42 0x224a13dc96516e2 0x9ec0ad889516e2 0x22440ad896084f7) (w 0x1b5c3878b5f04f6 0xc6e267853084f7 0x1b923aac38f0975 0x12c424c46f38de6)) (q (w 0x1e4e03183728edf 0x1aaa3d1c85d0d39 0x3b3a3a3c7470ede 0x1a7435547b38a3a) (w 0x1ede6ae88aa8d3b 0x20262f9828d0c85 0xc6c4048ee312c1 0x13fc2da87e30f92))) (q (q (w 0x16da404c3cd0326 0x18241fa880b1476 0x22242dd86bf153a 0x1ecc0cd86af0f96) (w 0x2c84002869d1bca 0xfd437b880a8337 0x16de5908de10c12 0x20ca3d9c70f1155)) (q (w 0x1b9413d8a790166 0x90c608827b1156 0x183c67283cb047a 0x1abc59085b71592) (w 0x155c35586830cc6 0x22c45898a329017 0x154c13d4817916a 0xdcc0318071036e)))) (q (q (q (w 0x18e40b870f02a6 0x20ae002817f1d25 0x217607480e500c5 0x5dc3c9c7930369) (w 0x205c031827b025a 0x1a0c405882b10ba 0x3a415c86ab0cc6 0xb6416883190336)) (q (w 0xf7a031c2d702ae 0x10e4687419b89ba 0xf04209819b08a6 0x2c840028063048a) (w 0x18e16b831902ae 0x66c039843b08a5 0x1412283c10826 0x9ee13d88168337))) (q (q (w 0x1aac33188d31056 0x2c841cd80e90336 0xae4031836906d6 0xb6416b831902ae) (w 0x66e1bb87f280c7 0x1a41b983698186 0x18e0ab806300ce 0x64c2da87e30d79)) (q (w 0x3a404282a51017 0xb4418c889f0bee 0x217603182d90186 0x3c9c649860d0aa5) (w 0x2c84002817f05d6 0x304412281128c1b 0x9142308e84910f 0x3a123d1c0050f46)))))) (q (q (q (q (q (w 0x16bc18d48898b76 0x222422a84671012 0x1aac2708663102e 0x2c8407481110f46) (w 0x1b9453c889f0bee 0x1e8e3a381930fc6 0x12fc0a881cb04f5 0x1ec35585190cc6)) (q (w 0x3a444387a30232 0x214a03dcb21000a 0x202c35e808b1a72 0x1f8c306807b054a) (w 0x8f430482430326 0x3a416b82b90d12 0xc6444f85f702ae 0x18c16c80c305a2))) (q (q (w 0xa94573406390ba 0xc9203dc87110ee 0xb6411183490a12 0x35320abc06305a2) (w 0x268c2cd424389ea 0x1f3216bc84504f7 0xfac4c745198aba 0x1a262338e948c1b)) (q (w 0x18f23d1c34b14d5 0xc92404c3e307ce 0x3c1456b48179796 0x38f242ecd9b1c06) (w 0x1d62443c08b1e6e 0x60a444c70f145e 0x18c192489d8aea 0xd40198bee913f)))) (q (q (q (w 0xb60168f08806b 0x9d64f88275138d 0x234e51389c703c9 0x2c4f8827504bd) (w 0x29c213ac0071eb2 0x243606188f58652 0x31924a4c2d90642 0x252e0f980c311ea)) (q (w 0x86c17c498f85b2 0x287405842f983ea 0x4e42d98011010a 0x78c15287d7026a) (w 0x7a441680c303da 0x3a416c88d90efe 0x9d44f082750232 0x4e616c894906ee))) (q (q (w 0x16ca0cec19d1c49 0xa9442288ab0116 0x30c2298a1d0f96 0x2dec26f85e50052) (w 0x11c17d870b0cb2 0x5dc0378067074a 0xbe44c7837701d2 0x11e4a4813905b2)) (q (w 0x11c3bf819d0185 0x2524074827502a6 0xa45cf404786ee 0x165c1008d1b0692) (w 0x28743e582a516d2 0x4e608c84df08a6 0x6b42bf824502a1 0x20ac46b87bf1802))))) (q (q (q (q (w 0xd1c0d48e6d1a36 0x17945ba81390222 0x30c3858659105a 0x794034807105f6) (w 0x9d40238bf5048e 0xbe44a4898f06ee 0x134c4ab404785b2 0x35a47648ab10f3e)) (q (w 0x2422983490f96 0x11bc33185e50a9a 0x1c2c32c882d1cda 0xb6406182fb189a) (w 0xb401a800504ea 0x45417f8dd30652 0x263c0238dd3021a 0xb64a480e906ee))) (q (q (w 0x234c06188f51ba5 0xb64a4802d00da 0xd61a5852108fd 0x27a2023c6090d45) (w 0x50c3ca413989e6 0xf0c3418a18833b 0x6b627985a08353 0xc7a122c4f30b3d)) (q (w 0x20ac0f142d9913e 0x50e005814285f3 0xd1e1e1848317d5 0x15fe10b834905b1) (w 0x165e249848d0231 0x3d022d9ca290185 0x18262ba85bb026e 0x301a32bc6790cad)))) (q (q (q (w 0x1c61946a3878e 0x6a61e481a88e17 0xf6a3cfc5df1e71 0x7440f743db8782) (w 0xd1e1e4834683df 0x4f2398c1dd0e61 0xed421e413d8a4e 0x44e7198112887b)) (q (w 0xa2134c2690ee9 0xf141ed47758d1e 0xd161a28d3487b7 0x26d201ac10d0069) (w 0x1a3c40647d78222 0x20ae51b81c4901b 0xf2a44fc51b1b91 0x10cc20c48d387b2))) (q (q (w 0x6560ca80e691af 0x163246cc3331141 0xe0c10c458d946a 0xe0e07481c68433) (w 0x1aea4a4c20105b1 0x344a4c7c8b913a2 0xc0c79549a39ae2 0x2f62181c7171dfe)) (q (w 0x167c70d49ad83f6 0x1d744ff8a790ece 0x25c464f89628ebb 0x26d60de8999109a) (w 0x2494151855d0cb9 0x26d44938935107a 0x1adc051465d8eba 0x88a051c96f12e6))))))))) (q (q (q (q (q (q (q (q (w 0x3c448742238e0a 0xe8c0d9470590ce 0x21841a089328747 0x228c53e88b88ebb) (w 0x11b449349b59152 0x22ac4ad891110d2 0x124416e866088db 0x27261738476936f)) (q (w 0x290a4e9c317062a 0x26e445d49d58562 0x236445b48bb92ea 0x8ce11989089373) (w 0x27664588dc5116d 0x215c41983370eb5 0x22ac45888a1116e 0x3a1c1418c7a8eb7))) (q (q (w 0x27861998d2e8507 0xac441949e792ce 0x20ea4dac9b513d7 0xe3c49a49f193f6) (w 0x1bda441cafb1106 0x33427049fb89aa 0x133419e83ae819b 0x4143bc877d03d6)) (q (w 0x154c5598554820b 0x19c620b8670941b 0x286648b81011161 0xd2c0208195029d) (w 0x31c20cac035021a 0x121a3e2cd310f8a 0x9943984a2f934e 0xd861b1836100b2)))) (q (q (q (w 0x1cc642b8341116d 0x13ac2798dc90111 0x27f45fb8bd29467 0x119c6c449fd8b16) (w 0x29bc0c84a37994e 0x28ee2c588b89473 0x30a530c34b1cb5 0x22e41c78a638fe6)) (q (w 0x22bc6078879153a 0x20cc52a80c294d7 0x1d9c2b08879039e 0x49426b45618326) (w 0x265a52ac475023a 0x265a53dc919170a 0x17ec47389451b32 0x19042ec85f90bfa))) (q (q (w 0xa643b44a7d8c86 0x162c4478a9c950b 0x1e7e3cf8982950f 0x902545cdfd1e39) (w 0xca444442418cf2 0x2a6612787d49527 0x3312551cecd121d 0x17461e083c30ba2)) (q (w 0x1a840fd8bd902e1 0xa9432041718732 0x119c4d38640954b 0x187c3738b2508aa) (w 0x2cf42dd83990d92 0x5c60fc8bb502e2 0x31dc54188071ea5 0x2dbc1fb86a7015a))))) (q (q (q (q (w 0x3b1c26a86f7153a 0x2c94152863f0bee 0x7ec37286e7159e 0xa1413f86bf0aae) (w 0xdcc1b780c302a6 0x15d430f82790732 0x27ea13fc1710b16 0x9fc5e380cd09ba)) (q (w 0x160c24c86a103f6 0xe6467b837306de 0x5c42c5857504f2 0x5c42c181fb0f96) (w 0xfd42db8160819b 0xca404286af0c1e 0x1dc42ba8a291362 0x7cc36780c3054a))) (q (q (w 0x7ec0b885830f96 0x7e40668ba9135a 0x252a0b0c6a10732 0x3345d4816100c6) (w 0x2272031c39903f2 0x9d413c86c90b16 0x18c513806d1ab6 0x2ac15a40cd8732)) (q (w 0x13e442b416184fa 0xd0442a4171916e 0x3ee07d8e2a84eb 0x9fe20e84270c2d) (w 0xa1611682210be1 0xfb41f787db0c85 0x38cc17f856887df 0xbfe7438ad70482)))) (q (q (q (w 0x1076242850f09c5 0x135649785c91259 0x288226ecc811231 0x10cc319450f849e) (w 0x962219c6c3176a 0x123467045698e66 0x1b3c38d89048b07 0x18ce07787568b6f)) (q (w 0xbfa0e4c9bf0391 0x2f6425a42838506 0xbfe33c80c715ae 0x16f225ac34b1c91) (w 0x1c5a292c52508c6 0x2d9c22946a189e6 0x321a35fc4550c6a 0x264a361c467039e))) (q (q (w 0x1f6e30d87ad0c42 0x108413780ed0819 0xe2c44840ed8bb6 0x18642eb85c9134a) (w 0x15c0ed822101da 0x1b3c39f82930f5e 0x108617786e7174e 0x10344258423013d)) (q (w 0x1e2c142822b052e 0x177423c86df16b2 0xdbc15c864d0ca2 0x774123861504a2) (w 0x2d7c3738a090842 0xddc50382ef0dae 0x26ba115c3b3090e 0x22d442782978116)))))) (q (q (q (q (q (w 0x8ac4c088e30843 0x1082115c6cf0766 0x11e43a144219286 0xa141238b5906de) (w 0x1b9c50485c90f5a 0x22c2211c6d716be 0xbbc3678423052e 0x29d42438377140e)) (q (w 0x229223cc6e7174e 0x212a23cc4791416 0x108423c883f0846 0x281c1778a830d9e) (w 0x2e9c53a848706ee 0x2a0c1158ab90dce 0x2e9c299815302f6 0x108c210422b8dce))) (q (q (w 0x38f42ed83b7134a 0xa4c30d803f04c6 0xddc1b9824704be 0xc24503848705de) (w 0x29d4367873f0186 0x283420386e7174e 0x1bec00983090456 0xb406186e5159e)) (q (w 0xa5a115c0c3054a 0x213445982938546 0x8ac4a0897d11be 0x3312115c0c30d9e) (w 0x1b8c4b7429788c2 0x11e60c988050e2e 0xec0a683290b65 0x12fc23c8d69021a)))) (q (q (q (w 0x115414b8663096e 0x2874367877108ce 0x11942308ac9199a 0x1dac2ab8abc852f) (w 0x119c22a829712da 0x30742ab8d3a852f 0x25b44c585c90ed6 0xf244c1897b12fe)) (q (w 0x3bea23cc6e7174e 0xec279814d0696 0x12cc18180c5021a 0x64c40a854f1b96) (w 0x29e42cf84eb0ed6 0x12fc35643038dca 0x43401d834b029a 0x28742238302896f))) (q (q (w 0xb422a846708f2 0x133c55280c28607 0x64c3f1830308f3 0x1daa181c45508ce) (w 0x11e4181859f8aae 0x119c0c987e3052e 0x1adc0a2429788aa 0x1d342a8414592e2)) (q (w 0xc92181c5770b7a 0xf45288025121a 0x18d42f744798076 0x16f62e48a7d0c2e) (w 0x22c44a884ab10dd 0x1f6c12485bc8c2b 0x2e9c50481930fc6 0x12ac43845bd8dce))))) (q (q (q (q (w 0x21ca30bc9531166 0x186e45a89550956 0x127430a86170b7a 0x152c0a985bb0a5e) (w 0x101c3728acf06e6 0x3c5c13b45bd854a 0x29f435f8d9684ef 0xdc1008dd504c6)) (q (w 0x14bc1e683c9093a 0x28240c987e30b7a 0x16ec15286e7174e 0x186c2e488170a96) (w 0xdcc0a986150c2e 0x14be01686e5159e 0x3074297898b17b1 0x152c2dd861b0b92))) (q (q (w 0xdcc0a986150c2e 0x2b3c3f9837705de 0xb43738ba70dca 0x2541948817080e) (w 0x1b3c3b88a2908f2 0x70c5ae86a48a5f 0xddc1b981530c36 0xb6418f82b90fe6)) (q (w 0x1b9456780e90062 0x30746cf454b805a 0x185c30d85c91b2e 0xddc1b981530c2a) (w 0x80419085090fe6 0x14bc20383d9006e 0xca413b854b102e 0x1740e880c31452)))) (q (q (q (w 0x1b94567809508f2 0x2e9c50486cf0ee2 0xc0a297c02d0dce 0x3584297817b039e) (w 0xc0e1158297005a 0xdcc78b84cb015d 0x25406187f306ee 0x294401283248997)) (q (w 0xddc1b98277007a 0x30c51487f30652 0xf63678771012a 0x30c13b8c310fe5) (w 0x132c0e5803c8a5f 0xf6115829702f6 0x132e4c9838f1121 0x266409c8be31a6d))) (q (q (w 0x26242114139932e 0x4e42e48c1d128e 0x20143f18145018a 0x1b9c5d38193102a) (w 0x26742b58dcc818b 0x4e64ca889512e6 0x5162298033102d 0x31617780c50995)) (q (w 0x16ea211c32910b5 0x7543a58433167a 0x43401282d100ba 0x10ce0028325063e) (w 0x1d2c0318abd0445 0x2cf40a64063805a 0x2af466283cb097e 0x1bdc29742238ba2))))))) (q (q (q (q (q (q (w 0xb4403181d50446 0xc40138c6500ba 0xb40028433042e 0x88e04a81450822) (w 0xf2c0ea85290299 0x25c031805d1d4a 0x319401880271a26 0x88c2bf82d91642)) (q (w 0x108c208802d0ea2 0x25414b8329028a 0xc600280070456 0x1fcc09c836b0189) (w 0xdc19085090a5e 0x11e402e81d5021a 0x20540188303007a 0x104421181930186))) (q (q (w 0x4c1948145080e 0x8ac04a8297005a 0x16ca018c005000e 0xc401ec6cf0ee2) (w 0xf041fd8efc8063 0x25e4149405d800a 0x18e425893f11b6 0x25744c0864b1299)) (q (w 0x229a04bc5dd0bae 0x210449b88c90526 0x2d7c04b86cf0186 0x31601680310dae) (w 0x4e60a2802b102d 0x51642581731099 0x22c445481731165 0x250446f89ae829b)))) (q (q (q (w 0x18c0a281730116 0x24e4149884280c7 0x3140a68063119a 0x25c36789a70186) (w 0xb401886d716be 0x18c471842080c7 0x25c36789a70186 0xc401686d716be)) (q (w 0x18c15c8ca080c7 0x1c5c6d24063921a 0x9144b740c58dca 0x281a0a2c9511322) (w 0x338c4ba4173934e 0x7564ba88690682 0x255c4b38539116d 0x2b02115c0311a32))) (q (q (w 0x34dc31684590ef2 0x216443185590fe6 0x1094115886710ea 0x1f8c0ea87171a9a) (w 0x1b5c5af80970326 0x18b20eacd690062 0x26444b7886f0682 0x21ba0eacd6903aa)) (q (w 0x3464115c9910a16 0x22da122c6cf0ee2 0x266c4b388751b82 0x199c532429792ae) (w 0x34dc4f483cf084e 0x21cc08e82a5104e 0x914433886510c6 0x1b943ce8099052e))))) (q (q (q (q (w 0x25c0c988050fc6 0x7542d286d716be 0x1b3c3b8822b00c6 0x109c53242458062) (w 0x13bc15288271a6e 0x142c432886309ee 0xb2c2f68650852f 0x295402981651c3e)) (q (w 0x12ac4d782ef067a 0x11d415287f31452 0x259c4738875116e 0xa5c4ab89451336) (w 0x4c184822b048a 0x1e74567809906ae 0x1b3c39f87710dca 0x2d7c04b81930fc6))) (q (q (w 0x7542d280310dae 0x26601680c300c6 0x7bc0b081f70565 0x75623381d10162) (w 0xdc5fd84b911a5 0x7dc1188a771a92 0x43405881610566 0x58604a803b03aa)) (q (w 0x25401d80050a5d 0xc40b081cb1d8e 0x9520b0c09900c6 0x28a44138a4505de) (w 0xc240a282a50fe6 0x1b3c3b886e514f2 0x1fcc1378aa4828b 0x7540b08455028a)))) (q (q (q (w 0x48401d81930fc6 0x30c03180950132 0x183c29084b68133 0x9dc2328461143a) (w 0xec2bf80951642 0x3b0a0a2c34b000a 0xdcc50e81830396 0x142468983990d06)) (q (w 0xb440a28b210012 0xd2c6e982d90642 0x14003810d0076 0x15fc03180950062) (w 0x1bdc65841458132 0x2874229852f0832 0x142468983990d06 0x216c0318095000a))) (q (q (w 0x37540138dd30062 0x2642bf8c6505b2 0x13ac6e04027921a 0x1b943ce8e33115e) (w 0x257c4368c2b172a 0x177c2f281fb129e 0x15fc018802703fa 0x25da013c1450132)) (q (w 0x1bb2031c92705ee 0x3c444b488b902d6 0x169c492414585ee 0x1bb2031c063028a) (w 0xa4c36741619e22 0xd40d3814e8307 0x4341e585950806 0x197201ac5210696)))))) (q (q (q (q (q (w 0x153c14384eb06ee 0x10dc21d84390d5e 0x28741e5860f056a 0x30c22a84471bc2) (w 0x69e00282611642 0x30c01382a500c5 0x183c35784eb0822 0x19ec0d381390782)) (q (w 0x21745908db716aa 0xae46898d7105fa 0x12d410b810d0642 0x1542031c34b004e) (w 0x10643578195006a 0x4e403185210796 0x36dc5aa867b034e 0xae46b882fd10ba))) (q (q (w 0x85c1908b211a26 0x1c086834b096a 0x228a01ac027000a 0x582031ce0f0e1e) (w 0x6560a9806306fe 0xd8c49782a500d5 0x58449a406b85aa 0x1ae0a9819500d6)) (q (w 0x1f8c03d82430635 0x1ac2a885570326 0x35c417e805d10ba 0x1abc35585f70c1e) (w 0xd406180270112 0x17663282b91bbe 0x1ae49387a512ed 0x35c42a881950fe5)))) (q (q (q (w 0xffc6f186a90832 0x1ee15c80051bc2 0x586296860f162d 0x35342ab83c100f5) (w 0x1aa417e885d00d6 0x174275816107fe 0x30c0138ddf18ca 0x1b0202ec90d006a)) (q (w 0x1e940a28eff032a 0x1ee04482a50fe6 0xe340f58c2d0ef1 0xce46a686210ac6) (w 0x3ca415287f311fa 0x21844618935125e 0x1c2403d8929125a 0x64c035879d0fc6))) (q (q (w 0xae47838a710dca 0xc9418f8d8101d2 0x7d410e82170692 0x30c01382fb00ba) (w 0xddc5174035806a 0xd2c086832080bb 0x734218859280f7 0x1f2c40b85c30b76)) (q (w 0x35c478d86571afe 0x149c590807b0ba6 0x1c086834b1cb6 0x16ec218841880f7) (w 0x6563e5800502c3 0x6860d0805d036d 0x263a031c75900c5 0x228c45488b90ac2))))) (q (q (q (q (w 0x68444180631516 0x2f646bc84350b82 0x61415c81950a46 0x1c03d80e50cc6) (w 0x35dc2f287cb0272 0x19ec24a867d0cf2 0x21f4031c90d000e 0xcd2072c007092a)) (q (w 0x18c07283c30a3a 0x3cc2758abe80c7 0x22bc719895f1306 0x206a072c92b10da) (w 0x1c3c5678a8b1cf6 0xae40a241858dca 0xc7c15281f5068a 0x30c01e83291b02))) (q (q (w 0x22e478584aa828b 0xbf4689419590ee 0x85c1948c651b36 0x5160318145007a) (w 0x51470781851145 0x30c03d808901ca 0x4e2031c15f00c6 0x281c1948b211402)) (q (w 0x57c01380630b76 0x281c1948f1e80f7 0x1c7419a867b0d0e 0x117c2318bd90796) (w 0x4e66928b2081cb 0x15d42bb88830759 0x1dc409c80e500f6 0x57c01380630d9e)))) (q (q (q (w 0x268c19040638d66 0xd408a8bd7064a 0x1ee47a8b20806b 0x18bc1cc857d0d91) (w 0x5746ea85091a4e 0xb6463288e5022a 0xd4013857f1ba6 0x30c03188f500f6)) (q (w 0x18e1ec852a806b 0x1ee1ec80410809 0xe82072c11517ad 0x2c209cc6c7176a) (w 0x119c04a803b03de 0x147c21f8c1e828b 0x18e405b415f8b86 0x1e320c2c2f70ed6))) (q (q (w 0xac450341a18b92 0xa945218716834f 0xddc0368882836f 0x7565868c5280db) (w 0x1be210bc4eb0df1 0x1a5c7a8422b89e6 0x4a2118c33b067e 0x64c3d885ab0c6a)) (q (w 0x18d462286b88487 0x916116887b111a 0x1ae432082ef13dd 0x2c9c173824c84ab) (w 0x91412a86210c56 0x8b43018e471c7e 0x21ec446876d0d32 0x1f8c2b18665110a)))))))) (q (q (q (q (q (q (w 0x2ce40c98815100a 0x1404118424589fe 0x64c3f18815048a 0x1994442887b111a) (w 0x19b444b42458ac6 0x172c622804284ab 0x181427f8b3908fa 0x64c402869b1b8a)) (q (w 0x38fc46587c10f22 0x95427985011c8e 0x2edc2b18567048a 0x1ac4442887b111a) (w 0x91644588970cca 0x181459382e90499 0x18ac332869b1b8a 0x2ce431487790462))) (q (q (w 0x1d7c09487e3102a 0x21ec446819309fe 0x2014332880f110a 0x225c27d85010326) (w 0x20e2094c2451116 0x91409481930486 0x4a644b86651116 0x225c332880f1125)) (q (w 0x20c4149887e8487 0x21ec44681d110f2 0x20c2122c6cf110a 0x223c28f85c10902) (w 0x64c3f185570d6a 0x10c4494245848a 0x19940948243048a 0x119c4184245912e)))) (q (q (q (w 0x155c2dd845513aa 0x9d433684eb0486 0x4a60948897048a 0x28fc51085c71c9d) (w 0xc1c0ff4243849e 0x1b640f587210b8e 0x38dc121829d0542 0x1cd445c41ff849e)) (q (w 0x244c48582b68487 0xb9c0ee80bb061a 0x1f543ac870f055a 0x9161bf82f70916) (w 0x93663087bf0cb5 0x25d212ac7a5151d 0x986488886913ee 0xe4a143c7b90b5d))) (q (q (w 0x133432382979002 0x18841c086190e5e 0x1b3c37586e7174e 0xa5a14ec37f0086) (w 0xcac6974297899a 0x15b2156c6cf0ee2 0x2eb422c87e902d6 0xa5c3d5877d058a)) (q (w 0xdfc36786eb099a 0xace15680b7084a 0xa743238d750c7d 0x2c941c086190e5e) (w 0x1b3c37586e7174e 0x10941bf80430952 0x32aa14ec621016e 0xcbc212829d07d6))))) (q (q (q (q (w 0x2c9452687a10c7e 0x12a436787710dce 0x188405b837f0086 0x1df42fd8990853b) (w 0x10c2548985128a 0x24cc31080b706fe 0x107c2e48606856b 0x1b9c5d382b5077a)) (q (w 0x188414b84cd016e 0xabc47382ab1266 0xacc45b4297930a 0x239c14e82970e6a) (w 0x10c2548985128a 0x265c31080b706fe 0x2de49982ad1266 0x1d3a14bc1cf146d))) (q (q (w 0xa7631b86391cae 0x27f42c2807d0d99 0x162c2e08ca708d2 0xa9c57080b280fb) (w 0xace36a86ee855b 0x21cc1a08a711205 0x105c2c08dca856b 0x1e5444a8931133a)) (q (w 0x24041c5837b071a 0x246c4aa8105006a 0x35cc281876711fa 0x1d9419c84eb09fa) (w 0x29c43f98d4d0326 0x26044a188e3054a 0x266c43985a51206 0x1a1436342d5856a)))) (q (q (q (w 0xddc1948201133a 0xebc1cb8d331236 0x1b3c3b88765075a 0xbe217ec3571206) (w 0x1ebc01a82471bd2 0xa942ab82d90402 0x24c2181c90306ee 0xca448d830305fa)) (q (w 0xa9453887f30eca 0xad44cd88731206 0x240a15ac2d50aae 0xd3a16ac873014a) (w 0xdec13389311292 0x266c3be86e105fb 0x15642ad8aa108b2 0xca419e83410672))) (q (q (w 0x1fcc6a686e70e2e 0x26044a188e314e2 0x412181c9651206 0x2a843b388fd05fa) (w 0x1b9c0c983290672 0x238c1528a710fe6 0x13f448189811286 0x35cc282899b0a06)) (q (w 0xad443985a50606 0xa4215ac2d51236 0xdec13389311292 0x240c14d84871206) (w 0x281a16ac6e71542 0x27a17ec29f067a 0x1c5c09388fb0856 0x27e37286fb0ed6)))))) (q (q (q (q (w 0x1c3c0aa8e7b1129 0x23c36c86d101d6 0x266c4d782d5011a 0xd0419c83a71236) (w 0xbf44c183290662 0x260445a8293109e 0x21cc36788e31286 0x27b415a89731206)) (q (w 0x2252093c90314e2 0x4ec4ce838f197a 0x121c21081271306 0x1b3c481898111c6) (w 0x6d215ac903054a 0x67e0e5817b033e 0x13ac05581ab02a1 0x347c6a68a1d008a))) (q (q (w 0x72c0cf85570af6 0x20ac0aa86d0833f 0x6720d5c32f0db2 0x13ac64782eb004e) (w 0x2b242bc8d4d008a 0x22541c7899d0aae 0x29c41948377033e 0x1fcc4c1812712e6)) (q (w 0x88a0cec903056a 0xbe4018803507ba 0x6a44cd40318286 0xc422a8a1d036e) (w 0x26740d5891b033a 0x67c44a838b071e 0x2b3c4b981271306 0xbbc1bb83290dca)))) (q (q (q (w 0x2340428a710fe6 0x250c36789af011e 0x260447182b5054a 0xe7c4ed40319206) (w 0x88436c87010e1e 0x24c41bd8995072e 0x29c43f982ef0062 0x1b3c4d7808f011a)) (q (w 0x260447182a51286 0xc3c11a40319206 0x26541cb8c7d0442 0x24c441489031302) (w 0x1b5c546893106f6 0xa9453887f305de 0x1f5c01441439206 0x3e448d895502ba))) (w 0x59438780e901ee 0x259409382b512e6 0x33b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14362787926),(4,1026919682631073927),(6,1139531660124684344),(7,810742502202146832),(8,657604719695413264),(10,3568508561317665567577733999289327069268459530),(11,1188999232510689289),(16,1482929),(19,117660295028871),(20,136351723864161),(22,16308986039),(23,118761685377159),(24,1089991516078620703),(26,16711606407),(30,56),(31,58830449360938),(33,68727262240828),(35,9187582058722657493170),(37,918831641232777354),(40,270248416456818714),(45,1135011021960085660),(46,1548432),(49,74961665934850811823186055),(53,1135030263882711087),(54,9298253488474849108029),(58,1135011021960126620),(61,8560262142083443400839),(62,76472970819336187845779601),(64,544755278406032920444406988938),(65,136904567079064),(68,14362820694),(72,163421989087055435124835434502),(75,1666464917665529957),(76,1117010367882911879),(79,8275470735617141511000924073697297),(80,359),(81,1089994262106079270),(82,3691372569),(84,1072112596985051201050039861270),(89,193520556802065),(91,1116994970558857271),(97,46),(98,73148277209932459366023190),(99,76473745663674070125183129),(100,116560246309013),(102,1139534413333717165),(107,116010826260627),(108,5050894460773731803735194545209366),(109,98416425255046),(110,8412701700842472407194),(114,118211594346631),(118,269898132162440588308129267722),(119,123708548259985),(122,117659959230487),(125,11437373171306787553299),(130,3568282583918177047825427756927333808281583650),(131,9335151481872773906588),(132,9335079445721561792672),(137,9298280542512569057480),(141,117659959230615),(142,12618090910408166268998),(147,16241590386),(148,1116978477884399644),(149,117277610963816738579562513),(153,166029410222094),(156,9335151500564874297500),(157,1139536065151049873),(158,5050921698178590426475167734767767),(159,8154447284910452949134),(161,1089973372056199199),(162,8412728695498912964743),(163,2312442301262406305528384630046738),(166,13651572462491592441886),(171,76171514141193877023252652),(174,1089990971020722311),(175,68917073689703725948608653),(176,8302016736649281101962),(182,122407096840672632358789126),(183,203417369329699),(184,1116976276444995614),(185,1179704),(186,175929980952593),(192,534854175943384603354314457224),(193,3689646078158121984017),(194,68725987049531),(195,18942837722587165978532398015749111814),(198,8966135548799832473746),(199,68457777383735339923533166140278956061),(200,12618090910408166268950),(201,413),(202,86447494243346119155220567),(203,1031424380426772503),(205,1548335),(206,1089990964241752083),(208,563013182521401386),(209,1585335794821455960),(210,139104932561077),(211,458769),(214,1585333595798208599),(220,113652604950925601607049277),(222,11585037196439035723823),(223,1139531116342124698),(224,12765561280206010277919),(225,157232243359766),(226,157232243359758),(227,157232243326990),(228,17044175241230),(234,76171477315281166639186055),(236,80273610948643),(241,828762946549137542),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,14905419600110310195234),(246,97316578082950),(247,1026944421978120337),(248,544994935452327961),(255,270908146706815252712057598481039808715004000268967954),(262,2089335797133173826439968242941962),(264,10846928735012546469894),(265,10847144907794660253719),(266,10847144912192706764806),(267,119305132630072),(268,14020088509751536082989),(269,11275657350),(271,121510397894811),(275,8117553796211801292946),(277,544992186270933048),(280,4237642504136567911243672469065987765041569826),(281,1116994974383554617),(282,282280554095039643588122443799),(283,136904567431383),(284,11142671169219251716110),(288,1139547611231617193),(289,1134965936949428254),(290,55010736960401652639285265),(294,614091709883496945490031198354),(298,9297816614570505494575),(299,10994736874783114616842),(300,10994736881380184383498),(302,12483657899),(303,11544125578),(304,614085966046746482738434072614),(308,901317066687058524539715969067),(314,702645112874147868),(315,7674615729923577430152),(317,554640662471343042032618881041),(319,1630361895557537869),(321,1139547611231650008),(322,1612345298024603689),(323,468427693735149616),(329,130869909619361766283927569),(331,1026944424528289937),(334,20771641892936388288001621821544005666),(340,65288525127252131567476872),(342,3579082707306444627982),(345,9777071615334374522886),(346,16242188402),(347,145657469730896578290034604044681771958290),(352,1094498968963571890),(357,1338782651207984607975840436797446),(358,11289920813158069854226),(359,123314123386405015691821122),(363,67705158993083867435622422),(364,1121499123901980838),(367,4381461043096104420541146531512456),(368,1089971177462849682),(369,1089973376486105234),(373,1089991520709730443),(377,481939041164943407),(379,8389091376),(381,227),(382,3154452505),(383,626472924476817991813362712760),(384,4612231007314788188191),(387,463901001343385614),(398,123616354679162591376637986),(401,824256598410469415),(403,11437526317883373985814),(406,517946396431958042),(410,136905573990600),(417,2434136757675242939008448914014232),(418,1139547607204798632),(419,1139531116678127770),(422,1121529912375025817),(423,166029410254886),(425,15975528912020155056142),(426,1008925627570028688),(432,52174349017582079009859655311515041832),(434,846853145309220564801958363154),(436,189),(438,9335169515515353694236),(449,157240296464398),(450,1089994819513278665),(452,24696946792),(462,1121529362753708233),(465,623988277582909994478114914452),(479,52174511276858908223245567086349860904),(489,1468220762355195910),(490,103375185313602399407587400),(493,118210990121095),(503,3283880773225885605902),(504,1139544861982433421),(505,122105197404644304371384354),(512,1094498968963571893),(516,1094495120471548105),(518,1486237360156401674),(519,32039338462675541940101126),(522,76473524235186243129000075),(526,1094492921246458006),(527,1630361895557636173),(534,120410617782426),(535,2066283055127776673814),(542,2028471242300489109506482273075206),(544,11142090152090762821673),(545,50031738740750),(546,18112901908010467600567090409097199650),(548,8966144564247370801302),(549,136123914096138964260731154650329780404230),(550,73450582456316567458594962),(551,8966144560948835467414),(564,1026944424327389329),(565,175925887434799),(566,8265123232007442333792),(568,1139544311690174673),(571,282270278373146871828672757766),(574,916177787583101432530488442964),(575,65289410679054060817121415),(579,491568),(581,491576),(591,1139534414742790297),(593,824242854582894678),(597,1288077324264357913),(605,563008783467905071),(608,819734300173066256),(610,1094477524124123270),(611,114362766901263),(612,972895727079022663),(613,138548934918205),(614,1842027226665984034),(615,138553498378336),(616,1540279456911474758),(617,1540279456911474710),(618,102262299713594),(619,1540278906820018198),(622,100063276458038),(626,968382781602865235),(639,420),(646,563008782662590481),(647,91277847448039477437923375),(651,62871558931738411075223692),(652,4612122917624860860447),(655,1026944424863801489),(658,1013430875927609497),(664,202317388120111),(666,8120623152),(667,123616354679158742481960994),(669,1094493471136882835),(671,1558296054712647754),(672,50583642456090),(673,1558296054712582170),(674,1292583126337929242),(690,123314123386407213708361757),(692,14905446625006609326090),(695,2515266406971510306941989988876316),(705,1094495120403849351),(710,614073271218696279718214991960),(711,194065882890262),(715,8966104024149914738822),(716,1585320401323089937),(717,1771099121151404851217),(718,1094498968963309715),(719,14831853648),(720,193520556802136),(721,1116992773615460380),(724,92487031332919954129707026),(726,193520556769297),(727,193520556802128),(728,1855549573440340016),(730,2080555022),(731,32437673631758),(732,8265118744350733107257),(739,122406174417886809864421391),(741,194620672491619),(742,20771215838525594552040946039781605407),(743,136355885244595),(768,13208413748962376736809),(772,9335065931623674618007),(773,76170591763467142023053466),(774,297137347494756763937762803746),(775,15638003880),(787,8389001245),(790,66526963761208),(792,2066283061724846407694),(793,8412728729038446862481),(809,1378133375638200343),(811,1139547611231699154),(823,309521583517151596751792594978),(824,1026941124986773643),(825,13724918087124272185396),(826,931043344219167655751412285492),(827,13724936103172250435636),(831,1288061931101593622),(832,30790016974870),(836,9187505493128194007185),(837,66528238829624),(838,1135043461982617780),(846,75264635295529717749399686),(848,66526963753040),(849,139104530211029),(857,49),(859,123153020641376),(862,1657463208317157406),(864,8080367511959618904086),(865,123709353599121),(871,432),(872,14351864145614343323654),(873,563016481660305512),(874,14499438098204019736582),(875,416),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(882,428),(883,424),(884,76473561110659443088392348),(885,3547451),(886,32438948806682),(888,2203913),(889,48384350666774),(890,3350797),(891,995409880146993294),(892,66527366414392),(893,3514641),(894,3547409),(895,14499591230488700059682),(896,117570471193471488694116358),(897,118477903405421912725274630),(898,8043600154838469697559),(900,188030850195478),(901,118210050842771),(902,846853145309220565352855535686),(903,2080587798),(904,3383583),(905,1121530461929758904),(907,6510280784),(908,963869287847886934),(909,3547423),(910,1139547610225058001),(911,14794739135668052885538),(913,3187015),(914,10884029392041627942946),(915,120960977158283),(916,3186987),(919,68723436568618),(920,136349642858526),(923,11031603344631304355874),(924,2312442299146564760276648040136722),(925,517972787932479526),(927,3547439),(928,1657393389530382383),(931,9187568539678109270162),(932,63779392733266),(933,1139534415615582346),(937,3547447),(938,563008783467798557),(939,1026944424931451080),(940,32989308665882),(941,9150593966942228447262),(942,1116994972370288697),(943,563016481593065532),(944,2515266397298923014271456770277404),(948,3959816221),(949,6510313552),(950,66528238952536),(951,1103514964244193426),(952,3547457),(953,133605830647955),(954,100614307520609),(955,3318099),(956,14942313105852063088706),(957,80273610948709),(958,15052993570294320398402),(959,80273610948638),(961,1837515931799576582),(962,1414162721406165018),(963,80273610948710),(964,68727262249052),(966,68726658187306),(968,3187027),(969,66497856896837421186105483),(971,481918149437308975),(972,3383639),(973,3449175),(974,3514711),(975,1139536614907363442),(976,68726658039856),(977,1121523865665069209),(978,8389091375),(979,3514715),(980,9335169527058145902764),(982,517972787932512298),(983,26391433527334),(985,123151744974870),(986,66196141802114400809312278),(987,1135030266030170142),(989,80273610948714),(994,4464598511228893577264),(995,63779392602162),(996,3449191),(997,125359426797777),(998,3579082731498989117471),(999,463901001410535438),(1000,53332421484570),(1001,11437499272096421175334),(1002,32989308600346),(1003,136903627563161),(1004,175925551816729),(1006,252227419736555537),(1008,1288077325875011610),(1011,1072082975572320985181528924174),(1013,562999985160183839),(1016,8120623151),(1017,491567),(1018,517946946456313882),(1019,307045703955139225257006268482),(1020,29922832695026112912244742),(1021,10552519497144876220463),(1025,1771099123350428139534),(1028,202317387866183),(1029,1134964283923415054),(1030,1135040155125219384),(1031,68727262240860),(1032,122408203798455938494070850),(1033,133605831188693),(1036,10552519497145680912406),(1037,86446239720610822038478870),(1038,1585335794821431325),(1039,68725987016733),(1040,563003285842821151),(1041,3758481425),(1042,128107534418070),(1043,66527366348848),(1044,50031738740758),(1046,133605831123122),(1051,1414162721943052317),(1060,6862837345655286128655),(1089,138550948626493),(1091,614082942625356764696279244815),(1092,6789226010846232305690),(1103,9187573043827760636039),(1117,13873068559294687772768),(1118,10552375365460568563734),(1120,819735405792378934),(1122,837749804301860922),(1123,1558357077675171922),(1125,14315123807345938333762),(1127,981864992377716826),(1131,130306759286922),(1132,100063678767134),(1134,12765709898993713274909),(1136,9003105606939157643476),(1138,118761685704839),(1140,1288055334031769617),(1142,1135006073687965820),(1144,66496823744058005491163275),(1146,1515567),(1147,2150183023526277184971203076702218),(1148,57128644878783260614418486),(1150,226505905512496),(1151,1711489367120257131),(1154,1288061931101593614),(1155,68916852234211894783967389),(1158,185),(1169,117657945956491),(1232,1094495120471548102),(1234,411078048925822023393198867443441444667426),(1235,1179697),(1236,196819561537603),(1237,196819561537571),(1239,1072086299601816100144589037582),(1240,15975704609030874193934),(1241,1360112928807968785),(1242,76170370253886477409320990),(1243,1094498968694907027),(1244,136351656124446),(1245,353),(1246,6863013036624933077107),(1247,287),(1248,1288079525166702614),(1249,86447346669393527331102742),(1250,7674566196924947456136),(1251,103366643605651),(1252,282270278373169389826809610246),(1253,321),(1254,1013428126947156118),(1255,3449209),(1256,381),(1257,51509897194785923004818461721001803782),(1258,66526426824721),(1259,8264979067335235330075),(1260,1693489807118237726),(1261,481917599077490714),(1262,1026940026482163865),(1263,3383599),(1264,1441220608355950647),(1265,68917073743773313178796185),(1266,175930249437213),(1267,96723216136084338197880887),(1268,1693419988130259032),(1269,9664077854),(1272,1116992772810080272),(1273,15827824379233628250182),(1274,12765664862997775466522),(1276,1116958686003912803),(1279,3383611),(1281,79171347423262),(1282,111833608276130740463616023),(1283,458800),(1284,3481959),(1285,1288055334031802385),(1286,8929210537655118545042),(1287,886438214855515747064765530159),(1288,8744666513181148037259),(1289,9596821526),(1290,1094495670428688586),(1291,8412728727934975844506),(1292,100062403944471),(1293,10402127894),(1294,125358554357905),(1295,1094475876802961555),(1296,11142297321521979711530),(1297,981886983817388054),(1298,13872514559911175979064),(1300,21475295279),(1301,63228495937586),(1302,3948013091778682150929),(1303,1179708),(1304,108205613165563492789141574),(1305,73450324053236762993762393),(1306,136351656902713),(1308,517963990832963606),(1309,1013431422730338334),(1310,76472970792329436978536602),(1311,11142315338119512449038),(1312,1360189345268744206),(1314,6979977264),(1315,1094477525801844870),(1316,282280554095039643588122443794),(1317,1396182408629731366),(1319,13208337187768711700553),(1321,118211527385238),(1323,12618117929806504124441),(1324,1932092074401251350),(1325,311),(1326,12416630951),(1327,139104596893867),(1328,1121530462734835865),(1329,60),(1331,2028478672963555933725056765018140),(1332,1121523864993988761),(1333,123709890822174),(1334,1139547611231568050),(1335,343),(1336,458799),(1337,963850593868234838),(1340,3514721),(1341,1441288232415084592),(1343,3449143),(1344,2028404386284037923462673126735878),(1346,11878752285),(1347,1139534415615557660),(1348,3579082731499056414746),(1349,981886983817388059),(1351,1134987379708313724),(1352,74961665921321318558793817),(1353,6751778579394756599834),(1354,1026944424931451089),(1355,1139536065151565984),(1356,481918149437284378),(1357,1139536065151107225),(1358,1139536065151606984),(1359,139102919434394),(1360,3481903),(1361,8043618185727237677083),(1362,202317387923503),(1363,1396217593001721878),(1364,1914056233065988110),(1370,1008906378531954727),(1371,175925551767569),(1374,16980418780),(1380,1139536064883155144),(1381,9150593984536427307062),(1382,3416445),(1383,3514655),(1384,1121530462063755417),(1385,1117015865104793657),(1386,16980418748),(1387,1139547611231617208),(1388,76473745663674069051441309),(1390,16309330098),(1391,103366643826827),(1396,1139547611231699122),(1398,3416411),(1400,1139547611231748312),(1403,120960977617035),(1404,981847947531182163),(1407,102265051201597),(1409,138548934950973),(1411,1612355193964904486),(1413,14462490573459618586630),(1416,63228831621150),(1420,8412728729038245593245),(1421,8265123215508995563547),(1424,16711983288),(1426,3481969),(1428,1135030266030686301),(1429,123159598211216),(1433,94909975115756512467681327),(1436,3449203),(1439,7932847631706153353351),(1441,1121523865061097589),(1442,981884780365078567),(1445,128107467563142),(1448,2515308503280075520234416035397666),(1450,9298280542510085734567),(1452,2170465435547780508135207559380998),(1453,950361788171845811),(1455,3416435),(1458,136346555850807),(1460,270242369075757070),(1461,828762946816860199),(1462,13651153631026661179442),(1463,119311374540934),(1467,1116994970223206443),(1471,13208332681418425950255),(1475,13577348630436500594705),(1477,175930250043445),(1483,9335079442422691348680),(1484,114362498007115),(1490,98967590600734),(1491,3481963),(1492,9335169527061367193780),(1495,3416427),(1496,1103514963975757970),(1497,995415378779332754),(1501,1711436585058926652),(1503,118761685852310),(1504,123709488177302),(1505,1094495120404332698),(1508,9150566928848098377817),(1510,118211594494102),(1512,100617260548230),(1514,1026944424662982860),(1515,118211594076295),(1520,1026942225236975816),(1524,14315123789751940145186),(1525,9335079442422691332250),(1528,175925820325917),(1530,1094477526070542490),(1531,123709823721632),(1537,10551947485560669921311),(1538,1094495120471548054),(1540,1094498968963555482),(1541,1139544861244612796),(1542,819734300642762767),(1543,1026944424931295389),(1547,1288077325875011598),(1549,7505387856700126030729720984199195),(1550,1630371791766306890),(1551,1026944424662892697),(1554,1012721393541574235948121702410),(1555,68725987041368),(1557,1099011914909311159),(1558,1657384043413250121),(1560,102815746965565),(1568,9298248963432396005392),(1570,15089999657227509891106),(1575,202324166148200),(1576,9298276039463032750258),(1578,102816283836554),(1580,9187577552375861928136),(1582,1121520017039089872),(1587,968388282651123847),(1588,103366643630131),(1591,14905419600110645796898),(1592,1612355193965133894),(1598,94904624852840169098043423),(1601,15638003879),(1602,9150404814659709632569),(1604,9298276039463033012434),(1608,1089990971088363721),(1609,986403780672577675),(1610,11437373169657520209951),(1611,133605831155925),(1613,103366643826860),(1614,9335151509363786260680),(1618,114362766442567),(1623,981904030141407378),(1630,1026944420635943057),(1633,252561531298705554139634548742),(1634,139104597278924),(1637,8389500958),(1638,9335174022963339559112),(1639,557133773543498658208816439354),(1640,120960977551387),(1644,114857140314784724117061689),(1651,1896081971361931352),(1653,1711436585663029340),(1654,819735406262214710),(1655,8929206035155875692742),(1656,601707171482019217629267410998),(1657,1139544311555875029),(1658,972895730301067417),(1662,12064621012759039246370),(1663,7969961829223346929810),(1667,8929066404872709161106),(1669,11437787517865735675935),(1673,136905573728423),(1675,118761684885527),(1679,1026942225773822109),(1680,9187577545774496686231),(1683,1121521666105204940),(1684,80274080784414),(1685,125359158403281),(1687,175930249535544),(1688,1657391190574424112),(1689,175930249535536),(1691,1657391190574424111),(1701,1896078671618916402),(1702,6510313560),(1704,130306826453197),(1707,990912328639144093),(1708,13355929156955920621615),(1710,1135026959375114270),(1711,139104932503731),(1714,1117015863091470423),(1715,139104932790485),(1716,1117015867252736089),(1717,28723388447),(1718,80274080784430),(1720,134704335896755),(1725,517249969341432039186687935647780430217282),(1727,1121529913046376658),(1729,123709823844433),(1732,8412728725739174199456),(1739,13208386729564038815782),(1741,8929061902373466046632),(1743,138555109113961),(1744,16643866729),(1747,9298122849998177460310),(1749,968375087236792473),(1752,76171477310752275358351477),(1759,8043694750228364476572),(1762,1693419988130259000),(1763,1099011914909573335),(1764,1094495120471548039),(1766,1711436585058926621),(1771,2028481146123219314910669719347234),(1772,85222285762590),(1773,76473708765672976156090523),(1774,103367622207080622914215958),(1776,136903225057464),(1777,936859786657513607),(1781,968374535332282392),(1782,79168125919262),(1783,2028374673607142817089751238328326),(1784,120410617364555),(1785,968375087236694151),(1786,511805451490984385436834557390216818393122),(1787,11437499272096421175318),(1794,963853886832238615),(1795,837769589873303595),(1797,119857236893723),(1799,963872585039691799),(1801,5608057922228349820951),(1802,9297978721614217019446),(1803,98967590600806),(1804,1116992771199459367),(1806,11437373169657520111647),(1807,3367548648892260790728930442054176270729756678),(1810,21475328047),(1812,68915671629080378624622727),(1814,1819518574713471015),(1816,8276139231400080858972935762116627),(1817,16711983320),(1820,7674620241769743368332),(1823,122408351372412926619615298),(1824,921139219441970303187357696050),(1825,297140974715023048830978760738),(1826,747805852612901954708832616486),(1827,123315045737123898500644930),(1830,6863017558368784269427),(1832,1914089222441812010),(1836,117570471175457090184601610),(1839,53330340937759),(1841,123709554950289),(1843,8412728726285708402833),(1844,123709554892945),(1845,4125806661722910743014263376384913609589063714),(1846,8966135553199758000274),(1847,9187505493131415617696),(1849,1026944424863858841),(1851,1026944424864317652),(1852,8412728728487953268889),(1853,1121521666641600657),(1855,68917073743777711762178193),(1859,1139547611231649980),(1863,5756032695184325312527),(1864,614061784394123961498654203919),(1872,1116992772810154000),(1877,206716307021912),(1879,91276150149420264703877134),(1893,2535548817784198423396314847182882),(1898,136351925076011),(1899,166029410197518),(1904,824242854582894622),(1907,1139540462795194525),(1911,12765628834200420605963),(1913,108203104088588605979025455),(1914,13873068538399537184824),(1916,9298275989428407902297),(1920,465519862336850895076083253388),(1925,9298140900131283918875),(1928,1135009369000632363),(1932,76473745663672971553079447),(1945,435805674616520401644369838214),(1950,74961702814824861019668632),(1953,842273747645841542),(1954,9150593984536695742522),(1955,9298167937122211668057),(1958,79171682705455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563650 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4431f86130a85 0x884116855f02b6 0x25cc4ca81eb0722 0x2a8459286e50f4e) (w 0x29c43f982ef0dce 0x260447182b5054a 0x50c1ab87631206 0x1ec06f81ec8287)) (q (w 0x11427581510162 0x12742ac83cb1a9a 0x38e43be807f00f2 0x18fc0e584590bee) (w 0xe2c1378895154a 0x260c4c0894304c6 0x1b9c59287f3024e 0x25cc152819311fa))) (q (q (w 0xad44818a710652 0x4142538cea824f 0x208472283e9059e 0xcfc0d187eb0aba) (w 0x49c0f581430442 0x1b9c55086e514f2 0x23f43b386d7159a 0x1fcc17789730326)) (q (w 0x23436f896514e2 0x6742e38733011e 0x1b3c4d780850062 0x260415a82a51286) (w 0x232a082c8e31206 0x291438b849d07da 0x1b440828455143a 0x2340478031033a)))) (q (q (q (w 0x64c36788fd135e 0x26044a188e3054a 0xad44b989031306 0x250c47181828063) (w 0x240c018884f1302 0xfb411684448063 0x1b9c5928a45154a 0xc601888b4820b)) (q (w 0x2cc2d684a50209 0x208c151845b11fa 0x18b2082c1930f62 0x155c00641278a0a) (w 0x50e1a0848a801b 0x311402182f10915 0xd6c340419d899a 0x306a0cfc70f0916))) (q (q (w 0x16042378553080e 0x23fc1b941a3837e 0x186420382470aa6 0x1eba0d4c621183a) (w 0x1b9c5048d970c6e 0x327430f83888357 0x1db40c986630fc6 0x21b42fc851109d6)) (q (w 0x6de437851310ea 0x1f8c2fc86210711 0x6dc43b81ed8326 0x144c43a886f10e2) (w 0x88614b882e836f 0x1b22111c6650085 0x30c4243426386d6 0xa5c0ac885484df))))) (q (q (q (q (w 0xac44178889056b 0xb5642b886d075a 0x2154321858b1b05 0xbe60db837d074e) (w 0x217c41782b50fe9 0xbe41d682d50562 0x21b419486af0bee 0x1f8c3b38857036e)) (q (w 0xac411042b58326 0x21b45f88a0710aa 0xbe42fc886e8443 0xad443a8a3505aa) (w 0x1f8c3b382210652 0xbda110c0310326 0xb5442f42b58562 0x2fc40ac83290fea))) (q (q (w 0xad4417829710aa 0x21dc1bf81930ece 0xc442b886d0442 0x17e443a422190c2) (w 0x21dc1948ad705f2 0x1f8c6998e25075e 0x218415281930ece 0x88643781b70442)) (q (w 0xb561bf8cd91a5d 0x378a110c2210185 0x1b9401787a7118e 0xb4270811708de) (w 0xf5c231853b1782 0x21b42bb8c0f10ce 0x21542ab8221036e 0x324443b8a63071e)))) (q (q (q (w 0xe3c42a8577181e 0x6dc436887714c6 0x2a740db8c90805f 0xbe6017857510da) (w 0x74c002874b18cd 0x2f04084802d022e 0x2a7417c84630a76 0x21b401785870b16)) (q (w 0x30a017c221036e 0x218c42c81098306 0x119c417422190d6 0x6dc2dd88570442) (w 0x156c465402f805e 0x93c2e641b78ab2 0xaec16181fe85f3 0xbe439f8ba7058a))) (q (q (w 0xc20ffc6cf0dce 0x87c32b42bb8582 0x16644ba42c19d0e 0x17e413042f990a2) (w 0x9864ba8ab512de 0x2ad4422810104f5 0x564424427b9222 0x16d4747870f0b6a)) (q (w 0xc6e078802e8607 0x15420adc15b085d 0x1984018433d8aea 0xc417d8ae88693) (w 0xe2653680308703 0x16d218dc31b1c09 0x27ac503438b8202 0xad449243919372)))))) (q (q (q (q (q (w 0x11d433287488727 0xe66638892c872f 0xb8a1cfc48d0061 0xb4c01842e38c8a) (w 0xef632c803085a7 0xc21f4c65b0061 0x291c01843ed8cbe 0xb8632282e087ff)) (q (w 0xc2201c6450931 0x121401844218cf2 0x109e24480308847 0x126a215c645092d) (w 0x124c018442f8c8a 0x10e624880308867 0xc221dc6550061 0xb74018443f8cf6))) (q (q (w 0xb6e16d803085bb 0x2ec2222cbc30061 0x302401844798c8a 0x121664480308903) (w 0x33ba244c6a30061 0x33cc018448d8c8a 0x124e40980308923 0xc224bc82d0061)) (q (w 0x238401844999342 0x12d63228c908937 0xc225bcc970061 0x19141ce44098812) (w 0x11362268030873b 0xc2200c4010061 0x19145aa44b999e2 0x13de5748030897f)))) (q (q (q (w 0xc227ec6451881 0x3724018450398a2 0x14266e380308a0b 0x36c220ac4150061) (w 0x30ac018450b8c8a 0x14763228ba88a23 0x376a290c6450f51 0x63401845238c8a)) (q (w 0x113e2278030831b 0xc2295ce870061 0x2b64018452d95ae 0x14e673680308a5f) (w 0x203229dca1f0061 0x19146cd45438c8a 0x153e78c80308a97 0xc21c2c6450709))) (q (q (w 0x19140ae45618b3a 0x1126224803082bb 0xc2175c64505d5 0x1dcc018413d827a) (w 0x15b650a80308acf 0xc2089c6450225 0x2fd401844c5898a 0x15fe3228a0e8afb)) (q (w 0xc22c2c6570061 0x31c018459395e2 0xb60168030818f 0x341a2ccc6450e8d) (w 0x1914051459d8c8a 0x169e44f80308147 0xc22cbc5970061 0x19143b745ab95ba))))) (q (q (q (q (w 0x16f66bf80308b67 0xc22e6c6451419 0x28cc01842418482 0x174e4db80308ba3) (w 0xc2036c06d0061 0x93401842ff85fe 0x25e3228096849b 0xc2141c2830061)) (q (w 0x107401845ed980a 0x7560ea8030883b 0x312238c4710061 0x160c01840c58c8a) (w 0xb0616080308b07 0x147a018c34d0061 0x3be44bb434d8c66 0x1b9c2e48e508c07))) (q (q (w 0x256c27989668c0f 0x22ac50186408c27 0x22cc5888d588c2b 0xbd43e346179162) (w 0x1b3c37582bf037a 0x186e2fc8d96837b 0x1836320860d0c7d 0x24221a2c1f50689)) (q (w 0x18be497892d1de6 0x3902319c4591bad 0xb144ed46358ffa 0x54c38788a08c73) (w 0x71402b89f48c8b 0xf8c0db86d102d2 0x3e407f87171a9a 0x1b943d38acf1472)))) (q (q (q (w 0x38c0a08e7e8c8f 0x278a071c045181e 0x114607807f014e 0xc62938030814f) (w 0x12ac0b48a350029 0x244c09080f309f2 0x5648e890b117e 0x22820a0c1cf1ccd)) (q (w 0x1c1c3b3885f002a 0xc3728acf0326 0x119c2e08577121e 0x73c65e82970d12) (w 0x2c642df4015922a 0x22fc489818289f3 0x5441d88a11216 0x15743b5401591de))) (q (q (w 0x116434a8d7a8c97 0x20543b587891a9a 0x8b476546558326 0x1954320865787d6) (w 0x121c50388fd0c7e 0x1b2a32ac1930fc6 0x22c3e74659950e 0x19761be87f48cb7)) (q (w 0x84e18982130621 0x242448784431141 0x159c067844e8cbf 0x2442067c44d0576) (w 0x349c5ea891d0b1a 0x142433184eb13ba 0x155c21682fb122a 0xf2c204839f0aa2))))))) (q (q (q (q (q (q (w 0xbec1cf8481085a 0x98c216444d922a 0x2f5424285731aa2 0x12dc15d839f0a26) (w 0x70c673871484c7 0x198c2c2891d122e 0x142424c84eb01d2 0x13a42a888a102a6)) (q (w 0x163c40e4567873e 0x54c4508567123e 0x3a46ab85511102 0x2444275839f09d2) (w 0x2454067849904c6 0x70c0748bd689d3 0x16843d887111142 0x5fc25c850509d6))) (q (q (w 0x33c1cf844d02a6 0x98c4888557122a 0x33c0bf84b90a0a 0x12e2131c44d122a) (w 0x1544274817f07ba 0xe7c48a80cf04c6 0x12a43a4426385f6 0xfac527444d88e6)) (q (w 0xf5623a83d487d7 0xeaa239ce151221 0x296437244e98666 0x159e11188ec8a0b) (w 0x257a2b9c9d11775 0x15d455e458d9472 0x19861528a208b1f 0xdfc1be86591315)))) (q (q (q (w 0x178c2f283c506ee 0x2af42c583a0878b 0x7ec2f281fd0d8a 0x144449543a18bc6) (w 0x1c443cc89c10322 0x14420c8c5e50bbe 0xeac1e2892b0b1a 0x1c6407981910ece)) (q (w 0x8dc43684eb0652 0x177c5308e331642 0x7dc5d2895f0bca 0x1a7a0c8c1fd03f6) (w 0xc9432883290bce 0x4745e8821b0572 0x261c04c8a3901d2 0x177c2f2851108ea))) (q (q (w 0x2ce43cd89cf0e32 0x7dc0fd8e1709fe 0xddc1d4409983fa 0x1d244c586950d8a) (w 0x2644bf85c9072e 0x64c3b380c3054a 0x17942ef851108ea 0x6444c3895f0bc6)) (q (w 0x7f40fd87191c2e 0xca42a5409983ee 0x64c3b382a50752 0x7f40fb892b078a) (w 0x7341d143978186 0x150406a888f0aae 0x11bc24a80cb11ba 0x12ac1f688ed10da))))) (q (q (q (q (w 0x2bb456782b90f3e 0x1b5c3728759072e 0x26449583c502d6 0xf242f285df0e32) (w 0x7dc0fd8ba512be 0xae41de409983fa 0x5ac2f285df0eb2 0xe842b3897e8197)) (q (w 0x7f40fb892b078a 0xf144c380cb03f6 0x6445d2895f1256 0x32e0fe81f703f6) (w 0x145434f834110d9 0x31c41e6848d09d6 0xf242fc897f0b92 0x273c04c8191130e))) (q (q (w 0x32c28884ff0f92 0x7ec70b85df0bca 0x65a04cc1fd03ee 0x321418a80e9139a) (w 0x7ec0fe81f7046e 0x2c8464240cb922a 0x7ec0fb81fd0652 0x20c2938e3281ab)) (q (w 0x1f24583897a8107 0x253c06583cd09fe 0x261c06a8a5b1c3a 0x20e04c89150106) (w 0x7f470b820b0185 0x26448a81fb03ee 0x37144bd40838106 0x20e04188ae8133)))) (q (q (q (w 0x32e49583c50915 0x15446d5848f05c5 0xca41a0855710da 0x8dc4c3848b0ebe) (w 0xf142ef85e50a12 0x20c2c788ed1256 0x6460fe81fb03ee 0x64424581531525)) (q (w 0x7dc49583c5174a 0x1f1a0c8c1fb03fa 0x355c1b8846f0572 0xe3c447857702f6) (w 0x23b42858a6306ee 0x7f40fb81910b1e 0x1794284823703f6 0x2620c8c5df0106))) (q (q (w 0x3544c384ff139e 0x6442c782370a16 0x177c04185e50a12 0x2660fd81f703fa) (w 0x32e18480d50195 0x2e940808c690d01 0xddc1c7888f02f6 0x32c2c788ed0916)) (q (w 0x1c64041830901aa 0x7dc0fe81fb0132 0xf2406b842a8197 0x35e2bb8d5681ab) (w 0x163c47682a50c4d 0x223c0fe81fb03ee 0xf419480d501ae 0x24542ef85e50a22)))))) (q (q (q (q (q (w 0x30c04180990196 0x24ac1e28a628107 0xddc56a40838106 0xccc279862c8133) (w 0x356319876a8197 0x121a06bc11502b9 0x26606182a50132 0x264476837f14c5)) (q (w 0x24ac0fd81fd03ee 0x57647287748133 0x13ac3568987190a 0x25b42f085e51a9a) (w 0x7dc53883290106 0x64606181fb03fa 0x1ad455286570c7d 0x25b449e88d50baa))) (q (q (w 0x29c43f982a50106 0x64406181930fc6 0x65c365898a832f 0x1fcc1bb81910aae) (w 0x6462f185e50186 0x65e22d82b10c81 0x1c6427a80f30d81 0x223c5d2817b0322)) (q (w 0x23b42ae895f0ad6 0x155c041896d157a 0x7f40fd81f70132 0x24541d38d0a846f) (w 0x10ac28886550b56 0x72c0d980df1aae 0x65c007823710da 0x298c1bb86b5174a)))) (q (q (q (w 0x64c36787e30ea6 0x15ac4af888f02f6 0x155c55e88ed0aba 0x17541e485e50bbe) (w 0x20c4b6893d11aa 0x7ec0c887190132 0x2a42007c1f703fa 0x7dc0fe84eb1c66)) (q (w 0x35340c8808303f6 0x3e007808312da 0x4ea041c2a70cb5 0x279445c4099801e) (w 0x15dc0e380df90f2 0x30c04280e90aea 0xa8c554413b8aa6 0x21469488330dce))) (q (q (w 0x27c29b83528323 0x1fcc17e8a030672 0x22b404288230d9e 0x20cc151889b114a) (w 0x27e06180e91bd6 0xbbc14a82050685 0x208c24382671542 0x4640c881210dce)) (q (w 0x2144588775013e 0xac44d88ad0612 0x20cc06880c30546 0x3b8401a8170813f) (w 0x17ac35e41218efe 0x7341278a97069e 0x135c09089231166 0x1e6c550887909a6))))) (q (q (q (q (w 0x13fc37387690fc6 0x3a406182a30326 0x229c45880d108de 0x5c600788331146) (w 0x64601682eb085d 0x1e6c26984eb02e1 0x3a423788a709fe 0x13ac73480d10322)) (q (w 0x3b8427f879b09a6 0x5c6074846f114e 0x1aac2cc843f0929 0x65e0498453082e) (w 0x359c35685f70485 0x65c22a8a1d0962 0x134c26b84eb079a 0x11bc45984ff0f36))) (q (q (w 0x22e20cbc00f114e 0x2cac215852d0a1a 0x6ce41980d108aa 0x1664501854f1369) (w 0xf340d98453082e 0x1e6c26984d709d6 0x27c17d88b309fe 0x1dd445b834b032e)) (q (w 0x229c23780e91156 0x3b840c888a3021a 0x134a04fc17101a2 0x248c090817194de) (w 0x34423780e9013e 0x13cc0b8409f914e 0x28ea090c8a7116e 0x1d9c40a8e0b05aa)))) (q (q (q (w 0x31742ab81930a82 0x382a0cbc8a908de 0x19bc2a088b90b16 0x226c45288ad0aae) (w 0x1be428385bb1152 0x228c0cb88b70e62 0x444237802d0b2e 0x23943e588b11bd6)) (q (w 0x65e007809f09b6 0x2b3c2298dd90275 0x64c37284170ece 0x137c3e58197091a) (w 0x27c26d88e50efe 0x1cc209dc00f01a2 0x27ac50383290d3a 0x12c425785bb08ce))) (q (q (w 0x136c47281110276 0x49a09dc0d1013e 0x37ac19a88b70e62 0xf0c25881111156) (w 0x49e04f84db0276 0x22e4296831909ed 0xa417d80c30f4a 0x100c2be88a311ca)) (q (w 0x22ac20b807100de 0x23943bf81270276 0x65e04f80d109b6 0x22cc50383390209) (w 0x226c45288ad1066 0x1acc09d88ab1bd6 0x114a082c09f0186 0x41409dc093143a)))))))) (q (q (q (q (q (q (q (w 0x137c3bf8127032e 0x34404f84db11ca 0xa943d0409f801e 0x3314014897712e2) (w 0x30c25884af066a 0x119c50e846108ca 0x3c472845308aa 0x41626d80e91426)) (q (w 0x21404f80e90b69 0x78c19487dc824f 0x22c2da41978022 0xc7c16c8d708367) (w 0x1aac6f086af1906 0x6cc417834110a2 0x27c0748a070652 0x30c152811109b6))) (q (q (w 0x27c082812708a6 0x49e0b58544820b 0x9bc421883d1036 0x105c038806f0366) (w 0x11bc06182a5032e 0x49c4e04197880e 0x3440748196824f 0x41426d88e5013e)) (q (w 0x21a426781f0832f 0x16ec662897512de 0x16cc2cc84af0052 0x29c20f8c8e5091a) (w 0xa44ba88690682 0x1abc21d804683ef 0x50451140478d56 0x108c1e5804703ee)))) (q (q (q (w 0x30c47281f1005a 0x104c20b8447001e 0x136c04f80d101d2 0x24340cb81050222) (w 0x136c472890d03c6 0x23d40f1410581a2 0x16ea0a0c0d1021a 0x35a4233813f827e)) (q (w 0x1e6c26984eb110e 0xac04485b509fe 0x50408c8035004e 0x27c23780e90186) (w 0x35a208cc10501a2 0x2a2c269881b0d86 0x1b94387879b159e 0x30c044814109fe))) (q (q (w 0x11bc074802d066a 0x12c41e18caf013e 0x464068842f092a 0x1bc0d84119820a) (w 0x26fc40d414180ca 0x286c0d841978186 0x288c0cb81cb00f2 0x1254259819103e3)) (q (w 0x46449180e91766 0x7de068809f020a 0x30a09dc00f0275 0x7ee20b813b0606) (w 0x30c002802900d5 0x14a41a5804683fb 0x154c2bb858103fa 0x109c0fd81790ce2))))) (q (q (q (q (w 0x64404f892301d2 0x7dc20b810501a2 0x1c3a023c00f0232 0x10ac25781fb99a2) (w 0x105c04f80e9008e 0x414068811903ee 0xf342378504808f 0x34407481910112)) (q (w 0x23c204fc04709be 0x7442e241058396 0x269c1d6411988ce 0x11bc2828a728323) (w 0x137c019809f079a 0x11e07480d1008e 0x119c152808b13e1 0x118c50d80dc813f))) (q (q (w 0x39e20fbc00f088e 0x7f622985470822 0xcc08d80e903ee 0x11c068811f0056) (w 0x3c0fe41f7801e 0x7f422a882683fb 0x3c1a680c31bda 0x46c0fb88b71162)) (q (w 0x34408f802b0066 0x12c469041f7808e 0x7f454a87cb0b7e 0xcc08d81f70a4e) (w 0x11c068811f0056 0x3bcc42641f7801e 0xb820fec83b1096 0x167462a825f03f2)))) (q (q (q (w 0x22cc474884c83f3 0x22c3d08852846f 0x332c32a4243838e 0x229444d88b91156) (w 0x26fc121425f915a 0x2134041898c85ab 0xa9412f82d51232 0x62c2b742d58186)) (q (w 0xb867a3899e8317 0xb8e27989d51089 0x13b447e818b090d 0x26144ba82f90562) (w 0x134c38482e310a2 0xe443ce8a790e1e 0x1ac400186e50326 0xf1c25780808317))) (q (q (w 0x38642798ab48103 0x1d4c269831505c7 0xca437286cf0f3a 0x12cc2588151066a) (w 0x11bc50e8465095a 0x13ac0b84151801e 0x2411e807a82e3 0x12c13e83cb01c2)) (q (w 0x114c05580b10822 0x142598131143a 0x3c01580250066 0x2ac15480b08013) (w 0x54432280dc8097 0x3c061844708ca 0x4c40b8804a8263 0xc23780e90012)))))) (q (q (q (q (q (w 0x47c01580250236 0x2602381f701a2 0x1d402d82810159 0x1aa025c37506e6) (w 0x12e0258b3309e6 0x13cc7a2867f112d 0x173c45d8c550242 0x30c0258cc50cc6)) (q (w 0x2b3c0c9880504ee 0x1e7426986cf0dd6 0x12e001846f0dca 0x315402dc8830fe5) (w 0x1aac23c843b0702 0x15342a384110096 0x12e061800508a6 0x54c0fd81210f65))) (q (q (w 0x12c425780dd066a 0x12c2238a1d08ca 0x2409b81350396 0x9408d846f01d2) (w 0x34408f802b0066 0x26007804703ee 0xb5416081fb0721 0xbec10f81d70332)) (q (w 0x75c2c082d48097 0x2cac215804b0aa6 0x166a025c455088e 0x21344c6820b054e) (w 0x31c09041319232 0x1e8445c8cc508f2 0x22cc41988ab08b6 0x214a063c00f08de)))) (q (q (q (w 0x8dc42886210506 0x2b3c279808b0c7e 0x1b9436085b50fc6 0xf2c03d85f70326) (w 0x30c13d82a5084e 0x3a442da407b801e 0x1ec23c86ab0d82 0x104415280c704f6)) (q (w 0x12c229854d0a8e 0xc0748137026a 0x47c01580330236 0x11c06181f701a2) (w 0x14d4599404b8012 0x1bac60681f90102 0x1b3c2da83350a9a 0x12cc2578cc503f6))) (q (q (w 0x11e41e183c7095a 0x20606182a50856 0x111c03d84eb0d81 0x30c13d854d0a8e) (w 0xb542c9818a80f7 0x114c22a835507f6 0x11bc1e583e100f6 0x3c21380030a66)) (q (w 0x114c21b81fa80f7 0x14040807b0822 0xa0c30880d880f7 0x155c27585f70c2a) (w 0x1dac38b8a450fc6 0x22e40c981210f5e 0x20cc22d8ded0f42 0x22cc458820b1156))))) (q (q (q (q (w 0x24025807b1142 0x11bc07481f70186 0x47c01580330236 0xe42004c04701a2) (w 0x1d9c5678a7b0486 0x11540c986e5054a 0x30c20c8cc508a6 0x3a41e383c3066a)) (q (w 0x47c0158033000a 0x12c45d98caf008e 0xce0688009092a 0x134c56582e3062d) (w 0x1b3c15c879d0ea6 0x30c17d84970dca 0x4641e18003066a 0x125421784b10066))) (q (q (w 0x46c0048caf1766 0x11c068846f01d2 0xce55a82d68013 0x1dfa025cded0c29) (w 0x3a4042802b038e 0x20c008407b81a2 0x2063bf88c10f0e 0x30c019859f03f5)) (q (w 0x31e2fb80d88067 0x22c452285c90416 0xcc450875b1bda 0x30c040810f046e) (w 0x1ec2298455143a 0x11bc07486e5159e 0xe7c26d804701a2 0x3c00484df0906)))) (q (q (q (w 0x82c06388b68067 0x22c45c38a450b92 0x20cc4558a031bda 0x214203dc8a11166) (w 0x186c2fb87491686 0x20c42681fd0b92 0x20610584ff0f92 0x1b3c3a9820b154e)) (q (w 0x31e0d9884a8107 0x31c0418c0d0b69 0x64c3f1807b01b3 0x3a4019813b0186) (w 0x137c26d804708de 0xce004839f0906 0x11bc07480d90185 0x2fc165407b89b6))) (q (q (w 0x194460d805305da 0x4c2da870f0e92 0x242c460891909ba 0x2ebc27f8b39117e) (w 0x11c03d40d98dae 0x18e203dc009073e 0x1e1c46285c91836 0xcdc70c41198f76)) (q (w 0x82c331886f0d56 0x37dc18b864f0652 0x10142fb862f058a 0x30c08c8025021e) (w 0x1f2459c8baf03f2 0x13fc36b80d90ea6 0x3a403d8a1d0d9e 0x137c26d80d108de))))))) (q (q (q (q (q (q (w 0x10441e5854d080e 0x11c01984170906 0x1ee0078009073e 0xb14123859d1145) (w 0x2ce45d786510c3a 0x22c427f86d71622 0x153403d88a11166 0x11bc1cf8033080e)) (q (w 0xce004804701a2 0x1ee6ae880f1171 0x30c10583310629 0x3a43bf810f10ae) (w 0x22c4367875301a2 0x36600480471142 0x13dc45b88d913b1 0x1ec0c9880505f6))) (q (q (w 0x153c4dc41199166 0x47e15c83130652 0x22cc074807b0232 0x1b3c3a982fb1156) (w 0x1ee02380331142 0x2284074811f0779 0x4ec02580c28233 0x22e429f8621080e)) (q (w 0x1ec33181191aba 0x22ac45984df08de 0x64c3f182fb1152 0x1b3c3a986e50f4e) (w 0x108c06c8033008e 0x37b43e7404b8012 0x1ee0428d290186 0x17dc19486ad116d)))) (q (q (q (w 0x82c77983150c36 0x3a402585b30186 0x1d4c45984db01a2 0x22c427f87c90d9e) (w 0x2401980471142 0x243c09389088097 0x206c082881881b3 0x17c59584528233)) (q (w 0x17e0d881050282 0x3a400281f1022d 0x12bc25980d10096 0xcc26d84df091a) (w 0x352a08fc0470012 0x23142e484ff058a 0x2f22090c7bb0f0e 0xcd478587170c96))) (q (q (w 0x1154387846d198a 0x3a4015810f08a6 0x4dc09088c0826f 0x12c237811f0832) (w 0xf1c06885b3096a 0x136c26f848d095e 0x47e02380090066 0x3a4387815303f1)) (q (w 0x47c023804b01a2 0x54c038859c8243 0x331459441378e1e 0x4dc22984550b5e) (w 0x1c3c0c987b11636 0x3a8209bc5b5010a 0x4d418a85f70d5a 0x17c60684c103fa))))) (q (q (q (q (w 0x54c0458137020a 0x1d4c3e4870f0b6a 0x45c06186cf09fe 0x12bc08f8121000a) (w 0x12342d983c70966 0x136c02380d101d2 0x12c004803309be 0x20fc26089d280bf)) (q (w 0x30c606808b011e 0x16d43a98357009a 0x41408fc6cf0e1e 0x45c02580e902ee) (w 0x17c0688047000a 0x10ec6628074820b 0x1d4037837480eb 0xf2c6df8045015a))) (q (q (w 0x4ec209807100ca 0x47c0078a1d0126 0x12c01980e9020a 0x2426f805f0846) (w 0x3440238005022e 0x39c1828ade80e3 0x1e4a03ac4230192 0x271202ec17700ba)) (q (w 0x4bc03a805d143a 0x17c2118071025a 0x11c00281170012 0x2f8202ec00f01a2) (w 0x4ec03c81cb0a2e 0x1c60078a1d0126 0x47a03ac423023e 0x1d42c884130276)))) (q (q (q (w 0x12c01980e900ba 0x2426f805f0846 0x3440238005022e 0x2a2c038819680bb) (w 0x26ca038c4230e1e 0x4bc4e240759e22 0x30c08c881b025a 0x1c3c56781531516)) (q (w 0x65a073c0e90dca 0x39c0078423143a 0xcc074805d00e2 0x2426f805f0096) (w 0x3440238005022e 0x21340ff885280bb 0x20f441f8847106a 0xcc074819680e3))) (q (q (w 0x22c06140e78096 0xc52008c0110b6a 0x20fc4178317030e 0x14c606808b0416) (w 0x1b3c38785b50ea6 0x4c08780c3018e 0x3a407383570022 0x174025804701a2)) (q (w 0xdca008c00900be 0x244406c853f11f2 0x248423b40c7921e 0xc54054835f05ce) (w 0x31c1058a21062e 0x1cfc3a9815300a6 0x1b3c38785b50f4e 0x2a6009846f0dca)))))) (q (q (q (q (q (w 0x70a063c29904dd 0x24b406381530a8a 0xa640548961024e 0x10640618435015a) (w 0xac6338277080e 0x11c23780e9004a 0x287402e804b0066 0x2402f84230022)) (q (w 0x13144624011801e 0x233c387882902a6 0xcc06880e90022 0x4602f805d0096) (w 0x3c24187cb027d 0xce0b08452804b 0x16d47a680831819 0x1b9456782370486))) (q (q (w 0x209c45b404b8186 0x331402588b11bda 0x108c25884af066a 0x118c23387cb08be) (w 0x11bc012803308aa 0x2312019c00f0186 0x724127815318aa 0x36c4608787060e)) (q (w 0x21401587bb0efe 0x34407480c30066 0x2426f84db008e 0x27c2da402b8022) (w 0xce23380c30722 0xc0a025c9b914e1 0x1762018391023e 0x1a43f9859d1105)))) (q (q (q (w 0xe7c01285490c12 0x7440e684af00ba 0x3a401985c30b76 0x1408b80c309be) (w 0x4406880470056 0x202a019c00909b6 0x3a40128609010a 0x11c00281170022)) (q (w 0x136c01584df01a2 0xe9464d40258012 0x183c38781f31516 0xc4296843b14d6) (w 0x17dc0128403027a 0x12bc1528ad10d5e 0x170c2dd81cd026a 0x1408b80c301d2))) (q (q (w 0x4406880470056 0x96019800909b6 0x12bc2cc81350b7d 0x943e584830846) (w 0x4400484db0066 0x11c0158005022e 0x2eca004c00f01a2 0xa8c3b440118a8e)) (q (w 0x1a3416f83e8804b 0x6bc25e812f01c2 0x1994170402b836a 0xf2a018c69b0d3e) (w 0x3c54d4033801e 0x17e0078a9c80bb 0x2b22041c00f13b9 0x3c3e5409f801e))))) (q (q (q (q (w 0x31e0078c588153 0x349a068c00f183d 0x3c66640d9801e 0x3860078d2a81b7) (w 0x372073c00f1a3d 0x3c5cb40dd801e 0x45e0078bea820b 0x105208cc00f08d1)) (q (w 0x3c714411f801e 0x49e007844e8243 0x147a096c00f0a5d 0x3c224412f801e) (w 0x4de0078a3c826b 0x303a09ec00f0ead 0x3c483413f801e 0x5460078d888283))) (q (q (w 0x28720b0c00f03dd 0x3c0ab4171801e 0x61e0078e7a82af 0x285a0c5c00f0e39) (w 0x3c3384197801e 0x6be00782968333 0x39da0d8c00f05fd 0x3c73941b3801e)) (q (w 0x5160078144836b 0x11c203ec00f00f9 0x3c0af41c9801e 0x7be007834c82bf) (w 0x38a0f8c00f1cdd 0x3c05340e3801e 0x7de00784f8814f 0x390a007c00f019d)))) (q (q (q (w 0x15cc24584870952 0x13645b740cf8086 0x2cc14987bc83f3 0x237c4a085530aae) (w 0x62403b41fb92fa 0x1bec567809b038a 0x1df437a86e500ef 0x19042ed86250c46)) (q (w 0x62615383ef094a 0x7c05c82b3002d 0x71c0e2809d03b6 0x1c6c37e87e7052a) (w 0x16bc0c487ef0e7e 0x7e4dd82a70b5a 0x13c39e86fb0135 0xa9c12888031366))) (q (q (w 0x1dc3788038809f 0x190c138822f0246 0x71c2d685af0c82 0x29e43f1809b013a) (w 0x1cf44ef86fb159e 0x1bc403b4039854e 0x16b42d78123002e 0x2745678a79038e)) (q (w 0x26cc12486e50df6 0x41dc8039052a 0x13c153801f0776 0xc3c5034001810a) (w 0xecc17980c2802f 0x2dfa00fc921076e 0x1f2449f83b70762 0x23da01cc8f309fe))))))))) (q (q (q (q (q (q (q (q (w 0xb4485404f84ce 0x7c4a040778072 0x15e406d401f80ee 0xed41db8a2a80ef) (w 0x1f24518409b803e 0x27604d84ff0572 0xd6c19482d91241 0x80404d8487140e)) (q (w 0x242c27f87c90bea 0x24fc1d883b70072 0x26c14688f28137 0x17d408a8775128a) (w 0x1c3c28287c9126e 0xedc1d884ff0b6a 0xe448588a5076a 0x274074893f1276))) (q (q (w 0x242c1db83b1127e 0x144c35340398072 0x26a42fb8c71128a 0x1d2427f86630f92) (w 0xe41da83b70762 0x251201cc93f003e 0x13ac34885f70d4e 0x198c3e484d11352)) (q (w 0x1b943a484ff0f3a 0x7c1da83b70762 0x7e01c8937127e 0xe62f784c90ca1) (w 0x272204dc43d09a5 0x305c18b8e1d00a6 0x7c38d87530fc2 0x25dc15a8926813b)))) (q (q (q (w 0x7c06a40b9908a 0xabc3b0855f01ab 0x1d9c71241238556 0x23c146809c8313) (w 0x4042da86cf140e 0x59400e8cc2813b 0x1c3c28284f100a6 0x7c23a8a390b6a)) (q (w 0x17bc1f2869883fb 0x106c01941ff8bfe 0x8be549848a843f 0x34e06982fb0575) (w 0xeb41d58225077d 0x6d211bc7710dd6 0x3460fb80d10b12 0x58405880a7015d))) (q (q (w 0x73406840a788ce 0x42600f810881a3 0x170202ec1cd00b9 0x138a0a8c1510b0e) (w 0x7c5ac41b58216 0x63e00f818e83ef 0x1b7211ec01f1021 0x7c36f4243803e)) (q (w 0x9c600f8c2484df 0x1de213ec01f0add 0x7c4654281803e 0xa5e00f877c851b) (w 0x1b52153c01f0da1 0x7c6bd42a9803e 0xad600f8a668567 0x37d2106c01f0419))))) (q (q (q (q (w 0x7c71f42c1803e 0xb7e00f8e1e85af 0x171a171c01f1c8d 0x7c72c42ed803e) (w 0xbe600f8a8085e7 0x159217fc01f0e01 0x7c23b4305803e 0x5b600f816c8633)) (q (w 0x26ba18fc01f0fed 0x7c15b4335803e 0xcde00f844a856f 0x242167c01f059d) (w 0x7c0c14091803e 0x8c600f82308307 0xa72149c01f0525 0x7c165429d803e))) (q (q (w 0xd0e00f8eca8597 0x19520dbc01f036d 0x7c323434b803e 0x43e0878bd6803f) (w 0x16a1a6c4170aa9 0x2f446b882d30272 0x1524023802d000a 0x60a09cc0c302f2)) (q (w 0xd4e418888d10f6 0x20f449488c30305 0x21e21aac3530b6e 0xd5441988a3004a) (w 0x3abc1d640258186 0x1dc439f81c506ab 0xd7e37286cf159e 0x1cc056827304b9)))) (q (q (q (w 0x5c409d807907ee 0xc9212ec4170126 0x2e419480291a26 0x269c5e88d71140e) (w 0x154c2c08047000a 0x105c2aa842704ba 0x21401240b9805a 0xfc40394025805a)) (q (w 0xb4c0838a5f1422 0xb40028bd11ae2 0x11e20b8555008e 0x165402380930049) (w 0x155421383c10172 0x25c2012c4170aa6 0x12ec520884d03f6 0x2da43b38f1113be))) (q (q (w 0x21404989a70322 0x30c20b85530aae 0x11c1ef8452808f 0x47c06e81991106) (w 0x11140168005004a 0x1b45314025882e 0x154c01285750aee 0x333c0e94025882e)) (q (w 0xfd40f887a30eb2 0x15d437b84851106 0x5e411381530152 0xf0c1e0802d0016) (w 0x19c17d83490572 0x249a023c0250272 0x1614014897113b6 0xd2415c80470b2a)))))) (q (q (q (q (q (w 0xf041e182fb0186 0x5e41138153000a 0xb401281390016 0x24d425d892e808f) (w 0xd8c4ff818880db 0x30c1a482b900da 0x89c2ab815305f6 0x11c08288830016)) (q (w 0x5e40168139082e 0x220c5314025804a 0x1b60ac87d4808f 0x142aa80091379) (w 0x1ce01284170016 0x24c11c40b982f2 0x2e40234107810a 0x23444b58108808f))) (q (q (w 0x2e601488451156 0xddc1b9825b02ae 0x1f1208fc005145e 0x25d435b896f054a) (w 0x7e40898029099e 0x47c09d83cd07ae 0x240028bd10186 0x4e65e0813c823f)) (q (w 0x2409c8483023d 0x5fc20b85531926 0x11e012804705d6 0x4ec27380d90171) (w 0x154c00481370aea 0x5fc6498a9f068e 0x9420b800505d6 0x1ce0398047808e)))) (q (q (q (w 0x228c43c82a50ed1 0x26f456780e90386 0x1cc0a981790dca 0x9400580050186) (w 0x15c42a94025808e 0x373448f4047882e 0x37c08089191102 0x64c2828771102a)) (q (w 0x15dc09c80030d9e 0x11bc00485570aea 0x114c1e685550aa6 0x9420b80470152) (w 0x18841a540478186 0x116c4298835108e 0x97c16a827b0262 0x9420b800b0b9a))) (q (q (w 0x1ce26180c3054a 0xa94039810104bd 0x2c20b85cd0186 0x42441d40738986) (w 0x2284054c8bf1226 0x1ce023802500e6 0x2e648880b31075 0x25bc19485b90101)) (q (w 0x30c05981731156 0x2063728a790172 0x212c03885c90351 0x2044298833109a) (w 0x154c23785570172 0x1b9453c80c30aaa 0x1b5c5d78193102a 0x105c0398003088a))))) (q (q (q (q (w 0x114a038c047004a 0x12bc004813714a6 0x1ed2039c5530aaa 0x60407a82611aca) (w 0x2d2c1fb80818b26 0x16042aa84af16de 0x2ce2e680030aa6 0xfe41fe83fb0101)) (q (w 0xc2e680b308a6 0x160404f81d700e6 0x15542a98009095e 0x105c005800500e2) (w 0x11e02380c3004a 0x246449789e1132d 0x38422940719332 0x9ec455407396de))) (q (q (w 0x27c02d40818186 0x16e061872701ce 0x132c70c85f90afd 0x91c3f98b03069e) (w 0x1b3c39f800b0b3a 0x44c1e684ff0f92 0x37404f845303f2 0xd3402d85530332)) (q (w 0x30c0128417000a 0x4ec1eb85cc80b7 0x105c005805b0786 0x2714305405b808e) (w 0x5c42a980731cc6 0x141ef83f70782 0x1554213813b088a 0x2ce20b804700b6)))) (q (q (q (w 0x72c05cc0f50a09 0x3bc05c40dd8006 0x11bc05980dd0b2a 0xf342a980250006) (w 0x111400283df0782 0x16c2aa84270276 0x1342059c417008e 0x12c080879d1596)) (q (w 0xc23785050dca 0x15d42228555079a 0x2d2c05985930aa6 0x154c21380730276) (w 0x11c02d84450aaa 0x30c0128417000a 0x16d408080a8808f 0x1ec458405b8006))) (q (q (w 0x94005805b1142 0x16e0238093010a 0x16c2aa80090271 0x2ad202dc4170e4e) (w 0x167427581071a9a 0x1a4005845109ce 0x154c2ab86cf0e7e 0x16c02380c3004a)) (q (w 0x15540048417088a 0x116c0004069882e 0xab2000c83b1232 0x228441988b10416) (w 0x4042838a80e7 0x214061808100e6 0xc02d80470126 0x154c2ab8069004a))))))) (q (q (q (q (q (q (w 0x18e441e4001882e 0x7145058c0d109a 0x11e06186e5159e 0x2b3c0808c0d0389) (w 0x3c00186e50606 0x5e40a98025008e 0x30c17d800102fe 0x22045428908808f)) (q (w 0xf7c1fb8101015a 0x109c0b8813b0e1e 0x140078003031a 0x5e40a984170016) (w 0xbec023806100ce 0x11e012800102fe 0xfc3c586230819 0x381c484826f1ab2))) (q (q (w 0x3e445f84dd1232 0x16e36b8baf0202 0x381c44087851211 0x1b3c375817902a6) (w 0x30c012800102fe 0x17ec3c1873a80c3 0x230c317820b04de 0x224a033c639125a)) (q (w 0x3dc033892f0cba 0x71400c805b00c2 0x13fc3878acf0f92 0x13429980470dca) (w 0x5fc061817902a6 0xd92023c0250002 0xbe43c883d10032 0x1e7415080030db2)))) (q (q (q (w 0x3c17482c304d6 0x2a6437283070f5e 0x93c10586390dda 0x226c45988b11146) (w 0xbec29988a1115a 0x40a9817f008e 0x6012804d0186 0x3a012c39f0aa1)) (q (w 0x2846cb40478ba6 0x16e19a86ce809b 0x281c1c6833f0db1 0x64c3b38b8b090e) (w 0x19e0e8814480c3 0x1a63ac830d0e1d 0x1ce2c982411049 0x1cc203dc1ab0c0d))) (q (q (w 0xbd41d540938222 0x6da050c6770672 0xaa438140a9854e 0x2ce0178868815b) (w 0x1e0205cc2ed03d5 0x4a444c40dd8552 0x7a40f3850281bf 0x41e17d848481cf)) (q (w 0x2ac057823b0091 0x2ae05b899e8093 0xf5c05bc00909c1 0x44e2e2813f1782) (w 0x3cca08fc6e1052d 0x832010c1f50042 0x1d9c3d7835500a6 0x4a6367873f0326))))) (q (q (q (q (w 0x150202dc2a500b5 0x2662098c70f1a2e 0x155c33186650d8e 0x1f4c2f485ca8273) (w 0xc142ad876108fa 0x1b843bb82810f86 0x2814189413b83d6 0x8a41a1813b057a)) (q (w 0x25f446f81390d36 0x1b5c5af8193100a 0x140427586cf0ea6 0xddc279895309f6) (w 0x18ec34d413984d6 0x4ec33480d48277 0x29ec24581390ed6 0xc244be88df09f6))) (q (q (w 0x1a3c0c988050ece 0x4e60b2870e81ab 0x6e00d801d0e75 0x353209dc2250881) (w 0x7c4f9400d801a 0x109404d401f9ad6 0x1e741f1801d00a6 0x1bcc38785b51a9a)) (q (w 0x2574062895b0dca 0x16f204dca39119a 0x1c8c0db40c5884e 0x1e7408e83e307aa) (w 0x4f63728d4d0e2e 0x256a09fceef054d 0x103c0e2414593ae 0x1e9c56787d113ea)))) (q (q (q (w 0x61445c41578dca 0x3fc13741738f6e 0x7f43e882cf01f2 0x1e9c777413d827a) (w 0x24b40b586e5027a 0x236c4b08af9131a 0x258450c81fc827b 0x22c20bcc8b111b6)) (q (w 0x3fc09f413d827a 0x11d43e681b701f2 0x270c45b899711ce 0x13c42798f450c26) (w 0x237c00f413f8112 0x38b430d417f92c6 0xfac140822b0eda 0x1f240bf85c9089a))) (q (q (w 0x353438b842509fe 0x61622c87168303 0x6264b483931085 0x24d20c6c24318dd) (w 0x6464b4891f1806 0x24720ccc4f3063d 0x6a648b8913063e 0x8da0d5c7250425)) (q (w 0x3aac4c241b78536 0x7c6441848a83a7 0x7a0fcc1af0111 0x20f200fc0891e8a) (w 0xdec1f941fb8132 0xa9c121812b02ea 0xb3417687448257 0x7f628c891082eb)))))) (q (q (q (q (q (w 0x22f2109c2f30db1 0x218418d8ddd03f2 0x116c2d841f98132 0x18b449342278562) (w 0x2e2114c9330466 0x2e652489db11be 0x8ae2ec85db0c7d 0xada11bc24f1349)) (q (w 0x116407c8297063a 0x1a8441487d10ab2 0x244c45f89190f9a 0xccc569833b067e) (w 0x14d448f423982d6 0x90c399423b85ee 0x6aa12bc25704b7 0x6ae1bd8379055e))) (q (q (w 0x1e4416b83e30e19 0x1e742b18be918de 0x35ac17b83010676 0x13cc1bf86a11cbe) (w 0x97e04c883084bb 0x98649981ad124d 0x8520d5c1ab09d1 0x23c17682df0e5a)) (q (w 0x2fc210ac35f090e 0x1d9c0ac837d00d2 0x42441e426f8326 0x1c3c0a986c084e7) (w 0xcfc19d821484f7 0x1cfc46f862d054a 0x76c1a742158d9e 0x9ee279827a8543)))) (q (q (q (w 0xd5476b82ff17d1 0x2ec15b42ad838a 0x19fc48988bf05ce 0x8940ac826f106e) (w 0x220c24584870b46 0x1b3c37586e5159e 0x2ae19980aa8587 0x2341f1816f0151)) (q (w 0x1e74221811d08ea 0x353427f8b390dca 0xdf403640a98e2e 0x5641b6855280db) (w 0xb24056411d82a6 0x5640d1888a815b 0x24a400f416f82a6 0x48a00fc9271186))) (q (q (w 0x13a477a84fb0cd2 0x242411982290a6a 0xbfc4ae86d88347 0x7c49242cd82d6) (w 0x259c3128180803f 0x172400f80a91ab2 0x4fc04d817f01f2 0x30c0448097027a)) (q (w 0x2b3c014801301ae 0x13fc59c86e50f4e 0x249200fc6d7175e 0x24a446189330346) (w 0x26e0c988050ece 0x94c0488ab7066d 0x3dc31c832d0496 0x24740b5844301fa))))) (q (q (q (q (w 0x239c4b389971386 0x2b3c0c98767130a 0xd0405640a98dca 0x29c463e808d0472) (w 0x197c414801b0186 0x246448b88bf121e 0x26c05486cf0dd6 0x242056c01f0d62)) (q (w 0xb3419681c504a6 0x76c07e80f701aa 0xaac157862d06f2 0x1fc42748a4b0626) (w 0x2b416285350666 0x7c04d80a9044e 0x2b3c0c987670d62 0x7e27f8a7f0dca))) (q (q (w 0x18941bc82c90419 0x34dc3f98c7d011a 0x25bc221861b0186 0x25c4493896b12ea) (w 0x64c3f1801f12b6 0x1b3c37584ff0f92 0x3542e48038803f 0x18b404480e909d6)) (q (w 0xa3c076803e8073 0x1fcc19d833f011a 0x29c402d8d370c36 0x24cc497892d09aa) (w 0x64c3f189291186 0x3b204dc4ff0f92 0x18640468379050a 0x17243f98a71007e)))) (q (q (q (w 0x26444cb8ed500b6 0x13fc3e4898511ce 0x236c11b40a98186 0x1bb2056c98d12f2) (w 0xbfc15382690592 0x176c37086d90fbe 0x2b42fc8d371356 0xd7c47e833f011a)) (q (w 0xa94538837906f6 0x30c04d80a90fe6 0x1d9c18480290026 0x13fc3e481930fc6) (w 0x1b5c5d786cf0e7e 0x33f41e9409b8a66 0x8c15582f501ab 0x13a40658ef50a02))) (q (q (w 0xe6430d86010a6a 0x135448482330452 0x230c499892f125a 0x64c40287671252) (w 0x2a209ec4ff0f92 0x1fc40d540a98a66 0x245c16285350666 0x64c3b3897911b6)) (q (w 0x3b209fc4ff14fe 0x81401f8379011a 0x1fcc02d8d3701db 0x137430d80c31c0e) (w 0x64c3f189191226 0x1f2409f85f91356 0xe40cf417f89fe 0x5fc16283330196)))))))) (q (q (q (q (q (q (w 0x4f4054813f0bf2 0x13fc59c87c90136 0x7c29986d7175e 0x93c07687f28073) (w 0x30c0c987e31a6e 0x25bc0b7861b038a 0x25c449388d112ea 0x7c29980390d6e)) (q (w 0x2b3c3e48b39175e 0x7e37284ff0dae 0x13ec28082310d35 0x1db43f18805102a) (w 0x24b42fc86650326 0x24a44618933126a 0x26e6d580888073 0x13ac1708cf50c05))) (q (q (w 0xec08680368153 0x1a7c1a08877012a 0x367c4cf87750152 0xc407484e48153) (w 0xccc34086510c5a 0xf34054891f058a 0x186c63888530402 0x26642e48d9f044e)) (q (w 0x64c4028993133e 0xc627f8b390f92 0x6743108c2d05c5 0x239c4c889971776) (w 0x64c40a87e3130a 0x88c46f829c8153 0x2a43328b8b0d72 0xdfc17b8d2f044a)))) (q (q (q (w 0x64c3b388150062 0x47a018c01f0072 0x864112841f0942 0x122c3af8b8b03fe) (w 0x201440a87c9175e 0xdfc17b87490ece 0x19940c984ff0dae 0x25ac4ba896f12ee)) (q (w 0x1adc4b8892711a2 0x259a00fc01f0062 0xadc0a9816b067a 0x193423782c9057e) (w 0x2ce447389850e92 0x9b430c403189fe 0x15c12140398496 0x1c3c0e2803f0032))) (q (q (w 0x3904164835b06b2 0xdec37081eb1002 0x2ce43728acf06f2 0x4744b3405789fe) (w 0xadc60d81c1080e 0x28416486490952 0x26440088751c82 0xac41788851099a)) (q (w 0xa1402b84870062 0x1d9c4cf88e7130a 0x1f2437287a70326 0xc62e484ff1672) (w 0x122c50382af00ad 0x2ebc4cb85c90062 0x239c4c889330dae 0x37da018c01f130a))))) (q (q (q (q (w 0xac40fd40a18636 0x2a624584870eba 0x20f431281831bdd 0xcfc1d380991a62) (w 0x1f8c3ae83330676 0x2a446189290326 0x24940fc82108197 0x20f437f8c0b0e56)) (q (w 0xaac15786630cd2 0x29c45038ef5034e 0x186c1cc80230196 0x2a41bb892f09aa) (w 0x7c49488c3125a 0x2b3c0c988050062 0x13fc3e486e50f3a 0x3b60d3825e8197))) (q (q (w 0x97a08ec61f189d 0xb2412b413d8562 0xa2c13280550032 0x19fc482883703ba) (w 0x1bac3728acf00da 0x198c3b6406d8d9e 0x187c31186cb047a 0x34c404481eb0b16)) (q (w 0x21ac42c886f04ea 0x8420b7c871005e 0x8c418872b0306 0x186c04c86ff18e2) (w 0x224c43d888d0b92 0xccc27f87c915fe 0xd0419f83a702de 0x3440c987e306ee)))) (q (q (q (w 0xd0419f83a702de 0xdf41bb81930fc6 0x2c2a0b7c37b06f2 0x1bfc2f7817f8046) (w 0x28a4157861b0b92 0x224c43d888d0bf2 0x73c03e418195fe 0x474365407d9096)) (q (w 0x371427586630b76 0x69c03e85f90df2 0x1d9c05081810b16 0x29fc0c988050fc6) (w 0xdf41bb84ff0f92 0x5bc503837b06f2 0x1f406880ec80fb 0x31c203ec37d02de))) (q (q (w 0xe415286ff02fe 0x216443785c90c36 0x30a01cc87110d6 0x4f40ac806d1532) (w 0xcfc01c80d1090e 0x121c274833b0682 0x7c065807d0916 0x1f240c987670062)) (q (w 0xe636b8baf09fe 0xf8c108807508b9 0x190c3c7872b0c46 0xe9c37086ff1a62) (w 0x64c3f18333067e 0x23ac4c486cf0e7e 0xdec1bc80231332 0x188c31e4075926a)))))) (q (w 0xf9414b407d84fe 0x150c6e284cd094e 0x20141bc8075140e 0x23ac4c489350326) (w 0x26642e48c710c36 0x1d627f87c91326 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1794187),(1,14362787926),(4,1728663),(6,1139477232688496696),(7,8338914727845095194738),(8,995413179554685074),(10,123707273224246),(11,30239791308823),(13,517972787932028935),(15,1117015865373384735),(16,54709796980292424695906438),(18,990912328974418034),(19,117660295028871),(20,136351723864161),(21,1544941100557331636090438912874897083627605042037095759986),(22,12550856818),(23,123709487775768),(24,9150422798268403441695),(25,14228750536),(26,16711606407),(28,9335169496267524825119),(30,56),(31,58830449360938),(33,68727262240828),(35,8338914727844826472562),(36,515043508537341656271311437958),(37,136351656042526),(38,517972787999858726),(39,2150183024433192946639856491315210),(40,270248416456818714),(43,168799994745464305431037859481015535550495),(45,450385803542257678),(46,139103321694361),(47,139103322218696),(48,14315236417679198126114),(49,74961665934850811823186055),(51,123705326968967),(52,2213875032562933686298),(53,1135030263882711087),(54,4243228550952579751965),(56,11807051250632135983210),(57,9335174016365933805682),(58,41874454702456833199205991391190032415),(59,9335174018015067472072),(61,4243233078741328805926),(62,13578434000146190319693),(64,1008906381753581655),(65,119311441690777),(68,14362820694),(72,13903901385238838151036934),(73,9150553435095270105118),(75,1666451723256750181),(76,139103321661585),(77,6863017558368649945174),(78,34457595853725325345546271),(79,139103053766856),(81,1008869545429696550),(82,3691372569),(83,8301755495431609131150),(84,9335169517712161865786),(85,1135043458021924919),(86,6125540257904577696971302927458348),(89,118207701319704),(91,118761685827735),(92,1271278599067165742245243631806059532284739599),(97,46),(98,1121520566727778418),(99,1121530462735098056),(100,116560246309013),(102,1139534413333717165),(103,37783359595004040105656354),(104,15100780697),(105,986406526297202802),(106,2028453907815208552735172242718726),(107,981902928548782195),(108,136903762043084),(109,1139547609688015048),(110,1472695771055865862),(111,1135043456009134108),(112,14832836817),(113,68007981018575742270840969),(114,118211594346631),(115,76171477031510404481728626),(119,123708548259985),(122,117659959230487),(125,11437373171306787553299),(130,1139531116342493384),(131,1135043459768008818),(132,54977863344145),(135,118211594100871),(137,8302007728900270194845),(139,1139531116342476954),(140,123709286916241),(141,117659959230615),(143,247613398103517349159771635746),(144,6899911046515666370695),(145,20605062415814434980139166153430147106),(147,986406526230118514),(148,17115838832783799473107897694283849746),(149,6490670684883363956988357170511878),(150,9335174000970690699378),(151,123709823328401),(152,7969961764346052993050),(153,166029410222094),(154,1013428127685329010),(155,9335038907827155951770),(156,50029859618835),(157,1360118426701742121),(159,819721660353265723),(160,8080516178031825715357),(161,8120664089),(162,8265123232001669980187),(163,2312442301262406305528384630046738),(166,13651572462491592441886),(168,1139534415212970144),(171,19109802615014026643703779301288722438),(173,27505128679287941501263894),(174,972895729293926497),(175,8301971669862990356621),(176,123706937647249),(182,14942272559708702466054),(184,14228791441),(185,9298167939319422476318),(186,2312328408058450683973249662074895),(188,8043600134498310430807),(193,450385803542257681),(194,6510280777),(195,136904298438801),(196,1135026965348221018),(197,139104932864209),(198,247603725700723652258024210438),(199,8356662278288005361759417547350045),(200,708177872841491424612241301535),(201,413),(202,86447494243346119155220567),(203,1013430323420307610),(204,37481165033586331208130647),(205,1548335),(206,123617277223554399500304418),(207,265743168031678486),(208,563013182521401386),(210,139104932561077),(212,74960115989458871575576630),(214,1585333595798208599),(215,123709487816849),(216,76473745564587181741637746),(217,123709823844564),(218,972895731106128019),(219,8782565638935489725668479438544938),(220,113652604950925601607049277),(222,4243233067197262110767),(223,1139531116342124698),(225,157232243359766),(226,157232243359758),(227,157232243326990),(228,139103322120306),(233,206724829847640),(234,76171477238713925323776114),(236,80273610948643),(241,828762946549137542),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,14905419600110310195234),(246,68727597785191),(247,123709756219537),(248,138550948626488),(251,264949393471234821048244518918),(254,554652148336738722608451076127),(262,255045873156951779398740230154),(265,2028377149487147582856308617043978),(266,164714279929731763351614763091922335817746),(267,119305132630072),(269,11275657350),(271,14228717645),(272,83564964282385),(275,226507516289041),(277,24696889392),(279,824191721117311002),(281,1116994974383554617),(282,282280554095039643588122443799),(285,1135007169776148528),(286,14942407690241203429452),(288,1139547609419292786),(289,1823976541990764550),(290,55010736960401652639285265),(294,614085060385566118166249226354),(298,9297816614570505494575),(300,10994736881380184383498),(301,1346594981489491974),(302,170161290346347790728184409616268851953695),(304,106394622720056504598847546),(305,986406528108871734),(311,32439284260893),(312,123623216985037856336625674),(313,6862837368745768534047),(315,7674615729923577430152),(317,8080218893171848110102),(318,307039356319764441765379637276),(320,1824012830304206920),(321,1139547609688113266),(322,1612345298024603689),(323,468427693735149616),(326,1747451636638908488),(329,15975330753636013957137),(331,1837523629186318408),(336,166029410254883),(339,1751918947952836614),(340,1769933346462318598),(342,53175245827228865514298211171722969094),(345,63140865398124028221031242144504447048),(346,247617025508246573941046968348),(349,1017933926738837618),(352,62476251402708054862894843430483329058),(353,623996740063656301879213121567),(357,143617366974359995321851920390),(358,4421711386238358975924283461820422),(363,14942425704640249831496),(364,1121499123901980838),(365,100617327632498),(366,102816350888050),(367,411077715827796721407849408258558233034758),(368,9298276029016866521177),(369,15053106169082507141192),(374,14942074387581001416719),(377,14351814606019314769930),(379,8389091376),(381,227),(382,3154452505),(383,14351832620417824284678),(387,463901001343385614),(396,34456525915544701768908806),(399,37481165033586331208130648),(401,824256598410469415),(403,11437526317883373985814),(410,130869909538296972991258638),(414,1139534415481421978),(417,309515236545922659105659748386),(418,139104932520117),(419,1139531116678127770),(420,124258908258418),(423,166029410254886),(425,702640709861367836),(431,265738769448296462),(432,52174349017582079009859655311515041832),(436,189),(449,157240296464398),(450,1013429777355841651),(452,1139547609016713330),(462,1121516168412733555),(463,120410953375858),(478,134155586650226),(489,1468220762355195910),(493,118210990121095),(511,842271545871089778),(512,1017933926738862194),(516,986407080079990898),(526,968391028141899890),(527,1630361895557636173),(528,139104933027954),(529,118211795902578),(531,120410819158130),(534,120410617782426),(537,120410684416114),(540,118211661160562),(541,134704335839346),(545,50031738740750),(546,986406529451376754),(565,175925887434799),(569,9298167919527810760758),(575,65289410679054060817121415),(576,1017933926604423282),(578,9298276030116244635762),(579,491568),(580,139103322153074),(581,491576),(584,1139534964968824946),(585,124259646742642),(588,986407080079966322),(589,9003029041347177382002),(591,1139534414742790297),(593,824242854582894678),(603,124259378307186),(604,559615093345517799776568885302),(607,9298280510623979987059),(608,819734300173066256),(611,114362766901263),(613,138548934918205),(616,1540279456911474758),(617,1540279456911474710),(618,102262299713594),(622,100063276458038),(628,175929981108279),(635,1139547610090455154),(638,9297807598024261525520),(639,420),(642,47834259308566),(644,1099002568590942322),(647,91277847448039477437923375),(654,9335169523759611019379),(656,9335169497370795016307),(657,76473708626048742719709299),(658,1013430875927609497),(661,1139547609687883890),(664,202317388120111),(666,8120623152),(668,8338910223695174844530),(669,828762947018973298),(677,6863017558368784285811),(688,1017933924591100018),(692,14905446625006609326090),(694,990912328974811250),(697,68726658138172),(705,986406525491798130),(706,1139547610090717298),(713,1139547610493419634),(720,193520556802136),(721,1116992773615460380),(723,9187464955233519591538),(724,92487031332919954129707026),(730,2080555022),(744,66195551420748845068066905),(745,1017931725836279922),(758,986407080079573106),(769,9298276029012705771609),(771,517973337956999210),(774,7464223872398003729398358012690466),(779,13355960682700450684958),(781,13208413755560050876454),(791,108205723864023092169228335),(792,2066283061724846407694),(794,990463861641951598581708652594),(796,4243233054552609906714),(805,68725987041360),(809,1378133375638200343),(816,1360143716006092842),(825,13724918087124272185396),(826,931043344219167655751412285492),(837,66528238829624),(838,1135043461982617780),(848,66526963753040),(859,123153020641376),(864,8080367511959618904086),(871,432),(873,563016481660305512),(875,416),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(880,15089887040847405711394),(882,428),(883,424),(884,76473561110659443088392348),(885,3547451),(886,32438948806682),(892,66527366414392),(898,8043600154838469697559),(901,118210050842771),(903,2080587798),(905,1121530461929758904),(909,3547423),(911,14794739135668052885538),(916,3186987),(919,68723436568618),(920,136349642858526),(923,11031603344631304355874),(924,2312442299146564760276648040136722),(925,517972787932479526),(927,3547439),(928,1657393389530382383),(937,3547447),(938,563008783467798557),(940,32989308665882),(942,1116994972370288697),(943,563016481593065532),(944,2515266397298923014271456770277404),(948,3959816221),(950,66528238952536),(952,3547457),(954,100614307520609),(957,80273610948709),(959,80273610948638),(963,80273610948710),(964,68727262249052),(966,68726658187306),(971,481918149437308975),(974,3514711),(976,68726658039856),(978,8389091375),(982,517972787932512298),(983,26391433527334),(986,66196141802114400809312278),(989,80273610948714),(995,63779392602162),(996,3449191),(999,463901001410535438),(1001,11437499272096421175334),(1002,32989308600346),(1003,136903627563161),(1004,175925551816729),(1008,1288077325875011610),(1016,8120623151),(1017,491567),(1020,29922832695026112912244742),(1021,10552519497144876220463),(1028,202317387866183),(1031,68727262240860),(1039,68725987016733),(1043,66527366348848),(1089,138550948626493),(1092,6789226010846232305690),(1122,837749804301860922),(1131,130306759286922),(1138,118761685704839),(1140,1288055334031769617),(1150,226505905512496),(1237,196819561537571),(1240,15975704609030874193934),(1251,103366643605651),(1253,321),(1261,481917599077490714),(1264,1441220608355950647),(1266,175930249437213),(1267,96723216136084338197880887),(1268,1693419988130259032),(1276,1116958686003912803),(1281,79171347423262),(1283,458800),(1284,3481959),(1292,100062403944471),(1296,11142297321521979711530),(1298,13872514559911175979064),(1300,21475295279),(1302,3948013091778682150929),(1306,136351656902713),(1311,11142315338119512449038),(1314,6979977264),(1316,282280554095039643588122443794),(1317,1396182408629731366),(1323,12618117929806504124441),(1326,12416630951),(1332,1121523864993988761),(1333,123709890822174),(1336,458799),(1340,3514721),(1341,1441288232415084592),(1343,3449143),(1348,3579082731499056414746),(1349,981886983817388059),(1351,1134987379708313724),(1356,481918149437284378),(1359,139102919434394),(1360,3481903),(1361,8043618185727237677083),(1381,9150593984536427307062),(1382,3416445),(1383,3514655),(1384,1121530462063755417),(1385,1117015865104793657),(1391,103366643826827),(1403,120960977617035),(1407,102265051201597),(1409,138548934950973),(1411,1612355193964904486),(1416,63228831621150),(1426,3481969),(1436,3449203),(1439,7932847631706153353351),(1441,1121523865061097589),(1442,981884780365078567),(1448,2515308503280075520234416035397666),(1453,950361788171845811),(1455,3416435),(1458,136346555850807),(1461,828762946816860199),(1462,13651153631026661179442),(1467,1116994970223206443),(1471,13208332681418425950255),(1477,175930250043445),(1484,114362498007115),(1491,3481963),(1495,3416427),(1497,995415378779332754),(1503,118761685852310),(1504,123709488177302),(1508,9150566928848098377817),(1510,118211594494102),(1512,100617260548230),(1531,123709823721632),(1541,1139544861244612796),(1550,1630371791766306890),(1555,68725987041368),(1558,1657384043413250121),(1570,15089999657227509891106),(1578,102816283836554),(1587,968388282651123847),(1591,14905419600110645796898),(1592,1612355193965133894),(1609,986403780672577675),(1610,11437373169657520209951),(1613,103366643826860),(1618,114362766442567),(1623,981904030141407378),(1634,139104597278924),(1654,819735406262214710),(1658,972895730301067417),(1663,7969961829223346929810),(1673,136905573728423),(1687,175930249535544),(1691,1657391190574424111),(1702,6510313560),(1707,990912328639144093),(1711,139104932503731),(1715,139104932790485),(1718,80274080784430),(1743,138555109113961),(1744,16643866729),(1747,9298122849998177460310),(1783,2028374673607142817089751238328326),(1784,120410617364555),(1785,968375087236694151),(1795,837769589873303595),(1799,963872585039691799),(1801,5608057922228349820951),(1806,11437373169657520111647),(1810,21475328047),(1816,8276139231400080858972935762116627),(1824,921139219441970303187357696050),(1826,747805852612901954708832616486),(1830,6863017558368784269427),(1845,4125806661722910743014263376384913609589063714),(1872,1116992772810154000),(1898,136351925076011),(1899,166029410197518),(1907,1139540462795194525),(1913,108203104088588605979025455),(1914,13873068538399537184824),(1920,465519862336850895076083253388),(1925,9298140900131283918875),(1928,1135009369000632363),(1950,74961702814824861019668632),(1953,842273747645841542),(1954,9150593984536695742522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563650 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec19f82ab1bdd 0x122c24384e90fe6 0x31c4011807d00ea 0x367c4cc85c90c36) (w 0xe44c9898911d6 0x1d9c3f187c9175e 0x16940c984ff0dae 0x17ba011c031003e)) (q (w 0x19ac14b85fb1012 0x15cc021819d083e 0x8944cb86210b92 0x122c5928a09174e) (w 0x24cc1bf86e705ee 0xc64c288e71322 0x11bc5838b6b16d9 0x44467a84e3079a))) (q (q (w 0x18ac0f5823d0112 0x8cc3ae833f0c52 0x1a6c3698b8b0652 0x1d9c40287c91672) (w 0x64c27f85f909d6 0x24a4461892d0eda 0x8f404440398cca 0x21bc01789e903d6)) (q (w 0x8f404d402f90b2 0x7ac1b086990572 0xdfc46d87a50c6e 0x26a021c26d0bb6) (w 0x26ac25282b90582 0x1e942fc89e906c2 0x1b406f80150086 0x13fc3e488050d62)))) (q (q (q (w 0xca411286cf0dd6 0x176c245833b0666 0x205435c875f0852 0xc4332837f0326) (w 0x9b4017862105ee 0xd0435c85db0852 0x201440a82250676 0x64c17b848b0ebe)) (q (w 0xc401c837f0cca 0x48a00fc023003e 0x14d42748ef505ea 0x13ec0ae89090466) (w 0x169418f84eb1e8a 0x24b449988c31252 0x64c4028767124a 0x6e43634023803e))) (q (q (w 0x2a4017c3770d92 0x201401189270b16 0x24cc49681930fc6 0x292a011cf0b1516) (w 0x3f41668031840e 0x67c135837906b6 0x233429a833309d2 0x29fc0c9876702d6)) (q (w 0xf6c10f403989fe 0x224251828d083a 0x13cc27d85011792 0x1400982ff063e) (w 0x2a8c4ae88cd0eea 0x5ac4b389610072 0x4645fb8f3c8073 0x162c04c81af039e))))) (q (q (q (q (w 0x10c08488428087 0x257401c81450912 0x2a2c011816b119a 0x4da011c01f1e16) (w 0x13ac7a28499068e 0x24cc49485a5063e 0x6e46054039926a 0x15d405483770d92)) (q (w 0x201401c806d924e 0x24d449681930fc6 0x4a201cc01f1266 0xa9403ac37906f6) (w 0x26140618ed50fe6 0x424428407d82c6 0x1f603e89908137 0x28619e81bf1115))) (q (q (w 0x222c42a809906a5 0x3b6080819e8197 0x244208cc5a31102 0x1022076cad301da) (w 0x45c2ab8d4d09d6 0x30a08bc39f004a 0x1a2c19d811d855a 0x13441f1827d0952)) (q (w 0x6ec07f855108de 0x74c3608557084a 0x22427986a1035a 0x1d9c0ac8533022e) (w 0x2b3c0c988050f62 0x1b3c39f86e50f3a 0x8c0a9803900fa 0x32c0614117803e)))) (q (q (q (w 0x93c03a40cb82b2 0x25c406187f3054a 0x1d60b1896f12d6 0x10c0e68221105d) (w 0x109c0658075032e 0x7c1cf808914ae 0x54c0ac80a108de 0x1f408b86e50f3a)) (q (w 0x10e01181530072 0x72c12680650055 0x11140858029151e 0x214c1cf8025024e) (w 0x13ac17086030ba2 0x264c2d2831f044e 0x1494019402b9312 0x295c43b81cd0822))) (q (q (w 0x9423784270112 0x25dc2bb85510aa6 0x1e7402188990056 0x56403e81930dca) (w 0x54c00f80230072 0x49c08a87748047 0xc7c275815c8057 0x2f0402f802e8087)) (q (w 0x24a402189270152 0x20143f18935125a 0x24cc38780e90326 0x249c04c827280cb) (w 0x1940448e0f0332 0x24d449688c31252 0x2d42032c9330e1e 0x3bd415782ab05ea)))))) (q (q (q (q (q (w 0x8cc29a848b0df2 0x64c40280651212 0x230c4948023003e 0x19d2032c92d1266) (w 0x1b2203ac6e11002 0xddc0b88c6711ae 0x3b54516805110a2 0x30c2ab82a5132e)) (q (w 0x11bc21184eb1512 0xa400280e511ca 0x73c44b400592ce 0x1440a8885106fa) (w 0x265c76a81c9145a 0x144ba80c3054a 0xae4376400592ce 0xbec4cb853916ee))) (q (q (w 0x26404d4051800e 0x21d4028802912ea 0x14044870f01e6 0x1982002c8e7130a) (w 0x1b3c39f80c31daa 0x26444cf8005123a 0x160328023003e 0x25bc43780991095)) (q (w 0x1f6043812a80a3 0xc841bb843b0d8d 0x353419485571112 0x57407284eb001a) (w 0x363ba870f01d2 0x74c4ed831f0429 0x14e407c84f30572 0xbec061800d0112)))) (q (q (q (w 0x1c3c1848775000e 0x1940028193100a 0x8d2003c023003e 0xde41bd800d867e) (w 0x30c3f98a7113b6 0x21e184897112d6 0xde41bd802f0159 0x30c3f98a71054a)) (q (w 0xc240438bc100be 0x1cfc0c988050fc6 0x34da017c0e90d9e 0xcfc05680b90bb6) (w 0x29c4152837906f6 0x3e4043c0c30fe6 0x714003802f0112 0x1c3c3f18acf0e7e))) (q (q (w 0xc240c986e50d9e 0x8c0328005003e 0xdec00686ec800f 0x381c538891306f2) (w 0x7c06187f10fe6 0x1c3878065000a 0x29c43b40078046 0x214c4418341039e)) (q (w 0x4244bb87f314e2 0x23ac4c480430186 0x264c4b48443010a 0x1c00f8065000a) (w 0x5840af80ae801b 0x25dc42981d108ce 0x65407c819900fa 0x262400f800d0112))))) (q (q (q (q (w 0x110c00c808511d6 0x64c3b3806512d2 0x264c38786e5159e 0x360118005000e) (w 0x2c403f80450065 0x10740e58171015e 0x226403e887710a6 0x3dc07882990112)) (q (w 0x247c11d819104de 0x1d9c56780e9001a 0x1b9438780850032 0x23ac4b484430326) (w 0x7c00280071312 0x2312002c0650046 0x41cf80d301ca 0x2240cc806c800f))) (q (q (w 0x64c3f18805000e 0x24cc49a892d0072 0x3600f80051252 0xe7c07281e70575) (w 0x16a2017c5610002 0xbb44ed8a990e8a 0xba01cc8e7132e 0x41403780e503d2)) (q (w 0xe7c0938bcd01a6 0x79a021c70f01d2 0x30a032c34915ee 0x3e404383090072) (w 0x1cfc0e280430112 0x1b3c38787e3159e 0xe618481930dca 0x49c07280d3151d)))) (q (q (q (w 0x214a021c001073e 0x21dc03e897703de 0x22407980f90332 0x3a40e280190086) (w 0x1b943878767159e 0x267c4c488eb0326 0x7c00680391326 0x17b2006c0050046)) (q (w 0x8cc0808089042e 0x7c499892d1212 0xbec007403981d2 0x10e0808089001f) (w 0x26441d406d923a 0x22fc0cc807d1222 0x1f8450c80f91226 0x1b4007808901ea))) (q (q (w 0x1d9c00f80050072 0x2b3c0e280190326 0x8c006870f0dca 0xe4021891e8073) (w 0x8c00f800d0e1e 0x1a42454005800a 0x974061400d923a 0x6246b680a68047)) (q (w 0x5140e6853b0f4a 0x8e1a088670046 0x32540b4820f0631 0x242411987e11c3a) (w 0xe600f892d124a 0x24cc49681ed125d 0x622036c0050087 0x7340a5814f01c6))))))) (q (q (q (q (q (q (w 0x30a037ca8b0a2a 0x5143ba8013031a 0xd04433811100de 0xbdc24583290676) (w 0x58c4b388cd12ba 0xdfc358816b02ce 0x14036837f045e 0x23344ae80228027)) (q (w 0xca4545816b12ce 0x1ac40c987671a5e 0x224021837f045e 0x4e002801f0026) (w 0x8e19381470625 0xbcc18c80310db1 0x5a40b2802301fa 0x309c27581308047))) (q (q (w 0x4d408940318aba 0xc44938515039a 0x1c3c07480f110c2 0x13a4441838d0046) (w 0x249448482331716 0x24a44618933125a 0x64c3b384ff14fe 0x7c00980050d62)) (q (w 0x2a8c0b589e68047 0x15400c80908087 0x71454c81df0176 0x91438787590faa) (w 0x2b3c011837f0086 0x64c3b380710dca 0x8e00980050d62 0xe64998b8b0071)))) (q (q (q (w 0x1f84487801503f9 0x22401c82c30086 0x2b3c53f80710046 0x64c37284ff0ece) (w 0x4e00286b10026 0x249c3ae857703e1 0x94093802b0222 0x31bc19a40239266)) (q (w 0x13441e782d70186 0x155c0dd855108de 0x249c7a282610d82 0x1b3c49688c31252) (w 0x2e2c372879d0f62 0x54c49981930ece 0x19c41e40398112 0x30c52b818310c2))) (q (q (w 0x1204462848508de 0xe400082fb0ac2 0x1ac40a980230112 0x24a400f8013000a) (w 0x1b943ce89331186 0x1e00381268047 0xbb41538c6f00c1 0x64c3b38b8b011a)) (q (w 0x22407c80c30073 0x7140748019000e 0x1b9456780230e1e 0x24a4009801f000a) (w 0x41a003c9331186 0x2ca011c8970af6 0x444011802b0286 0x54c1cf8127004a))))) (q (q (q (q (w 0x30c76a81b68047 0xdfc36782f70612 0xe40484025930a 0x13cc468896b00fa) (w 0x16d428284d3003a 0x1b943ce81930ece 0x13cc0e9811c803b 0xac4b5811c8057)) (q (w 0x11bc00e81bb01fe 0x54c17d8481090a 0x1d9c044816302ce 0x1b945678193100a) (w 0x9419d86cf0e7e 0x1ac40ac80230916 0x176c35c401d86fe 0x10a415a402b8bba))) (q (q (w 0x13bc34a86b90d76 0x11bc28284d307ca 0x1ac417d8481090a 0xac372879d0a66) (w 0x472021c193102a 0xac02181bb01fe 0x9419d801d0b4a 0x1d9c40a8acf0e7e)) (q (w 0x64c37286cf0916 0x54c0ac80230112 0xdfc009801f0d62 0xba00ec005000e) (w 0xac524402385f6 0x205407c82e704ca 0x1c3c3ac87d5044a 0x22417b81930916)))) (q (q (q (w 0x1c1bf801d0046 0x4c002801f0612 0x1ac4055891c800f 0x1c036837f0916) (w 0xf8c268401d800a 0x1544138846f05c6 0x1a8436085570376 0x540768acb035a)) (q (w 0x46400e89e1117e 0x1d9c0a9815902ce 0x1b943ce8acf0f62 0x2240c988150056) (w 0x1c036837f001e 0x3e00f80050026 0x1c3c19d80bb0e71 0x3403487590faa))) (q (q (w 0x89440a802b001e 0xdfc17b81930916 0x7c002800700da 0x20c5df8032800b) (w 0x1cfc76b8334800f 0xcbc15783ae801b 0x59c0b1820c801f 0x7639789928027)) (q (w 0x78446f878d11d5 0x115c159401f83ba 0x9628081848047 0x2ec17481750389) (w 0x276c54c870f159e 0x3741e9402b8dca 0xbe08080fd01ee 0x23c16382bd03ed)))))) (q (q (q (q (q (w 0x13fc53f85b5062e 0xc5417383188087 0x14c105808f062e 0x994121856880a7) (w 0x6ec18387cf00b2 0x1a02cc0f701fa 0xcc1eb8083016e 0x70c02981c6800f)) (q (w 0xd9a019c71b0ea6 0x1bac15f81bd0a7a 0x123c0da40538d9e 0x13dc5ad858480c3) (w 0x11bc6f8803e80cf 0x1a627f8b390ca2 0xabc155837900e9 0x64c29a848b100a))) (q (q (w 0x1074003406d8666 0x3646b3800680df 0x77408182de80eb 0x82c510831701f6) (w 0x20e0bc896e80fb 0x1f3c5108055009d 0x39aa027c8c3125a 0xb141bd807d11b6)) (q (w 0x3c53882ef009e 0x64c3b382a50fe6 0x2ce436787530e7e 0x4b4374404f89fe) (w 0x1fcc53883770652 0x6c4295407d8842 0x1fcc53883770652 0x17742eb864c810f)))) (q (q (q (w 0x96405d825a8123 0x15400c81dd04ce 0x28843e98311062a 0x39aa02ac20b0f9e) (w 0xdec3e983790406 0x15449688db058a 0x2d0a02ac2a508d6 0x11bc2f987c70bee)) (q (w 0x3a427384e3079a 0x1f243678753062e 0x1e9445c409b89fe 0xc28d809a8143) (w 0x13c43b820b0137 0x1e943ec83291326 0x1d9c347830914e2 0x13fc59c80910326))) (q (q (w 0x17c2dd40a9858a 0x1de1e1807680bf 0x18d2030c51b00c1 0x2ae0fb871f058e) (w 0x4cc1a782670036 0x17e42fe8e250656 0x18bc4978a710416 0x230c494892d09aa)) (q (w 0x1cfc0c987670612 0x13fc59c87c90d9e 0xca404d40b18186 0x154438804f0416) (w 0x64c3b38309131a 0x2ce416280910ea6 0x1cfc27f80c30162 0x1f644cb868f0d9e))))) (q (q (q (q (w 0x30c0c987670fe2 0x143c1d387d2809f 0x15616287970416 0x187c0b68ee71689) (w 0xd3c30681eb0412 0x2bfc1528a71001e 0xde41bd8055027e 0x18e43cb82a106ee)) (q (w 0xb14048804f049e 0x1f8c3b383090162 0x1b3c3a9873f0326 0x1ac406184ff1672) (w 0x101c22a84c6809f 0x4cc04dc3cd0123 0x2dfc058cc1d0e82 0x135449789350416))) (q (q (w 0x1cfc0c987e3125a 0x2ebc27f87c90d9e 0x2ce02780c30dae 0x1d9c18480a900e1) (w 0x2cc02780c30326 0x93c02a801c80e3 0x13c0598071058a 0x1b3c39f87530186)) (q (w 0x13e0ee82a0803b 0x156310838d0c19 0x1c604f8a9f01b5 0x19a04fc2a514f5) (w 0xc24033c4f71abe 0x19ca054c2fb003a 0x2ce4078d4d094e 0x23c05bc0f705bd)))) (q (q (q (w 0xcc195832f0e7e 0x1fcc367805b0416 0x24a4461892d14e2 0x1f8c30640b9854a) (w 0x1fcc0c9832b071a 0x32e3f882a514e2 0x20541a182b31a99 0x64c22c8457065e)) (q (w 0xa943d08a710fe6 0x228a069c6210fe2 0x2e600e80c30172 0x226c45685f900d9) (w 0x1ac405c88b1116e 0x760548005003a 0x1e944cc850f1325 0x2e4367873f054a))) (q (q (w 0x266200ec0c3003a 0xa6c510406d8f4a 0x5cc45540a98492 0x2403940b99146) (w 0x309c616802280e7 0x2494310855d0c96 0x24bc4968935124e 0x64c40a87e31252)) (q (w 0x1de1e380768047 0x17a068c0d110f1 0x17e289839d0316 0x36e002801d1141) (w 0xdc0a7849d00c5 0x43459f81cb052e 0xa450180250076 0x188c24f80851156)))))))) (q (q (q (q (q (q (q (w 0x21e43708201147e 0x1f8c39f853108aa 0xca4398833f0f5e 0x209c3b4837906f6) (w 0x93c0c986cf0bf2 0xa943f98a710142 0x226c45688b31162 0x30c00288b71146)) (q (w 0xc8c1a7400581b6 0x1cfc09d403b94e2 0x1b3c3f98a7100ae 0x246448988bf09ba) (w 0x1434782fb00ce 0x247c0618e071212 0x228448487a5003a 0x220a031c0c3003a))) (q (q (w 0xa4c243883d030e 0x228c033c2a50d9e 0x30c00288c31252 0x1403380c281b7) (w 0x3902033c9291186 0x23417682cb0ffe 0x2d7c17780dd811e 0x2d436b87f300b6)) (q (w 0x24a426a8a71118a 0x30c347801d1186 0x40318005006a 0x1fe41ac864c81c7) (w 0x344c10e87af0cc6 0x39342a580b50402 0xca4047808d03c6 0xd7c5af837906f6)))) (q (q (q (w 0xa9436b87f314e2 0xd140618001006a 0x1ac4071800500c6 0x187c773887881c7) (w 0xddc451861706fa 0x1b5c3f980e3175e 0x23c0fb40e38186 0x16c14281a1016a)) (q (w 0x24b426a8935118a 0x13fc3e48929125e 0x30c53887f305de 0x3c4410687ae81db) (w 0x2b405a808d1312 0x9541af837b0f4a 0x1cfc177804f01da 0x7436787f314e2))) (q (q (w 0x228a05ac0c3054a 0x30c07180b50142 0x40318005006a 0x11ec05d8650816b) (w 0x2d7c17780dd0272 0x249436b87f300b6 0x24a445184d514e2 0x14347801d1186)) (q (w 0xf8c1e940ed8186 0x17cc522896302ae 0x17f4127835d0146 0x1f2410681eb0f5e) (w 0xbb4154878109fe 0x1f8c115808d011e 0x1f5c43840a38326 0x1c3c07c80eb0112))))) (q (q (q (q (w 0x14164816313b6 0x28c05640eb8186 0x29c41af82ef06f6 0x30c00e82a50fe6) (w 0x13c07586cf0e7e 0x30c03186cf0e7e 0x1ac4051c0b501da 0x1b84718820c81d7)) (q (w 0xdec1028b5f0816 0x1ebc36b803f05de 0xa941278a07090e 0x22c458888a91166) (w 0x3b4075889b115a 0x30c002868f0d62 0x19ac14040eb816a 0x1e24616845703d6))) (q (q (w 0xbbc142855d0492 0x68431087410fe6 0x24b426a8a71124a 0x1e940278929125e) (w 0x28c3f1873f0f92 0x64c36784ff00d6 0x3ac05a80b90186 0xde41bd801280d7)) (q (w 0x1fcc127802b0f5e 0x1e1c0ec877b054a 0x42b087bb118a 0x30c0028035003a) (w 0x1c4c03e401385f6 0x29c421085850652 0x1a3c06180230147 0x359a011c2fb000a)))) (q (q (q (w 0xbec05140b9896e 0x28e00280130186 0xae785802b00d9 0x13c01187a50146) (w 0x74367873f0026 0xacc2d040238186 0x115c53c8acd0147 0xa1c3f687e508b2)) (q (w 0x23f405140eb8c7e 0x18a051c7b1102a 0x1f2011c06b0046 0x2e416d81e70002) (w 0x228c3d288b909ee 0xd417d806b0046 0x8e061800500c6 0xa0a02ac2ef00a9))) (q (q (w 0xe22035ccaf1766 0xef205cc2db0866 0x405c81e903ce 0x224a05cc421006a) (w 0x1406187fb030e 0x4ec02b40f18046 0x1b3c39f824f0b92 0x13c05680f100af)) (q (w 0xdf41bc837b012e 0x29c45af8acf0e7e 0x1b5c37286cf0fe6 0x74071805f01da) (w 0x1ac401180050d1e 0x15a056c0c3054a 0x7c03689931312 0x1a3c3d287f314e2)))))) (q (q (q (q (q (w 0x2b406d80c3000a 0x2f04063401f8046 0xbec2c2849b0012 0x2e402bc4210912) (w 0x7c009806280db 0x19c3d2802a8027 0x74367873f009e 0x8c00f806d0186)) (q (w 0x4e009800500c6 0x2d7c10682c90ca1 0x1894205805308ea 0x1eb404486d70f5e) (w 0x22c402f8b110c0e 0xa944568023000a 0x228c06188b3049e 0x28400980b51152))) (q (q (w 0x7600988a30186 0x228c00e806d0141 0x18c00280230026 0x149c14140058186) (w 0x3bc535812e8027 0x7e0358584803b 0x267a011c3570009 0x2892015c9910342)) (q (w 0x265c4cc8da116ca 0x14e0c988051232 0x1202fc2d10009 0xffc0024063872a) (w 0x1b60be800480cf 0x12044c17b0009 0x5dc00240a186d6 0x2d61b78004815b)))) (q (q (q (w 0x1205cc3730009 0x8c12c40c78736 0x38e16e800481b7 0x12076cadf0009) (w 0x12e400240ef9926 0x3ce011865281e3 0x1207dcd570009 0x8c72240ff938e)) (q (w 0x41609080048207 0x12083c0230ec1 0x315400241098e16 0x4360a080048217) (w 0x12088cc9b0009 0xb64002402d805a 0x45e01186da8227 0x12066c0cd0009))) (q (q (w 0x9c00241198ba6 0x167a18004804f 0x16204ec0230139 0x8c01940598046) (w 0x8e01180dc8067 0x2ec05e84dd0ca1 0x75407340dd81ee 0x11e1cf80470802)) (q (w 0x28605085490a55 0x11c346849315ed 0x11e2008509073e 0x247a073c9f91321) (w 0x2e208ec9170342 0x14d4450412186ee 0x247c1c783ac8247 0x22da00ac0151102))))) (q (q (q (q (w 0x47448c41238246 0x4a64e58014823b 0x28627b80a10b09 0x1c3a095c2470171) (w 0x1b9456781c50032 0x147413c85208033 0x4e43fc412d86d2 0xac3f8811c825f)) (q (w 0x4b412380c300a6 0x16d402c81c48057 0x30c09087f280a7 0x1cdc081402b8056) (w 0x1894097405984ce 0x198c29889610c9a 0x1d456885f7153e 0x29c4177832914d2))) (q (q (w 0xcd4046808f0fe6 0x1b9c550804f0d9e 0x64c3f182a50456 0x11413b40758186) (w 0x1dc000807102e2 0x169403a80030106 0x14442580170616 0x28841a7898d10de)) (q (w 0x2140c18a71048e 0x2a8402786cf066a 0x1f8c152822b0dce 0x64c3b3800f0fb2) (w 0x2d7c01580b90186 0x30c3f983770dae 0x91c05f8068808b 0x4e405c870f121e)))) (q (q (q (w 0x137448c802301ba 0xac3478335008a 0x1b5c5af86cf0d62 0xddc3738aa1009e) (w 0x8ac3f98a7105de 0x30c0c987e3054a 0x1160958a208047 0xddc01188b11142)) (q (w 0x1b9c55087f3054a 0x1ca406d40238186 0x10e017804280a3 0x1a64c680551325) (w 0x29c40278377008a 0x64c3f182a50fe6 0x1cea022c6e71542 0x1d0460e828f0136))) (q (q (w 0x137408e891900b6 0x22fc4898917123e 0x1f8c36b8baf008a 0x2c439d40458326) (w 0x22cc45c820b1622 0x2a8402288b11142 0x64c3738baf0fc6 0xc42022c68f0dae)) (q (w 0x11203ac2bd0656 0x8e01580c30046 0xa7c02685d903ed 0x1f3c02980dd01fa) (w 0x2ce43728acf0b6a 0x77427f8a7f00ea 0xa3c144800c8057 0x13602886d8808b))))))) (q (q (q (q (q (q (w 0x28a41978059069d 0x10a028c2a50fe6 0x176412881dd0bfa 0x1b9c5048ef307ce) (w 0x132021c20b0e76 0x8ac1338043011a 0x13c197834f0056 0x1d9c15287f31452)) (q (w 0x1b9c55081930fc6 0x10e172802b8416 0xddc03481a51321 0xa943f98a290666) (w 0x1f8c3b3804311b6 0x2f432840438326 0x6c0fb82c7062e 0x17f4152834f0f9e))) (q (q (w 0x22cc588820b1de6 0xb9402188ad1162 0x29fc3738a091542 0xfa021c4ff1672) (w 0xa3c1e684551732 0x282430d8c71104e 0x1cea01fc0850dce 0x11422a8407194a)) (q (w 0x247c08e8741183a 0x21401f891d034a 0x1fcc02d82a506ee 0x245c45084dd1232) (w 0x2e9c02188bf1226 0x64c37386cf0fc6 0x2142011c0230186 0x22c41a88470072)))) (q (q (q (w 0xcac18782de8087 0x28a471282a5001e 0xba022c8db12f2 0xbe779873b0bf6) (w 0x2a840c987670089 0x1c3c06180190dce 0x1d4015404d82a6 0x1c3c06e804d0416)) (q (w 0x2ce453f802302a6 0x1f3a015c0c309fe 0xa9460e87410122 0x22e4105873b079a) (w 0xac45888b31622 0x1b9c5d381930fc6 0x114061402b8186 0xbe105802e808b))) (q (q (w 0xbc4be807500a1 0x234022820b009e 0x1c3c00c81c501ba 0x1cfc0c9876702a6) (w 0x1f2436787530e36 0xbe06184ff1672 0x14d4503822d0155 0x3bcc59c801b0516)) (q (w 0x1ec12484ff0f92 0x1b3c3a9820b00ea 0x82c367873f0266 0x226c45688b31622) (w 0xac358802f1162 0x3902015c0c30046 0xa9407982ef007e 0x64c3b38a290fe6))))) (q (q (q (q (w 0x245c26e84ff1672 0xbb43ff87451232 0x13fc59c870f01ba 0x1c6c0118153038a) (w 0x228445f80c30d9e 0xb7a017c6b10056 0xa94147828505de 0x1d9c08e8a290fe6)) (q (w 0x1f24367873f0326 0x244c45f84dd09fe 0x71406e802f122e 0xac450870f0032) (w 0x1b3c27f871b1672 0x66061802302a6 0x6b200bc0170529 0x116402a86050686))) (q (q (w 0x1d0451487f30a62 0x1dc43728a79054a 0x18840c987e30d9e 0xcec1c383aa8047) (w 0x44402f85208057 0x1c6c1c189b0805f 0x13603181a4808b 0xe406080bf16d9)) (q (w 0x2ce438785b5011e 0x2f43e3405189fe 0x23c01c40538176 0x1b3c152804480ab) (w 0x554029870e808b 0x87413382df020e 0x344c10d834f0cc6 0xca417781130402)))) (q (q (q (w 0x13c53887f3054a 0x14c202cc6cf0e7e 0x16402fc5d90bb6 0x30c3588045011e) (w 0x640c987e3006a 0x16607c8138808b 0x44c10d81f5097d 0xd40618a710652)) (q (w 0x42a01ac019008a 0xe2022c001000a 0x25646d3805100a6 0xea01cc08f12ae) (w 0x2d412381e501fe 0x1406187f306ee 0xa9401f403b8002 0x25c44ba86b700b6))) (q (q (w 0x64c3f1805f12de 0xbe066802e80a3 0xd040e780a710dd 0x18e4c8884b0996) (w 0x267c4cc85c9007d 0x1e40538048807f 0x4e2024c467039e 0x214442184fd00a6)) (q (w 0x279406f80490086 0x78c0178063007e 0x214047832906ee 0x16c53887f3054a) (w 0x17c0c181090ee2 0x1441c281930fc6 0xec061804f0052 0xba024c6cf0e7e)))))) (q (q (q (q (q (w 0x3fc5e8402f8336 0x3c02002c00503c6 0x73c03c80a70042 0x210a005c0ad0016) (w 0x86047804300b2 0x37c010800b0009 0xddc031803f13ca 0xa9404280390652)) (q (w 0x1dc402d8a710fe6 0xa4028802f0306 0x2ce40248097009e 0x1b3c39f803b09fe) (w 0x2e00c80350186 0x14c429186111605 0x39c34980b9021a 0xa44328864f048e))) (q (q (w 0xc840f982010572 0xca41bb81051be6 0x1cfc53887f3054a 0x13fc59c87e30d9e) (w 0x394237811501ae 0x30c0058193004e 0x1dfa005c0350032 0x86000804500da)) (q (w 0x17ec124801b01a9 0x17c42fa834f052a 0x24c192401b854a 0x130c00d82010226) (w 0xa1419488ad1136 0xae407680048037 0x229c0138021029a 0xca417783770036)))) (q (q (q (w 0x1cfc5888a710fe6 0x13fc59c87c90d9e 0x30c00588b31162 0x15ac3aa40058032) (w 0x66002802c8017 0x29c200dc0330d9d 0x15c03e4021946a 0x124406184210a12)) (q (w 0x30c010800505f6 0x202013c005005a 0xdc27580950f6a 0x29741a8823f0482) (w 0x33142ba81b10022 0x19c54f807107b2 0x38c03580010142 0x13421084f70b0a))) (q (q (w 0xbec08d80f50006 0x840138005005a 0x46002802d0186 0x1b3c3f1805f0019) (w 0xcc404e40218326 0x2282013c0c3000a 0x32a014c857014a 0x216443b88710c42)) (q (w 0x15b2013c0c3004e 0x160c208845301c2 0x33fc03380d907ba 0xb41cf81190576) (w 0x9a017c001000a 0x9e00280c30036 0x24442fd82d70165 0x5429881eb1002))))) (q (q (q (q (w 0x1f8c19c838d188a 0x29c417e87f30ece 0x247c15286210326 0x244c42f89171232) (w 0x3d40148027117e 0x30c17d802f0006 0x1a3c0088005005a 0x29400d886e802b)) (q (w 0xb7a013c0050186 0x23419c838d041a 0x1fcc09c873f011e 0x1b3c2da82fd14e2) (w 0x217c48b890f123e 0xa9401388bf1226 0xcbc16f40278186 0xbe1778e1301ee))) (q (q (w 0x217c094812508e5 0x23c02f804f005e 0x8438287e30e7e 0x64c3678a710fe6) (w 0xa94002802d004e 0xb406180290186 0x4600a8011000a 0xb40088a350079)) (q (w 0x2143184011800a 0x151c35584530652 0x30a00ac2b90876 0x20ea00dc0050036) (w 0x6c4b740278526 0x3a840ad88308053 0x6d2016c8430982 0xbe00280110872)))) (q (q (q (w 0x562c983fb0029 0x3a408081270005 0x33141ec80148067 0x1c454f80670a52) (w 0x1421080110002 0x13dc2c280a10066 0x165200ac2fb000a 0x19c03280ef0862)) (q (w 0x169c1cf80610576 0xd600280c50022 0x6c3b384cb1c49 0xd400181010326) (w 0xd600a80c305f6 0x441cf842d000d 0xe600282fb018a 0x25bc4c680231325))) (q (q (w 0xc00d897911b6 0xd404480330072 0x5600280c3002a 0x52401b8ced03ad) (w 0x11fc1ec804114ba 0x1c400480f10a52 0x28407180c90002 0x2c48f84f70b0a)) (q (w 0x244400880c31102 0x1417d80c51232 0x31c2c0852a8013 0x28c2fe83428017) (w 0x1e843f184590a62 0x247c31080cf0326 0x1a3c15280090016 0x24644888913117e))))))))) (q (q (q (q (q (w 0x5400289170186 0x7c28d80728013 0x1427b858501c6 0x2dc00d400b8022) (w 0x17c02780690416 0xcac3f18aa1011e 0x64c3738021065e 0x30c1528a710fe6)) (q (w 0x1a3c17d800b002b 0x64c051401f8012 0x157431080eb0bf6 0x1400582a5123e) (w 0x30c48789130d1e 0x244448c82fb122e 0x22e2004c009003e 0x2a7c043401f81a6))) (q (q (w 0x108400585090142 0x7c061800505f6 0x1406188ad1136 0x2445088b31156) (w 0x408780668013 0x44002839f0576 0x6c4c8400185f6 0x404014810104f6)) (q (w 0x240008003003f 0x245c565831e8003 0x244c488891d04c6 0x2400286b10002) (w 0x13441e782d68003 0x3ec006846f18de 0x155c4408b8b00aa 0x207c3ce876701f2)))) (q (q (q (w 0x64c13d86cf1a9a 0x247c48b8acb0dca 0x22fc4898911123a 0x40238003003e) (w 0x2406182fb000a 0x6c05482128003 0x3c4c8832b011a 0x13c3f88a7100b6)) (q (w 0x1f8c3b3809f00be 0x30c3738aa10326 0x189408f400f8012 0x940d48d3709f6) (w 0x29c420d833f0676 0x440028491000e 0x244c45f86b105f6 0x1f8c48b891d1232))) (q (q (w 0xa003c0c30326 0x247448b80070332 0x1ac400789131222 0x1ba003c009000a) (w 0xa6407480af00fe 0x72c02a800d0b6a 0x33b4018888102ca 0x140422a802f031e)) (q (w 0x192c41d84eb1596 0x247c4878183184e 0x22fc4898911123a 0x1c0c986cf001e) (w 0x4400280c30002 0x30c004804b0012 0x17400840018032 0x4428a81b2800f))))) (q (q (q (w 0x4400280128013 0x342ba800a801b 0x2744748ea08017 0x1b9456780050202) (w 0x244c013400d8186 0xc006800f917e 0x22001c6cf0186 0xa7c08b40098aea)) (q (w 0xac05480f71496 0x211c42688310a6a 0x212c01684c1106a 0x64c3b3800510a2) (w 0x1b9c55084ff14fe 0x5c474400d8186 0x2a84006808b0546 0x30c3728acf0dce))) (q (q (w 0xc2488009001e 0x30c17d800b0d9e 0x1c0088099000a 0xbec00540038002) (w 0xc41982a30246 0x400880c30132 0x30c3f880148007 0xa9409440058006)) (q (w 0x400180c3000a 0x121c1c780d0800b 0x22e400e88330546 0x440618003000a) (w 0x190002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h32 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3849,(R u1 Z11 1),(R u1 Z11 1)⟩,Z917,(R u98 Z1840 98),Z2656⟩,⟨⟨(R Z296 u66 66),Z3944,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),Z2089,Z2998⟩,⟨⟨Z531,(R (R Z4029 u87 87) u117 117),Z531,Z531⟩,(R u82 Z1328 82),Z2240,Z3422⟩,⟨⟨(R Z665 u79 79),Z4147,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1507,Z2365,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u34 Z1911 34),(R u56 Z2755 56)⟩,⟨⟨Z380,(R Z3964 u79 79),Z380,Z380⟩,(R u56 Z1189 56),(R u34 Z2122 34),Z3111⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,(R (R Z1390 u95 95) u123 123),Z2265,Z3491⟩,⟨Z704,(R Z1547 u96 96),(R u63 Z2401 63),Z3726⟩⟩,⟨⟨⟨Z176,Z3907,Z176,Z176⟩,(R u82 Z1011 82),(R u98 Z1950 98),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z424 1),Z3984,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1245,Z2166,Z3222⟩,⟨⟨Z606,(R Z4093 u117 117),Z606,Z606⟩,(R u32 Z1413 32),(R Z2299 u61 61),Z3553⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1735 98),(R (R Z2485 u111 111) u128 128),Z3773⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3924,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1075 u87 87) u117 117),(R u103 Z2041 103),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z497,(R Z4008 u117 117),Z497,Z497⟩,Z1285,(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z628,(R Z4127 u115 115),Z628,Z628⟩,(R (R Z1469 u31 31) u61 61),Z2339,Z3602⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R u98 (R u82 Z2583 82) 98),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,Z934,Z1860,Z2693⟩,⟨⟨Z306,Z3951,Z306,Z306⟩,Z1130,Z2096,Z3015⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,Z1341,Z2247,Z3445⟩,⟨⟨Z680,Z4151,Z680,Z680⟩,(R u32 Z1513 32),Z2370,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u34 Z1922 34),(R u56 Z2767 56)⟩,⟨⟨Z400,(R Z3971 u79 79),Z400,Z400⟩,(R u32 Z1196 32),(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4057,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1394,Z2269,Z3498⟩,⟨Z713,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2446,Z3745⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3911,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1027,(R u119 (R u103 Z1990 103) 119),Z2922⟩,⟨⟨(R u65 Z440 65),Z3995,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,Z2174,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z613,Z4114,Z613,Z613⟩,Z1429,Z2309,Z3572⟩,⟨(R Z750 u31 31),(R u98 Z1742 98),Z2499,Z3787⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3931,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),Z2052,Z2969⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨Z633,Z4132,Z633,Z633⟩,Z1478,Z2344,Z3615⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2598,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3866,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z938,(R u103 Z1880 103),Z2707⟩,⟨⟨(R Z323 u39 39),(R Z3955 u115 115),(R Z323 u39 39),(R Z323 u39 39)⟩,(R (R Z1151 u31 31) u55 55),Z2106,Z3085⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,(R (R Z1363 u31 31) u59 59),Z2254,Z3460⟩,⟨⟨(R Z695 u16 16),(R Z4156 u115 115),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1525,Z2377,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),(R u98 Z1936 98),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z404,(R (R Z3975 u79 79) u115 115),Z404,Z404⟩,(R u56 (R u32 Z1202 32) 56),(R u98 Z2151 98),Z3177⟩,⟨⟨Z595,Z4062,Z595,Z595⟩,(R u32 Z1400 32),Z2275,Z3521⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2460 u16 16) u64 64),Z3758⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3916,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1039,(R u119 (R u103 Z2003 103) 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z3999,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,(R Z2191 u59 59),Z3317⟩,⟨⟨Z617,(R Z4118 u115 115),Z617,Z617⟩,(R Z1441 u96 96),(R (R Z2325 u111 111) u125 125),Z3578⟩,⟨Z821,Z1766,(R (R (R Z2537 u97 97) u115 115) u117 117),Z3801⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3935 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1095 18),Z2065,Z2978⟩,⟨⟨Z518,(R Z4018 u87 87),Z518,Z518⟩,(R u18 Z1303 18),Z2228,Z3353⟩,⟨⟨Z643,(R Z4136 u117 117),Z643,Z643⟩,(R (R Z1496 u95 95) u125 125),Z2356,Z3619⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R (R Z2616 u55 55) u59 59),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z965 u87 87) u115 115),(R (R Z1903 u97 97) u117 117),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z353,Z3960,Z353,Z353⟩,Z1182,(R Z2115 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z560 u79 79),(R Z4045 u117 117),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1370,Z2258,Z3465⟩,⟨⟨Z700,(R Z4161 u117 117),Z700,Z700⟩,Z1535,(R u63 Z2388 63),Z3716⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3900 u87 87),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),(R u98 Z1943 98),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z417 1),(R Z3980 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R u98 Z2158 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R u32 Z1406 32),Z2283,Z3539⟩,⟨Z723,(R u34 Z1714 34),Z2479,Z3762⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3920,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,(R u56 Z2028 56),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z466,Z4004,Z466,Z466⟩,Z1274,Z2198,Z3323⟩,⟨⟨Z621,Z4123,Z621,Z621⟩,Z1452,Z2330,Z3591⟩,⟨Z830,(R u103 Z1779 103),(R u34 (R u18 Z2557 18) 34),Z3809⟩⟩,⟨⟨⟨Z275,(R Z3940 u79 79),Z275,Z275⟩,(R u82 Z1109 82),Z2080,Z2992⟩,⟨⟨Z525,(R Z4025 u87 87),Z525,Z525⟩,(R u82 Z1319 82),Z2233,Z3390⟩,⟨⟨Z653,(R Z4141 u115 115),Z653,Z653⟩,(R u32 Z1501 32),Z2361,Z3635⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R u56 Z2652 56),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3854,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z922,(R u98 Z1841 98),(R u56 Z2664 56)⟩,⟨⟨(R Z298 u66 66),Z3945,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),Z2091,Z3003⟩,⟨⟨Z532,(R Z4031 u87 87),Z532,Z532⟩,(R u82 Z1329 82),Z2241,Z3424⟩,⟨⟨(R Z666 u79 79),Z4148,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1509,Z2367,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z973 18),(R u34 Z1912 34),(R u56 Z2756 56)⟩,⟨⟨Z382,(R Z3965 u79 79),Z382,Z382⟩,(R u32 Z1190 32),(R u34 Z2125 34),Z3112⟩,⟨⟨Z574,Z4054,Z574,Z574⟩,(R Z1391 u123 123),Z2266,Z3493⟩,⟨Z705,(R Z1548 u96 96),(R Z2404 u39 39),Z3733⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,(R u82 Z1012 82),Z1955,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z426 1),Z3985,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1247,Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z610,Z4097,Z610,Z610⟩,Z1418,(R Z2300 u61 61),Z3559⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1736 98),(R (R Z2486 u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3926,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,(R u103 Z2042 103),Z2965⟩,⟨⟨Z498,Z4011,Z498,Z498⟩,Z1286,(R (R Z2219 u111 111) u123 123),Z3331⟩,⟨⟨Z630,(R Z4128 u117 117),Z630,Z630⟩,(R (R Z1470 u31 31) u61 61),Z2341,Z3603⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R u98 (R u82 Z2586 82) 98),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,Z935,Z1872,(R (R Z2694 u115 115) u120 120)⟩,⟨⟨Z308,Z3952,Z308,Z308⟩,Z1132,Z2097,Z3016⟩,⟨⟨Z542,Z4036,Z542,Z542⟩,Z1343,Z2250,Z3451⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,(R u32 Z1514 32),Z2371,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z984 18),(R u34 Z1923 34),(R u56 Z2768 56)⟩,⟨⟨Z401,(R Z3972 u79 79),Z401,Z401⟩,(R u56 (R u32 Z1197 32) 56),(R u34 Z2137 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z590 u16 16),Z4058,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u32 Z1395 32),Z2270,Z3500⟩,⟨Z715,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z2456 u64 64),Z3749⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3912 u115 115),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1032,(R u119 (R u103 Z1994 103) 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,Z2175,(R Z3228 u125 125)⟩,⟨⟨Z614,Z4115,Z614,Z614⟩,Z1430,Z2311,Z3574⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2511,Z3789⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3932,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1087 18),Z2055,Z2971⟩,⟨⟨Z513,Z4015,Z513,Z513⟩,(R u18 Z1296 18),Z2223,Z3339⟩,⟨⟨Z634,Z4133,Z634,Z634⟩,Z1479,Z2345,Z3616⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2604,Z3830⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z940,(R u103 Z1882 103),Z2710⟩,⟨⟨(R u103 Z330 103),(R Z3956 u117 117),(R u103 Z330 103),(R u103 Z330 103)⟩,(R (R Z1153 u31 31) u55 55),Z2109,Z3086⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,(R (R Z1364 u31 31) u59 59),Z2255,Z3462⟩,⟨⟨(R Z697 u16 16),(R Z4157 u115 115),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1532,Z2380,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3897 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),(R u98 Z1937 98),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z405,(R (R Z3976 u79 79) u117 117),Z405,Z405⟩,(R (R (R Z1230 u87 87) u96 96) u120 120),(R u98 Z2152 98),Z3195⟩,⟨⟨Z596,Z4063,Z596,Z596⟩,(R u32 Z1401 32),Z2276,Z3524⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),(R (R Z2461 u16 16) u64 64),Z3759⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3917,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,(R (R u103 Z2006 103) u111 111),Z2947⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1265,(R Z2193 u59 59),Z3318⟩,⟨⟨Z618,(R Z4119 u117 117),Z618,Z618⟩,(R Z1442 u96 96),(R (R Z2326 u111 111) u125 125),Z3579⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1768 u39 39),(R (R Z2538 u97 97) u115 115),Z3803⟩⟩,⟨⟨⟨Z244,Z3937,Z244,Z244⟩,(R u82 Z1103 82),Z2067,Z2989⟩,⟨⟨Z519,(R Z4020 u87 87),Z519,Z519⟩,(R u18 Z1305 18),Z2229,Z3375⟩,⟨⟨Z650,Z4138,Z650,Z650⟩,(R (R Z1497 u95 95) u125 125),Z2357,Z3620⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2619 u55 55) u59 59),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z966 u87 87) u115 115),Z1905,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z377 u16 16),(R Z3961 u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1184 32),(R Z2116 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z561 u79 79),Z4047,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1381,Z2259,Z3467⟩,⟨⟨Z701,Z4165,Z701,Z701⟩,Z1536,(R u63 Z2392 63),Z3719⟩⟩,⟨⟨⟨Z172,Z3901,Z172,Z172⟩,(R u82 Z1008 82),(R u98 Z1944 98),(R u56 Z2878 56)⟩,⟨⟨(R u1 Z420 1),(R Z3981 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1236,(R u98 Z2160 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z600,Z4085,Z600,Z600⟩,(R u32 Z1407 32),Z2285,Z3540⟩,⟨Z735,(R u34 Z1715 34),(R (R Z2482 u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3921,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,(R u56 Z2031 56),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z472,(R Z4005 u115 115),Z472,Z472⟩,Z1277,Z2200,Z3324⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,Z1453,Z2331,Z3594⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,(R u34 (R u18 Z2560 18) 34),Z3813⟩⟩,⟨⟨⟨Z277,Z3941,Z277,Z277⟩,(R u82 Z1113 82),Z2083,Z2994⟩,⟨⟨Z528,(R Z4026 u87 87),Z528,Z528⟩,(R u82 Z1322 82),Z2235,Z3397⟩,⟨⟨Z654,(R Z4142 u115 115),Z654,Z654⟩,(R u32 Z1502 32),Z2362,Z3639⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R u56 Z2653 56),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,Z924,Z1850,(R u56 Z2665 56)⟩,⟨⟨Z300,Z3947,Z300,Z300⟩,(R u82 Z1121 82),Z2093,Z3004⟩,⟨⟨Z534,(R Z4032 u87 87),Z534,Z534⟩,(R u82 Z1331 82),Z2242,Z3427⟩,⟨⟨(R Z670 u79 79),Z4149,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1510,Z2368,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),(R u34 Z1916 34),(R u56 Z2757 56)⟩,⟨⟨Z389,(R Z3967 u79 79),Z389,Z389⟩,(R u56 (R u32 Z1191 32) 56),(R u34 Z2128 34),Z3113⟩,⟨⟨Z575,Z4055,Z575,Z575⟩,(R (R Z1392 u95 95) u123 123),Z2267,Z3495⟩,⟨Z706,(R Z1552 u96 96),Z2435,Z3735⟩⟩,⟨⟨⟨Z185,Z3909,Z185,Z185⟩,Z1021,(R u103 Z1985 103),Z2912⟩,⟨⟨Z429,Z3986,Z429,Z429⟩,Z1248,Z2171,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z611,Z4099,Z611,Z611⟩,Z1424,(R Z2302 u61 61),Z3560⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1737 98),(R Z2487 u128 128),Z3784⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3929,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1077 18),(R u103 Z2044 103),Z2966⟩,⟨⟨(R Z509 u66 66),Z4012,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1288,(R Z2220 u123 123),Z3333⟩,⟨⟨Z631,Z4130,Z631,Z631⟩,(R (R Z1471 u31 31) u61 61),Z2342,Z3613⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),(R u98 (R u82 Z2587 82) 98),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,Z936,(R Z1874 u39 39),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨Z314,Z3953,Z314,Z314⟩,Z1135,Z2102,Z3017⟩,⟨⟨Z546,Z4039,Z546,Z546⟩,Z1344,Z2252,Z3452⟩,⟨⟨(R Z693 u16 16),(R (R Z4153 u115 115) u117 117),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u32 Z1515 32),Z2374,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),(R u34 Z1924 34),Z2778⟩,⟨⟨Z402,(R Z3973 u79 79),Z402,Z402⟩,(R u32 Z1199 32),(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨⟨Z592,(R Z4059 u115 115),Z592,Z592⟩,Z1397,Z2271,Z3505⟩,⟨Z716,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2458 u16 16) u64 64),Z3753⟩⟩,⟨⟨⟨Z194,(R Z3913 u117 117),Z194,Z194⟩,Z1037,(R u119 (R u103 Z1996 103) 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1259,Z2179,(R Z3229 u128 128)⟩,⟨⟨Z615,Z4116,Z615,Z615⟩,Z1436,Z2320,Z3575⟩,⟨Z816,Z1746,Z2512,Z3792⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3933,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),(R Z2063 u120 120),Z2972⟩,⟨⟨Z516,Z4016,Z516,Z516⟩,(R u18 Z1297 18),Z2224,Z3341⟩,⟨⟨Z637,Z4134,Z637,Z637⟩,(R Z1494 u95 95),Z2351,Z3617⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),Z2610,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,Z941,Z1887,Z2719⟩,⟨⟨(R u103 Z333 103),Z3958,(R u103 Z333 103),(R u103 Z333 103)⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z3087⟩,⟨⟨Z558,Z4043,Z558,Z558⟩,(R (R Z1366 u31 31) u59 59),Z2256,Z3463⟩,⟨⟨Z698,(R Z4159 u117 117),Z698,Z698⟩,Z1533,Z2381,Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3898,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),(R u98 Z1938 98),(R u56 Z2871 56)⟩,⟨⟨Z406,(R Z3978 u79 79),Z406,Z406⟩,(R (R (R Z1232 u87 87) u96 96) u120 120),(R u98 Z2154 98),Z3197⟩,⟨⟨Z597,Z4064,Z597,Z597⟩,Z1403,Z2278,Z3536⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2472,Z3760⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3918,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1044,Z2011,Z2948⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1267,(R Z2195 u59 59),Z3319⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,(R Z1446 u96 96),(R (R Z2328 u111 111) u125 125),Z3582⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1769 u39 39),Z2541,Z3805⟩⟩,⟨⟨⟨Z247,Z3938,Z247,Z247⟩,(R u82 Z1107 82),Z2076,Z2990⟩,⟨⟨Z522,(R Z4023 u87 87),Z522,Z522⟩,(R u18 Z1306 18),Z2230,Z3380⟩,⟨⟨Z651,Z4139,Z651,Z651⟩,(R (R Z1499 u95 95) u125 125),Z2358,Z3632⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2620 u55 55) u59 59),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z378 u16 16),(R Z3962 u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u56 Z1186 56),Z2117,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z563 u79 79),Z4048,(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1388 u95 95),Z2261,Z3488⟩,⟨⟨Z702,Z4166,Z702,Z702⟩,Z1545,(R u63 Z2394 63),Z3722⟩⟩,⟨⟨⟨Z174,Z3902,Z174,Z174⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z3982 u87 87),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1239,(R u98 Z2161 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z601,Z4088,Z601,Z601⟩,(R u32 Z1411 32),Z2294,Z3542⟩,⟨Z737,(R u34 Z1719 34),(R Z2483 u111 111),Z3764⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3922 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1071 u87 87) u117 117),(R Z2033 u39 39),(R Z2962 u123 123)⟩,⟨⟨Z478,(R Z4006 u115 115),Z478,Z478⟩,Z1280,Z2205,Z3325⟩,⟨⟨Z624,Z4125,Z624,Z624⟩,Z1455,Z2332,Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1790 103),(R u34 (R u18 Z2561 18) 34),Z3816⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,(R u82 Z1114 82),Z2086,Z2995⟩,⟨⟨Z529,(R Z4027 u87 87),Z529,Z529⟩,(R u82 Z1323 82),Z2236,Z3399⟩,⟨⟨Z663,(R Z4143 u117 117),Z663,Z663⟩,(R u32 Z1503 32),Z2363,Z3641⟩,⟨(R u82 Z914 82),(R u98 Z1838 98),(R u56 Z2654 56),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1852,Z2671⟩,⟨⟨Z302,Z3950,Z302,Z302⟩,Z1126,Z2094,Z3007⟩,⟨⟨Z536,(R Z4033 u87 87),Z536,Z536⟩,(R u82 Z1332 82),Z2243,Z3432⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,(R u32 Z1512 32),Z2369,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R u34 Z1917 34),Z2762⟩,⟨⟨Z392,(R Z3970 u79 79),Z392,Z392⟩,(R u56 Z1192 56),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z585,Z4056,Z585,Z585⟩,(R (R Z1393 u95 95) u123 123),Z2268,Z3496⟩,⟨Z710,(R u32 Z1617 32),Z2440,Z3739⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3910,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1023,(R u119 (R u103 Z1987 103) 119),Z2921⟩,⟨⟨(R u65 Z437 65),Z3991,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1251,Z2172,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z612,Z4101,Z612,Z612⟩,Z1428,Z2307,Z3561⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1739 98),Z2488,Z3786⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3930,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),(R u103 Z2046 103),Z2968⟩,⟨⟨(R Z510 u66 66),Z4013,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨⟨Z632,Z4131,Z632,Z632⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3614⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2597,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,(R Z1875 u39 39),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨Z317,Z3954,Z317,Z317⟩,Z1141,Z2103,Z3071⟩,⟨⟨Z547,Z4040,Z547,Z547⟩,Z1349,Z2253,Z3458⟩,⟨⟨(R Z694 u16 16),(R Z4155 u115 115),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u32 Z1516 32),Z2375,Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z986 18),(R u98 Z1932 98),Z2799⟩,⟨⟨Z403,(R Z3974 u79 79),Z403,Z403⟩,(R u56 (R u32 Z1200 32) 56),(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z593,(R Z4060 u117 117),Z593,Z593⟩,(R u32 Z1399 32),Z2273,Z3517⟩,⟨Z718,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3915,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1038,(R u119 (R u103 Z2000 103) 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1260,Z2181,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z616,Z4117,Z616,Z616⟩,Z1440,(R (R Z2323 u111 111) u125 125),Z3577⟩,⟨Z818,Z1754,Z2513,Z3800⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3934 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1094 18),Z2064,Z2977⟩,⟨⟨Z517,(R Z4017 u87 87),Z517,Z517⟩,(R u18 Z1299 18),Z2226,Z3352⟩,⟨⟨Z638,(R Z4135 u115 115),Z638,Z638⟩,(R (R Z1495 u95 95) u125 125),Z2354,Z3618⟩,⟨(R u82 Z902 82),(R u34 Z1814 34),(R (R Z2615 u55 55) u59 59),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,Z951,(R u103 Z1893 103),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3959,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3091⟩,⟨⟨(R Z559 u79 79),(R Z4044 u115 115),(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3464⟩,⟨⟨Z699,(R Z4160 u117 117),Z699,Z699⟩,Z1534,(R u63 Z2385 63),Z3706⟩⟩,⟨⟨⟨Z139,Z3899,Z139,Z139⟩,(R u82 Z1000 82),(R u98 Z1942 98),(R u56 Z2872 56)⟩,⟨⟨(R u1 Z411 1),(R Z3979 u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1233 u87 87) u96 96) u120 120),(R u98 Z2157 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z598,Z4081,Z598,Z598⟩,Z1404,Z2281,Z3538⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z2476,Z3761⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3919 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1046,(R u56 Z2025 56),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4003,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1273,(R Z2196 u59 59),Z3321⟩,⟨⟨Z620,Z4122,Z620,Z620⟩,Z1447,Z2329,Z3589⟩,⟨(R (R Z827 u79 79) u96 96),(R u103 Z1777 103),(R u34 (R u18 Z2551 18) 34),Z3806⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3939,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1108 82),Z2077,Z2991⟩,⟨⟨Z524,(R Z4024 u87 87),Z524,Z524⟩,(R u82 Z1316 82),Z2231,Z3385⟩,⟨⟨Z652,Z4140,Z652,Z652⟩,Z1500,Z2359,Z3633⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),Z2647,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u34 Z1910 34),Z2753⟩,⟨⟨(R Z379 u16 16),(R (R Z3963 u79 79) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1187 32),(R u34 Z2119 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z564 u79 79),Z4049,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1389 u95 95) u123 123),Z2262,Z3489⟩,⟨⟨Z703,Z4167,Z703,Z703⟩,Z1546,(R u63 Z2398 63),Z3724⟩⟩,⟨⟨⟨Z175,Z3904,Z175,Z175⟩,(R u82 Z1010 82),(R u98 Z1949 98),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z423 1),Z3983,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R u98 Z2163 98),Z3220⟩,⟨⟨Z603,(R Z4091 u115 115),Z603,Z603⟩,(R u32 Z1412 32),(R Z2297 u61 61),Z3543⟩,⟨Z739,(R u34 (R Z1729 u2 2) 34),(R (R Z2484 u111 111) u128 128),Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3923,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1072 u87 87) u117 117),(R u103 Z2039 103),(R Z2963 u125 125)⟩,⟨⟨Z486,(R Z4007 u117 117),Z486,Z486⟩,Z1282,Z2211,Z3327⟩,⟨⟨Z626,Z4126,Z626,Z626⟩,Z1464,Z2333,Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1796 u97 97) u115 115),(R u98 (R u82 Z2577 82) 98),Z3817⟩⟩,⟨⟨⟨Z288,(R Z3943 u87 87),Z288,Z288⟩,(R u82 Z1115 82),Z2088,Z2997⟩,⟨⟨Z530,(R (R Z4028 u87 87) u115 115),Z530,Z530⟩,(R u82 Z1325 82),Z2239,Z3408⟩,⟨⟨Z664,(R Z4144 u117 117),Z664,Z664⟩,(R u32 Z1504 32),Z2364,Z3642⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),Z2655,Z3848⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
