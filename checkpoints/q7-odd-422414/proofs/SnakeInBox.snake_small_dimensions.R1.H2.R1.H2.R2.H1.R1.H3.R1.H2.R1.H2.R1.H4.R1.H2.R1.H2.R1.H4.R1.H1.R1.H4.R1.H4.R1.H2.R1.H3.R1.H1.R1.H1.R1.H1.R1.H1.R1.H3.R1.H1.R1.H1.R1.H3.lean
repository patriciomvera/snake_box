import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619602099) (lf 1630362445917470762) (lf 15369207836)) (node (lf 87420906365063) (lf 1026937276964864194) (lf 139104597410012) (lf 12214681654)) (node (lf 50029859676187) (lf 63228026183699) (lf 3473719) (lf 50029859676187)) (node (lf 1335331) (lf 121510733455517) (lf 3424633) (lf 1335331))) (node (node (lf 4764852231) (lf 1482901) (lf 202318730297424) (lf 15369224222)) (node (lf 3422773267) (lf 13490512009) (lf 3227907) (lf 15033983072)) (node (lf 120407060603019) (lf 7852433429) (lf 3342661) (lf 120407060603019)) (node (lf 125356406571170) (lf 6510338079) (lf 83572547584016) (lf 125356406571170))) (node (node (lf 109960827576454) (lf 136351657132184) (lf 66528306159669) (lf 15033720928)) (node (lf 117108525703317) (lf 7315628109) (lf 3490067) (lf 138553095848026)) (node (lf 85837127537679366701088780) (lf 66526963769369) (lf 3490145) (lf 85837127537679366701088780)) (node (lf 32438747488267) (lf 1843408) (lf 133050571571216) (lf 32438747488267))) (node (node (lf 13624369291) (lf 68723570860061) (lf 9150688575524852891828) (lf 15033172014)) (node (lf 10671546515) (lf 1630351) (lf 3326245) (lf 868454)) (node (lf 10551960965571011592206) (lf 120410617757850) (lf 3285391) (lf 10551960965571011592206)) (node (lf 166029410254862) (lf 1612345848116297798) (lf 10201382936) (lf 166029410254862)))) (node (node (node (lf 1597575) (lf 133603213631667) (lf 8389501035) (lf 136349911810076)) (node (lf 10671480967) (lf 1630343) (lf 139104597410012) (lf 13087752250)) (node (lf 32437673615379) (lf 14295916691) (lf 3391803) (lf 32437673615379)) (node (lf 811043) (lf 139103322218709) (lf 3219847) (lf 811043))) (node (node (lf 10134560903) (lf 170427993702438) (lf 1666395641519816754) (lf 136350046027806)) (node (lf 12013707411) (lf 1663051) (lf 3350935) (lf 1597542)) (node (lf 102815008776331) (lf 16443482325) (lf 3162443) (lf 102815008776331)) (node (lf 30239724199943) (lf 53332555800657) (lf 10939924496) (lf 30239724199943))) (node (node (lf 5033271307) (lf 1414163272303001626) (lf 68727597867061) (lf 1335398)) (node (lf 30238247673875) (lf 13758980237) (lf 3490073) (lf 15033253984)) (node (lf 120956816408724) (lf 51133398278219) (lf 3309923) (lf 120956816408724)) (node (lf 102815948431499) (lf 106994141352965631956762658) (lf 86871619387416) (lf 102815948431499))) (node (node (lf 112709673787531) (lf 614467) (lf 66528306077785) (lf 868398)) (node (lf 12282224791) (lf 6510223433) (lf 3359023) (lf 16241279082)) (node (lf 10671538318) (lf 68725987057755) (lf 3457393) (lf 10671538318)) (node (lf 1409168) (lf 1908841) (lf 138548666662936) (lf 1409168)))) (node (node (node (lf 1335443) (lf 8929043885775664726162) (lf 8389500973) (lf 10603577374)) (node (lf 10035389081661512728584) (lf 7047028807) (lf 1056893) (lf 15369453626)) (node (lf 50031738707987) (lf 133605361344659) (lf 3309885) (lf 50031738707987)) (node (lf 1859747) (lf 139103322218653) (lf 3473789) (lf 1859747))) (node (node (lf 11208417415) (lf 12282388631) (lf 134156727894226) (lf 12214255651)) (node (lf 12013756563) (lf 14698520779) (lf 3547567) (lf 16644595832)) (node (lf 120409073868939) (lf 1720470) (lf 3211609) (lf 120409073868939)) (node (lf 88859811120682653817520134) (lf 106390194929471084095537232) (lf 9664225296) (lf 88859811120682653817520134))) (node (node (lf 5033385995) (lf 12550815914) (lf 139104933028083) (lf 16643981347)) (node (lf 87421443301523) (lf 14832738445) (lf 3408159) (lf 835685)) (node (lf 18144022454295) (lf 12765570287955624935450) (lf 3424615) (lf 18144022454295)) (node (lf 7315234859) (lf 860261) (lf 100065759117336) (lf 7315234859))) (node (node (lf 25839664226311) (lf 1663171) (lf 1693423836756508760) (lf 102266795671606)) (node (lf 48929945346057) (lf 15101206729) (lf 3506479) (lf 138554706460786)) (node (lf 53328528793629) (lf 68725987057741) (lf 3391859) (lf 53328528793629)) (node (lf 63225878454323) (lf 66527500755017) (lf 10469359644) (lf 63225878454323)))) (node (node (node (lf 1006706695) (lf 7852171315) (lf 7315726417) (lf 13087522846)) (node (lf 1812111379) (lf 5973286921) (lf 1056865) (lf 136351925076026)) (node (lf 102815008792731) (lf 7852433491) (lf 3195205) (lf 102815008792731)) (node (lf 1482915) (lf 8265136760400524181660) (lf 3441023) (lf 1482915))) (node (node (lf 9740205152083657170950) (lf 2039991) (lf 133605831098546) (lf 1597475)) (node (lf 46731190509587) (lf 1679437) (lf 3326223) (lf 14630568026)) (node (lf 8043618172539944263818) (lf 53332287332377) (lf 3244381) (lf 8043618172539944263818)) (node (lf 7046766601) (lf 106390194929469984315408416) (lf 9664503824) (lf 7046766601))) (node (node (lf 13624254603) (lf 33539064504349) (lf 139104664576181) (lf 12482723886)) (node (lf 10671562903) (lf 1712271) (lf 3522847) (lf 16242221170)) (node (lf 10551681742394114621454) (lf 120960977617098) (lf 3391851) (lf 10551681742394114621454)) (node (lf 1417357) (lf 1941733) (lf 119856968712216) (lf 1417357))) (node (node (lf 9961376916589078724614) (lf 1679561) (lf 14020102025498824900700) (lf 123157516910646)) (node (lf 10268893321) (lf 123709085524113) (lf 3309875) (lf 10268893321)) (node (lf 18143888220177) (lf 123709890977997) (lf 3539315) (lf 18143888220177)) (node (lf 63225878437907) (lf 15638233288) (lf 13087506460) (lf 63225878437907))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 1630362445917274154) (lf 10469818396)) (node (lf 9731956871) (lf 1630279) (lf 16980541676) (lf 133053121708086)) (node (lf 32437539397651) (lf 12470404363979179180050) (lf 3506487) (lf 32437539397651)) (node (lf 319523) (lf 139103053766861) (lf 3449251) (lf 319523))) (node (node (lf 2617434119) (lf 2007221) (lf 1990771) (lf 10604036126)) (node (lf 5570453523) (lf 15638077641) (lf 3260675) (lf 1597541)) (node (lf 120409073885339) (lf 14832804051) (lf 3162439) (lf 120409073885339)) (node (lf 1368103) (lf 6376087583) (lf 85771570872336) (lf 1368103))) (node (node (lf 109961364447366) (lf 1531963) (lf 68727329415253) (lf 1335397)) (node (lf 954862087250813074) (lf 14027432139) (lf 3178773) (lf 15033213024)) (node (lf 121506572230805) (lf 66526426767385) (lf 3514795) (lf 121506572230805)) (node (lf 58827831894059) (lf 1859683) (lf 136349106503696) (lf 58827831894059))) (node (node (lf 13624500363) (lf 68723570810909) (lf 9298262528114529304756) (lf 827438)) (node (lf 12282159251) (lf 114362766901390) (lf 3211559) (lf 16241279078)) (node (lf 87421577519247) (lf 1810525) (lf 3375473) (lf 87421577519247)) (node (lf 166029410222094) (lf 1612345848116297766) (lf 10201415704) (lf 166029410222094)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 7315742797) (lf 138548935098396)) (node (lf 1187857) (lf 1646665) (lf 1056863) (lf 119859250413626)) (node (lf 32437673615371) (lf 16309248211) (lf 3473723) (lf 32437673615371)) (node (lf 1368227) (lf 123709890928797) (lf 3375485) (lf 1368227))) (node (node (lf 10134610055) (lf 170427993702422) (lf 1666395641519685682) (lf 138549069316126)) (node (lf 10403111059) (lf 58829979607051) (lf 3449251) (lf 1597546)) (node (lf 120407194820747) (lf 14832803989) (lf 3195211) (lf 120407194820747)) (node (lf 56628540203047) (lf 53332555800609) (lf 9664053264) (lf 56628540203047))) (node (node (lf 1812062219) (lf 1414163272302936090) (lf 112434528969722038816768052) (lf 868387)) (node (lf 30238650343447) (lf 14832771277) (lf 3522841) (lf 133055940280416)) (node (lf 120956816408716) (lf 50033349713947) (lf 3342691) (lf 120956816408716)) (node (lf 102266125508770) (lf 106994141370980030466244642) (lf 10200834072) (lf 102266125508770))) (node (node (lf 95118293082253) (lf 680003) (lf 13872528070710125199448) (lf 16241279022)) (node (lf 12282159239) (lf 6510223377) (lf 3408175) (lf 16643981418)) (node (lf 87421510402190) (lf 53332555816989) (lf 3482023) (lf 87421510402190)) (node (lf 1466419) (lf 8121032807) (lf 86871887822876) (lf 1466419)))) (node (node (node (lf 1597587) (lf 8929061900174174208146) (lf 139104127393965) (lf 100066161770526)) (node (lf 114908697059465) (lf 5973352521) (lf 8658067553) (lf 12483084346)) (node (lf 50031738707979) (lf 8929206032956583854226) (lf 3350935) (lf 50031738707979)) (node (lf 368681) (lf 139103053717661) (lf 3359103) (lf 368681))) (node (node (lf 13355901063) (lf 100617260679318) (lf 134156727894194) (lf 12215148598)) (node (lf 14161240211) (lf 13758980235) (lf 3383707) (lf 16913031292)) (node (lf 6862900449933387776138) (lf 1622166) (lf 3359067) (lf 6862900449933387776138)) (node (lf 12215181474) (lf 106390194929471084095537184) (lf 13087408144) (lf 12215181474))) (node (node (lf 5033517067) (lf 12550815898) (lf 136905641320661) (lf 16644333688)) (node (lf 10268893331) (lf 8707854109071898132620) (lf 3440927) (lf 1876070)) (node (lf 18144022454287) (lf 121510733439179) (lf 3457383) (lf 18144022454287)) (node (lf 7315365933) (lf 958565) (lf 102264782405656) (lf 7315365933))) (node (node (lf 25840603766799) (lf 1728707) (lf 16712106216) (lf 12214362166)) (node (lf 10330573015638421454868) (lf 14027399313) (lf 3522863) (lf 138555109113976)) (node (lf 18144022437905) (lf 68725987057693) (lf 3424627) (lf 18144022437905)) (node (lf 32439284424723) (lf 8121032777) (lf 100066027552796) (lf 32439284424723)))) (node (node (node (lf 2617319431) (lf 7852236853) (lf 1657395038865129552) (lf 119857371365406)) (node (lf 3422724115) (lf 7047028745) (lf 3162371) (lf 138550948364346)) (node (lf 120407194837147) (lf 7852466261) (lf 3227973) (lf 120407194837147)) (node (lf 1482925) (lf 9298154428528259072156) (lf 3473791) (lf 1482925))) (node (node (lf 84122371432583) (lf 1482905) (lf 2007157) (lf 1597603)) (node (lf 46732801187861) (lf 5436448843) (lf 3457297) (lf 14630600794)) (node (lf 8043618171440365453450) (lf 66526426865689) (lf 3318163) (lf 8043618171440365453450)) (node (lf 1400875) (lf 15101296848) (lf 15369109520) (lf 1400875))) (node (node (lf 10403045515) (lf 68723570860085) (lf 139104933028053) (lf 548910)) (node (lf 10268893319) (lf 1663175) (lf 3178789) (lf 16643981413)) (node (lf 10551960966121102983190) (lf 990912328639266970) (lf 3441003) (lf 10551960966121102983190)) (node (lf 1941677) (lf 2007269) (lf 123155503644696) (lf 1941677))) (node (node (lf 9961448974183116652550) (lf 1745097) (lf 14020102025498824900668) (lf 12214640694)) (node (lf 84122707067016) (lf 1008921229187940496) (lf 3359031) (lf 84122707067016)) (node (lf 53328528777241) (lf 139103322218715) (lf 3309941) (lf 53328528777241)) (node (lf 92484965266054652776169490) (lf 59930565173323) (lf 119857237147676) (lf 92484965266054652776169490))))) (node (node (node (node (lf 1204359) (lf 102816485367955) (lf 1630361895557480490) (lf 10469851164)) (node (lf 10671497359) (lf 1468213065706651654) (lf 16980541660) (lf 136351656640566)) (node (lf 32437539397643) (lf 14698586323) (lf 3522871) (lf 32437539397643)) (node (lf 352291) (lf 121510733389981) (lf 3506553) (lf 352291))) (node (node (lf 4765048839) (lf 1499191) (lf 64329148424243) (lf 10604068894)) (node (lf 82814444134824463330082835) (lf 14027399305) (lf 3293443) (lf 1876163)) (node (lf 102815008776339) (lf 16443416787) (lf 3211591) (lf 102815008776339)) (node (lf 30239724216359) (lf 1843297) (lf 86871082516496) (lf 30239724216359))) (node (node (lf 1138699) (lf 32439015923739) (lf 68727329415221) (lf 1876131)) (node (lf 954862087519248530) (lf 14832738507) (lf 3277077) (lf 15369764960)) (node (lf 86321998758028) (lf 12691900403601361141784) (lf 3539297) (lf 86321998758028)) (node (lf 58827026554891) (lf 63229100089443) (lf 138548129792016) (lf 58827026554891))) (node (node (lf 7453250302387237781643) (lf 11658900734476825231388) (lf 9298276040562678857908) (lf 1876014)) (node (lf 100615985488007) (lf 1712209) (lf 3326247) (lf 16643981414)) (node (lf 10671571094) (lf 53332555817045) (lf 3408241) (lf 10671571094)) (node (lf 1360112928808026126) (lf 1612345848116068390) (lf 133051108442136) (lf 1360112928808026126)))) (node (node (node (lf 1335435) (lf 6863008549520194945170) (lf 7315742765) (lf 10603487262)) (node (lf 44532435656719) (lf 5436416071) (lf 25636634718) (lf 123157785346106)) (node (lf 50029859659787) (lf 14698569875) (lf 3522875) (lf 50029859659787)) (node (lf 1400995) (lf 139103322218701) (lf 3391869) (lf 1400995))) (node (node (lf 11208351879) (lf 170427993604118) (lf 1666395090623021106) (lf 376867)) (node (lf 12013723795) (lf 12175256454401242972170) (lf 3482023) (lf 16241942642)) (node (lf 120409073901723) (lf 14161600663) (lf 3244363) (lf 120409073901723)) (node (lf 56628003266567) (lf 53332555735073) (lf 100065222246416) (lf 56628003266567))) (node (node (lf 2885804043) (lf 1414162721943142426) (lf 112434676543674628493180980) (lf 1335402)) (node (lf 30238650327059) (lf 15906513101) (lf 3391773) (lf 136354475212896)) (node (lf 120956816359564) (lf 12765570287955625001034) (lf 3359079) (lf 120956816359564)) (node (lf 94569476931722) (lf 125359560868002) (lf 10939990040) (lf 94569476931722))) (node (node (lf 918828892453707914) (lf 811075) (lf 1693423836756607080) (lf 16643981358)) (node (lf 6715326495144419672198) (lf 15101206733) (lf 3440943) (lf 16912449642)) (node (lf 18144022470681) (lf 68725718605853) (lf 3539313) (lf 18144022470681)) (node (lf 32439284441139) (lf 7047274569) (lf 10469269532) (lf 32439284441139)))) (node (node (node (lf 873787397950750854) (lf 1482805) (lf 130307430383788) (lf 102265185058846)) (node (lf 14026940557) (lf 7047094345) (lf 1056889) (lf 12483117114)) (node (lf 87421711769747) (lf 1744981) (lf 3547567) (lf 87421711769747)) (node (lf 10773348927599370633250) (lf 139103053652125) (lf 3383707) (lf 10773348927599370633250))) (node (node (lf 7305658333200028598407) (lf 1499317) (lf 134156727763122) (lf 12482723875)) (node (lf 14161436819) (lf 14698504331) (lf 3178761) (lf 123159932829786)) (node (lf 8043492070650799079562) (lf 14094483606) (lf 3391835) (lf 8043492070650799079562)) (node (lf 11208507526) (lf 106390194929471084095471648) (lf 119856431841296) (lf 11208507526))) (node (node (lf 9597722763) (lf 12550750362) (lf 136905641320629) (lf 16912769148)) (node (lf 87421443301511) (lf 1712331) (lf 3473695) (lf 868453)) (node (lf 18144022421519) (lf 121510733439131) (lf 3539303) (lf 18144022421519)) (node (lf 1417387) (lf 1876195) (lf 10201096216) (lf 1417387))) (node (node (lf 25840603750411) (lf 1859779) (lf 2072701) (lf 13087719478)) (node (lf 10330573015638421454856) (lf 15101206673) (lf 3162419) (lf 10330573015638421454856)) (node (lf 53328528793625) (lf 105181121517887267174711324) (lf 3473779) (lf 53328528793625)) (node (lf 63225878470707) (lf 8121032745) (lf 102265050841116) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 1482931) (lf 202318730330216) (lf 123155906297886)) (node (lf 3422740499) (lf 14027399367) (lf 3187075) (lf 14631329882)) (node (lf 120407060603027) (lf 7852499029) (lf 3260741) (lf 120407060603027)) (node (lf 1876141) (lf 9298167940976408625308) (lf 3506559) (lf 1876141))) (node (node (lf 110510650499207) (lf 2039989) (lf 68727597867123) (lf 14631067738)) (node (lf 10182981059645553156114) (lf 7315497035) (lf 3490065) (lf 133055537627226)) (node (lf 8043618172539877081226) (lf 66526963769417) (lf 3375457) (lf 8043618172539877081226)) (node (lf 32438747504683) (lf 1843420) (lf 9664512016) (lf 32438747504683))) (node (node (lf 11476787339) (lf 33539064438813) (lf 139104933028021) (lf 1597486)) (node (lf 12282175639) (lf 13624729743) (lf 3227941) (lf 16644874360)) (node (lf 10551960966121102983182) (lf 120960977617050) (lf 3457387) (lf 10551960966121102983182)) (node (lf 25841409253391) (lf 57731273482279) (lf 10201374744) (lf 25841409253391))) (node (node (lf 87420906365067) (lf 1745101) (lf 14020102025498824769596) (lf 15369420854)) (node (lf 1269787) (lf 1728595) (lf 3408183) (lf 1269787)) (node (lf 53328528777233) (lf 123709890977949) (lf 3252619) (lf 53328528777233)) (node (lf 92487031301390908245950482) (lf 59930565173291) (lf 123155772080156) (lf 92487031301390908245950482))))) (node (node (node (node (lf 1335431) (lf 133603213615283) (lf 1941613) (lf 133051376877596)) (node (lf 10671480971) (lf 1646791) (lf 16980476124) (lf 138550679928886)) (node (lf 50031738724379) (lf 16309199059) (lf 3359035) (lf 50031738724379)) (node (lf 417827) (lf 139103053766813) (lf 3187075) (lf 417827))) (node (node (lf 9597689991) (lf 30239992635415) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 10403094675) (lf 1044949476249747592) (lf 3326211) (lf 835651)) (node (lf 120407194820755) (lf 14295916693) (lf 3342663) (lf 120407194820755)) (node (lf 56628003282983) (lf 53332690018385) (lf 9663963152) (lf 56628003282983))) (node (node (lf 1812045835) (lf 1414163272303001642) (lf 68727597867093) (lf 835619)) (node (lf 1237015) (lf 15906480331) (lf 3375385) (lf 15033221216)) (node (lf 990878240020267148) (lf 1794139) (lf 3162467) (lf 990878240020267148)) (node (lf 90068884478223274941366282) (lf 106993846205060452603936802) (lf 85772107743256) (lf 90068884478223274941366282))) (node (node (lf 86321394720907) (lf 581699) (lf 2039929) (lf 835630)) (node (lf 10671546503) (lf 6510223437) (lf 3309867) (lf 16912449638)) (node (lf 10671571086) (lf 53332555817037) (lf 3441009) (lf 10671571086)) (node (lf 1417361) (lf 1612345298024710182) (lf 136349643374616) (lf 1417361)))) (node (node (node (lf 1597579) (lf 8929061901273753084066) (lf 8389501005) (lf 10940039198)) (node (lf 10035389081661512728588) (lf 5973286983) (lf 8658067577) (lf 12483076154)) (node (lf 50031738740763) (lf 16309182611) (lf 3244349) (lf 50031738740763)) (node (lf 1466531) (lf 123709890863261) (lf 3416479) (lf 1466531))) (node (node (lf 13355835527) (lf 1396146124410372118) (lf 134706483585203) (lf 1335342)) (node (lf 14161207443) (lf 12175328511995280900106) (lf 3514795) (lf 16643981379)) (node (lf 120409073868947) (lf 1720518) (lf 3342675) (lf 120409073868947)) (node (lf 56628540137479) (lf 53332287299617) (lf 102264245534736) (lf 56628540137479))) (node (node (lf 5033287691) (lf 102816283967642) (lf 112434676557187076642734132) (lf 16241680498)) (node (lf 30238650327047) (lf 15906611405) (lf 3359007) (lf 138553498501216)) (node (lf 1302559) (lf 12765570287955625000986) (lf 3408231) (lf 1302559)) (node (lf 1417261) (lf 827491) (lf 10200924184) (lf 1417261))) (node (node (lf 1171471) (lf 1630403) (lf 1693423836756607064) (lf 16912449582)) (node (lf 1253401) (lf 14027432081) (lf 3457327) (lf 136355683172466)) (node (lf 18144022470673) (lf 68725987057749) (lf 3359091) (lf 18144022470673)) (node (lf 63225610018867) (lf 7047274537) (lf 10940022812) (lf 63225610018867)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 8657936489) (lf 10603749406)) (node (lf 936828446616682632) (lf 5436416009) (lf 8658034785) (lf 133053390143546)) (node (lf 87421711769739) (lf 5973385299) (lf 3178821) (lf 87421711769739)) (node (lf 1417379) (lf 9298167940976811344076) (lf 3408255) (lf 1417379))) (node (node (lf 1122313) (lf 1499289) (lf 1099011914909499570) (lf 12483584058)) (node (lf 1220629) (lf 981896882577490058) (lf 3211535) (lf 15369715802)) (node (lf 8043618172539944263826) (lf 66526963769429) (lf 3490139) (lf 8043618172539944263826)) (node (lf 2751782921) (lf 106390194929471083827036192) (lf 123154966773776) (lf 2751782921))) (node (node (lf 10403029131) (lf 102816283967642) (lf 139104664576213) (lf 12214255662)) (node (lf 100615985504407) (lf 1712327) (lf 3490079) (lf 1876074)) (node (lf 17044242358287) (lf 120410684874907) (lf 3359083) (lf 17044242358287)) (node (lf 15906218155) (lf 1908965) (lf 13087473688) (lf 15906218155))) (node (node (lf 25840603750407) (lf 11953940565911115726914) (lf 68727329235005) (lf 119858981978166)) (node (lf 10268893333) (lf 123709085556881) (lf 3277107) (lf 10268893333)) (node (lf 53328528793617) (lf 123709890978005) (lf 3506547) (lf 53328528793617)) (node (lf 63225610002451) (lf 16644907236) (lf 10469531676) (lf 63225610002451)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 202318730330192) (lf 10604027934)) (node (lf 5570224147) (lf 15638012103) (lf 3195139) (lf 15033172035)) (node (lf 102814874558603) (lf 6241820693) (lf 3293509) (lf 102814874558603)) (node (lf 1876149) (lf 6510338139) (lf 3539327) (lf 1876149))) (node (node (lf 110511187435657) (lf 2039961) (lf 66528306159701) (lf 15033172003)) (node (lf 86321931657363) (lf 6241787981) (lf 3522833) (lf 136354072559706)) (node (lf 1286173) (lf 53332287234073) (lf 3440993) (lf 1286173)) (node (lf 58827026571307) (lf 15101296848) (lf 9664544784) (lf 58827026571307))) (node (node (lf 11476885643) (lf 68723570860077) (lf 9298276040563618513076) (lf 14630469678)) (node (lf 100615985488019) (lf 1663119) (lf 3309861) (lf 16913309820)) (node (lf 10551960966121102950414) (lf 120960977551514) (lf 3539307) (lf 10551960966121102950414)) (node (lf 166029410254886) (lf 57731273252903) (lf 15369175064) (lf 166029410254886))) (node (node (lf 9731956875) (lf 1876181) (lf 14020102025498287898684) (lf 12214648886)) (node (lf 32437673631771) (lf 63228026200147) (lf 3424567) (lf 32437673631771)) (node (lf 53328528744465) (lf 139103053766869) (lf 3375481) (lf 53328528744465)) (node (lf 92487031319405306755432466) (lf 1630362445917470794) (lf 10469810204) (lf 92487031319405306755432466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x78237ac30b065d 0x16542a646f780e6 0x133e2ca84ce8df3 0x154437dc58309d9) (w 0x1b1c1f586cc8dfb 0x1c061a085e08dff 0x1c04363470387d6 0x160c2c047018dca)) (q (w 0x13a62ca84e88e0b 0xedc2c085830a7d 0x16061f5846a8a7f 0x1c1e35c810f0d25) (w 0x1232384c4cf0a79 0x164a385c4b30b26 0x123429e85938b2a 0x15fa387c3b70e1b))) (q (q (w 0xfac2c083e10df2 0x141e2ca85068e23 0x1692389c2eb0b79 0x14ec26f471585d6) (w 0x1c5e13b81950a3e 0xf9c38cc4ad0aa5 0x164e2c9857e8e37 0x16542b1471d891a)) (q (w 0xbbc17982808e3f 0x1c8e05884388e43 0x12f226cc4b109b1 0x6ac0ef44bd8a86) (w 0x1c9e27485628e4b 0x12bc2cec59d0919 0x15ac26a472989ae 0x43c0ae44d589de)))) (q (q (q (w 0xe7c1d0861a8e57 0x1ad41d1861c8e5b 0x70c0f0472d8e5a 0x1cc630886150e5f) (w 0x1cce0c7820b0029 0x119227ac58709e9 0x96c23d47358446 0x107239bc48f0892)) (q (w 0xa74199473987ea 0x153638f854c8e77 0x57a38fc4d502b9 0x83239ec1750196) (w 0x75c241473f843a 0x1d0e1bd83bc8e83 0x6823a2c4510869 0x3640b247478476))) (q (q (w 0x1d2e06c81688e93 0x3ea3a6c7490c21 0x12cc2c5474f81b2 0x15062a185408ea3) (w 0x14ca3a9c4ab09fd 0x1422299c53d0b2a 0x18f400a47558b1e 0x1acc00a463d8d3a)) (q (w 0x1a8400a469d8caa 0x18dc00a47578c82 0x45408b87598d12 0x1d7625485208eb7) (w 0xa023afc4e104ee 0xe341c4876185e2 0x1d823b1c3bd0782 0x1664246476186f2))))) (q (q (q (q (w 0xa023b2c4ab0b33 0x121a1c6c38d0712 0xac41af476783b6 0x21c31e47698706) (w 0x1db625684ee8ed7 0x4da3b7c0870ead 0xa0209bc1390016 0x4c099413985da)) (q (w 0x191400a4771801e 0x9c413983588ee7 0xf641ed84808eeb 0x134e3a984d28eef) (w 0x1de633a86330029 0x13bc3bdc56b0b35 0x1df60f184ef891a 0xa02279c4b109e5))) (q (q (w 0x163c2c6477f8706 0x1e0e25784d68f03 0x4a43c2c08702cd 0x19d431980150f0f) (w 0x78c25784f08f13 0x145c13b44af89ae 0x6340c7825089af 0xf641ed84828f17)) (q (w 0x1d1e3c587470f1b 0x195636f86550341 0x12a60ca84a909c1 0x592270c2b506bd) (w 0xc34198478b81a2 0x62c0c782328f1f 0x4a4092863c8f23 0x9cc19a4793825a)))) (q (q (q (w 0x49400a479584de 0x1d5427e47978252 0x1e6e22884328f33 0x14d23cec12702c9) (w 0x123c31545358b1e 0x1e8622884728f3f 0x1e8e24a84990d99 0x13fa0acc4af02b1)) (q (w 0xad41ac44af8df6 0x18a41d186be8df7 0x1e9e1f583e48f4b 0x523d4c54d0841) (w 0x523d5c62f0cba 0x3123c8c7950f22 0x29e053832b0286 0x50e36383a10c45))) (q (q (w 0x189c3d6c3c50c49 0x1ec61e286c88f5f 0x1ebe3d783a10d96 0x1ece31083a10d89) (w 0x190632083a10c1d 0x1ed62fe81010d69 0x1ede1ea83db0861 0x13560f184d502bd)) (q (w 0x57a0dac18b0369 0x80412847b98e52 0x1ef625685688f77 0x17f4367836d0d69) (w 0x9ec13e82fa8f7f 0x155e2ca85568f83 0x1f0e13081c30495 0x10723e2c19b0481)))))) (q (q (q (q (q (w 0x160c2b947278e4e 0x16562ca856e8f8f 0x5201ac2890069 0x6ac35c47c98112) (w 0x16542b147cb8cee 0xa9c18282808f9b 0x15c42c784fc8f9f 0x11f43a8856e89fb)) (q (w 0x39c07080148adf 0x1f4610e82528ea3 0x70c0f284af0451 0x161c24d44af83ea) (w 0x65400084db0fa7 0x7160df81c50fab 0x16ba3ebc43f08dd 0x11ba3ecc615010a))) (q (q (w 0x10f431447db8682 0x15c62c785708fbb 0x23eec7dd0c55 0x10aa24dc49d0936) (w 0x1e64117449d887a 0x1f7e2c784ea8f33 0xc8c1ce45098a12 0x6ce0c581b2873b)) (q (w 0x1f8634c81c30cd9 0x9323f1c1ab0459 0x6ac0f247e583ea 0x12c6258850c8fcf) (w 0x162a286c1ab07cd 0x2240b445078a0e 0x1fae1b984788fd3 0x1d5a3f6c2570d19)))) (q (q (q (w 0xbac21047ef81ce 0x11c23f9c48b0fe3 0x10ec24047f587d6 0x1fde21d84848903) (w 0x1fe633c83a10c25 0xd643bfc37f0efd 0x198439381e08ff7 0xe8430c47278916)) (q (w 0x190632080150eae 0x120621384070901 0x1ff633083a10c21 0x1dfa3ffc3630fed) (w 0xe843124801850e 0x15ac2ae48038d92 0x1562285c50b0abb 0x142c20048058b1e))) (q (q (w 0x101c243450b8496 0x15cc2c1855a900f 0x91a2b9c427080a 0x1f7c2ac48098962) (w 0x1f222acc40503c2 0x18ce33a8633010e 0x2243b7839f0ed5 0x1a2c1cf868c8ed7)) (q (w 0x1ae23e4c127024a 0x121a3efc6c7073e 0x9cc1b0480b8652 0x161c294480d84e2) (w 0x9dc15685170a53 0x1d861bb8760901f 0x11fa408c0890f55 0xa1c19948138812))))) (q (q (q (q (w 0x205e1858360902b 0x154240cc409083d 0xde414045518b06 0x206e093816a8b07) (w 0x77c1f183fd0839 0x2076144833487fb 0x118a40fc3230501 0x160a231c4730446)) (q (w 0x2cc0b2458386ee 0x7ac12b48218662 0x9842b7842a9047 0xffa2b7c48b03ea) (w 0x154c1fe44818902 0x12ac256856309da 0x13ec27f85010966 0x6ac24583eb045a))) (q (q (w 0x12ae1fc847287fb 0xcba09cc2f10271 0x6d411944ad84de 0x175c2e680148967) (w 0x12b613984ac89f7 0xb5c09c8323065d 0x5432283c1077a 0x10ca2e6c0e1095a)) (q (w 0x67c1ea83db041a 0xbb419182810626 0xcb417183bd05e2 0x209616b832e8c8b) (w 0x1e5c32288278782 0x3a4043816700c2 0x1916007800d01c2 0x25a3cbc19b03d1)))) (q (q (q (w 0x1f4c28b40438086 0x1f5228bc2770002 0xf8a3e9c1ed03e6 0x122c1f581ab0f52) (w 0x173632285cc8f53 0x17340b482d90781 0x19161aa83bc8b9b 0x10f412b856f0c6d)) (q (w 0x63c32785ef0ca6 0x543bc869d031a 0x18de3cb82408adf 0x15be0b3856f00fa) (w 0x1e5e23983db08c5 0x1e5c1eb82a30501 0xdf41bd83790ade 0x3641e083bd06c6))) (q (q (w 0xc34322816501d2 0x9cc17e830b060a 0x1f40b3456f8b9a 0x15be2b788268b9b) (w 0xcca285c1c30a15 0x39c3f44645805e 0xef22b7c56f1053 0x1f92415c3c10596)) (q (w 0xf541e645098a12 0x20b617583b6879b 0xcc2417c08702d1 0xca421848318616) (w 0x195c03985ac9067 0x56c38483b2906b 0x12342c9846e8e13 0xeca41bc43d08df))))))) (q (q (q (q (q (q (w 0x14d42cb48398e1a 0xda4246834d1077 0x57a41ec39f0926 0x118241fc22b09a6) (w 0x10b2420c21f085e 0xffa122c405048a 0x43c0ad48438812 0x211e07f815a908b)) (q (w 0xfac1a0853f08e1 0x16840b785c68a7f 0xd3c29983b29093 0x212e10484328a67) (w 0x21361f682e90835 0x1d7e0ca831b0ebd 0x13fa427c11b02cd 0x56a27fc22b0eca))) (q (q (w 0x45c2f847658e52 0x21460ba817b0c22 0x1232429c1750b9d 0xdcc41c48558b2e) (w 0x21661b4883890af 0x12342c6858f0b2d 0x9da2cbc4790b1b 0x1dec2a945218a42)) (q (w 0x154e1f583e1091a 0xf823bdc08702d5 0x167a42dc41b0a9a 0x1234126885d8962) (w 0x141628a850490bf 0xce19780330661 0x8ba430c2610491 0x1c742c048638a0a)))) (q (q (q (w 0x21962a883e08e3b 0x15ac2cdc59b0919 0x14ec2bd45698ad2 0x113613b844d0a3e) (w 0x9da433c3eb07c1 0x1144241451b8a36 0x214e429861090d3 0x18bc00a875101a6)) (q (w 0x43c126462f8cba 0x21ae11f85ce8ea3 0x9da436c10f06a1 0x164c238451f8a3e) (w 0x10e410f84648b27 0x1d74272486f8862 0x34c2e744e584ee 0x14da3aec3410662))) (q (q (w 0x217424645378a86 0x154e2a9866690bb 0x922438c71d0ccd 0x219c333485d90ba) (w 0x21d638683b490e7 0x20ee246883b069d 0xa022c9c5930919 0xf3243bc3071056)) (q (w 0x63c10943cd8322 0x11861ed84608427 0xc4a108c18f0421 0x6340e5431384e6) (w 0x7360c681cc8397 0x83a22fc3db08bd 0x63c106420f831e 0x1cd61ed8734841b))))) (q (q (q (q (w 0xada232c3db08c9 0xf6420a427184e2 0xf661eb83f6856f 0x1cfa1fbc3d707f1) (w 0x1dac39643f9831e 0x1cfe0438810882b 0x71a3b5c3db1081 0x12542c041c7830a)) (q (w 0xabe13482ae8b03 0x113a156c2690559 0xf4c225444f87a6 0x7fe0c381fe8897) (w 0x7ea0fec18703f9 0x9ac18141fb830e 0x6c60c181b084d7 0xf22142c2670509))) (q (q (w 0x6241e343038312 0x6260c483ca878f 0x1f6a1e4c3a10e79 0x18cc3fc43cb892e) (w 0x1cf61d188448c67 0x1c4239cc4950e71 0x12644164711892a 0x6160c281c48fb7)) (q (w 0x14ca0e2c39f10b1 0x125c29f4533873e 0x129625280008a7f 0x2253c4a70001) (w 0x1284000449f893e 0x625180008943 0x652052c4c10149 0x13740ca44a389b6)))) (q (q (q (w 0x65626f81948983 0x9da26dc51904ed 0x167c24642778a3a 0x13362c784cc891b) (w 0x132225dc56b0975 0x150c05244c98a86 0x12fe28a84be814b 0x151a265c5150995)) (q (w 0x161c29144dd8b0e 0x14562c4852a89bf 0x136a24fc589093d 0x15f425044db8b12) (w 0x13062be84c08943 0x228cc57d0a35 0x158413b40018ac2 0x129629d84a484ef))) (q (q (w 0x12e228dc53b0a3d 0x144c25344b98a26 0x62e0c58014894f 0x520ccc1990029) (w 0x60400a41918322 0x6360c680148303 0x520c7c18f0029 0x190c00a4197832e)) (q (w 0x147630780148a27 0x5228fc6490029 0x17bc00a45238c9e 0x14ee32980148a57) (w 0x522a1c64d0029 0x1c0d040158b52 0x3600681a0800f 0x682008c0110341)))))) (q (q (q (q (q (w 0x9b418141a18c76 0xf1e13683c68607 0xc0a0c4c26d0311 0xf3c1e34303879e) (w 0x6261e78188878f 0xf322a3c6a50ee5 0xc943b5456184ea 0x64613a81908ad7)) (q (w 0x144a0c0c6390301 0x1a940d045138d46 0x15f616682b68343 0x147a28ec6190a39) (w 0x1ab4291451f8d52 0x14ae2fc852a8a47 0x150a29dc6b10a75 0x16cc00a45438d56))) (q (q (w 0x71624981c4802b 0xfe22c3c10710c1 0x2b419845898462 0x19741e684308b1f) (w 0x16a619483bc8b3f 0x197433282810b3e 0x19743328281060e 0x34003818e8b3f)) (q (w 0x167e415859e8bdf 0x12ca307c05f0399 0xb8a31cc005015e 0x15a420f463b8506) (w 0x192625284f88c87 0x20ca326c5050455 0xc9421c464f8646 0x15742cd46538866)))) (q (q (q (w 0xf02351c6691086 0x1740e646a585ca 0x14be253852e8d53 0x3400880070f55) (w 0x1dce17e84348ed7 0x190a166c2cd090d 0x1e042a748118812 0xf14204887308f2)) (q (w 0xd8c19782830cd2 0x167c335843d0646 0x199414083890cde 0x1e0633686670cba) (w 0xa04416c3290955 0x1e063c0865d0cca 0x1212419c407083d 0x1e041de4841864a))) (q (q (w 0x211606387648f03 0x5a242cc43b084d 0x2ac3d548618102 0x184439c3310066) (w 0x1c5a43cc35906ba 0xd7a208c411081e 0xbf4198471781fa 0x4041b6834e90f7)) (q (w 0x18e605a863890fb 0x95243fc1eb04a5 0x1ef4210488180ba 0x22161b184849107) (w 0xa0c443c2fd065d 0x1dae332876a9113 0xcc2445c363090d 0xe54140488d81b2))))) (q (q (q (q (w 0x17c424383958726 0x199432e8171111f 0x224e1f584209123 0x199432e8101111d) (w 0x22562048478911f 0xccc19780af0625 0x226606c8332912f 0x226e22b83070861)) (q (w 0xdd244ec4590865 0x9aa1bac5190a72 0x9ae21484270146 0x21e229cc2c9012d) (w 0x36c42948798616 0x107a317c62f01ce 0xa0c19942c18582 0x9ac051852e90a7))) (q (q (w 0x11a40d784270852 0x195c1f083e7008a 0xcc06e82830f56 0x196c3ae8331065e) (w 0xd042e783370c5a 0x9ae21e88948147 0x14be242842f04a5 0x1eaa3aec11f04a9)) (q (w 0x183a44fc0db01a6 0x106a450c25303aa 0xa7444b440f881e 0x31c43d48a384f6) (w 0xfac441859a90f7 0xe141c082809107 0x1f40bf85aa8703 0x1d340b3862f0b9e)))) (q (q (q (w 0x46c1c2c61102ca 0xaa4240474d8be2 0x12061ae835f05fa 0x2296119821d0425) (w 0x57a453c833090d 0x106a078c09101e2 0x2c41084807900e 0x109a454c25104aa)) (q (w 0x1e02455c5990f8e 0x222a3c0c27b04fa 0x1842445c3ff080e 0xfa43cb48919122) (w 0xc461888438915b 0x532457c4070905 0x102433448b183b2 0x158c457841a9167))) (q (q (w 0x22d614e83c0915f 0x59a45bc4dd0945 0x43c30888b9810a 0x1d3430848bb81fa) (w 0x5a23a6c17502f6 0x16ac42880850c5e 0x5d40bf8611070a 0x14e029880e870b)) (q (w 0x110e23c84010886 0x592407c3851071 0x1072428c0e1022a 0x1c2c2b186690812) (w 0x22fe33783e9117b 0x1c2c2c588b308f1 0x22fc239843b0cde 0x9ec22d84aa9167)))))))) (q (q (q (q (q (q (q (w 0x203e407886a88b7 0x8e425381af0cad 0xed420c83ff0556 0x14c44078345070a) (w 0xbfc180852109b6 0xfb415c843b084e 0xf841f382810956 0x116c44b8283050e)) (q (w 0x20143348667078a 0x215429e85510f8e 0x199432e870b0b32 0x119c316865b0cc6) (w 0x1984459866b068e 0x20c03f87aa8573 0x135c29482ae85ff 0x10b410c844e855f))) (q (q (w 0xa8c2394301884e 0x1140fb84a6868b 0x18bc293842d0cae 0xccc14282fd01ba) (w 0xa0c1478025065e 0x18b432d83e107c6 0xed43a6886a889f 0x1a8c20484428a53)) (q (w 0x1c2c2c5865b0cc6 0x110e3348855100a 0xc6c15a862f1071 0x109c17f84db05c6) (w 0xa1417e830d0a4a 0xa0c012832f0666 0x196c33183e107c6 0x14c62cc87c70aa2)))) (q (q (q (w 0xbf4197880106b1 0xffc21d82a9084e 0x14c41f4841908e6 0xbac2d584430cde) (w 0x14a417282e705d2 0x215429e87c7100a 0x19a41e2870b0b32 0x19ac32f86650cba)) (q (w 0xae633082b90cce 0xd7a1ffc0ad04a5 0xa1c44b44198702 0x10f423e444384f6) (w 0x9429282848a53 0xb9c21f83e309b6 0x154c43883eb05d2 0x1544333865b0cc6))) (q (q (w 0x14f41e283b10b32 0x10fe33686670e16 0x225c19783231081 0x154c13582830cde) (w 0x199c385858b078a 0x136a298c66d0cd6 0xed4142852505ce 0xf841f1844f004a)) (q (w 0x173c17e842708d2 0xcf419b83410146 0x198c2988347087e 0x1c2c29e83c50cb6) (w 0x199c2cc87c70aa2 0x1fd2051c66b0cda 0x199c21fc70b0afe 0x28e0518668889f))))) (q (q (q (q (w 0x1982298c4db0a49 0x112a051c2b90146 0x21aa15cc51b0af6 0x1c341d9866d070a) (w 0xd4c24243858cc2 0x113c1c2444b88a2 0x86c18d82b8870b 0xc1c22984308573)) (q (w 0x11fc15c84788637 0xae4173841e8573 0x1c2c2b1858b109a 0x19bc33386690812) (w 0x108c330865b0cc6 0x197a229c3850146 0xb8c154844b069a 0x14dc17585ab05fe))) (q (q (w 0x1144385859d115e 0x10c421980b505fa 0x12ac1e6829f0546 0x114c228847307d2) (w 0x1984332865d0cda 0x22f4337444b8146 0x114e225866707d6 0xcbc44682871121)) (q (w 0xf8c012828488ff 0xbf41a683fb0aa6 0x102c26d852508fe 0x198c1da841b080e) (w 0x14f433383eb0cb6 0x167429b870b0ac6 0x1ea1fdc5990aa2 0x1141f2815f035e)))) (q (q (q (w 0x227c14186110cae 0xcbc44680c701ba 0xb3c297407b8662 0x22ec3088659111e) (w 0xa1c196828102d6 0xbfc07e82a905c6 0xbf4187834f069a 0x16ac29084b900f6)) (q (w 0xb941d782eb05ce 0x196c331866507f6 0xf3444d866907d6 0x197419e83370cce) (w 0x15442ce85370f06 0x1ee1a085cf0b32 0x197437a880110f1 0x1ec32f40dd8cca))) (q (q (w 0xe14225845301ba 0x59a03dc0a30cc2 0xb1440f40a380c2 0x5ae27b81fa81bb) (w 0x1ef4200884d00a5 0x21542cd86a3100a 0x102432d8663078a 0xdc41b786670cd2)) (q (w 0x19ac330807b06d2 0x211440e40538cde 0x46c08e86110f56 0xc2c37d835d01fa) (w 0x14c1b985f106c6 0x1ec33783690cbe 0xd2444540538cc2 0xf142278301023b)))))) (q (q (q (q (q (w 0x15c4402866708ea 0xba428d857b10aa 0xd9c1b2865b0cc6 0xedc334807b0cc2) (w 0x1984029870b0a7a 0x109a0d7c65f0cd6 0xfa4239843b023a 0x1ec2a983e10cda)) (q (w 0x15c440283c500a6 0x199c2cc855110aa 0xfac4438300823b 0x15ec142802507c6) (w 0xa3c26b851b09be 0x196c331811d0506 0xd941b3805308ea 0x15c41e2866100f6))) (q (q (w 0x199c2cc855110aa 0x197c33581af0cd2 0x6be37d8872823b 0x6bc17e87f7084d) (w 0x215440285710902 0x4743338669078a 0x14c03d83630cd6 0x1144438866c823b)) (q (w 0x158c40341af8876 0x14c1b183eb0e16 0x1ec33086670752 0x1ec442805283f7) (w 0x6bc0fd866c851f 0x14e08e805308a2 0xa3a08ec27d056d 0x2044334405380a6)))) (q (q (q (w 0x1ec02983ad0cde 0x88c3b540538cc2 0xd8c0298767090a 0x1ccc129405380f6) (w 0x6be09c83be80f7 0xf020fdc0df02c9 0x14c3c0828f8272 0xcba029c65d0cca)) (q (w 0xe341df42e9850e 0xd2624c866085ff 0xd221c2c0cb107d 0x14a1dfc0530782) (w 0x12c412543fb8922 0x167c22883448897 0x14c1de8348868b 0x113c451838c889f))) (q (q (w 0x19bc332865d068a 0x14c1a483bf07f6 0xd1424a866c868b 0x1244337434580a6) (w 0x1264029434980a6 0x1d0c1a440538cc2 0x120a029c053068a 0x2140b4434583b6)) (q (w 0xefe083834e8693 0xc601880af0315 0xd820c5c1150ef1 0xb76186833505ba) (w 0x1a141a080d90ba1 0xfcc1fa841087f7 0x113e07381688823 0x129a0c5c1170315))))) (q (q (q (q (w 0xa02229c1090216 0x1de21c7c38f0716 0x1c33e8011001a 0xd7c059835888ff) (w 0x11fe33e847e8973 0x19d43bc87330621 0x11a623484788623 0x190226fc23b08fd)) (q (w 0x5f42f544f780b6 0x154e11987f88a5f 0x20922cfc2890665 0x1cb430c8281060a) (w 0x16ae17782f30f66 0x216a308c0ab0c81 0xf143ee8711074e 0xe9e31483eb0916))) (q (q (w 0x142a316c3590e59 0xac171450b84c2 0x142a317c289103a 0x2c430a84390f5e) (w 0x195e07e872d025e 0x9843e185071025 0x190409886150cb3 0x122c20483cd0cae)) (q (w 0x3f40a186190e5a 0x17ac1b08803079b 0x1ff431683630702 0x1cb43d987fb0c56) (w 0x18b62d5862f0c32 0xb8c03f861106c1 0x18bc3168287066a 0x2162308c5ab0e5a)))) (q (q (q (w 0x18b62ad84850f8e 0x70c28584010c56 0xb4c30a85eb080e 0x3f41aa81310242) (w 0xfa4432462f85fa 0xe9c20087970ab6 0x1da40dd862b0812 0x1ebc034862f00ca)) (q (w 0xa1c14087fd1006 0x1ecc03f82e30506 0x16ac0a1861d0c32 0x18441858627060a) (w 0x20c17140698e5a 0xc3430843a78512 0x1a432046118e5a 0x1a62d583a70c22))) (q (q (w 0x184607180eb0c81 0x120640285710901 0x1fe232bc3e9054d 0x68c0d580350c22) (w 0x12042a7865707c6 0xf40a187fd0f5e 0xd4c32086270106 0xba418683570616)) (q (w 0x1cb415a85ab050e 0xcc201ec0691006 0xcbc14486410156 0x1dfc182865d86ba) (w 0x18643d9803d0502 0x1cb403482b50562 0x198e16d8068807b 0xf8a351c30d065d))))))) (q (q (q (q (q (q (w 0x210c0d5855b0aa2 0x1ebc14087f90cae 0x1bd418286110052 0x19043fe832f0666) (w 0x16ac30c87b30d46 0x1cb415a82b10552 0xf431580691006 0x17aa01ec1430cc6)) (q (w 0x1ff41b18381079a 0x1cb43d9835906c2 0xa24401862b0c32 0xcbc16d832f050e) (w 0xf361fb846280d3 0xfac21387cd0835 0x118e24586290fba 0xc2c3d982790799))) (q (q (w 0x12a22d5c72d060a 0x149c3fe81a7037e 0x109c0128445050a 0x155c2ca83e30802) (w 0x216c20d85630df2 0xbac30f860d0916 0x102430e803d0b4a 0x16ac140828b115a)) (q (w 0x118c18286190f66 0x187401e85a505d6 0x1ebc401862b0812 0xbf4396830b0c4e) (w 0x87c108402580d2 0x8640dc875e80d3 0xee43f9840b081a 0x1004213842d0122)))) (q (q (q (w 0x15c425e85410ac6 0x13ac27884e9100a 0x185c306848b0e62 0x18540e182eb0c3e) (w 0x40c0fc80a4837f 0x14b425085190172 0x109c2b98577055a 0x102c31484730876)) (q (w 0x122c3f9841f07d6 0xbac30f86170c1a 0x130429640a58386 0x102c20682ad0432) (w 0x1014213842d034e 0x155c2ca81df0802 0x2e62b6856309e6 0xa8c05280c70e75))) (q (q (w 0x1bc03882e30172 0x183430a81c3037e 0x2960be828b0c3e 0x117412982310421) (w 0xfac31484730666 0x208c21641bf87d2 0x2e42ca81bb0773 0x18340df87f30ac6)) (q (w 0x107a0dfc6270c3e 0x29205cc4070172 0x1dfc1c385eb037e 0x18641a3836306aa) (w 0xc2c313830d05fa 0x70c05c8486814b 0x2941af81310c2a 0x18341a3848b008a))))) (q (q (q (q (w 0xc2c31382fd0c3e 0x13f411640a585d6 0x2e6239843b084e 0xfa43f9854d07c5) (w 0x6ac1fe86290172 0x167c07580c70ff2 0x1ecc3fe80a50c82 0x200c01e85a50c3a)) (q (w 0x1ebc313830d05fa 0x296012872d0616 0xd7c02b82cd0c5d 0xc2c3d786271006) (w 0x1dfc18682890c82 0x2941438281004a 0x18643d9872d060a 0xbac45340a58ffa))) (q (q (w 0xd4c24085650916 0x189c3d780a506ae 0xf42d2861d0616 0xf601288030e5a) (w 0xf439686fb0cb9 0x294174877e814b 0x9430c872d0f66 0xc41994025807a)) (q (w 0x943114031865e 0x2b4015818e804b 0x4c40978640807b 0xe042fe86590d1a) (w 0xd6436780fd06c6 0xa1c16d87fb06c2 0x1ecc2458335103a 0x941d086a10e5a)))) (q (q (q (w 0x1902052c8030ffa 0x2ac09881bf8066 0xcba166c0a50e5a 0xff6396836105b6) (w 0x1b3a205c07f0c81 0xe043bf85fd0cb2 0xb34346832f050e 0x1cb43d9848b06c6)) (q (w 0x1ff401283a10d42 0xb361fe80fd1006 0x2ac16686fb037d 0x29639680a507fa) (w 0x6fe24587bd0839 0x50c0d181ab0aa5 0x120c36741a38ffa 0x109c40c84070876))) (q (q (w 0x20142b885630802 0x70c0f084eb09d2 0xc2c36582fd0916 0x941d0872d014a) (w 0x1ea405c86cc859b 0x4c430887f90356 0x16dc03982cd0d1a 0xbf417282a305e6)) (q (w 0x1cb4052830b0d96 0x31c3fe80250742 0x13da1fec2870666 0xff4222c2e30056) (w 0x29418682870666 0xcb422243fd8e5a 0x111639680a5061a 0x142c200862d0d9d)))))) (q (q (q (q (q (w 0x1a342fe84070386 0x15c098812105a6 0x111419982890c82 0x1ff4365830d05fa) (w 0x1ebc1fe828101fa 0xd7c0a188030616 0x1ecc39680a5060a 0xb4e01283a10d42)) (q (w 0x1fe40b781ab02b1 0x4c409186110bfa 0x31c03982cd0d1a 0xb5c17783330b6e) (w 0xff414082d305ca 0x1ff440180fd0f5e 0x1a843d9835f0286 0xc1418580250742))) (q (q (w 0xb540acc72d014a 0x120442186ce859b 0x6ac1f1854f100a 0xfa40a187fd0f5e) (w 0xa43fc82cd054e 0x190414383330c22 0xad41ab88030502 0x1ecc0ac82a90562)) (q (w 0x1b2c182830d0d42 0xe8439680a50616 0x9543464159804a 0xe843fe82cd8386) (w 0x2940ac8355004a 0x1bfa169c1bb0e5a 0xf8c21d83e908e6 0x13b42b88551084e)))) (q (q (q (w 0xb8c03787e709d6 0x1a843d9877f050e 0xe8418586cb05fa 0x50c3fe81ab004a) (w 0x1cb4052815906a6 0xf9c037863a85df 0x156c279855103ca 0x1b3c20484010abe)) (q (w 0x941d082d305de 0xd4c0a187fd0356 0x1b2439680a502b2 0x1bfa177c0250742) (w 0x941d083fd8472 0x70c0f587ec888b 0x794231c42d0376 0x15542a784f30ae2))) (q (q (w 0xd5436582fd07c6 0xe843d7880302b2 0x1cb4052830b004a 0x1cbc34644818286) (w 0x184402e8257097b 0x15c421681eb0346 0xbf42aa854f09e6 0x200c0ac83550d96)) (q (w 0x1cb4052830b0f5e 0x941d0806f0286 0x6ec16641a38ffa 0x1cb4052880306aa) (w 0xb3601283a102b2 0x29418680830815 0x2ec0a0440b8e5a 0x12a426680510092))))) (q (q (q (q (w 0x103427582ad09b6 0x5bc0f08559057a 0xb3420585b70e4e 0xa1429285270a2a) (w 0x69c0d681a307c2 0x1bc3fe84450902 0xa2c14385fd05c6 0xd1c3d9877f070e)) (q (w 0xd8c31f86c30d3e 0x1ebc17787f91006 0xc2c01283a10d42 0x2940ac83530286) (w 0xee434640498e5a 0x6fc0dd81c30aea 0xd5436582fd0e4e 0xe843d7880302b2))) (q (q (w 0x1cb4052830b004a 0xff403787fd0286 0xc2c3d782ef0ff2 0x12436784090286) (w 0xe84052872d1006 0x6fc2c84051804a 0x1b3437f840904d6 0x1441718287079a)) (q (w 0x1b2c18287b30916 0xd4c185880306c6 0x1b3c39680a502b2 0x12601283a10092) (w 0x15e427982d303c1 0x1bfc239843b084e 0x1b2c17e848b0842 0x1ff403982a305ca)))) (q (q (q (w 0x1ebc40182f30b6e 0xb2c14081430616 0x29418281590092 0xe8435087b30e5a) (w 0x118c0f04051804a 0x15b42b184f30b2a 0x50c40187af00a2 0x1b2c17e87fd00e6)) (q (w 0xbcc2db83550616 0xc140ac82cb0502 0x1a843d9872d014a 0x9601283a10092) (w 0x206a024c0e10f39 0x4a43f7405181c2 0x940b481670f92 0x2b40c740a58d1a))) (q (q (w 0x50609581668177 0x10e4218821f0419 0x56618787228287 0x10e20d1c11702cd) (w 0x87c21c41bf8616 0x10e2145c30b0862 0x836185828b041a 0xb3607380e10c79)) (q (w 0x105404480b10965 0x94074816902ca 0x2cc170833485a7 0x1054166816505df) (w 0x77a19ac025010e 0x1db435d83538386 0x197c0d5822d0a02 0x1e4c3458169018e))))))))) (q (q (q (q (q (q (q (q (w 0xcd40b4816701ce 0x943ef82d30cee 0x1db41a986c8866b 0x1dbc052822d0a02) (w 0x6ac01280e701c2 0x29619a839f0cc2 0x10521a9c1c30d91 0xbbe0b4816505de)) (q (w 0xbba052c025014a 0x19e401280a5018e 0xcd41cf87df05a6 0xb4e1a9868c814b) (w 0x1f92177c50903c1 0x59219ac1f50f32 0x12bc3ac435381c2 0x150c28f82530356))) (q (q (w 0x21c39f818f0a46 0x18cc0b2802b00de 0xd84057881701d2 0x940b280a5101a) (w 0xbbc29143b985be 0x150c10686330386 0x2243ac81910f22 0x4ac09381630e7e)) (q (w 0x941dc80fd025a 0x1d62177c06f014a 0x38427d43b983ea 0x94177816887c3) (w 0x70c19a852287fb 0x4b40d58759041a 0x59c2a1851f01fa 0x5043d587790322)))) (q (q (q (w 0xff407380e9018e 0x14417780a5004a 0x96052802505de 0x1f52052c1b51149) (w 0xe62177c1ad034e 0xcd62428483059e 0xa121fec3c5084d 0x10aa205c2670a62)) (q (w 0x13cc0ef44158ae2 0x10ae0fa8228884f 0xf1a14fc29f0665 0xb445244458356) (w 0x6ac36340a5814a 0x7b412d824688c7 0x12061c5813884b7 0x102423d44af8782))) (q (q (w 0x127c27181b088f7 0x133627781e48983 0x19e226dc1ab0ef9 0xc2c218446388c6) (w 0x13a6404848c89c7 0x1b6400680070a45 0x34003875889db 0xc4a277c0110d22)) (q (w 0x14721aac3550646 0x443108007001a 0x194c39a44f18c42 0x2c40fd44f78866) (w 0x202c23044fd8466 0x120c16782b68a03 0x14563a08509890a 0x121c298c1d7056d))))) (q (q (q (q (w 0x153628a827d0652 0x117a2a7c21d04a1 0xdac305445f8a02 0x4943ab450186d2) (w 0x120a2a9c68d0252 0x5ec2e744138826 0xd042ec45558be2 0xbac29f45578d7e)) (q (w 0xdac2fa453f82fe 0x38441045598d1a 0x12a42a583028abf 0xd4e09283528953) (w 0x1a2a5c0e90f21 0xc241404565847a 0x1f404087908613 0x19143c8457381d2))) (q (q (w 0xdcc36045758252 0x1702280c5010bf6 0xe6a2bbc5c5087a 0x94a2bcc3bd1056) (w 0x19fa01ec167007a 0x1e1c01e4591878a 0x16ae21d8772807b 0x17c613c827b0735)) (q (w 0xef2280c5010f7d 0x102431245f18be2 0xcc401980ec8c23 0xbdc17c82808c2f) (w 0xa6400d803885ef 0xa661f5841c8073 0xd72316c7c70859 0x70c200462f8246)))) (q (q (q (w 0x18fe1b4861a8c67 0x19061e2871b0b35 0x13f2322c3410b91 0x2d410940df81be) (w 0x10e2109c21f085e 0xa8419944fd8ac2 0x196611e84f08caf 0x159400680110a85)) (q (w 0x229a2b2c23d0dae 0x79c23f465d86c6 0x197e17b81e888ff 0x198e06880d50ef1) (w 0x922bec1db0af9 0x2cc1aa456f8ade 0x137e11b84de86ab 0x37201cc1b70071))) (q (q (w 0x35c33140dd84e6 0x6de1d1886c81af 0x17ba331c4911031 0x123c29445ef8022) (w 0x1a8624888128a53 0x1caa351c3a310f9 0x1edc43747118746 0x9fe13f845a8e37)) (q (w 0xcc2134c269055d 0x125438e42af8056 0x1c76247883688b7 0xbba208c3d10821) (w 0x6842f742ef8306 0x1c8e24c884c8bdf 0x224a135c49504d5 0x5c43054727892a)))))) (q (q (q (q (q (w 0x1a44277472b8d9e 0x194c232843289df 0x1cc61e283e28e5b 0x5920fdc11503f5) (w 0xfac37947358162 0x984294473b8dce 0x1b8c1f586ee8e83 0x1b841f586ea8e87)) (q (w 0x34008853a8e9b 0x1dae36e875f800e 0x94a3b9c3250661 0x1df60cd87bb0c1e) (w 0x198a3c0c20909ed 0x10f436f479785ca 0x13b23ccc6dd0db2 0x4429d869d087a))) (q (q (w 0x1e763cc8007001a 0x34008818d04a1 0x1ea60d080070bde 0x1c00680110321) (w 0xca41e643d587aa 0x1ebe1f5846c8f57 0x9423d9c30b0065 0x7540e647bb8412)) (q (w 0x1f2602d851c8f7f 0x76c22fc45f0905 0x117c08e84608f9b 0xac3e4411d8a12) (w 0x1f363e6811c8f93 0x14a23eac0ab0a39 0x11f2294c48f0b1a 0x14dc2c5834f0b56)))) (q (q (q (w 0x8aa23ec59d0e16 0x18c40b458d83ea 0xc8c41345ab80be 0xf8607383e08fbf) (w 0x177c006801109f5 0x150a3f2c5df000e 0x1b5c008800d000e 0x44003818c8fcf)) (q (w 0x1fce07f85fa8fdb 0x1fca3fac4f30e5d 0x70c34047f3821e 0xdac31e47f78ce2) (w 0x1d5a3fcc52b0eae 0x1fee0068011000e 0x1ff6295817d0029 0x20060be817b0b41))) (q (q (w 0x200e083810f0bd5 0x1782403c1010be9 0x16da404c1ab0196 0x1fea405c17302ea) (w 0x1c28f46c58d8a 0x1fee369800d0022 0x100a276c01109d9 0x1232407c4070552)) (q (w 0xa7437a4427884e 0x2066248859a9027 0x59c40dc02b02c9 0x34c06d818c903b) (w 0xa940498040903f 0xf6c1eb84728127 0x1a040d586e087af 0x18ca239c1e30e5e))))) (q (q (q (q (w 0x1cc0ae48238812 0xdbc28d4825821e 0xf601e816486df 0xdba207c2e7081d) (w 0x1524181436f86e2 0x78400f81b086e3 0x11a41d841b183be 0x11a608c88b88763)) (q (w 0xf8a41bc1150f15 0x100241fc3eb0356 0xda41da48418aba 0x213608b85cc908b) (w 0x206242cc10b0935 0x123242dc4091082 0xbd41e0444b8896 0xef41c582f685eb))) (q (q (w 0xbac42242f78782 0x33c24d48458922 0x21ae0ec814490cb 0x128a436c36b077d) (w 0x694114486f84ba 0x7940ab822e90e3 0x128c084885883cb 0x79412f81a9034a)) (q (w 0x13cc42f824704b6 0x96e24684b10a0a 0x1f4a12fc0cd10c9 0x6f40e081a9034a) (w 0x13a60e184e88fa7 0xf1e25184dd078d 0x137603b80750949 0x216a123c1c3048d)))) (q (q (q (w 0x80c44e4859878a 0xef417c838c8407 0x7fa439c3c110cb 0xda435f46498c92) (w 0x28432448798de6 0x4043844649830e 0x68400687ec8e13 0x4400681348fdb)) (q (w 0x1c261b58708826b 0x16d2276c6d909d9 0x18aa43ec5c506d2 0x1fb412b463f8c7e) (w 0x43c3b248878bde 0x223e0f5885c9117 0xf461e983d108d5 0x21d429a82bb06a1))) (q (q (w 0x52a1a8c36710aa 0x714343406b80d6 0x11ae087867087a7 0x10823f0c7e10dd5) (w 0x7d442e48918822 0x224e19580fa90bb 0x1aea44ec20704a5 0x129244fc6ed06d2)) (q (w 0x1d42088c1110226 0x7543f641138386 0x1fb60d587308ea3 0x1a5431288250b7d) (w 0x5c40bb85a2904b 0x18a407f87c2914b 0x229e34c86f30c12 0x14be452852f0b49))))))) (q (q (q (q (q (q (w 0x211a452c6630c55 0x5bc2fe48ad82e2 0x209641286ba915f 0x4400680070c79) (w 0x16840f387e49167 0x182245dc17702ea 0x171a45ec6bf0e12 0x17aa45fc17502e2)) (q (w 0x22fe45f85c902f6 0x78c1fa81830981 0x1adc45944c18842 0x23061a086989167) (w 0x3c626c84bf01e1 0x20042e3817f0b45 0x17a41a086f2897f 0x230646085d29003))) (q (q (w 0x230e0bb817f0b91 0x230c2d281750b41 0x231638e84ec9187 0x5140a5832b0185) (w 0x52e2f7879a8187 0xd62463c2310661 0xc2c32786f505b6 0xb6c11c871a85b7)) (q (w 0x14ca16dc30b0ac2 0x1dac1b4810f0682 0x5d4459865509de 0xecc175887c8deb) (w 0x43c360471b876e 0x21142e1487d8d36 0x3bc40083410aae 0x13de2b084f69193)))) (q (q (q (w 0x12c4126815703c1 0x232438d48cb89e6 0x23260e188ca8e37 0xb6c0ba870d0e35) (w 0x1bd417e87b68e1b 0x1c3427b81e70bde 0xb6e11c823505b6 0x1cc2da810f0b5d)) (q (w 0x1e0227bc15f02b6 0xb6c11c86f58ac2 0x1954462876a85b7 0x1ca427b470d83ce) (w 0x1e0645386ea8e37 0xd0436e81e70ebd 0x4841ad470d8e1a 0x1c3611a870c86b7))) (q (q (w 0x1b9437587e110b1 0x1df23afc6f30dde 0x15dc2c042018402 0x1c322bbc5c30e26) (w 0x1f6c2bb470d8472 0x1c2c2a0857f0e1a 0x5d411c870f0b3a 0xb9c205457785b6)) (q (w 0x10040ee83e7083e 0x1dc37583c50812 0x158c36d80c70f72 0x154442a88050e16) (w 0xf14375470d8b32 0xa2425981eb085a 0x1c34198833305fa 0x1c0437788550ae2))))) (q (q (q (q (w 0x3bc1d282391002 0xcfc19c82db02ea 0x142216dc5770682 0x1c2435c4345868a) (w 0x116c28f45778c06 0x1c6c0f3800d0ed6 0x10ec1ed80eb037e 0x158421c84330c72)) (q (w 0x31c11a82390462 0xa24018445b82ea 0x1e5411984b30006 0x1a4c29f85ae8063) (w 0x20942a288c90d32 0xd8c394871b0766 0x5d4284848503ce 0xc2c01881eb0426))) (q (q (w 0xb6c22d82390662 0xd9c28c850e88b7 0x21b41a7821704ca 0x1d5429a81130496) (w 0xbf4087873d09a2 0x6fc21c81cf0aae 0x1b6c3f086eb0ed6 0x8e411888c10d5e)) (q (w 0x11d406385610406 0xa0410984128967 0xcc444d82870062 0x1b74358876b0666) (w 0x12cc2b082030472 0x116c19c833f0682 0xc616d817501de 0x114a101c5590d15)))) (q (q (q (w 0x31c3b287b900ee 0x15ec18082fd0662 0x101415e851b0a42 0xf1440285710c66) (w 0x1b6c3f086eb10aa 0x1c0437786af0ca2 0xcb43e742139182 0x3f401b876906ba)) (q (w 0x1324063876501ea 0x118201bc7750b3a 0xdc24283018ee6 0x10fc2bb40378eee) (w 0x3f405b8149117a 0x1674264876501e6 0x2de0ba883906c6 0x2dc06383011109))) (q (q (w 0x20e41728363006e 0xf6411a81750e1e 0xd0410940378472 0x8e401b8339067e) (w 0x5d407783a50062 0x1eea018c2db08ea 0xc401bc2091142 0x80411c87cc816f)) (q (w 0xc616d8031016e 0x18a41a0843f0c45 0x1eea018c0310472 0x76c0f440b783aa) (w 0x806448841e81df 0x1fc2011c0230981 0x10f423d420987d6 0x84e37386e30dc2)))))) (q (q (q (q (q (w 0x78c08581090045 0x1cc17587b902ba 0x8242ce878302ee 0x1c2c246856309e6) (w 0x179c3f281e70b42 0x17242e982350472 0xc411282370baa 0x211c39e85fa8047)) (q (w 0xc411c85e68213 0xb6e20485968217 0x11b2085c2370215 0x1c74385857f0e06) (w 0x8c37a85e5087a 0xc42f4810b08ce 0xc060e4875c8217 0x42a1aec71f03c1))) (q (q (w 0xbac321410b846e 0x8e405b845f080e 0x42c01182350fca 0x1682011c031046e) (w 0x8dc3f2802303ce 0x592011c031046a 0xbac2d1403181d2 0x42e08b8784816f)) (q (w 0x152a0a0c07d0281 0xc20fdc02303f6 0x3943f44031822e 0xc6011803103f6) (w 0x1600281b501bd 0x4ec3c8830b055d 0x3a40b2816900b6 0xc60118031000a)))) (q (q (q (w 0x3a400280a502d1 0x24a018c0310046 0x58c3e44027804e 0x29606c83e08127) (w 0x22b206fc39f10d9 0x124420740e58742 0x7ee24987ea836b 0x211214cc4950531)) (q (w 0x1254104439f873e 0xe860c387d28413 0x3c21ecc80d0831 0x125c1d840f182e6) (w 0x80624782008763 0x2042049c0ab0125 0x15d40b443e18922 0x3a4018835302ca))) (q (q (w 0x82435f40238046 0x120a018c6b90b6a 0xb4119842f01de 0x16c2b98791055e) (w 0xb6074816502d2 0x94a077c4090d91 0x15a414c42338246 0x21343ab42af8812)) (q (w 0x164c38e873a881f 0x10660b985a28827 0x182a229c8490b91 0x106222dc62b02da) (w 0x139220cc45302da 0x100c0d882bb04da 0x10240e186631046 0xfac1f984470363))))) (q (q (q (q (w 0x11bc1e8873b07ea 0x1c2c2bf85630b26 0x166c3b68855100a 0xf4620482988577) (w 0x1ce439b83cf0951 0x5aa1f9c4091046 0x104c3a140018002 0x984109416b8b26)) (q (w 0x22bc30e42138dce 0x1b221fac52f0b6e 0x1b1c36686cf055e 0xfac3528420855f) (w 0xd5411882528827 0xef416b88270666 0x111e01182af0782 0x159c23dc70508d9))) (q (q (w 0xfac204843d083a 0x19bc333866b0cd2 0xb6c36b448f8cda 0x9bc14087990dbe) (w 0xe2c1be88a3112e 0x20ac1e083bd06c6 0xe2e223848e86fb 0xe2a223c16d0bf9)) (q (w 0x84c301438b8dea 0x149c14242138d26 0xab61a382ac891f 0x162c1be84130425) (w 0x8c157870b0ac6 0xe2c3af838b00a6 0x3be07786ce8427 0xa6421082e50782)))) (q (q (q (w 0xa66385856307d6 0xd0c19d81930361 0x1b842f082bb07e6 0x191c36886e70d26) (w 0x158c2c588050532 0x1234385885509e6 0xe2c11280530046 0x64e11b82130846)) (q (w 0x1f8441183dd084d 0x1ef42ae841d00a6 0x1bac20486991032 0xe2c0c986e50de6) (w 0x6c60f585868327 0x952109c1e709dd 0xdb43a0422581fa 0x64c11a87cc8533))) (q (q (w 0xd1201bc037046b 0xeea157c38908c2 0xc941c4832f05ae 0x7ac08942bb88c2) (w 0x10ec27184330d6a 0x1664258870508da 0x1b2430e86ff091a 0xcee2b0868d0d9a)) (q (w 0x8c40ce88150719 0x10cc284848504e6 0x10bc19843438862 0x14016437d8462) (w 0x10e41398762805b 0xcec1a183db06fa 0x14c0118561005a 0x8e0c98235006e)))))))) (q (q (q (q (q (q (q (w 0x114c2f581790b49 0x231c0df402d8832 0x79c36240378616 0x8d62be84868327) (w 0x18ea19dc0e30f1d 0x4841ec434385ca 0xa1c3b4828086fb 0xf6608c803c8717)) (q (w 0xfce09281190a55 0x25a209c3070869 0x213429d403f807e 0xa3614683e48833) (w 0x188a075c0eb0b3d 0x18aa229c6b90746 0x1ada254c6c10746 0x150a259c6210746))) (q (q (w 0x1306245869d112a 0xda268c12b0ef5 0xe8c31e40378ac2 0xf6c14744e58a3a) (w 0x3c01284330ca6 0xdc07180e909ca 0x8c6118856101d6 0x921edc4570825)) (q (w 0x12cc43b42ff85fe 0x8c43ca8025102a 0xde1188331006e 0x8c609c83070661) (w 0x156a01bc56f006d 0xfac245884308f6 0xaec2424413878a 0x941bd87750332)))) (q (q (q (w 0x6ba15dc03701d6 0x1ddc3ba82bb04fe 0xaee19d802506f6 0x205400983090661) (w 0xc2417683ba8613 0x4c0718815071a 0x9415d84b309ca 0xc140d742bb81d6)) (q (w 0x6be012877506b2 0x1654433888907f9 0xbb61e2858b0df2 0x151c0d782a90825) (w 0x13041b1843d01d6 0x150c34e843d05da 0x8e429d430981d6 0x3ac291851f0612))) (q (q (w 0xaee19d82bb006e 0xc2635d83a30c49 0x139407186390661 0x6ba071c2bb01d6) (w 0x941bd8777056a 0x142c33242bb81c6 0x1a4430083c50812 0x1b4c36c86d70dbe)) (q (w 0x4841af80fd035e 0xaec01b835f0262 0x920d7c0e3056a 0xcee071800f051e) (w 0x1b74135c2ed04d5 0x1b6436b86df0f32 0xd8c01b833b0da6 0x6bc1bb82bb0472))))) (q (q (q (q (w 0xbb423c41af804a 0x1b6424587990dba 0x9aa15dc6df0812 0xf04012426b887a) (w 0x38c007876285db 0xcee0d780250966 0x189a1acc3bd0049 0x9aa1fec6bd0746)) (q (w 0xcec1ac84a906c6 0xdc1fe84530f4a 0xbfa19dc1af0612 0xbfe012827f0272) (w 0x12ac17f85a90799 0x12cc071800f0676 0xdc0d780250886 0x3c00984e4806f))) (q (q (w 0x3ac002879081c7 0x3a4417803701d2 0x31c2c64005806e 0x184c1d18676806f) (w 0x240714005800a 0x4c076879481c7 0xaec3f340eb8012 0x67c0ce83d70da6)) (q (w 0xdec1b184ad0ec2 0x6be1768359004a 0x204c25687b70501 0xde417681af0616) (w 0x6be012835906ee 0xd8c184826b08a5 0xe3425483fd0f4a 0xd6425980e30886)))) (q (q (q (w 0x15b2135c1af004a 0x10dc20d81eb0c9a 0x1024229856107d6 0xc1c19480c70952) (w 0xb9409c82310ec6 0x94245830905da 0x38c00284b306b2 0x160d7826b0f4a)) (q (w 0x4e2135c7ab0955 0xbb415dc2f1105a 0x6bc25980e3000a 0x2182002c02506b2) (w 0x15bc002402581ce 0x38e06a87e8800b 0x1b604b81d900d9 0x1a042f987c30ce1))) (q (q (w 0x9cc0098142812f 0x204c2c141af84ea 0x9d6002870a83b3 0xbe017802b0665) (w 0xbb6002810f069d 0x230c2ed880b0c39 0xc2607380ba85ff 0x11f2011c0050045)) (q (w 0xe5a19dc005111e 0x13321acc27904f6 0xcea1bbc0050356 0xf0219dc261020e) (w 0x2b42c442f985f2 0xe5e1eb84aa86f3 0x21d21d1c4950de5 0xa7444c43cd800a)))))) (q (q (q (q (q (w 0x50c056843887fb 0x125437544138662 0x10ce24a86288837 0xd1221bc16f0029) (w 0x12441d1445388b2 0x16f40d585ac8747 0x11e62c7861688af 0x11ee0d588090c45)) (q (w 0x122e24c84910d9d 0x1d1a254c0050b31 0x1441d44b383ce 0x52e1ea814a8983) (w 0xa6614c85070b0d 0x57a0adc00502b5 0x141db415f800a 0xece00283b2876f))) (q (q (w 0x5820aec00502b9 0x141a74161800a 0xd36002834c869f 0x1ee21dac0050769) (w 0x1426a44cd800a 0x1396002883889ab 0x13fa283c0050e39 0x1423744ff800a)) (q (w 0x1236002848c88df 0x1672285c00510a9 0x142cd450f800a 0x1486002885e8a33) (w 0x14a293c0050ec9 0x143874053800a 0xefe00283be8a5f 0x22aa29dc0050c81)))) (q (q (q (w 0x1429f4547800a 0x14a600285288a7f 0x206223ec00508f9 0x1442d4559800a) (w 0x13a600284e88ab7 0x96a1f0c00507c1 0x141d8425b800a 0x109e00284268763)) (q (w 0xd4226dc00509b5 0x142254351800a 0x3c600280f08897 0x21721c2c0050709) (w 0x1421f4567800a 0xd76002835c887f 0xb6a0b5c00502d5 0x1408442db800a))) (q (q (w 0x13de00284f68213 0x220a2b4c00510ad 0x14445456d800a 0x15be3b8880c800b) (w 0x15ce0ad873d100d 0x195209ac135110d 0x57a2bac23d0922 0x19c0a3415f80e6)) (q (w 0x39c07085228aef 0xed22bdc1a302d2 0xb9c29e85630582 0x24617580908583) (w 0x57214fc29f07ed 0x26428b43f781fe 0x1f42914099863e 0x3642f240818102))))) (q (q (q (q (w 0x21342e0817f063f 0x35406885228afb 0x1704040857a81a3 0x15f406885e502fe) (w 0x5ec18f40d181c2 0x13b2068c0d10c0e 0xc7e0f380d58476 0x5d40bb85c10bca)) (q (w 0x1702068c0d10c4e 0x1b8a2bdc177063e 0x1bbc24b857d89b6 0x19ac11b823f0d06) (w 0x15ec313816900de 0x2040b4423781a2 0x17043038165022a 0x5d40bf817b0c4e))) (q (q (w 0x20606882370bca 0x582068c0950299 0x1364246411581fa 0x8a2bdc161046f) (w 0x12bc1de40238472 0x1b2c35686d9095f 0x198c37445878102 0xf0417282750ac6)) (q (w 0x1b2a2c4c0810d96 0x1b6443280810782 0x170404086cb0d5a 0x17942c3860702f2) (w 0x1bc22c4c5890de2 0x1ab436c849110e6 0x17042c480810d96 0x17942c3860702f2)))) (q (q (q (w 0xef405380fa8b0f 0x5940cd80270b13 0x20436581690b0e 0x36404086cb0782) (w 0x163e2c380d50b0e 0x17040b784810c0d 0x3541de83c103ce 0x20436586ad0db2)) (q (w 0x2062c786270b0e 0x22a206ac1c30a41 0x744125454f8a9e 0x7d411741d183a6) (w 0x92e039815c83a7 0x11cc34984db0ce1 0x4242b9868a88e7 0x15ce3de85188213))) (q (q (w 0x142a19dc36d0675 0xda41d94415882a 0x31619580c48b0f 0x842195c55d0a31) (w 0xbac1da458f816a 0x1656175865d0b27 0x11760cd845d0a11 0x165e129860f04a1)) (q (w 0xef22ccc79f0c51 0x13c28b459b8b06 0xefc0db809f062e 0x57400e853706a2) (w 0x3fc293850f0f06 0x6de1e684e50526 0xa4e24983730799 0x123218bc32b0809))))))) (q (q (q (q (q (q (w 0x7d4290432b90c6 0x1ba40e1842686a3 0xb0c29c43bf8d2e 0xcc405583fe8587) (w 0xffe06580048157 0x46412a87d10ea1 0xd76039835c8a2f 0x1d42290c3890cbd)) (q (w 0x1cc26a4539843a 0xd7c1ce836089ab 0x16763d886c6873b 0x18722d1c3250625) (w 0x155433045a98c7e 0x175638284a88aab 0x1c42303c23707ed 0xbfc26a4237846e))) (q (q (w 0xd1226ac14f0b6e 0x12543b5460f88a2 0x1b7435887628c73 0x8c1d187a3092a) (w 0x3fc1ae40238472 0xd760cd88a88473 0xfca298c531056e 0x114421843f38252)) (q (w 0x164e24c85928c77 0xb022c3c4930b0d 0x9bc1c542c18932 0xb6e24882da84df) (w 0x15b21c5c4930ad1 0xf5c1354569892a 0x5ae24a816a84d7 0x10fa2b6c5750745)))) (q (q (q (w 0x119c0b5443f892a 0x15d611d875082d7 0x1aa402e802f032d 0x41e08385fc80bb) (w 0x1ea231fc4950b85 0x15406146418f1a 0xabe15787668187 0x1a62321c4950c11)) (q (w 0x111c2ed4647892a 0x32c33b4447917e 0x32c27f464d8bb2 0x194633c861d0bb6) (w 0x4f409b80570299 0x176c1ff868c80af 0x4de30e86b50cf2 0x536187820b0871))) (q (q (w 0x18a2187c5a90799 0x6da1ffc6230f5e 0x17541ff41b786d6 0x172429f85a48bab) (w 0x14fe30e86230c52 0x1a8a187c30f0c39 0x15c0a4465d85fa 0xdf615a837c80af)) (q (w 0x197e01987d50661 0x175214cc1f50531 0x18641c687dd0b32 0x12aa2ccc6270c42) (w 0xd8c31282db0876 0x188430c838d0c56 0xb6c31244ab8b32 0xe3431583630876))))) (q (q (q (q (w 0x1c922ccc6210c32 0x14c07e82550376 0x212c17e86130982 0x188c1b185610862) (w 0x18542cc848d09e6 0x17ac2c1861b0676 0xe343158491071e 0x12ae25586210c32)) (q (w 0x4c30c84370a55 0x1802004c009001e 0x1d8c31085bb02de 0xe32004c3910012) (w 0x21a42568897116a 0xdec1c481db033a 0x12b43b14013877a 0x200c2fa41db833a))) (q (q (w 0x79c31f44378202 0x1fcc21b868a8a57 0x66c0098240886f 0x70c22545998046) (w 0x175601182408b77 0x1212235c46b0ced 0x81c3a846018446 0x12d230dc25304aa)) (q (w 0x5742f9804704be 0x24404781e30072 0x1db407887830046 0x1334287848d0976) (w 0x17b42ac852f00e6 0x2dc2f5860b0bee 0x1cc30340398116 0x18ac1758292808f)))) (q (q (q (w 0x187201cc039008e 0xfd401c85fd008e 0x1a4a01cc48b0116 0x1a02023c695078a) (w 0x70c392408f8b22 0x2de14b80988123 0xf32078c2f90b05 0x206c42742938e26)) (q (w 0x15cc210411b8236 0x12d617c859a8843 0xdc225dc2fd0829 0x70c397872509ba) (w 0x9540a143719046 0x5fc00a45598616 0x29607080e7014a 0x164624983690799))) (q (q (w 0x59c07381290a45 0xbc291459b82d2 0xd4c2cd81650252 0xac44085228bef) (w 0xd4c2cd85f702c6 0x8062b9820082c7 0x87401183530421 0x15ce10e82108a47)) (q (w 0x124436587630de1 0x1b642be859b8932 0x1cc01186830d5a 0x148c313866b0b82) (w 0x148c0f384ec8a47 0x8160118573040a 0x136437784950919 0x1704040824a89db)))))) (q (q (q (q (q (w 0xc7e33584ed063e 0x94a127c575049d 0x81418f84ed81fa 0x8143df8250863f) (w 0xc7c31387490252 0x8f43a8431f847e 0x51611081448a47 0x32c10284ed0a4d)) (q (w 0x189c04080230d06 0x20618f85e502c6 0x20435686d90b35 0x78c1d084fe8103) (w 0x58e24684f303c2 0x19ac37181ab077d 0x20604080230d06 0x2020f0c12b0f09))) (q (q (w 0x20635686d90b36 0x10d2061c0c302cd 0x1782102c3290646 0xf842f1422189b6) (w 0x12540398220863f 0x14c2f380230ba2 0xb9418f85e88653 0xbe41de83c1071a)) (q (w 0x178a18fc5d70bbe 0x17a4040843d05b6 0xf643ef85788743 0x175c2ef83a103b2) (w 0x17241e083bd06c6 0x179c18f85a10652 0x7642cc852083b3 0x175c2ef83bd0782)))) (q (q (q (w 0x177c15d83c083b3 0x7661de81d90bae 0xc7e1e082bb0779 0x171a194c5d70bbe) (w 0xe3c10285e90362 0xbc409c87630bb2 0x123425883bd0ec2 0x7642e985d70bbe)) (q (w 0x6c619485e7092a 0x17a42ec82990b8d 0xbc43b18761071e 0x8c2e885d70bbe) (w 0xca42f381d90ba6 0xf041de81b10102 0x9442884fa8363 0x70c12d41d9909a))) (q (q (w 0x7d40f98370840b 0x146410284f30aba 0x6fc040425b891a 0xa6611188ba837f) (w 0x1722178c387090a 0xca62ed81d90532 0x10d4056820707f1 0xdc6011830b0662)) (q (w 0xc3419880c709fd 0xe3c25d8616871f 0x174404085d303ea 0x7ac25d8478871f) (w 0x10f41c7812304a6 0x124c0ec83710102 0x8c2f385db0bd2 0xcdc20883b08247))))) (q (q (q (q (w 0x141c23683af0756 0x162c2bf853d087a 0x48a1b8c49304ea 0x176c0ec85c905e2) (w 0x172445d823d0652 0x13ea091c5db03b2 0x46c024884f010e 0x13ea08dc12305fe)) (q (w 0x12fc0a080250092 0x46e2ed811b117e 0x173c24c80d50bc5 0x4a42e981f501fa) (w 0x59c01185d10102 0x179a091c5db00fa 0xf0c3a285cf107e 0x17a417e814307f2))) (q (q (w 0x12a419d84c10aa2 0x8c2f085d30ba2 0x13ec0b3812901fa 0x17641b584990246) (w 0x9427d807d0bb6 0x48c07083488247 0x46c2ed85c7117e 0x7d427e80808247)) (q (w 0x17840d5822f03d6 0x141417e822102aa 0x8c2e8848d0982 0x176408785db0932) (w 0x8f43f242218236 0x76411085c885e3 0x20cc24442218246 0xda41d685e90532)))) (q (q (q (w 0x158c2e7822106c6 0x17642ed849904ea 0x48c0ec85c90236 0x79c14c85088443) (w 0xa660a785db05fe 0xca62b1853d0b29 0x19e219dc1b10bb5 0x5dc366436b8932)) (q (w 0x18da1c7c6290b86 0x139432843a18046 0xec624b83b68757 0x1592169c49905a5) (w 0x1244376841b0b32 0x106c11f84990d92 0xefc0e18646877f 0xa743d088968787))) (q (q (w 0xdec1c4838d0546 0xf041de86910d12 0xa761df81c30786 0x81c151c1db0c81) (w 0x8c14e82510a9e 0xf5c15d42078376 0x12b414ec3c1077a 0x81e10382bb8746)) (q (w 0x1e8c22e860f1151 0x8c10382d30916 0x124435942078376 0xdee24c86c885a7) (w 0xe2639286fd0fd9 0x122a0d8c0cb0361 0x1cd41fc42bb8576 0x83a1bcc02306f2)))))))))) (q (w 0x8c307820f847a 0x190c0b78238877f 0x2a431c886b0a56 0x10cc1fc821d0162) (w 0x81c01183bf0c8e 0xa98576 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,4722776342873476685846),(3,125356406571143),(4,9335065932719830728737),(6,125356406571147),(8,125356406571155),(9,139104932864173),(10,657604719695413264),(17,183),(18,10671497351),(19,14026924169),(22,711654513233231905),(23,1171591),(24,13577920650814249771098),(25,1720455),(26,747680011046158471),(27,1396198905330753591),(28,76170591488721166876925969),(30,106665178554522),(31,7674750842310646415500),(33,62871522002217068389302406),(35,102262299713594),(36,14698143891),(40,120407194755214),(41,46),(43,66498963696977144620155026),(46,106664104706191),(52,1103514961828012178),(53,990887036314665105),(54,62871669594184056575180936),(61,8965991420965225054342),(64,1982578),(71,100063276458038),(72,11142315362309506523183),(73,85222285762590),(75,777482566437148365988521435162),(76,16617236399593237087901235419493253126),(81,111611101692043),(82,5866744738157469376545),(83,121508115734677),(84,837767947585855535),(85,14094393491),(91,136128400686889749762659555718424179056646),(92,616564261504849560192244039702),(93,873796744135131270),(97,54407528654423566593441931),(98,995394484165582994),(104,990906827523915921),(106,4722848400468722704410),(107,716156463526002742),(110,1026942225236975816),(111,12765583798204147130397),(113,10671562887),(114,10551974491763392094230),(117,107214598815896),(119,138553498378336),(120,8412728729038447198353),(131,8264843959346414444571),(132,86446239720617418101612566),(133,10671595659),(136,122407096840672632358789126),(137,94904624852840169098043423),(138,1288114707659669518),(141,1008926723255050264),(142,1139547061408399532),(145,8264843990136363687960),(154,68916815340722098231558300),(155,4543799549296868539339439805825056),(156,1026944424327389378),(160,120407194738827),(161,8966135548799832473746),(162,99516339667084),(165,9335174031210213441708),(166,133605830910099),(172,133605830647955),(173,1288047087694594070),(174,1288047087694594062),(175,10551749296938616537105),(176,1288046537603203086),(177,316942875637783676450943189006),(181,138554706436184),(192,80273610948643),(194,2170465435547780508135207559380998),(196,194621209395299),(197,6715331001493094449206),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,123157383094368),(202,14905419600110310195234),(203,873793445264703622),(204,873797843311214726),(208,13087703212),(209,87421711663243),(215,133603750527158),(216,1013393482733314071),(217,1491111),(218,1657393389329195085),(219,21269676413706892252499262635289862173),(223,124259512238194),(226,563003285842886688),(227,10994736874783114616842),(229,12483657899),(230,11544125578),(232,1414190210337841178),(233,11437499272096353927190),(236,716158662616424472),(237,16980385965),(240,14698143883),(242,6288294709540321106910483858055195),(253,14020088509751603503133),(254,11289920813158069854226),(255,11289920815357093109778),(256,316950433453410719727190704162),(257,8265123232005697019962),(258,174245343221420068151800719575267477307423),(259,8657428523),(260,1657391190238830609),(262,8966135553747634798738),(263,1121529360605954227),(264,1089971177462849682),(265,102266662166586),(272,8264825971883792146456),(274,12550750235),(280,8966144564246968025238),(281,120409074057373),(282,16980345041),(283,4722776342873476685838),(290,7505387856700126030729720984199195),(291,11585037196439035723823),(293,10551749296938616569873),(295,1026923531324309657),(301,21270183498708504413061611276076335135),(303,117570471175457090184601610),(308,32040223946946570214768650),(309,1135044011537178824),(311,9335079442422825541786),(312,119860459298954),(314,3383424),(315,14794739153262386675778),(319,16980582613),(322,179225227747334),(325,133605831172277),(326,13208337187767570735142),(327,125359426797762),(329,5313238810062257618976),(332,9335061391178662666264),(334,16711950530),(335,1908886),(337,139103321940148),(342,1486308278656393226),(343,9335169527060628930733),(347,15906472108),(348,4237315833064303522959802078134545244209348674),(349,2064513),(352,226505905512480),(353,923349533773119624),(358,981872140075745370),(361,16913031297),(365,68727262240860),(366,986372990857011343),(372,1720521),(374,12765561280206010277919),(375,2089335797133173826439968242941962),(376,136900741627928),(378,1843345),(379,1026944423119003793),(380,15101141137),(383,1008893188151312417),(384,102815948316811),(385,194621209362531),(388,873796744672108682),(391,623989487689222133035544346654),(392,601707171482019217629267410998),(393,1089990970819895442),(395,576519582752784426),(397,136905506963669),(399,136904500322498),(404,15201256597817649266705),(405,576490992228941846),(410,9335151502766045298844),(413,10201333784),(417,111060204527687),(418,2072820),(420,10671538321),(422,1558296054712647754),(423,1558296054712647706),(424,4722884429266077171738),(425,12550660243),(426,133055739748507),(428,1135030266232520905),(429,8117553796212875042955),(430,1089973926376087722),(437,123157517180982),(439,122408351372412926619615298),(440,309521584070576433661741383713),(442,2515266406971510306941989988876316),(443,4722830383870988599310),(444,12483715231),(445,15033442410),(446,1026941124986773643),(448,8412710713539151020189),(450,2029367045683685826574),(452,34760565385583352403583018),(453,563003285641101341),(454,9335079445721964413122),(455,9150593953747551846433),(458,9335079443521531822237),(459,16712106184),(462,76170591763467142023053466),(463,12987070831177366765585),(464,16644243600),(465,16913465473),(467,114362766467207),(469,4543710409150452314871843418161184),(472,12987052816778656350240),(473,12987084341976316444704),(474,12987084341976316379168),(475,12987084341976047943712),(476,56220437682920203387068467),(483,262474119626695491017844785186),(484,10551974489564368805902),(485,1693419988130209817),(486,576514084792041504),(488,1657393390470127719),(489,76169041687463665823301664),(490,15235186860),(491,2040037),(492,106665178554525),(493,139104530112690),(496,8389484624),(505,842260551895662620),(506,1008893188419747873),(507,10551803340134145040398),(508,102266796662930),(509,74960116147105199498666038),(510,114912455286937),(511,13873068523007180177438),(517,3689727158896883720198),(519,67705712670180088998838368),(520,309521583849251543470790049826),(521,1094498968359354550),(522,576524531696025650),(524,74959267587867864047075448),(528,8590786640),(531,70371898638374),(533,1396179110363324454),(539,8043618172539943247899),(543,8121016408),(545,16242131145),(546,13060772240176380764199),(547,8264852999535111446559),(549,576493741612023834),(550,2515308503280075497729613917339700),(551,10671472775),(553,16980533429),(555,819734300173066256),(557,9297870667660967288857),(558,16980582581),(559,1139547061408858292),(560,1117027414004367540),(561,1008906378531954727),(562,1135043461982617780),(564,102815008792721),(565,8043618185727237677083),(567,70376865300568),(569,11142671190115408535566),(572,945855989319712920),(573,5829855704675302826007),(574,601692661014597148005957599258),(575,100067638911030),(576,8412728729037776109725),(581,16913268865),(582,3539072),(583,224305204486150),(589,14351864145614343323654),(590,13651153631026661179442),(591,14499438098204019736582),(592,14647012050793696149510),(593,14315123789751604543522),(594,14942159955973048975366),(595,15089733908562725388294),(596,3440768),(597,1013431425616298014),(598,195),(599,125359426650269),(600,3547451),(601,139100771524753),(602,1026944424797028497),(604,120960977551507),(606,91282164359977885575274510),(607,702645114417979425),(608,576511335945879578),(612,3514649),(613,3547417),(614,576478346570022926),(615,3383583),(616,120407194779787),(617,2547999),(618,554643082094090383697098563606),(619,14315123807345938333762),(620,3547423),(621,576517380843626510),(622,122406174417886809864421391),(623,11543978038),(624,120960977158283),(625,134156727894235),(626,576514084792107040),(628,4722848401019082522671),(631,102266662387770),(632,98967590518814),(633,3547439),(634,3186995),(635,708167595791243854139286085654),(637,684627416971264024),(639,70372435574806),(640,1135030266030686301),(642,3547447),(644,16980541612),(645,3408000),(646,13208332681418425950255),(647,3506304),(649,80273610948709),(650,16980541611),(651,125356876226717),(652,3473536),(653,14942313105852063088706),(654,711649014735487006),(655,80273610948710),(657,16711975083),(659,576478346570055702),(660,563016481593065532),(663,576514084523606048),(664,1090001415643291830),(665,316941969902793790644325449754),(666,3416411),(667,3514715),(668,15302287531),(669,4722884455657577693222),(671,9150593953748088913950),(672,3514721),(673,80273610948714),(675,576524531696156754),(677,824246152782233734),(678,16980287659),(680,3449191),(681,8264857502583775559738),(682,1008892088638881825),(683,9150566928848098377817),(684,73450582456298424442765458),(685,68726658187306),(686,3481963),(687,1302675),(688,227),(691,4722884429816101527578),(692,8121016400),(693,136355885244595),(694,16912842881),(695,986395533261389980),(696,3416435),(698,15302221977),(699,8117274542246028517515),(701,576477796478664718),(704,1693419988130259032),(705,8412728729038447247554),(707,12987070831177367224352),(708,8301845566324644954248),(710,1396179110363324438),(711,1089987120515678387),(712,563003285842821152),(713,1585320401322639377),(715,12550815916),(718,123153020641376),(719,1228935),(721,1103514964244193426),(724,9298167939323516395550),(725,133605361016971),(733,4722848401019082498074),(742,87421510361227),(746,16644472984),(759,125356406628524),(760,1135030815786868892),(768,16980345013),(775,16980582643),(776,86869808095262),(779,945855987910377618),(781,133605965127834),(790,1896078671618916402),(791,990912328639144093),(793,13355929156955920621615),(796,136351522848897),(797,1139547611231699154),(798,981864992377716826),(800,139100771745964),(802,5829855740962542395422),(804,282270278373146871828672757766),(806,8043600154838469697559),(807,133605831188693),(809,133605831123122),(810,138550546104444),(811,13490110601),(812,136900741677086),(814,12766097227253968789533),(815,945842793569402910),(846,1134987379708313724),(848,1711436585058926652),(849,12765709898993713274909),(866,123157383315552),(891,1360112928807968785),(893,120960977617035),(896,1117015863091576921),(898,3449209),(899,981886980193509403),(905,79171683098705),(906,711647912471961630),(907,120960977551387),(908,3481959),(912,1026937277300359313),(913,1657384043413250121),(914,1360143716006092842),(915,202318260527184),(917,9298167905236373741599),(918,9298276039463032750258),(919,1360145915297783822),(920,13208386729564038815782),(921,8965991420966902775942),(927,87420973473838),(930,1139547611231568050),(931,139100771680409),(932,10671571097),(933,10671562894),(934,16643866729),(935,87421443276936),(936,15302295723),(937,3449143),(939,1008886590141939808),(940,837749804301860922),(941,6862904954082770862138),(945,139103523578050),(947,16980345005),(948,139102919434394),(949,136351522848888),(951,8264857497636577525856),(954,14765744323),(956,819735405792378934),(957,87421510402187),(959,9335079443522806939842),(960,777502516148277351237173575727),(961,3514655),(962,10671571083),(963,12550660235),(964,6899902026120527134774),(965,87421510426771),(966,2072805),(969,842260551895662682),(971,202324166287467),(973,1139547611231699122),(974,9298276038910189863029),(976,139104933011688),(977,16644833409),(979,1612355193964904486),(982,711631969956159518),(985,16309248135),(986,8265123215508995563547),(990,3481969),(991,1400970),(992,123159598211216),(994,136351657074840),(995,3449203),(997,981884780365078567),(1000,12550840474),(1003,13872528070710057959509),(1004,837748149664858128),(1009,1396172513025056790),(1010,98967590469656),(1011,12081004650),(1012,10671538311),(1014,108203104088588605979025455),(1015,8264857500385557954656),(1018,1950117466483318798),(1019,837769589873303595),(1020,67707889381477186628796509),(1021,12081004646),(1022,47153494062834282639663137),(1023,16979501149),(1026,3416427),(1031,1630433370859986986),(1034,1646742),(1035,133605361270938),(1038,10671571079),(1039,873792346222944394),(1040,10671538323),(1043,1843410),(1044,1302663),(1045,1843405),(1048,16309248150),(1050,819734300642762767),(1051,87421711753363),(1054,563003285842837578),(1056,1914089222441812010),(1057,1630371791766306890),(1062,87421711687819),(1063,120407194837134),(1064,10671595667),(1065,1228871),(1075,1612355193965133894),(1079,960671695881713977011655163933),(1080,1396146124410445865),(1081,1139536065151385745),(1084,9298276025712023183453),(1085,679959),(1086,9298140900131283918875),(1087,12550619187),(1092,680007),(1094,14094164121),(1097,995412625906122888),(1099,133055538430150),(1100,13288857753),(1102,133603213615258),(1103,1135026959979126877),(1104,12550815915),(1106,13577938632224927252510),(1108,1089973926376145066),(1112,120957890175124),(1113,119858848432218),(1115,13097638680886774136866),(1116,10671571089),(1119,711654513232846881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c12081db0e8d 0x8fc2c784788163 0xd1410f80b10c1e 0x2a615d80230152) (w 0x2a410e82a306f1 0x2c3df40a98576 0xd1422e88a900d2 0x183c107860f0046)) (q (w 0xaec01180a90f46 0x2c621c80808153 0x9420edc6f70b7d 0x6bc3b1420f9142) (w 0x1e34011819b055e 0xe8c05487a3041e 0x14241118638835f 0x1d8a0d7c3a3035e))) (q (q (w 0x11740d0821f8f1a 0xc7a0d0c56d035e 0x6740d7801305a6 0x105c20040138342) (w 0x13ac2ce8389100a 0x1b1c3cd87250102 0x2a410384990ac2 0x122c011836b06f6)) (q (w 0x922009c1af0026 0x202054c25903e2 0x1cb404041a18e8a 0x4e0098052835f) (w 0x1082103c17f09f5 0x219c34942398026 0xad41c0835a8493 0x7d40ee832a8547)))) (q (q (q (w 0x1392157c01306a2 0x4c1a0846f0ffe 0xb4e32286288577 0x202185c30b0101) (w 0x1164040431f88aa 0xd6e21880808657 0x11821b5c4350101 0x1ccc04043798846)) (q (w 0x846211821086f7 0xeda189c4230625 0x4c1d943898026 0xece22880808747) (w 0x11b21dbc01308e1 0xc1c04043bf8026 0xf0e2178080860f 0x1072200c013083d))) (q (q (w 0x4c1da44178026 0x82e1058080876b 0x20220dc0130999 0x4c3eb441d902e) (w 0x108600984e4883f 0x14ca217c01309fd 0x108c44b44318026 0x9d600982748867)) (q (w 0x123221ac01308dd 0x4c25444398026 0x1156009850a88a3 0x146222cc0130a1d) (w 0x193c04044618026 0x11be329808088db 0x202238c0130a4d 0x4c15c431b8636))))) (q (q (q (q (w 0x110e21184428573 0x202106c20d0101 0x4c297428b8516 0xc46188808088f3) (w 0x14ea1aac42306a9 0x4c2a344898026 0x12363cd80808917 0x202248c7b30101)) (q (w 0x4c1e6449389c6 0x1256211879c879b 0x47222fc42308bd 0x50c040411d8846) (w 0x125e2d580808287 0x11f6009847d0101 0x13a224cc8310101 0x4c21344a98026))) (q (q (w 0x12ee00984da884f 0x159a225c0130895 0x108c0b544cd8026 0xf6e1ed808082d7) (w 0x202002c0130009 0x56404042318462 0xdde009837682b3 0x1302209c4130101)) (q (w 0x108c13544c18026 0x1ee03d808084d7 0x11ca26dc4231151 0x18ec04044738026) (w 0x13963d0808089c7 0xd42034c42300d1 0x4c18b43518026 0x6de00981b6862f)))) (q (q (q (w 0x15ea274c4230a61 0x4c20a44eb8026 0x13b621185a2882b 0x2021aec42306b9) (w 0x186c040414b8296 0x35600980d48847 0x8da1ffc01307fd 0x4c18742378026)) (q (w 0x4de0098136861f 0x2020a6c14d0101 0x4c2dd44fb913a 0xa4e009829289fb) (w 0x58a100c0130401 0x156404041638026 0x816009820489ff 0xca212dc01304b5))) (q (q (w 0x4c1d543298026 0x20622980808027 0x1de21d5c2750b15 0x7d421744538a96) (w 0x11841e288408a0f 0x1a5424486928a13 0x187438a84008a17 0x91c10d84148a1f)) (q (w 0x91e21c84b103e2 0x37e36680df0c11 0x19c228cc3eb0e61 0x148634a86930fda) (w 0x352207c025081d 0x943bc452783ea 0x16b4295c851109a 0x14be0ba817f0c26)))))) (q (q (q (q (q (w 0x16b4298c1e709bd 0x16b41c987208a67 0x19e40b881770be6 0xe4e309867d0cea) (w 0x19d41c988730011 0x9c3a540098cfa 0x3641fe82811126 0xb2c33e86750012)) (q (w 0x17cc0bd86788013 0x19d433e8395071a 0x16b429585f28727 0x5d40bf817b0c26) (w 0x5e417c85ac872b 0xe5433c83910be6 0x19e21c9c5d10726 0x16b4004817d0782))) (q (q (w 0x19fa004c3930a62 0x8fc34282eb0ad2 0x17cc1c886790726 0x8ec23f40098012) (w 0xe4c00485328723 0x24300847e8013 0x17443b384de8727 0xff61de8678872b)) (q (w 0x16b4004839502fe 0x5f41fe40098726 0x5ec26f85d08727 0x79c2d643958cf2) (w 0x174426f85f302fa 0x5f62f9867902f6 0x79c1ca43fd9056 0x16b21cac3bd0be6)))) (q (q (q (w 0xe4e2f983950726 0xc541e082e50401 0x1a1c33986310736 0xff40be83930012) (w 0x3c4342847f042a 0x5f41c986750cfa 0x1742078c47f047a 0x3c42d681790e96)) (q (w 0xf040be42018be6 0x3642c48748862b 0x80418a80270476 0x3c42d681790ba2) (w 0x14ca013c17d0be6 0x17cc0b685d102de 0x137a013c0270c26 0x35a078c0271162))) (q (q (w 0x184c07d884f010e 0xbec0bb82a506b2 0xb2c01380090cf2 0x19d433e84810b5a) (w 0x35e0788391004e 0x38c0c587850ef1 0x5dc309883701e3 0x16b406b83c10cf2)) (q (w 0xa3a06bc0270722 0x35c06086750cfa 0x3c430940c1804e 0x2fc060867902ee) (w 0x9c1c885ad01ae 0x3060f5836a817f 0x35e33e8675095d 0xbf41ad40f1804e))))) (q (q (q (q (w 0x3c4297867882df 0x9e05f85d1004e 0x12ea05fc30b0c5d 0x37c35f40f180e6) (w 0x41e08386b481bf 0x19c433b82370c25 0x62e11d800c82fb 0x8063ab81770029)) (q (w 0x14c11bc0910c45 0x1854147c43909e6 0xa9631280230012 0xd7408f83c30cbd) (w 0x13c43a88255041e 0x8c15283450446 0x6ac215420f8f1a 0xb2e15784ea854b))) (q (q (w 0x1d5a17dc2230689 0xc562278169014a 0x18721acc0e10fdd 0x1243ab435d917e) (w 0x1d5a1c8c0250282 0x58a1c9c3591042 0x8c0048555055e 0x1ad2004c69f0d86)) (q (w 0x78a0b1c5fb02e2 0x55412f84a3034a 0x10ac2228428872b 0x12941ca85490436) (w 0x13341a881bd0382 0x33c066815101aa 0x13cc28287c70a0e 0x5460fa843908a2)))) (q (q (q (w 0x8340df80ad0931 0x4c42488310815b 0x125c27f41c1815a 0x6fc10584910ef2) (w 0x3020e0c1c1015a 0x15840e040c18876 0x49c09587588383 0x8361d586a08417)) (q (w 0x1b5a188c4090a11 0xf5c36e86d307a2 0x67c0ce878d0caa 0x1e9a0cec2750ac6) (w 0x454049419f90a6 0x114a049c06f018e 0x21c015806f06ee 0x150c0e187fb0e7e))) (q (q (w 0x65c0cc825709de 0x21c39f80bb031a 0x45605782730056 0x95e03f872105c5) (w 0x51a1cac0730835 0x95a1d5c05900c2 0x1c5c2384257833a 0x7340cd821087a3)) (q (w 0x16fa0cdc25504a6 0xfd20afc62502be 0x67421141498292 0xf5e23184d4839b) (w 0xee2100c2010a39 0x147c1e2842d04aa 0x24c2a1818d0ef2 0x2bc17e82730056))))))) (q (q (q (q (q (q (w 0x147c07880148127 0xf321dcc51d0ef2 0x14c1eb83d106c6 0x2e61f480b887a3) (w 0x188c11c83c50356 0x57c1e886130a7e 0x14c1dc80db05fe 0x24c17182e50e42)) (q (w 0x116422887830f8e 0x8c05782fd018e 0x9cc19683050616 0x2e43144093833a) (w 0x82411c83c50356 0x169430e87150c46 0x1f8a05cc6130c4a 0x8e621c815f8a0a))) (q (q (w 0x16f436381770729 0xf4641a841a872b 0x2e41ca8239004e 0x95c02982750ac6) (w 0xbf413980c70126 0xc2c182832d0046 0x8e417f83d08127 0x14c1dc839501b6)) (q (w 0x205cc0af018e 0x91402582190142 0x106c238848b085a 0x9c340808f002e) (w 0x1f1c31886730ef2 0x622a880508a2 0x8c04982b50171 0xf141228526802f)))) (q (q (q (w 0x9162a1851f0eb2 0xa9c1f4858d0a41 0x66c02982450052 0x14142a887c7100a) (w 0x10e422884550002 0xbf406380170e42 0xd5c154832d015e 0x9cc18282b10502)) (q (w 0xc2c0118093056a 0x95430a4001833a 0x10b420281f50376 0x11543d687c7100a) (w 0x184c312862308a2 0x24c15483570002 0x601182fd0616 0x141406387e300a5))) (q (q (w 0x8c30986230872 0x13dc2bb8108802f 0x1543e082e28127 0x4260a385770756) (w 0x5841a782af0405 0x9c084843702c6 0xfac43c40938126 0x148424283970982)) (q (w 0xabc34586930d1a 0x3f40ad8161004e 0x1e0c29b85510126 0x31c029845908a2) (w 0x13b4221801705fa 0x10cc1918327015e 0x24e0118001065a 0xf1422881f50c59))))) (q (q (q (q (w 0x5862a1851f0eb2 0xe9c2238095028d 0x9c0a4816101b6 0xc8c193801705fa) (w 0x10cc13e82710046 0x2bc049813d065a 0x16442ab40958002 0x12141cb887d08f2)) (q (w 0xb8c1728471026e 0x4de063802b01b6 0x25409b81610ef1 0x5c17e809304e2) (w 0x9f405784ed0886 0x419684330646 0x89423840938046 0x11c407e819a812b))) (q (q (w 0x8c00b80af018e 0x34422341378126 0xac06d82e305fe 0x121411f849481a3) (w 0x66428f83c50916 0x3440768543032e 0xbf41398271026e 0x9f405784ed002e)) (q (w 0xcb42198323064e 0x422068c0230002 0x1e5c1714137823e 0x1a8c30282a90ac6) (w 0x1404395807f069a 0x121409b83f502c6 0x4de22c853704ea 0x1402031c0630129)))) (q (q (q (w 0xb8c17283b5090a 0x9d429e87b500c6 0x42420d806f08e2 0x34409b847101fa) (w 0x13b419383230126 0x2bc17e80c70866 0x18e00b8001065a 0x20d403984570459)) (q (w 0x10e420d850500a6 0x16401f82808127 0x16603f82570566 0x67413980958e42) (w 0xc1c00b80c70126 0xc076832d00c6 0x372049c0af0046 0x1fc12b8067007e))) (q (q (w 0xfe0ce82730e42 0x169c2df825b0b89 0x19e2d785b10b72 0x1c841fa80f700ad) (w 0x9cc03183070002 0x24c057800301da 0xe5202bc19d0046 0x10e428280530fc6)) (q (w 0x5c063805700b2 0x9cc1968063060e 0x9c057800301da 0x15e0ce80230126) (w 0x95c01f82b30731 0xbb42da403f84e6 0x12f436440598b5e 0x13cc02c817700e6)))))) (q (q (q (q (q (w 0x14c22c84390a6e 0xbf402b8363007e 0x18c18380170002 0x8c00180ed065a) (w 0x108a01fc093015e 0x15e0ce83f5023e 0xfa02cc19d0129 0x3b4049805900ae)) (q (w 0x8c05782730006 0xe0318307065a 0xc00b80230171 0xe9c1618270807f) (w 0xc00080290056 0xc1c139803f0e42 0x1d6202bc19d00c6 0x11c400280fd00f6))) (q (q (w 0x2bc06380570c7a 0x9cc00180170002 0x3e4076405780c6 0xb8c13882c30052) (w 0x41968023015e 0x9cc01f87210006 0x60ce8063060e 0x70c07e82550eb1)) (q (w 0x150c28f837709d6 0x4037802b00ba 0x2bc13980c700a6 0x15c0138003002e) (w 0xc8c09c40018046 0x67413983bd0782 0xe5a000c0010007 0x3a40004017864a)))) (q (q (q (w 0x1de412981608053 0xc2c15a83570612 0xa405782fd04e6 0x1a7201fc00101ce) (w 0xb14163883d090e 0xbf41ac8271059a 0x39c1548003015e 0x1a6201fc001007e)) (q (w 0x21c051405781be 0x1a3201fc001007e 0x19e436486c70122 0x16621c83cd09e6) (w 0x6ec1e68463084d 0xcb4171825505ca 0x14c1af83630006 0x16202ec029007e))) (q (q (w 0xc19682e305ca 0x1740148363007e 0x45401f835f00a6 0x149c0df405d8002) (w 0x2ec3bc820b0a86 0x14c07e80af04e6 0x1742b0812d0256 0x407380290002)) (q (w 0x1de411c851e80bb 0x14c01480af018e 0xf340d1850080c7 0x3bc200407f810e) (w 0x1fe13a856300fe 0x14c33c84630459 0x8d2049c4510ea6 0x24c17283cd06c6))))) (q (q (q (q (w 0x21c17182e500fe 0xa402e803f065a 0xfe06380010006 0x401f80e700c5) (w 0x1760f08000807f 0x39c1ac80430149 0x9c413c82c901b2 0x416f816700c2)) (q (w 0xfa021c03f0006 0xac3b78085014a 0x21c0018001015e 0x10c19682e30057) (w 0xac00040438002 0xac19682e28057 0xb7c1ab81668057 0xae00080430056))) (q (q (w 0x58423787210ff9 0xbf413980bb0eae 0x1742b080270006 0xb640b3812d109e) (w 0xa4000803f0056 0x1c82021c19d015e 0x67413982f3002e 0x40738042802f)) (q (w 0x1b1c04885528087 0x17621c84f30d92 0xd040b583230909 0x95c192830700ae) (w 0x14dc17e82730276 0x48c0bd83f308b2 0x39c02e84bf002e 0x9c00180af01b2)))) (q (q (q (w 0xb5c16a80530052 0xfc01582d902ce 0x1752014c0430002 0xd640528199002e) (w 0x3640738029022e 0xfc01582d902ce 0x9cc05780010006 0xdec08f81cc8003)) (q (w 0x104c01984ad0162 0x122200bc0010ac2 0x1de428f85430356 0x77c0e987f68053) (w 0x79c0c5402b8a16 0xa44268617033a 0x14c1978283002e 0xaa01fc0010066))) (q (q (w 0xae31186130356 0x6ac07884890b7d 0xac1ca84f7004e 0x11443a984590f06) (w 0x93a015c43909e6 0x8ec108802b023e 0xa401f81a30c2e 0x14c14182e1002e)) (q (w 0x4063832f0066 0x15d412a4017833a 0xba4151402b833a 0xba201fc19d001e) (w 0x8c00b40438002 0x3c2578001007e 0x67417b4017833a 0x15e0ce838c807f)))))))) (q (q (q (q (q (q (q (w 0x4202ec19d0efd 0x6740064011833a 0x1e0ce8006801b 0x17ba030c19d0701) (w 0x6741184063833a 0x21e0ce826e80ff 0x4d2049c19d0b05 0x67428b4095833a)) (q (w 0x2be0ce87508147 0x15d205cc19d0e41 0x6740a540d1833a 0x3760ce837c81b3) (w 0x148a06fc19d0a71 0x67425a40e7833a 0x3b60ce84ae81d3 0x21ba07bc19d0315))) (q (q (w 0x40c254849b04b2 0x6a429381f5020a 0x2dc07a40f9834a 0x118205bc2bf01e6) (w 0x99c0d583e70e32 0x40e32d86a704da 0x40e08180230ce5 0x4161af84b90265)) (q (w 0x42642880250831 0x113208ac3d30cf1 0x4ce081836706ca 0x5cc367803f0b89) (w 0x1acc315845b02ea 0x4de0e08676826b 0x1e9a09cc5610159 0x134c0ad413b8506)))) (q (q (q (w 0x2cc446413d8456 0x40c0c241478f16 0x52e08184a08293 0x129a0b0c1030949) (w 0x40c1ba41638206 0x616081827682d7 0x135a0c5c1030a35 0x40c24d41978206)) (q (w 0x676081849e8337 0x10420d4c1030571 0x40c17741bf8206 0x786081836e83a7) (w 0x97a101c10309b9 0x40c32442118206 0x4460818110844b 0x6da04cc1030131))) (q (q (w 0x40c12d41b78206 0x8d608183708463 0x542102c1030409 0x40c07c41518206) (w 0x2de08180b681f3 0x40e21c85050459 0x10ba122c1eb085d 0x111a060c4350182)) (q (w 0x2c00b424f829e 0x93e127835c802f 0x1f1212cc02307f1 0x5c40db425b8046) (w 0x30e00580c282e3 0xf820dbc1f901a9 0x205404941f985ca 0xd54174805c84bf))))) (q (q (q (q (w 0x19e42c985ac84cf 0x19e03385a484db 0x19c01c80470491 0x21c06e826b0f02) (w 0xb941718283050e 0x1344191805300b2 0x154421c84b10002 0x11642a0826d08a2)) (q (w 0xad41af836306c2 0x76c3d640398046 0x14c2ce8293078a 0x16443f842c80b3) (w 0x1f1c01c82550376 0xbf421c845109e6 0x4268835f06c6 0x18a201cc2b506c2))) (q (q (w 0x1662d286230412 0xad41b080390615 0x189438a88a48073 0x3c4363408782ee) (w 0x19c2b180870c3a 0xfd41c3802b04ea 0x14c01c802705fe 0x4268802306be)) (q (w 0x412f82b506c2 0x3c15a836106be 0xd82033c1410073 0x7540e54087856a) (w 0x1741ce82d100ca 0x3c15a84e100c2 0x3c049835e80c3 0x1c943804065856a)))) (q (q (q (w 0x7ac2168013011e 0x7240dd80f704a6 0x10e4279836304aa 0x93a009c4510f8e) (w 0x174135801301ee 0x9541af80dd0392 0x21c17e806500c2 0x14c01182b500ce)) (q (w 0xa1c12b4013801e 0xad4007801304f6 0x4e15a841d0072 0x400982e10665) (w 0x4e2009c2b506c2 0xe601180130262 0x1a1c2038267090d 0x1a0404b86710c66))) (q (q (w 0x48407e800f011e 0x115440284390962 0x14c01180130262 0xfb42478488801f) (w 0x18d429081ab02c6 0x1a52030c5270d26 0x33403086e1054a 0x15440ae801d001e)) (q (w 0x114423887830a0a 0x11401c84590872 0x4c098805301fa 0x149c056400f8046) (w 0x158430986250c2a 0x1840fb822e80cb 0x1a4c34a80770356 0x10e428282cb09d6)))))) (q (q (q (q (q (w 0x11ca030c4510aa2 0x10e4279806102aa 0x19400780270072 0x3f40298023008a) (w 0x4c007c12b0262 0x7dc0cd81968027 0xa3201cc22b083e 0x534056404587e2)) (q (w 0x158c1ee841680c3 0x5ba032c275084e 0xd9c04c40678876 0xe8c1c482970032) (w 0x13242a080f501e6 0x8ac09e804b0a06 0x12e0658175070a 0xe2400c810d016d))) (q (q (w 0x3d40ad83c90746 0x5d426487830a82 0x109421840198196 0x6140ff810d06ce) (w 0x130c26284f50336 0x6c04d8321017a 0x5d407a80f30536 0xe4112401b8432)) (q (w 0x43400f8367052a 0x56c1e483a30712 0x131c26584cf0a8a 0xedc11682190036) (w 0x642c285030796 0xd040ba80cb0096 0x6e14f84e48033 0x8ba01cc2070029)))) (q (q (q (w 0x6ac213404b818e 0x1dd41c3856e810f 0x25e07e84c08127 0x2662f381750c51) (w 0x14c21c815f0c05 0x93c25f8349018e 0x8c013817b074a 0xd0428380c08137)) (q (w 0x4243ac80c70002 0x214423480250692 0x2943f440b78216 0x42c05b80c1802a) (w 0x8c013817f10a2 0xb4c21f8622816f 0x26c05b809902ea 0xbfc0f386588133))) (q (q (w 0x26e04c8175074a 0x147c032c0650ab5 0x1f9c32a81c30812 0x2de02981e7001a) (w 0x68405b831f06d5 0x407082590a0e 0x90c0128349018e 0x214408580c0816f)) (q (w 0x1d6c2fa40c1897e 0x9405b816707e6 0x9c04d80c1010a 0x2640bd817f0046) (w 0x5a40d180a4810b 0x8c0a880268133 0x79c04282f08137 0x1302052c3a505fe))))) (q (q (q (q (w 0x102c0a985810632 0xebc1d682e70042 0x15a41f284bb008a 0x9d42bf81ab07d6) (w 0x902022c4510aa2 0x2de05280230102 0x306111821d06d5 0xe9417f82210ba5)) (q (w 0xbf404b40dd810a 0x37412080c10fa2 0x17a41b48023014a 0x21408d85d9016e) (w 0x96c3f24097874a 0x17a205bc085014a 0x2dc10a82350532 0x172405285e7012e))) (q (q (w 0x25e1d280850b96 0x2961d28123097d 0x26408580890071 0x25c052885103b2) (w 0x21442074039810a 0x1540a280c2810b 0x1560b2816706b2 0x45c3ab802f0629)) (q (w 0x15401c808510a2 0x17343ab40558072 0x9412183530aa6 0xdb4266847c810b) (w 0x41c35a85fd04c2 0xcac19a40978d1a 0x25c367800907b6 0x1a340838023004e)))) (q (q (q (w 0xe440c982590072 0x5a4063800b010a 0x17f40bc85b700fa 0xe4c01c833b00aa) (w 0x17f40bc85b7004a 0x2601c833b00aa 0x119c1d0400b85ea 0x5e42e140258016)) (q (w 0xe419d829d0c12 0x3b401280090016 0x16ca004c4ad0012 0x40a005c61902e6) (w 0x3ac01f402588c6 0x8c012403f8046 0xfc30e80cb00a6 0xe419d8023004e))) (q (q (w 0xbe425540258012 0x79c2cb403f877a 0x8c421785f503d6 0x9c0658057026a) (w 0x14c2fc85ff0bda 0xfc0b686050046 0xe419d8009049e 0x93c17c83bd004a)) (q (w 0x3b2012c009004a 0xb401c833b0016 0x26004802505fe 0x209a005c19d0a49) (w 0x18c12840038006 0x2411d81e7015e 0x9c0a880ac804b 0x144c1ea84ef0046))))))) (q (q (q (q (q (q (w 0x1c008800d0302 0xf5411f81ae805b 0x1143fd403980c6 0x26c01c80d90ed6) (w 0x144c0c0802d1166 0x3400380110d8a 0x9411d84ef09e2 0x8c01380090006)) (q (w 0x14a2003c05303ce 0x31c116400d84c6 0x960d5819f0023 0x802016c23b0011) (w 0xfd400480d3002e 0x10201cc003000e 0x3ec01c80070cae 0x167a01fc0090072))) (q (q (w 0xfe004803f01b6 0x1b3c2e281770c55 0x15611f8008808b 0xe600480db0071) (w 0x16202bc1e10329 0x154401285bd02ee 0x10e422885630a0a 0x8c013838f04ea)) (q (w 0xc003805300aa 0x1541f086c880ab 0x12ec02940598006 0x8c013808d0d8e) (w 0xc00380550b6e 0x1fd421c405580b2 0x1d9a02cc6c90d1a 0xae320802b014e)))) (q (q (q (w 0x16dc029807300b1 0x1b1c07885b680b3 0xac02c861c80fb 0xb401f8055008a) (w 0x16600180070012 0x16d41b1810f0981 0x16bc0a884990ece 0x9c0bb85b90b4e)) (q (w 0x7a4029802b0046 0xb402c833105fa 0x1c02a80450072 0x83c004803f0006) (w 0x1c02a804507ea 0xb8444c40078006 0x1e00480070e96 0x260c8818f035d))) (q (q (w 0x2052013c0b30625 0x664004402b8086 0xe62248056805b 0xbc02d80b30a85) (w 0xbe3a5888d0e92 0xfe37087270dd5 0x10e238887b0981 0xcc06980170a85)) (q (w 0x21c40e340178662 0x8440b084a309ce 0x1334054804d04ba 0x3fc06780cd06a2) (w 0x1160fa80e507ee 0x14c4388025078d 0x10b43f38441039e 0x5c17e823b082a))))) (q (q (q (q (w 0x1a540fa80450c0a 0x1a0400386d50c96 0x136401786250046 0x1bac21c84b10a0a) (w 0x154422a8571047e 0xd5412a404588a2 0x1bb421d848501a2 0x11542b8849d082a)) (q (w 0x344128404d85fa 0x1bac00b804d03d6 0xefa00bc045047e 0xe2c0fd8337037e) (w 0x15fc003864b087a 0xde2026c2750b16 0x94428a854d0476 0x7ac0f7804d0dda))) (q (q (w 0x8fc37580230d02 0x15600b8605008a 0x10ec19882fd0829 0x94c02f8515103e) (w 0x2ac034405784a2 0xb3c27440598ad6 0x15c02c8483090a 0x3402640578046)) (q (w 0x15402b86ed06e6 0x1aac02280170c0a 0x2b2006c23f0dd6 0xd8c44f8605017e) (w 0x1bb400384210716 0xcf419b818a802f 0x15243768017036a 0x16fc1f181890966)))) (q (q (q (w 0x114407885630aa2 0x1a0436a81ab04ea 0x1bac01786250046 0x1d343708561001a) (w 0xfa00bc053047e 0x158c21f80430752 0x2b435d810f04ea 0x158437080170d2a)) (q (w 0xbc3128023000e 0x36006823f0dd6 0xccc18682890a85 0x9a200bc0130662) (w 0x1894260883d021a 0x44198834905fa 0xce419f85bf05ce 0x7141cf83690b22))) (q (q (w 0x342f180070daa 0x1a0402986e10356 0x10e428282750a7a 0x79c3f3402f8046) (w 0xfc19485be807f 0x1c01786ed08ba 0x4400b402f84ea 0x10e4282802f0d76)) (q (w 0x1a0402986e10356 0x342ea80118046 0x10bc050844a802f 0x11dc26281bd017a) (w 0x6e40b581850072 0xedc14b82bf063a 0x3d41d883a30796 0x131c29e857f01e6)))))) (q (q (q (q (q (w 0x192c1a382750682 0x1bac02980070daa 0x1a0400685e30022 0xbe00b82150046) (w 0xedc14d85070265 0x3d42c383a30796 0x9d4263853d0afe 0x1c36a802f0d76)) (q (w 0x1bac1a080230d02 0x85400685e30022 0x28c3124017802e 0x1b5432586bb0032) (w 0x4437580230d02 0x1a54302800d0bc6 0x6412282328033 0x8c34080170d2a))) (q (q (w 0x20a42a140178c0a 0x18944288165022e 0x181400b80c70196 0x342f180230d02) (w 0xe2c15d86ec802f 0x443758341000e 0x3600685e3002e 0x5e00f80210911)) (q (w 0x1a12008c0110d91 0x19da00cc67f087e 0x18c433885f302e2 0x13e2010c6790cf6) (w 0x85c04e81fd0406 0xe61b48042805f 0x20ac07683230735 0x12b40638331077a)))) (q (q (q (w 0x32c11f85d2807f 0x405d80b08087 0x1fdc2ad8686808b 0x1b22026c08f0d02) (w 0x814373400d801a 0x7940c181ab0da2 0x70c02681f50a4e 0x10e427984510ea6)) (q (w 0x1561c38486809b 0x2e403682a105c5 0xdfc02e838300de 0x1542f9810507ee) (w 0x1bdc20382a90b5a 0x19fc0478509080a 0x13cc22c87830386 0x24c22a88050872))) (q (q (w 0x4c0a78023009a 0x16f403582b680af 0x180c37b838700aa 0x3f407f81ab0ed2) (w 0x15c0fa852703ca 0x13cc22887530386 0x34011804d0872 0x9940b0851080af)) (q (w 0x1dc03a809d03e2 0x1408984fd03a2 0x11ac0be8509027e 0x19fc31880210cee) (w 0x10e425881c3029e 0x792010c023000e 0x7d429381130f96 0x11d400380570042))))) (q (q (q (q (w 0x1d4c27984b1009a 0x70c01184510872 0x203c1af4021801a 0x2b2026c38700aa) (w 0x8402ac5610046 0xbc27e405780a6 0x53c0be800501aa 0x8c23586770c62)) (q (w 0x15c0298021001a 0x860e18426800b 0x10e427980910e0d 0x3541138426805f) (w 0x70c002802f08e2 0x1c02b8053001a 0xbe17381a8800b 0x15e35c80390dcd))) (q (q (w 0x9b202cc1570975 0x2c142405b86c6 0x522005c0cf019a 0x8bc03b81f703de) (w 0x10c22887530836 0x14641f78699084e 0x154434a868f0a42 0x8c33881ab08a2)) (q (w 0x16434940438d26 0x16600280230ce2 0xe434d80810425 0x1a34056868b00b2) (w 0x1a4c07885af0ac2 0x14c02180230ce2 0x14c0d5822d000a 0x11443a986710d26)))) (q (q (q (w 0x1600380050046 0x12021c00b0f4d 0x67425b40058006 0x1f640b3405980f2) (w 0x22c14780050c2a 0x3f445c80050c4a 0x17e308862a80bb 0x13cc00282370c29)) (q (w 0x1a6029800d0872 0x141411681ab0d25 0xd2406380530872 0xc0c0e888b680d7) (w 0x13c18b8403079e 0x109c00f8059034a 0x7b40f980910e5e 0x149c0e180d5030e))) (q (q (w 0x14029806900d6 0x201421c84b109e6 0x3402e808b08aa 0x17ac07c81de803f) (w 0x13cc02981c3009a 0x187c22a88050872 0x1430a80fd0c1a 0x13402f850e809b)) (q (w 0x3400282750ac6 0x14a026c01f00aa 0x3402680550a4e 0x82a026c0050c2a) (w 0x1243ac404f9052 0x4c02781670112 0x3f401b81648093 0x141402480378a4e))))))))) (q (q (q (q (q (q (q (w 0x154029800d0872 0xe7c3734049809a 0x102a026c1ab08ae 0x164c160801706ca) (w 0x14341ef829103c6 0x8c02385210d26 0x13cc22c854104ea 0x1a2c34784510aa2)) (q (w 0x141402980370b5e 0x3401b868d0872 0x7c21c850500a6 0x50a00bc0690092) (w 0x59c0b481590002 0x7c0378472803f 0x13cc01180530ac2 0x5e00b80690872))) (q (q (w 0x123427180b504b1 0x12e445c805a803f 0x1de201bc023024e 0x1430980371052) (w 0x70201bc0130046 0xdc1548317011e 0x1fdc00684590a82 0xde00b802300a6)) (q (w 0x7c4123834b0499 0x6da023c4390962 0x11c0ca81d30222 0x1424202840d0556) (w 0x2014318867b011e 0x19fc0d681a708aa 0x8241a485ac808f 0x7c00c868507f6)))) (q (q (q (w 0x8c33f80050c26 0x1a1c2048064800b 0x1fdc0108047000a 0x158c006856100a6) (w 0x19e4338867f04ea 0x5c01b80230cee 0x6a002c0070006 0xac25540178002)) (q (w 0xdec00240198776 0x7e09780048037 0x12010c12d0009 0x47c002402b8252) (w 0x11e08c8004806f 0x12024c1250009 0x94c002404f84a2 0x1663c4800480ab))) (q (q (w 0x1202dc7470009 0x1e1c002405d8f26 0xf601e800480bf 0x12032c7d10009) (w 0x1ec002406987b2 0x1b604a800480d7 0x1203bc4db0009 0x73400240798b2e)) (q (w 0x2060a6800480f7 0x12044c4fb0009 0xc04002408b8966 0x160428004811b) (w 0x27404f808f0859 0xcc0044085819a 0x2618580610516 0x24232846d0df5))))) (q (q (q (q (w 0xce14584930616 0x18633f83110d0d 0x9e198827f004d 0x1a0417384090351) (w 0x18434040918cf6 0x57400e847080c3 0x147a00ec4590f06 0x118a049c01f001e)) (q (w 0x152026c7cb009a 0x3c42e1409581be 0x1da04bc6290dca 0x11ec2174095812a) (w 0x26622887530452 0x18ac37380f10b89 0x75c08e409b8d0e 0x19404a409d88be))) (q (q (w 0xec0d9803480cb 0x15c17a86c6806b 0x16f42f080350126 0x11c406580c70496) (w 0x11643c1815d00de 0x2a01dc0fd00a6 0xa43f682910302 0x167c23087190a86)) (q (w 0x11c4063801f001e 0x11643c1815d00ea 0x214c244400b81fa 0x6ac063803f001a) (w 0xec07e84710016 0x188a005c05300ca 0x3e029800b0976 0x3c03781f905c5)))) (q (q (q (w 0x11842ae88430552 0x1224141862b0f5a 0x2c31181ab0c4a 0x22c2f0400b80a6) (w 0x6ec213400f8b7a 0x7e0d582fb00ee 0x11c412580cb001e 0x14c21c84d901fa)) (q (w 0x3c00f8622801f 0x2e02980650016 0x142401382bd0559 0x1dc0dd809d062e) (w 0x1a0433f808f05f6 0x2140a5852d018e 0x1d422887c708e2 0x18c421c84d902ba))) (q (q (w 0x14c0058613003a 0xf9a007c06501fa 0x77420082a90686 0x158c03084091086) (w 0x2014228855104ea 0x1a0433f808f08aa 0x574007868700de 0x10e426c800b0c26)) (q (w 0x8c029806501fa 0xb74028400b800e 0x4c05d8054801f 0x7e01e800a803b) (w 0x63a013c18d009d 0x4c00e8055001e 0x2224260400f903a 0x3f402e87f90052)))))) (q (q (q (q (q (w 0x8402480470056 0x2c029801f1052 0x8c03b401d8046 0xe82014c0e7047a) (w 0xa600e802905ea 0x17c402080c50e9d 0x38c0cc82f5077a 0x11c0248029043e)) (q (w 0x7400f802b0042 0x20430b400b8016 0x7600580230616 0x4da00fc2fb0ba9) (w 0x5c2714029822a 0xf60058561002f 0x178437282bb0d8d 0x10612d8078807f))) (q (q (w 0x1ea00fc03d003d 0x2c065847101fa 0x7140178590807b 0x1c8c00e85d906d2) (w 0x17a42f085db0812 0x119c00f803d0bba 0x162c2b180110ac2 0x1082008c00b04ea)) (q (w 0x742d4830f005e 0x18ac30e86110e46 0x162c008861f0c46 0x119c00f82750ac6) (w 0x1ae2008c00b0ac2 0x180c2de810101d2 0x106c238815f00e6 0xbe21c80530362)))) (q (q (q (w 0x8b4063807f0031 0x1d4c01786230356 0x3b4005805308a2 0x2442c840118022) (w 0xcfc00e867706d2 0x158423380290cf2 0x9d42c586870ba2 0x2c00f80230022)) (q (w 0x185c32e86768033 0x184c0058081003a 0x6401180d70be6 0x1a1c2b084550a6a) (w 0x4600f80230022 0x1c0436381c50d71 0x2c01940198dce 0x8c0088561003e))) (q (q (w 0x43419e8042803b 0x179c2ed8039038a 0x32c32685cb0bd2 0x7400c81ab02be) (w 0x14c22884390aa2 0x760118011003e 0x6ba014c23900a5 0xec04c808903d6)) (q (w 0x740d880290ac2 0x4400f800b00a6 0x1544012401d8046 0x188c31484510ea6) (w 0x760088053003a 0xbe1a081c5026d 0xdb4351806705b5 0x1a0401181c10cee))))) (q (q (q (q (w 0x19e406b85f30ac2 0x1a1c22a8535005e 0x7430985d10d0a 0x8c005801f0022) (w 0x7601286cc8023 0xc6c1d984930669 0x3e010800e803f 0xf3416d82eb0b89)) (q (w 0x1dec000835b0876 0x3440e88b900d6 0x2c03485010ac2 0x5402283488003) (w 0x2041e682eb1052 0x1584000802b0016 0x522000c0690a02 0x8b403883ef0192))) (q (q (w 0x1d4c04384bb082e 0x11442db85630436 0x1413a820d05b6 0x1b3c23186c701de) (w 0x140400085db0d86 0x1a4011801f001e 0x2c029800d0022 0x6ac02540058ac2)) (q (w 0xfc0f583c30662 0x11443a98041068a 0x36005800500a6 0xcc00c80010039) (w 0x8c0058561001a 0x1422885510ea6 0xb2000c0530022 0x157c02f821f1052)))) (q (q (q (w 0x44000829d0016 0x157c41480588003 0x1c00880010046 0x1600580168003) (w 0x16a006c01b009d 0x16f2007c0010ece 0xffc04b80250496 0x3f41b1843b04da)) (q (w 0x22c03d800f068a 0x1c140008053000e 0x136422885510ea6 0x1413a853d0872) (w 0x1600585610046 0x38c057805f0019 0x400582fb000a 0x3611f8000800b))) (q (q (w 0x40f3823b00d9 0x342b08008801f 0x4c00280230016 0x152007c00f0013) (w 0xdc046808900c6 0x20c01a40118016 0x204008802d01b6 0x4005800f0ac2)) (q (w 0x3600680050046 0x3e011809b00a5 0x31c199813b012d 0x9b4389804d0052) (w 0x2401883690b22 0x11442a884590a82 0x411f84610f7a 0x3400780530046))))))) (q (w 0x1f433c4005800a 0x8c02980050c3a 0x9a002c007001a 0x38c0a3805f0036) (w 0xc000800b000a 0x95a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h55 h56 h59 h61 h80 h94 h95 h96 h103 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1262,(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨Z331,(R u98 (R Z1745 u66 66) 98),(R (R Z3224 u125 125) u128 128),(R Z4045 u117 117)⟩,⟨Z622,Z2083,Z3577,Z622⟩,⟨Z830,Z2362,Z3860,Z830⟩⟩,⟨⟨(R u1 Z101 1),(R u92 (R u82 Z1328 82) 92),(R u56 (R (R Z2884 u24 24) u55 55) 56),Z3974⟩,⟨(R u1 Z423 1),(R u98 Z1829 98),Z3321,Z4086⟩,⟨Z653,(R u34 Z2137 34),Z3641,Z653⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u63 Z2392 63),Z3895,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u92 (R Z1444 u84 84) 92),Z2969,Z4000⟩,⟨Z498,(R u34 Z1922 34),Z3408,Z4132⟩,⟨Z693,Z2242,Z3762,Z693⟩,⟨Z1037,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3915,Z1037⟩⟩,⟨⟨(R u65 Z238 65),Z1510,Z3015,(R Z4025 u87 87)⟩,⟨(R u107 Z551 107),(R u119 (R u103 Z2003 103) 119),Z3496,(R (R Z4153 u115 115) u117 117)⟩,⟨(R Z750 u31 31),(R (R Z2328 u111 111) u125 125),Z3823,(R Z750 u31 31)⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R Z2615 u55 55) u59 59),(R Z3934 u115 115),(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1274,(R u56 Z2755 56),Z3959⟩,⟨(R u103 Z344 103),(R u107 (R u103 Z1790 103) 107),(R (R Z3229 u94 94) u128 128),Z4052⟩,⟨Z630,(R u107 Z2094 107),Z3591,Z630⟩,⟨(R u18 (R u1 Z840 1) 18),Z2367,Z3868,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2934 u59 59) u61 61),Z3979⟩,⟨(R u65 Z440 65),Z1852,Z3328,(R Z4092 u115 115)⟩,⟨Z658,(R u98 Z2160 98),Z3661,Z658⟩,⟨Z934,Z2446,Z3899,Z934⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1470 u31 31) u61 61),Z2978,(R Z4006 u115 115)⟩,⟨Z515,(R u98 Z1938 98),Z3437,(R Z4136 u117 117)⟩,⟨(R (R Z720 u80 80) u94 94),Z2281,Z3773,(R (R Z720 u80 80) u94 94)⟩,⟨Z1057,Z2512,Z3919,Z1057⟩⟩,⟨⟨Z277,(R u34 (R u1 Z1666 1) 34),Z3085,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u107 Z557 107),(R u56 Z2028 56),Z3536,(R Z4159 u117 117)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2332,Z3829,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u87 87) 88) u120 120),Z2647,Z3939,(R (R u88 (R (R Z1231 u84 84) u87 87) 88) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1285,(R u56 Z2768 56),(R Z3963 u87 87)⟩,⟨(R Z378 u24 24),(R u34 Z1802 34),(R u63 (R u56 Z3266 56) 63),Z4058⟩,⟨Z637,Z2109,Z3603,Z637⟩,⟨(R u82 (R u65 Z866 65) 82),Z2371,Z3877,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1370 92),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R u65 Z449 65),(R u103 Z1880 103),Z3339,Z4100⟩,⟨Z664,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3726,Z664⟩,⟨Z941,Z2456,Z3904,Z941⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2992,Z4013⟩,⟨Z539,(R u98 Z1949 98),Z3462,(R Z4141 u115 115)⟩,⟨Z725,(R Z2300 u61 61),Z3787,Z725⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2557 18) 34),Z3923,(R u18 Z1083 18)⟩⟩,⟨⟨Z306,(R u98 (R u65 Z1692 65) 98),(R (R Z3096 u28 28) u59 59),Z4034⟩,⟨Z574,(R u103 Z2042 103),Z3542,Z4166⟩,⟨Z781,Z2343,Z3835,Z781⟩,⟨Z1242,Z2655,(R Z3943 u87 87),Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1297 18),(R u56 Z2871 56),Z3968⟩,⟨(R u1 Z411 1),(R u34 Z1814 34),(R u63 (R u56 Z3272 56) 63),Z4063⟩,⟨Z647,(R u34 Z2125 34),Z3633,Z647⟩,⟨(R u82 Z903 82),Z2377,Z3883,(R u82 Z903 82)⟩⟩,⟨⟨(R Z165 u2 2),(R u96 (R u92 Z1427 92) 96),(R (R Z2964 u123 123) u125 125),Z3990⟩,⟨Z466,Z1905,Z3390,(R Z4127 u115 115)⟩,⟨Z668,Z2236,Z3745,Z668⟩,⟨(R u18 Z986 18),Z2461,Z3910,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1506,Z2998,(R Z4018 u87 87)⟩,⟨(R u107 Z545 107),(R u119 (R u103 Z1994 103) 119),Z3467,Z4148⟩,⟨(R Z745 u31 31),(R (R Z2323 u111 111) u125 125),Z3803,(R Z745 u31 31)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u98 (R u82 Z2586 82) 98),Z3930,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨(R Z322 u39 39),(R u98 Z1735 98),(R Z3198 u61 61),Z4041⟩,⟨(R u92 Z599 92),Z2055,Z3560,(R u92 Z599 92)⟩,⟨Z788,Z2357,Z3841,Z788⟩,⟨Z1254,(R (R (R Z2696 u84 84) u115 115) u120 120),Z3948,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,(R (R Z2724 u55 55) u61 61),(R Z3955 u115 115)⟩,⟨(R u103 Z333 103),Z1746,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4047⟩,⟨Z624,(R Z2086 u43 43),Z3578,Z624⟩,⟨(R u18 (R u1 Z833 1) 18),Z2363,Z3861,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u82 Z1329 82) 92),Z2912,(R Z3975 u115 115)⟩,⟨(R u1 Z426 1),(R u98 Z1837 98),Z3323,Z4089⟩,⟨Z654,(R u98 Z2148 98),Z3642,Z654⟩,⟨Z917,(R u63 Z2398 63),Z3896,Z917⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1447,Z2971,Z4003⟩,⟨(R Z509 u66 66),(R u98 Z1932 98),Z3412,Z4133⟩,⟨Z704,Z2243,Z3763,Z704⟩,⟨Z1038,Z2488,Z3916,Z1038⟩⟩,⟨⟨(R u65 Z239 65),Z1519,Z3016,(R Z4026 u87 87)⟩,⟨(R u107 Z554 107),(R (R u103 Z2006 103) u111 111),Z3500,(R Z4155 u115 115)⟩,⟨Z761,Z2329,Z3826,Z761⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R Z2616 u55 55) u59 59),(R Z3935 u117 117),(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,(R u56 Z2756 56),Z3960⟩,⟨Z353,Z1799,(R u63 Z3235 63),Z4055⟩,⟨Z632,(R u107 Z2102 107),Z3594,Z632⟩,⟨(R u82 (R u65 Z859 65) 82),Z2368,Z3873,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2935 u59 59) u61 61),Z3980⟩,⟨(R u65 Z443 65),Z1872,Z3333,(R Z4094 u117 117)⟩,⟨Z659,(R u98 Z2161 98),Z3663,Z659⟩,⟨Z935,Z2448,(R Z3900 u87 87),Z935⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1471 u31 31) u61 61),Z2989,(R Z4007 u117 117)⟩,⟨Z518,(R u98 Z1942 98),Z3439,Z4138⟩,⟨(R (R Z721 u80 80) u94 94),Z2294,Z3774,(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1071 u87 87) u117 117),Z2513,Z3920,(R (R Z1071 u87 87) u117 117)⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1668 1) 34),(R Z3092 u59 59),(R Z4031 u87 87)⟩,⟨(R u107 Z558 107),(R u56 Z2031 56),Z3538,(R Z4160 u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),Z2333,Z3830,(R (R Z776 u95 95) u111 111)⟩,⟨Z1235,(R u56 Z2652 56),Z3940,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1286,Z2799,Z3964⟩,⟨Z386,(R u34 Z1810 34),(R u63 Z3267 63),(R Z4059 u115 115)⟩,⟨Z638,Z2115,Z3613,Z638⟩,⟨(R u18 Z890 18),Z2374,Z3880,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨(R u65 Z450 65),(R u103 Z1882 103),Z3341,Z4102⟩,⟨Z665,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3733,Z665⟩,⟨(R (R (R Z965 u84 84) u87 87) u115 115),Z2458,Z3905,(R (R (R Z965 u84 84) u87 87) u115 115)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2994,Z4014⟩,⟨(R u107 Z542 107),Z1955,Z3463,(R Z4142 u115 115)⟩,⟨Z726,Z2307,Z3789,Z726⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2561 18) 34),Z3924,(R u18 Z1094 18)⟩⟩,⟨⟨Z308,(R u98 (R u65 Z1694 65) 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4036⟩,⟨(R Z588 u28 28),(R u103 Z2044 103),Z3543,Z4167⟩,⟨Z782,Z2345,Z3837,Z782⟩,⟨Z1247,(R u56 Z2664 56),Z3944,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1306 18),(R u56 (R Z2880 u55 55) 56),Z3971⟩,⟨(R u1 Z414 1),(R u34 Z1815 34),Z3317,Z4064⟩,⟨Z648,(R u34 Z2131 34),Z3635,Z648⟩,⟨(R u82 Z910 82),Z2380,Z3884,(R u82 Z910 82)⟩⟩,⟨⟨Z172,(R u96 (R u92 Z1432 92) 96),Z2965,Z3992⟩,⟨Z478,(R u34 Z1906 34),Z3395,(R Z4128 u117 117)⟩,⟨Z669,Z2239,Z3756,Z669⟩,⟨Z1023,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3911,Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1507,Z3003,(R Z4020 u87 87)⟩,⟨(R u107 Z547 107),(R u119 (R u103 Z1996 103) 119),Z3488,Z4149⟩,⟨(R Z747 u31 31),(R Z2324 u111 111),Z3805,(R Z747 u31 31)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u98 (R u82 Z2587 82) 98),Z3931,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R Z323 u39 39),(R u98 Z1736 98),(R Z3199 u61 61),Z4042⟩,⟨(R (R Z613 u80 80) u108 108),(R Z2063 u120 120),Z3572,(R (R Z613 u80 80) u108 108)⟩,⟨Z790,Z2358,Z3848,Z790⟩,⟨Z1256,Z2706,Z3951,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1267,(R (R Z2726 u55 55) u61 61),(R Z3956 u117 117)⟩,⟨(R u103 Z335 103),(R (R Z1768 u39 39) u43 43),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4048⟩,⟨Z626,(R u107 Z2091 107),Z3579,Z626⟩,⟨(R u18 (R u1 Z836 1) 18),Z2364,Z3863,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z104 1),Z1341,Z2922,(R Z3976 u117 117)⟩,⟨Z429,(R u98 Z1838 98),Z3325,Z4090⟩,⟨Z656,(R u98 Z2151 98),Z3644,Z656⟩,⟨Z922,Z2435,Z3897,Z922⟩⟩,⟨⟨Z194,Z1464,Z2972,Z4004⟩,⟨(R Z510 u66 66),(R u98 Z1936 98),Z3417,Z4134⟩,⟨(R (R Z718 u80 80) u94 94),(R Z2247 u43 43),Z3764,(R (R Z718 u80 80) u94 94)⟩,⟨Z1039,Z2499,Z3917,Z1039⟩⟩,⟨⟨Z244,(R Z1526 u32 32),Z3017,(R Z4027 u87 87)⟩,⟨Z555,Z2011,Z3506,(R Z4156 u115 115)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2330,Z3827,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2619 u55 55) u59 59),Z3937,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1282,(R u56 Z2757 56),Z3961⟩,⟨Z362,(R u34 Z1800 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4056⟩,⟨Z633,(R u107 Z2103 107),Z3596,Z633⟩,⟨(R u82 (R u65 Z862 65) 82),Z2369,Z3874,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2938 u59 59) u61 61),(R Z3981 u87 87)⟩,⟨(R u65 Z446 65),(R Z1874 u39 39),Z3335,Z4098⟩,⟨Z660,(R u107 Z2211 107),Z3665,Z660⟩,⟨Z936,Z2450,Z3901,Z936⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1473 u31 31) u61 61),Z2990,(R Z4008 u117 117)⟩,⟨Z524,(R u98 Z1943 98),Z3452,Z4139⟩,⟨(R (R Z723 u80 80) u94 94),(R Z2297 u61 61),Z3784,(R (R Z723 u80 80) u94 94)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z2537 u115 115) u117 117),Z3921,(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R u1 Z1669 1) 34),(R (R Z3093 u28 28) u59 59),(R Z4032 u87 87)⟩,⟨Z559,(R u103 Z2039 103),Z3539,(R Z4161 u117 117)⟩,⟨Z778,Z2339,Z3832,Z778⟩,⟨Z1236,(R u56 Z2653 56),Z3941,Z1236⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1288,(R (R Z2802 u117 117) u120 120),Z3965⟩,⟨(R u88 Z395 88),(R u34 Z1811 34),(R u63 (R u56 Z3269 56) 63),(R Z4060 u117 117)⟩,⟨Z645,Z2117,Z3620,Z645⟩,⟨(R u18 (R Z900 u2 2) 18),Z2375,Z3881,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1421 92) 96),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R u65 Z452 65),(R u103 Z1893 103),Z3351,Z4124⟩,⟨Z666,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3735,Z666⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z2459,Z3908,(R (R (R Z966 u84 84) u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2995,Z4016⟩,⟨Z543,(R u119 (R u103 Z1987 103) 119),Z3464,(R Z4143 u117 117)⟩,⟨Z729,Z2309,Z3792,Z729⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u98 (R u82 Z2577 82) 98),Z3926,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨Z314,(R u98 (R u65 Z1695 65) 98),Z3177,Z4037⟩,⟨(R Z590 u28 28),(R u103 Z2046 103),Z3553,(R Z590 u28 28)⟩,⟨Z784,Z2354,Z3839,Z784⟩,⟨Z1248,(R u56 Z2665 56),Z3945,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 (R u82 Z1316 82) 92),(R u56 (R (R Z2881 u24 24) u55 55) 56),Z3972⟩,⟨(R u1 Z420 1),(R u98 Z1826 98),Z3318,Z4084⟩,⟨Z651,(R u34 Z2134 34),Z3637,Z651⟩,⟨(R u82 Z912 82),Z2381,Z3885,(R u82 Z912 82)⟩⟩,⟨⟨Z174,(R u96 (R u92 Z1433 92) 96),Z2966,Z3998⟩,⟨(R Z484 u2 2),(R u34 Z1911 34),Z3397,Z4130⟩,⟨Z670,Z2240,Z3758,Z670⟩,⟨Z1025,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),(R Z3912 u115 115),Z1025⟩⟩,⟨⟨(R u65 Z232 65),Z1508,Z3004,(R Z4021 u87 87)⟩,⟨(R u107 Z548 107),(R u103 Z1997 103),Z3491,Z4150⟩,⟨(R Z748 u31 31),(R (R Z2325 u111 111) u125 125),Z3806,(R Z748 u31 31)⟩,⟨Z1141,Z2598,Z3932,Z1141⟩⟩,⟨⟨Z328,(R u98 Z1739 98),(R Z3200 u61 61),Z4043⟩,⟨Z618,Z2064,Z3574,Z618⟩,⟨Z792,Z2359,Z3854,Z792⟩,⟨Z1259,Z2707,Z3952,Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1268,Z2753,Z3958⟩,⟨(R u103 Z341 103),(R u107 (R u103 Z1777 103) 107),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4049⟩,⟨Z628,(R u107 Z2093 107),Z3589,Z628⟩,⟨(R u18 (R u1 Z838 1) 18),Z2365,Z3866,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z115 65),Z1355,(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨(R u65 Z437 65),(R Z1850 u108 108),Z3327,(R Z4091 u115 115)⟩,⟨Z657,(R u98 Z2152 98),Z3651,Z657⟩,⟨Z924,Z2440,Z3898,Z924⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1469 u31 31) u61 61),Z2977,(R Z4005 u115 115)⟩,⟨Z512,(R u98 Z1937 98),Z3432,(R Z4135 u115 115)⟩,⟨(R Z719 u80 80),Z2276,Z3765,(R Z719 u80 80)⟩,⟨Z1046,Z2511,Z3918,Z1046⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1663 1) 34),Z3071,(R (R Z4028 u87 87) u115 115)⟩,⟨(R u107 Z556 107),(R u56 Z2025 56),Z3524,(R Z4157 u115 115)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2331,Z3828,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z2620 u55 55) u59 59),Z3938,(R u96 (R u88 Z1222 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1283,(R u56 Z2767 56),Z3962⟩,⟨(R Z377 u24 24),(R u34 Z1801 34),(R u63 Z3265 63),Z4057⟩,⟨Z634,(R u107 Z2106 107),Z3601,Z634⟩,⟨(R u82 (R u65 Z864 65) 82),Z2370,Z3875,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1367 u31 31) u59 59),Z2948,(R Z3982 u87 87)⟩,⟨(R u65 Z447 65),(R Z1875 u39 39),Z3337,Z4099⟩,⟨Z663,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3706,Z663⟩,⟨Z937,Z2453,Z3902,Z937⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1494 u94 94) u95 95),Z2991,Z4012⟩,⟨Z529,(R u98 Z1948 98),Z3460,Z4140⟩,⟨Z724,(R Z2299 u61 61),Z3786,Z724⟩,⟨Z1076,(R u34 (R u18 Z2551 18) 34),(R Z3922 u87 87),Z1076⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1689 65) 98),(R (R Z3094 u28 28) u59 59),(R Z4033 u87 87)⟩,⟨Z565,(R u103 Z2041 103),Z3540,Z4165⟩,⟨Z779,Z2341,Z3833,Z779⟩,⟨Z1239,(R u56 Z2654 56),Z3942,Z1239⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R u56 Z2870 56),Z3967⟩,⟨(R Z401 u80 80),(R u34 Z1812 34),(R u63 Z3270 63),Z4062⟩,⟨Z646,(R u34 Z2119 34),Z3632,Z646⟩,⟨(R u82 Z902 82),Z2376,Z3882,(R u82 Z902 82)⟩⟩,⟨⟨Z141,(R u96 (R u92 Z1426 92) 96),(R Z2962 u123 123),Z3986⟩,⟨Z459,(R Z1903 u117 117),Z3384,Z4126⟩,⟨Z667,Z2235,Z3739,Z667⟩,⟨(R u18 Z973 18),Z2460,Z3909,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1499 u95 95) u125 125),Z2997,(R Z4017 u87 87)⟩,⟨Z544,(R u119 (R u103 Z1990 103) 119),Z3465,(R Z4144 u117 117)⟩,⟨Z735,Z2320,Z3801,Z735⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2583 82) 98),Z3927,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,(R u34 (R Z1729 u2 2) 34),Z3196,Z4040⟩,⟨(R u92 Z594 92),Z2052,Z3559,(R u92 Z594 92)⟩,⟨Z786,Z2356,Z3840,Z786⟩,⟨Z1251,(R (R (R Z2695 u84 84) u115 115) u120 120),Z3947,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),(R u56 (R (R Z2883 u24 24) u55 55) 56),Z3973⟩,⟨(R u1 Z421 1),(R u98 Z1828 98),Z3319,Z4085⟩,⟨Z652,(R u34 Z2135 34),Z3639,Z652⟩,⟨(R u82 Z914 82),(R u63 Z2385 63),Z3886,(R u82 Z914 82)⟩⟩,⟨⟨Z185,(R u96 (R u92 Z1439 92) 96),Z2968,Z3999⟩,⟨Z486,(R u34 Z1916 34),Z3399,Z4131⟩,⟨Z671,Z2241,Z3760,Z671⟩,⟨Z1027,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3913 u117 117),Z1027⟩⟩,⟨⟨(R u65 Z237 65),Z1509,Z3013,(R Z4024 u87 87)⟩,⟨Z550,(R u119 (R u103 Z2000 103) 119),Z3495,Z4152⟩,⟨(R Z749 u31 31),(R (R Z2326 u111 111) u125 125),Z3809,(R Z749 u31 31)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2604,Z3933,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u103 Z330 103),(R u98 Z1742 98),(R Z3201 u61 61),(R Z4044 u115 115)⟩,⟨Z621,Z2070,Z3575,Z621⟩,⟨Z795,Z2361,Z3858,Z795⟩,⟨Z1260,(R (R Z2721 u55 55) u61 61),Z3953,Z1260⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
