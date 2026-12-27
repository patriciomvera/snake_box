import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 95667980976156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 319523) (lf 1679437) (lf 134706483716307)) (node (node (lf 86321394720907) (lf 126455514972206) (lf 86321394720907) (lf 86321394720907)) (lf 3154468875) (lf 14295916691) (lf 3219847)) (node (node (lf 14161191059) (lf 15435874405) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 50031738740763) (lf 1417373) (lf 1612345848116068390) (lf 3506547))) (node (node (node (lf 4764852231) (lf 95668115193886) (lf 4764852231) (lf 4764852231)) (lf 1482925) (lf 8707854109071898132620) (lf 68727597867061)) (node (node (lf 43433863667727) (lf 13087752250) (lf 43433863667727) (lf 43433863667727)) (lf 11879686285) (lf 16443416787) (lf 3457297)) (node (lf 954862087519248530) (lf 30239992635415) (lf 139103053652125) (lf 3457359)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 8121032777) (lf 3539325))) (node (node (node (lf 9740205152083657170950) (lf 12214255651) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005875314855) (lf 13893197967) (lf 66528306077785)) (node (node (lf 113811198828687) (lf 1876035) (lf 113811198828687) (lf 113811198828687)) (lf 26941189365777) (lf 66526426767385) (lf 3522847)) (node (lf 100615985488019) (lf 66524279021593) (lf 53332555800609) (lf 3408225)) (node (lf 121506572230805) (lf 15503794375) (lf 199018852991018) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 15436374118) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 123709085573321) (lf 1711438235534524524)) (node (node (lf 936828446616682632) (lf 133054732320846) (lf 936828446616682632) (lf 936828446616682632)) (lf 32439284424723) (lf 120960977617050) (lf 3522863)) (node (lf 828746454143238280) (lf 172627285393434) (lf 1089996469384528034) (lf 3391851)) (node (lf 87421577519247) (lf 15638077641) (lf 7315726417) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (lf 1368227) (lf 6241787981) (lf 134156727894194)) (node (node (lf 918828892453707914) (lf 102266795671606) (lf 918828892453707914) (lf 918828892453707914)) (lf 102815948431499) (lf 16309182611) (lf 3326211)) (node (node (lf 12013756563) (lf 16643981413) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 123709890977949) (lf 3260741)) (node (lf 87421711769747) (lf 1135009372759752860) (lf 15638257863) (lf 3309941))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 44535523106831) (lf 136905641320661)) (node (node (lf 96216999387275) (lf 12483076154) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349415) (lf 14161600663) (lf 3522835)) (node (lf 17044108140551) (lf 1396146124410372118) (lf 9298167940976811278492) (lf 3277139)) (node (lf 6862900449933387776138) (lf 1745097) (lf 136904835915945) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 1597475) (lf 92919001325703) (lf 92919001325703)) (lf 8486322024707362447522) (lf 53331750412365) (lf 13872528070710125199448)) (node (node (lf 7600842271574581174406) (lf 15436636262) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 3288719377) (lf 51133398278171) (lf 3326245)) (node (lf 10671546503) (lf 12416639129) (lf 106390194929471084095537184) (lf 3514795)) (node (lf 14832345237) (lf 15503777927) (lf 893005) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (lf 11879653513) (lf 123709085524113) (lf 139104597410012)) (node (node (lf 936845489248239752) (lf 14630559834) (lf 936845489248239752) (lf 936845489248239752)) (lf 92484965266054652776169490) (lf 53332555817045) (lf 3408183)) (node (lf 101165338624136) (lf 12550824091) (lf 893029) (lf 3539307)) (node (lf 87421510402190) (lf 1663051) (lf 7047094321) (lf 113259898847256)))) (node (node (node (node (lf 1335443) (lf 10469810204) (lf 1335443) (lf 1335443)) (lf 434221) (lf 14027432139) (lf 133605831098546)) (node (node (lf 25839664226311) (lf 119858981978166) (lf 25839664226311) (lf 25839664226311)) (lf 837764100167843978) (lf 5973385299) (lf 3482023)) (node (node (lf 15944596496403) (lf 133056342933606) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 121510733389981) (lf 3211591)) (node (lf 102814874558611) (lf 581699) (lf 15504007335) (lf 3449251))) (node (node (node (lf 13355835527) (lf 10604027934) (lf 13355835527) (lf 13355835527)) (lf 30239724199943) (lf 12322848423588720590862) (lf 139104933028053)) (node (node (lf 113809185431687) (lf 136351925076026) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417102) (lf 1622166) (lf 3375389)) (node (lf 30238650327047) (lf 101167352135846) (lf 6510338127) (lf 3391835)) (node (lf 8043618171440365453450) (lf 1876181) (lf 1049465172316979368) (lf 83572547584016))) (node (node (node (lf 110512261243017) (lf 14630469667) (lf 110512261243017) (lf 110512261243017)) (lf 3288670247) (lf 6510223439) (lf 16712106216)) (node (node (lf 82209907429036952849072140) (lf 16644595832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702673) (lf 12765570287955625000986) (lf 3195179)) (node (lf 1253401) (lf 12416524441) (lf 15101296848) (lf 3342691)) (node (lf 18144022454287) (lf 7047028807) (lf 8389500973) (lf 133050571571216))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (lf 15637749897) (lf 1008921229187940496) (lf 1056893)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 68725718605909) (lf 3522871)) (node (lf 32437673631771) (lf 1532077) (lf 1941733) (lf 3457393)) (node (lf 18144022437905) (lf 6107521035) (lf 1657395038864932912) (lf 15369175064)))) (node (node (node (node (lf 1006706695) (lf 136349911810076) (lf 1006706695) (lf 1006706695)) (lf 1482915) (lf 14832771277) (lf 66528306159669)) (node (node (lf 25840603750411) (lf 126456051843126) (lf 25840603750411) (lf 25840603750411)) (lf 7315267629) (lf 7852499029) (lf 3178761)) (node (node (lf 86321931657363) (lf 138554706460786) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 139103322218701) (lf 3195211)) (node (lf 120409073885339) (lf 1630403) (lf 8121032807) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 136350046027806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811084653856798556166) (lf 14027448519) (lf 9150688575524852891828)) (node (node (lf 113810124955787) (lf 14630469699) (lf 113810124955787) (lf 113810124955787)) (lf 11879702695) (lf 66526426865689) (lf 3408159)) (node (lf 100615985504407) (lf 1515577) (lf 6375989279) (lf 3244381)) (node (lf 85837127537679366701088780) (lf 56630151012359) (lf 7315480619) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 1876003) (lf 1006739467) (lf 1006739467)) (lf 7046832169) (lf 6510223433) (lf 136905574121656)) (node (node (lf 114910844559503) (lf 123159127523406) (lf 114910844559503) (lf 114910844559503)) (lf 1466419) (lf 121510733439131) (lf 3408175)) (node (lf 84628054252200188107210760) (lf 9150418326558640242840) (lf 1859683) (lf 3457383)) (node (lf 10551960966121102983190) (lf 5973286921) (lf 1892527) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 119858445107246) (lf 11476885643) (lf 11476885643)) (lf 3154485291) (lf 12470404363979179180050) (lf 1056865)) (node (node (lf 82814444134824463330082835) (lf 126458870415456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 133602945163411) (lf 53332555767837) (lf 3473723)) (node (lf 32437673615379) (lf 16980074669) (lf 57731273482279) (lf 3359091)) (node (lf 53328528777241) (lf 120410282221707) (lf 1666395641519816786) (lf 138548666662936))))) (node (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (lf 352291) (lf 5436448843) (lf 134706483585203)) (node (node (lf 95117487743115) (lf 133052584837166) (lf 95117487743115) (lf 95117487743115)) (lf 3959775243) (lf 133605361361107) (lf 3227907)) (node (node (lf 10403111059) (lf 15436914790) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 123709890978005) (lf 3178821)) (node (lf 50031738707987) (lf 2072749) (lf 1612345298024710182) (lf 3539315))) (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (lf 1876141) (lf 1695823) (lf 112434676543674628493180980)) (node (node (lf 81605370651179753903570950) (lf 113262180548666) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1417357) (lf 14295916693) (lf 3490065)) (node (lf 1237015) (lf 1396146674501828646) (lf 9298167940976811344076) (lf 3490127)) (node (lf 120409073901723) (lf 1646787) (lf 8121032745) (lf 3359103))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 13893165199) (lf 66528306077753)) (node (node (lf 7600770206283894702214) (lf 1597541) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288719405) (lf 12691900403601361141784) (lf 3178789)) (node (lf 10671546515) (lf 12416639157) (lf 53332555735073) (lf 3440993)) (node (lf 10537361549) (lf 13490512007) (lf 199018181902378) (lf 13087408144))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 114912858284177) (lf 1711438235534524508)) (node (node (lf 7674638247921714299016) (lf 136353267253326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878470707) (lf 120960977551514) (lf 3277107)) (node (lf 84122707067016) (lf 172627285327898) (lf 1876069) (lf 3441003)) (node (lf 10671571094) (lf 14027399305) (lf 7315726385) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (lf 1400995) (lf 7315529805) (lf 134156727763122)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 102816082649227) (lf 133605361344659) (lf 3350935)) (node (node (lf 14161240211) (lf 16644874360) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 139103053766869) (lf 3293509)) (node (lf 87421711769739) (lf 1515697) (lf 15638257831) (lf 3252619))) (node (node (node (lf 13355786375) (lf 113260301500446) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 43435743043599) (lf 136905641320629)) (node (node (lf 113809185431691) (lf 15369453626) (lf 113809185431691) (lf 113809185431691)) (lf 26941189349391) (lf 1720518) (lf 3375385)) (node (lf 30238650343447) (lf 101717107957911) (lf 9298154428528259072156) (lf 3342675)) (node (lf 8043492070650799079562) (lf 1876169) (lf 128108608430249) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 1597603) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 5436465229) (lf 13872528070710125199416)) (node (node (lf 7600842271574514024582) (lf 16241279043) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11879702701) (lf 51133398212635) (lf 3211559)) (node (lf 12282224791) (lf 16711622839) (lf 106390194929471084095471648) (lf 3539297)) (node (lf 990878240020267148) (lf 8486430125394151096454) (lf 892973) (lf 9664503824))) (node (node (node (lf 9597722763) (lf 16912449571) (lf 9597722763) (lf 9597722763)) (lf 15637815465) (lf 941365585509941392) (lf 1056863)) (node (node (lf 1543675923) (lf 15369715802) (lf 1543675923) (lf 1543675923)) (lf 92487031319405306755432466) (lf 53332555817037) (lf 3424567)) (node (lf 1269787) (lf 12550758555) (lf 958565) (lf 3285391)) (node (lf 18144022470681) (lf 5302231115) (lf 8657707057) (lf 119856968712216)))) (node (node (node (node (lf 1597587) (lf 15369207836) (lf 1597587) (lf 1597587)) (lf 10773348927599370633250) (lf 14832738507) (lf 2007157)) (node (node (lf 25840603766799) (lf 123157516910646) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 7852433491) (lf 3514795)) (node (node (lf 46731190509587) (lf 136354877866086) (lf 46731190509587) (lf 46731190509587)) (lf 16443154611) (lf 139103053766813) (lf 3293511)) (node (lf 120407060603027) (lf 614467) (lf 15503777959) (lf 3187075))) (node (node (node (lf 11208417415) (lf 15369224222) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 12322848423038629232654) (lf 139104933028021)) (node (node (lf 96217938927759) (lf 138550948364346) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899384334) (lf 14094483606) (lf 3391773)) (node (lf 87421443301523) (lf 101167352135830) (lf 6510338079) (lf 3473755)) (node (lf 8043618172539877081226) (lf 1026937276964864194) (lf 1117020815994978472) (lf 85771570872336))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 53331750412305) (lf 136905574121656)) (node (node (lf 82209907429036952849072136) (lf 16912449603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686289) (lf 12765570287955624935450) (lf 3309867)) (node (lf 48930482233367) (lf 16711622825) (lf 1843420) (lf 3359079)) (node (lf 17044242358287) (lf 5973352521) (lf 139104127393965) (lf 136349106503696))) (node (node (node (lf 10403045515) (lf 11677491246) (lf 10403045515) (lf 10403045515)) (lf 8560118009301034123400) (lf 1728595) (lf 8658067553)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 68725718605901) (lf 3359035)) (node (lf 50029859676187) (lf 1532061) (lf 2007269) (lf 3482023)) (node (lf 53328528793625) (lf 99739700883462732043010058) (lf 1657395038596497456) (lf 126454038577176)))) (node (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 1417385) (lf 15906513101) (lf 68727329415253)) (node (node (lf 43432789794827) (lf 133053121708086) (lf 43432789794827) (lf 43432789794827)) (lf 11879686315) (lf 6241820693) (lf 3211535)) (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (lf 1482901) (lf 123709890863261) (lf 3244363)) (node (lf 102815008776339) (lf 1663171) (lf 7047274569) (lf 3416479))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 14027448463) (lf 9298262528114529304756)) (node (node (lf 113811198697611) (lf 14631329882) (lf 113811198697611) (lf 113811198697611)) (lf 11745452175) (lf 66526963769417) (lf 3440927)) (node (lf 10671562903) (lf 31339772813337) (lf 1843297) (lf 3342685)) (node (lf 10478164982626875818004) (lf 12027628456416746422278) (lf 6644391979) (lf 95667175669776))) (node (node (node (lf 1812045835) (lf 1335397) (lf 1812045835) (lf 1812045835)) (lf 7046897705) (lf 6510223377) (lf 2072701)) (node (node (lf 114910844559501) (lf 13825253454) (lf 114910844559501) (lf 114910844559501)) (lf 32439284441139) (lf 120410684874907) (lf 3440943)) (node (lf 84122774184073) (lf 1531963) (lf 7718363235) (lf 3539303)) (node (lf 10551960966121102983182) (lf 14027399367) (lf 1695919) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (lf 3959791659) (lf 12470512450370236071954) (lf 3162371)) (node (node (lf 10134659219) (lf 133055940280416) (lf 10134659219) (lf 10134659219)) (lf 133603213598867) (lf 68725987057741) (lf 3506491)) (node (lf 50029859659795) (lf 16980074653) (lf 57731273252903) (lf 3391859)) (node (lf 53328528777233) (lf 120410416439435) (lf 1666395641519816754) (lf 86871887822876))))) (node (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 417827) (lf 6241755211) (lf 133605898215603)) (node (node (lf 112709673787531) (lf 136351119769646) (lf 112709673787531) (lf 112709673787531)) (lf 90067113590792198824411146) (lf 16309248211) (lf 3260675)) (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 123709890977997) (lf 3195205)) (node (lf 50031738707979) (lf 2072733) (lf 15638257891) (lf 3178869))) (node (node (node (lf 9597689991) (lf 102265185058846) (lf 9597689991) (lf 9597689991)) (lf 1876149) (lf 44535523139655) (lf 112434676557187076642734132)) (node (node (lf 81605370723237347941498886) (lf 119859250413626) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1941677) (lf 16443482325) (lf 3522833)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 8265136760400524181660) (lf 3539279)) (node (lf 120409073868947) (lf 1745091) (lf 108807751456828358694338600) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 12482723875) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 936862535504150670) (lf 66528305946681)) (node (node (lf 7600842263877932630150) (lf 1876163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189333009) (lf 1794139) (lf 3227941)) (node (lf 12282159251) (lf 101717107974297) (lf 53332287299617) (lf 3473761)) (node (lf 14832345243) (lf 15503843527) (lf 1941613) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 123709085573265) (lf 1711438235534458972)) (node (node (lf 936845489248256140) (lf 138552290541646) (lf 936845489248256140) (lf 936845489248256140)) (lf 63225610002451) (lf 120410617757850) (lf 3309875)) (node (lf 101165338640532) (lf 1414162721943142426) (lf 827491) (lf 3457387)) (node (lf 10671571086) (lf 15638012041) (lf 8657936465) (lf 10201096216)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 1466531) (lf 5436448781) (lf 1099011914909499570)) (node (node (lf 25839664226315) (lf 13087719478) (lf 25839664226315) (lf 25839664226315)) (lf 837765199746654370) (lf 8929206032956583854226) (lf 3416479)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 121510733455517) (lf 3342661)) (node (lf 102815008792731) (lf 1507504) (lf 128108608413863) (lf 3375481))) (node (node (node (lf 10134610055) (lf 119857371365406) (lf 10134610055) (lf 10134610055)) (lf 56628003282983) (lf 12322848423588720623686) (lf 139104664576213)) (node (node (lf 87420906365063) (lf 126456320278586) (lf 87420906365063) (lf 87420906365063)) (lf 25841409253391) (lf 14094483606) (lf 3490073)) (node (lf 30238247673863) (lf 101717107859607) (lf 9298167940976408625308) (lf 3211609)) (node (lf 8043618172539944263826) (lf 1745101) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 13825064995) (lf 110511187435657) (lf 110511187435657)) (lf 8486322021408760414342) (lf 53331750412361) (lf 13872528070710125068344)) (node (node (lf 1187857) (lf 16241942642) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 50033349713947) (lf 3309863)) (node (lf 12282159239) (lf 12416622745) (lf 106390194929471083827036192) (lf 3162467)) (node (lf 1302559) (lf 1646665) (lf 8389500973) (lf 15369109520))) (node (node (node (lf 10403029131) (lf 16912769148) (lf 10403029131) (lf 10403029131)) (lf 12416524425) (lf 1008921229322190992) (lf 25636634718)) (node (node (lf 1812111379) (lf 126458467762266) (lf 1812111379) (lf 1812111379)) (lf 102816619602099) (lf 68725987057755) (lf 3473719)) (node (lf 17044376608787) (lf 102816283967642) (lf 1876195) (lf 3375473)) (node (lf 18144022470673) (lf 6107553867) (lf 1657395038865129552) (lf 123155503644696)))) (node (node (node (node (lf 873787397950750854) (lf 126454307012636) (lf 873787397950750854) (lf 873787397950750854)) (lf 1384611) (lf 15906480331) (lf 68727597867123)) (node (node (lf 43432789811215) (lf 12214640694) (lf 43432789811215) (lf 43432789811215)) (lf 3288703019) (lf 6241853525) (lf 3547567)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 1515701) (lf 139103322218709) (lf 3342663)) (node (lf 102814874558603) (lf 680003) (lf 1044962122311188646) (lf 3219847))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 56628003266567) (lf 114912858300615) (lf 136905641074869)) (node (node (lf 113810124972175) (lf 13825065027) (lf 113810124972175) (lf 113810124972175)) (lf 1360112928808026126) (lf 66526963769429) (lf 3490077)) (node (lf 10268893331) (lf 101167352037526) (lf 6376087631) (lf 3490139)) (node (lf 1286173) (lf 1630279) (lf 7315677259) (lf 86871082516496))) (node (node (node (lf 900812294652502150) (lf 15033172003) (lf 900812294652502150) (lf 900812294652502150)) (lf 2751782921) (lf 5436465169) (lf 16712106168)) (node (node (lf 97316511015049) (lf 16913031292) (lf 97316511015049) (lf 97316511015049)) (lf 11879653521) (lf 12765570287405265141786) (lf 3326251)) (node (lf 48929945346057) (lf 16711622809) (lf 15101296848) (lf 3408231)) (node (lf 10551681742394114621454) (lf 5436416009) (lf 130307430383788) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 63228026200147) (lf 1056889)) (node (node (lf 3422773267) (lf 15033213024) (lf 3422773267) (lf 3422773267)) (lf 102816619585683) (lf 68725718605853) (lf 3391803)) (node (lf 32437539397651) (lf 2072763) (lf 1892455) (lf 3506545)) (node (lf 53328528793617) (lf 120410416455883) (lf 1990771) (lf 133051108442136)))) (node (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (lf 1482921) (lf 14027432077) (lf 68727329415221)) (node (node (lf 25840603750407) (lf 136351656640566) (lf 25840603750407) (lf 25840603750407)) (lf 1417387) (lf 7852433429) (lf 3244303)) (node (lf 117108525703317) (lf 2007221) (lf 139103322218653) (lf 3359055)) (node (lf 120407194820755) (lf 1728707) (lf 7047274537) (lf 3441021))) (node (node (node (lf 13745036271623) (lf 11677319203) (lf 13745036271623) (lf 13745036271623)) (lf 96218610196615) (lf 13893198023) (lf 9298276040562678857908)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (lf 792729753094504590) (lf 53332287234073) (lf 3473695)) (node (lf 10268893319) (lf 66524279136297) (lf 53332690018385) (lf 3318163)) (node (lf 10478164982626875817996) (lf 12027736542807803314182) (lf 199018853187658) (lf 100065222246416))) (node (node (node (lf 5033271307) (lf 1876131) (lf 5033271307) (lf 5033271307)) (lf 7046766601) (lf 123709085573325) (lf 68727329366109)) (node (node (lf 114910844559497) (lf 15369617486) (lf 114910844559497) (lf 114910844559497)) (lf 63225610018867) (lf 120960977617098) (lf 3457327)) (node (lf 101715094462613) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 10551960966121102950414) (lf 15638012103) (lf 15436726446) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 11677769774) (lf 13624500363) (lf 13624500363)) (lf 32438747488267) (lf 14698586323) (lf 3187075)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 53332555702301) (lf 3522875)) (node (lf 32437673615371) (lf 1482909) (lf 1612345848116297798) (lf 3424627)) (node (lf 53328528744465) (lf 927853687049044106) (lf 1666395641519685682) (lf 10469269532))))) (node (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 811043) (lf 7315497035) (lf 134156727894226)) (node (node (lf 918828891648401546) (lf 138550143057966) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816082665643) (lf 14698569875) (lf 3293443)) (node (node (lf 14161207443) (lf 16242221170) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 139103322218715) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 16979959965) (lf 128108608643271) (lf 3277173))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (lf 1026919682631073954) (lf 44535523139599) (lf 139104933028083)) (node (node (lf 87420906365067) (lf 123157785346106) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 14832803989) (lf 3490067)) (node (lf 30238247673875) (lf 1396146674501730326) (lf 9298167940976811344028) (lf 3162451)) (node (lf 120409073868939) (lf 1679561) (lf 136904835915977) (lf 3408255))) (node (node (node (lf 110510650499207) (lf 12483584058) (lf 110510650499207) (lf 110510650499207)) (lf 6715398561535624495238) (lf 1712209) (lf 66527500640313)) (node (node (lf 7600842271574581174410) (lf 15435874371) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288719401) (lf 51133398278219) (lf 3309861)) (node (lf 100615985488007) (lf 12416639145) (lf 106390194929471084095537232) (lf 3490145)) (node (lf 10537312397) (lf 13893165191) (lf 1024109) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 16643981347) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 123709085556881) (lf 16980549853)) (node (node (lf 936845489248256136) (lf 123159932829786) (lf 936845489248256136) (lf 936845489248256136)) (lf 63225878437907) (lf 1810525) (lf 3359031)) (node (lf 101165338640520) (lf 12550824107) (lf 860261) (lf 3506539)) (node (lf 10671538318) (lf 1044949476249747592) (lf 8657936433) (lf 13087473688)))) (node (node (node (node (lf 1597579) (lf 123155772080156) (lf 1597579) (lf 1597579)) (lf 1859747) (lf 7315628109) (lf 1099011914909499570)) (node (node (lf 17043571204103) (lf 113261912113206) (lf 17043571204103) (lf 17043571204103)) (lf 783720904639398026) (lf 1744981) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 16913309820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482931) (lf 139103053766861) (lf 3162439)) (node (lf 120407194837147) (lf 1597507) (lf 15504007367) (lf 3424633))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (lf 56628540153895) (lf 12322848423588720623630) (lf 139104664576181)) (node (node (lf 96216999387271) (lf 133053390143546) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417126) (lf 1720470) (lf 3244315)) (node (lf 30238650327059) (lf 100617327796375) (lf 6510338139) (lf 3359067)) (node (lf 8043618172539944263818) (lf 1876173) (lf 1117020816129425576) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 13825761358) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 5436465225) (lf 13872528070709319761976)) (node (node (lf 44533509398543) (lf 16643981379) (lf 44533509398543) (lf 44533509398543)) (lf 97318524493969) (lf 12765570287955625001034) (lf 3162411)) (node (lf 6715326495144419672198) (lf 16711622837) (lf 106390194929469984315408416) (lf 3309923)) (node (lf 18144022454295) (lf 5973286983) (lf 8389501005) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 100067235512366) (lf 11476770955) (lf 11476770955)) (lf 15637881001) (lf 1008921229322158224) (lf 8658067577)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 53332555816989) (lf 3506487)) (node (lf 17044376608779) (lf 1532085) (lf 1908965) (lf 3408241)) (node (lf 53328528793629) (lf 5302214667) (lf 1657395038865129520) (lf 10201374744)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 13758980237) (lf 66528306159701)) (node (node (lf 43433863553039) (lf 15369420854) (lf 43433863553039) (lf 43433863553039)) (lf 7315234859) (lf 7852466261) (lf 3383707)) (node (node (lf 46732801187861) (lf 136355683172466) (lf 46732801187861) (lf 46732801187861)) (lf 12416622741) (lf 123709890928797) (lf 3162443)) (node (lf 120407060603019) (lf 811075) (lf 1908841) (lf 3375485))) (node (node (node (lf 13356032135) (lf 133051511095326) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 14027448523) (lf 9298276040563618513076)) (node (node (lf 96217938911371) (lf 13826023502) (lf 96217938911371) (lf 96217938911371)) (lf 11879702699) (lf 53332287332377) (lf 3359007)) (node (lf 87421443301511) (lf 100617260679318) (lf 6376087583) (lf 3539291)) (node (lf 51129237069837) (lf 56630151028807) (lf 7315677227) (lf 9663963152))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 7046766631) (lf 6510223437) (lf 16712007864)) (node (node (lf 114908697059465) (lf 119860592590926) (lf 114908697059465) (lf 114908697059465)) (lf 797232803100295312) (lf 121510733439179) (lf 3359023)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 1843408) (lf 3424615)) (node (lf 86441664234464075638292494) (lf 7047159881) (lf 1892559) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 113261375242286) (lf 13624270987) (lf 13624270987)) (lf 32438747504683) (lf 63228026183699) (lf 8658034785)) (node (node (lf 5570453523) (lf 15369764960) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 68725987057749) (lf 3440955)) (node (lf 50031738724379) (lf 12550774941) (lf 57731273482311) (lf 3539313)) (node (lf 18143888220177) (lf 113813212455051) (lf 64329148424243) (lf 136349643374616)))) (node (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (lf 1876137) (lf 14832738445) (lf 68727597867093)) (node (node (lf 43432789794823) (lf 138550679928886) (lf 43432789794823) (lf 43432789794823)) (lf 1450157) (lf 14832804051) (lf 3326223)) (node (lf 954862087250813074) (lf 1499191) (lf 139103053717661) (lf 3408207)) (node (lf 102815008776331) (lf 1859779) (lf 66527500754985) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 11678277678) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707719) (lf 113813078204559) (lf 2039929)) (node (node (lf 113810124955783) (lf 15033983072) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 66526963769369) (lf 3490079)) (node (lf 12282175639) (lf 66524279136281) (lf 53332555800657) (lf 3375457)) (node (lf 10537361557) (lf 13893181639) (lf 199018853187626) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 15435874339) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 114912858316945) (lf 14020102025498824900700)) (node (node (lf 792713258540826760) (lf 126457662455886) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225878454323) (lf 990912328639266970) (lf 3506479)) (node (lf 101715094462601) (lf 172627285393450) (lf 1035953273856082082) (lf 3359083)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 8657936489) (lf 95667712540696))) (node (node (node (lf 7453250302387237781643) (lf 15369355310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3959808043) (lf 16309199059) (lf 3195139)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 8929061901273753084066) (lf 68725987057693) (lf 3350935)) (node (lf 50029859659787) (lf 2072757) (lf 1612345848116297766) (lf 3473779)) (node (lf 1335331) (lf 981896882577490058) (lf 1666395090623021106) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ea48ec4850955 0x10b248fc7c90592 0x15f2490c4510a62 0x15fa491c391072e) (w 0xac2492c201040e 0x1e943a949278126 0x1ade3d286b69253 0x1d5c495c7910db5)) (q (w 0x23e42cc88fc925b 0x23e425f87f2925f 0x1e443c749319226 0x24d63d286d69267) (w 0x15343c787910e85 0x1e3e2cc86488e87 0x24de47681811159 0x77449cc6b70e7d))) (q (q (w 0x1a5c3d1866c9277 0x24fe3d2873e927b 0x1cfc4a0c7a50f45 0x15344a2c66d1287) (w 0x15f4494878c928f 0x1bca4a4c5990f1e 0x116c3e7494b8f4a 0x253e22d87b4929b)) (q (w 0x84c385873d0d8d 0x1a443ac49518742 0xcca4aac58312a7 0x25043c6495784c2) (w 0x13724acc66d1283 0x1e943b6495b890a 0xeca4afc7a312bb 0x18424b0c45f08c6)))) (q (q (q (w 0x1a5436049638212 0x1a8e3a486a28d83 0x1db24b2c233055d 0x1eb43364967926a) (w 0x25ae35f869312d3 0x25b636e87730d79 0x76a4b7c1230665 0x14cc41649718302)) (q (w 0x14dc41749738a5e 0xac24b9c97311ce 0x2084412897584fe 0x83417d801492ef) (w 0x25ee0a581e892f3 0x19824bec3190c79 0x17ba4bfc66f0c42 0x1524c0c2c70b46))) (q (q (w 0xf6c25849838052 0x1d4e4ae8752930b 0x76a4c3c5930961 0x4ac0ee498992da) (w 0xc3417e498b83e6 0x263e313860a931b 0x26461c283731165 0x1a06340872d0985)) (q (w 0x79a4c9c13b03c5 0x264c41049958276 0x26661a88168932f 0x524cdc0c103c9) (w 0x2354443899d816e 0x1a5c3cb499f90da 0x268e1c2883a9343 0x1c824d2c7490e8d))))) (q (q (q (q (w 0x26a63d589a78ee6 0x19624d5c35d0651 0x15bc2b9890b06aa 0x1c8e3a487228cb3) (w 0x1a3c37549ad8dbe 0x26c649c854a935f 0x26ce0c981970029 0x1cfc397c7a50e5d)) (q (w 0x26de34986fa936b 0x1ae44dcc79b0de9 0x26de4db87349377 0x228442389b31149) (w 0x22ec42980149367 0x6640c8819510a7 0x1cbc3cb41919366 0x21b446a80149367))) (q (q (w 0x215c45f8014937b 0x22844238014937f 0x270e0c4818b1383 0x1b241d0868b0e19) (w 0x271e23083b2938b 0x154c2ab85190a2a 0x271e28289c69393 0x1a3c3d4c7a90cd9)) (q (w 0x146428a83b29397 0x143c1fa84e2939b 0x214c05c88d6939f 0x274e34886dc93a3) (w 0x27564df80b911b1 0x6b24ebc339064d 0xeca0d6c1af0016 0x4c0d441af88ba)))) (q (q (q (w 0x217400a49d9801e 0x13724eec3b313b7 0xd824efc39b073a 0x1a4c37749e185b2) (w 0x19a2377c6bf064e 0x1aea4f1c5710ae6 0x210c00a49e5935e 0x1dcc3d549e7911a)) (q (w 0x1b7633686dd13d3 0x1a5437049eb8566 0x27b628783b28dc3 0x1afa4f7c79b0f31) (w 0x189c32a49f18d26 0x27d6132822693e7 0x67c4fbc0b903c9 0x27ee165822693f3))) (q (q (w 0x27f6487886d110e 0x210c44789f90029 0x1a4c36f49ff911a 0x221a349c6bf0566) (w 0xe824fec9fd059a 0x21b41134a018e06 0xe0c113486d921e 0x84c34586c89407)) (q (w 0x1b261fd84e28d17 0x78a502c0b703c9 0x28260cd8a078266 0x27d24fdc2cd13f5) (w 0x195432b85730c56 0x15cc30449f58412 0x121c2574a0b8ada 0x8241068336941b)))))) (q (q (q (q (q (w 0x67c0cd8852941f 0x2dc0f44a118346 0xe742594a13833e 0x66c00a4a158732) (w 0x26e43744a17833e 0x286e31386089433 0x267250ec9a10e39 0x26760f181e50286)) (q (w 0x1c7250fc19d03c5 0x288e39f8a218f4a 0x20ea512c79b0e61 0x189c3284a278cde) (w 0x28ae4d386bc9453 0x19bc47e4a2d8862 0x19e447e4a2f8ce6 0x280c47f4a318cea))) (q (q (w 0x752501c85711ee 0x24ac37541d58d26 0xc7413582268d27 0x24ae14f86550cae) (w 0x1c12519c6710ff1 0xcc2340c3a10d02 0x48251ac209041a 0x28de18d84a70392)) (q (w 0x27ec15c830f0661 0x3ec51b42b9946a 0x28d60df812093f7 0x28e643b85391041) (w 0x23c251dc3fb09b9 0x160251ec8390a6e 0x14e44714a3f8b32 0x1d4c2f94a419072)))) (q (q (q (w 0x20fc43a80149487 0x28545078014948b 0x129c0e08120941f 0x213c00a41c181fa) (w 0x14cc41a484f916e 0x156c41b4a4791f2 0x14cc2ad88fa9493 0xc440904a4b9492)) (q (w 0x20cc29988f68623 0x215c299881e949b 0x203c0b988e690af 0x15b42b98606949f) (w 0xacc4b681dc94a3 0x120624084ae94a7 0x2052125c2090495 0x2956456883502e2))) (q (q (w 0x1afe35f87490f59 0x194a3d6c96b03b9 0x1dc252bc56f0ae6 0x13d447347718d22) (w 0x11c252cc80f11fe 0x1d7a52dc3a9075a 0x9fc1b1475f8f4a 0x86c110835894bb)) (q (w 0x29864b385ee94bf 0x1bdc531c7910ef9 0x1bc03a80de94cb 0x299e3d2877880df) (w 0x5201cc3c70071 0x8cc4764a69817e 0x299c3b64a6b9122 0xf9c23e83b294db))))) (q (q (q (q (w 0x1dec3cd86e894df 0x1de64d0877894e3 0xc541c449a18cc6 0x29d63c6864e94e7) (w 0x29de0a481430029 0x9fc15a86930645 0x14d4473469385c6 0x1e4c33d4a7991b2)) (q (w 0x84c00086c314f7 0x29fe13c828114fb 0x228c41280b50f7d 0x2a0e25f864c9503) (w 0x1dea542c6151071 0x9fc15a477b8f36 0x2a16542883a950f 0x19ee33e867b0001))) (q (q (w 0x17f233ec9ef0edd 0x28641944a898c2a 0x2a360ce89be9517 0x1bd4547c79b0db1) (w 0x2a4e24f852c9523 0xe22124c2090491 0x221254ac21b043a 0x238254bc8b104fe)) (q (w 0x223a54cc8fb0a62 0x235a54dc8930a62 0x29e653c852f0a62 0x12b254ec233064d) (w 0xb8c1b24a9f876a 0x2a8e11982b49543 0x2a0a34ac6950df9 0x8cc2c146fd867e)))) (q (q (q (w 0x2a964a587969507 0x229a553c0bf03cd 0xb641718aa986da 0x2ab60a489be9557) (w 0x17ca557c19d0342 0x19ac558c45b0592 0x2ad630985fa9567 0x20aa38ec95d0e39)) (q (w 0x20ba4aec5310a66 0x25764ae88d90a72 0x1fb255bc6130cd1 0x208a55cc7d90a66) (w 0x79255dc8930a66 0x142c4f64abd80ea 0xac255fc4dd13db 0x19ac43d891f14c2))) (q (q (w 0x2b0608381e294c3 0x544df85331051 0x171455b485790ae 0x14cc4104ac38bf2) (w 0xefc4f64ac590f6 0x2b263b98764958f 0xc7431c4acb8df2 0xb8c1b04acd8cd2)) (q (w 0x2b4613f85c0959f 0x2b4e2e08acb06c5 0x213a56ac79b0ec1 0x16fa56bc9bf0a62) (w 0xd8a565c3631596 0x1d8a346c68d0dea 0x17e42e1877d0f22 0x1df634a835e8deb))))))) (q (q (q (q (q (q (w 0x1d824b3c9670561 0x170c1588761951e 0x2a6c05c8a68951f 0x2742421c88d1086) (w 0x108c05f89d50a5e 0x14bc45349d194f2 0x29a60ce819b114a 0x2b6647c852f11d9)) (q (w 0x2b6e1cd839d09c9 0x1c0c393c7930e4d 0x1c0c3c9871695bb 0x239238bc3a107e6) (w 0x140c4e34adf8c2a 0x2fc0608a44938f 0xf7c1ee827295c3 0x2b962e3866495c7))) (q (q (w 0x1392573c3bf0961 0x171c2f84ae9890a 0x1d5e3c8875695d7 0xeca3c8c9570495) (w 0xeca4abc445077e 0xdc2584aed8a0a 0x2bc61fa83b295df 0x17ba579c19d03d1)) (q (w 0x2bd6157857f0b6e 0xeca57bc3c70965 0xc6431d4af9893e 0x2bb257dc6510cae) (w 0x42c0f14aed8a06 0xdb257fc4af15fb 0x26842fe4b0185b2 0xc924d0c66b05c6)))) (q (q (q (w 0x10d42554b039432 0x2b0e56185bc886b 0x2c162cb86130ca1 0x2bd2583c5970cad) (w 0x1a443b686db0eb2 0x1bac37686970d1e 0xcfc2cc83270dce 0x16c2348c2330cd6)) (q (w 0x1b9e328865504de 0x1a4257ac26b0cad 0x2b242e046918592 0x6be23081ae9613) (w 0x12aa585c2331191 0x9841254b0d8732 0x1e463c88336961f 0x1f763f387dd0029))) (q (q (w 0x2c32588c2bf0719 0x127c2554b13873a 0x154c58ac439035e 0x2c4c00a885d0aae) (w 0x50c4298535109e 0x15cc17e860890bb 0xecc24682250ada 0x154c230845d093e)) (q (w 0x12aa58bc4a9088a 0x2c6e2ab8b198872 0x79403d8a17162e 0x340a1814b0172) (w 0x14d44754b17801e 0x1a3436c4b1d91ba 0x2c8613f82b1163f 0x2c0e55082e31605))))) (q (q (q (q (w 0xb5c591c3150719 0x382592c21d0442 0x39416a8b2780aa 0x29ec3814b29814e) (w 0xf4381c3a10002 0x56408a8111007e 0x2c0a01ec1f702ae 0x228c01fc33f04fe)) (q (w 0x1fa4471887711c2 0xfc4524115911e 0x1fac478887911de 0x285c08a85351122) (w 0x194405381e502d6 0x1624252846b0c0e 0xf2c1d985d90b1e 0x154c25583db0832))) (q (q (w 0x4ec0a581230aae 0x2c5c58e800f001a 0xc3c17e403f90ba 0x29ee2ec855e822b) (w 0x2c0e16d82e114f9 0xc9412b85cb0462 0x1bac2f985f1064e 0x1b6c34b868f0eda)) (q (w 0x19ac13f82b10dae 0x8cc521857e84af 0xb2412b468f8b32 0x182453d8879012e) (w 0x23a445c88a5022a 0x1b5e29a889110a2 0x290e333831d0c79 0x224431f833f0dae)))) (q (q (q (w 0x89a36bc5350fd6 0x18ac1a9852b0702 0x3432886570c4e 0x238c29a88f09657) (w 0x285c08a8608965b 0x14aa4cec99d14f6 0x1a3a50bc37506e6 0x444381468f8cd6)) (q (w 0x1ac401e81bb0972 0x17240fb86970d56 0xd8c565880b0de6 0x2440f2816b0316) (w 0x228c13f82570116 0x1f1419f88770592 0x22d446d888f0fd2 0x1f1a01ec057109a))) (q (q (w 0x156401e85350dae 0x267450b81150c12 0xf845958b2d1486 0x12341d983cd08d2) (w 0x111c273849f0832 0x2c7401f85570aa6 0x340078057162e 0x52c09d814310ba)) (q (w 0x127c2a9403d8246 0x28541d9803f895e 0x85610a801484af 0x95c34bc4190aa5) (w 0x95e21d8985163a 0x1ac64298535109d 0xf40f382570aad 0x95e26c8552807b)))))) (q (q (q (q (q (w 0x18541b689a1108d 0x82c106886510d2 0x1b5e00a89e7137a 0x297c379c29f0719) (w 0x2c94180836d0712 0x3405b80a700ea 0x2bea36bc1e50dae 0xeca423c6510ae6)) (q (w 0x1b5c423856f07c2 0x139c28485070a0a 0x52c09d85570aa6 0x11f4243825703c6) (w 0xf41ce8473090a 0x1b5e05381e484af 0xf6c4ee81a108d6 0x155c2558b1b0286))) (q (q (w 0x2c342828503095e 0xf62a9803d04ae 0x12c212bc27f1595 0x26760f3885d8062) (w 0xf601e89a18292 0x2a8234bc6970aad 0x40c0f34a179522 0xbdc1b64acb83ca)) (q (w 0x2c5e1f08556961b 0xeca2afc56d0abd 0x14a2027c21f009e 0x1532293c527075a) (w 0x2e40f3452988b6 0x1dd63a48774963b 0x181a595c485095d 0x120c2708b2d894a)))) (q (q (q (w 0x19441378654965f 0x21bc04987bc84df 0x76449c85489663 0x139420984e09667) (w 0x4241b481a8966b 0x2ce617b8610966f 0x193259dc79b0d71 0x1854326c66d1282)) (q (w 0x2cf64a285489283 0x133c59fca250f4d 0x19cc2768b418cda 0x1ec1fe4b438a5e) (w 0x7725a2c4e109ba 0x17fa4f2c32513ca 0x16f25a3c5c306ba 0xf7c02a4b498b8e))) (q (q (w 0x2d361368b4b8056 0x1cc25a7c18103b1 0x134c5a787319676 0x5cc2694b3b8302) (w 0x1dcc3994b5187da 0x170c26787658eca 0x5c40ec4b5387da 0x12fc3a1864e96ab)) (q (w 0x7b43eb47438b32 0xf142594b578f62 0x2d6e27684d296b3 0x2d7626889b50a91) (w 0x1afe33686bf03b5 0x17b23a3c7750e8d 0x27123bac59b08b2 0x7924e2c213092e))))) (q (q (q (q (w 0x272c3754b5f831e 0x25ac0ec46eb864a 0x2d8622885ec9397 0x7e4410818b1001) (w 0x11342a64b6383e6 0x2d9e25f854896cb 0x1f7a5b4c2d50719 0x1e9c3364b6b83e6)) (q (w 0x2dbe27f8b3c96db 0x221c1bdc37b1001 0x2cf25b8c4ed09de 0x1e6c3d34b7389da) (w 0x197c33687998f32 0x1c3638683a08f4f 0x19825bac26d0719 0x27a43ac4b778f2e))) (q (q (w 0x1d662cc857d0cda 0x151a4f4c0b903d1 0x15f249fc7a3127e 0x19925bcc5ed0ea6) (w 0x10b25bdc66d0f32 0x1a543d74b7d888e 0x2e06336836516ff 0x21c25c1c3cb0955)) (q (w 0x1c043784b8586ea 0x12ac01a84ae8de3 0x19b43cc8660806b 0x2e1e19c838c8f33) (w 0x2e0a5c4c6f10651 0x25643c74b83806a 0xccc019824a9717 0x1d5c2be4b8d8662)))) (q (q (q (w 0x257e4af866c971f 0xcc25c8c5990af9 0x1c1c1d04b93868e 0x17b433e865e8e0f) (w 0x2e5e3098662972b 0x20825ccc6270cd1 0x29dc09a8b6b96d6 0x29de43a883f002a)) (q (w 0xe325cdc18106c9 0x7cc3ef83551256 0x1e8c3d2873f0a96 0x21fc41f84ed0cda) (w 0x1e9613285b08f47 0x134a41fc4470aa9 0x1c2c1d0492b8302 0x2e7629b866c8e17))) (q (q (w 0x18f25cfc5590c0d 0x2e8630386110626 0xbdc09f83490665 0x12bc09a87de9747) (w 0x24fc3364ba5897e 0x5cc1bd8870927f 0x2b741d0437b8302 0x1cd63a4873495bb)) (q (w 0x19b25d3c1a709c9 0x1d644404b7f96fe 0x2ea65c588808eb3 0x22025bfcb7f06c1) (w 0x14543344bab9722 0x2ebe3348886975b 0x13b45ce89430a95 0x2e764a2854a9287)))))))) (q (q (q (q (q (q (q (w 0x2cfe3368b3f09a1 0x79a5d8c3c50955 0x22125d9c1e300e6 0x26a43364bb58dce) (w 0x11fc34b83b29353 0x2ee604a81da976f 0x12c439083b50861 0x1eb43d581230ee6)) (q (w 0xd2c32a47218cda 0x260e13189829777 0x157a188c0ff0621 0x834181455f841e) (w 0x91e10482468607 0x18e2127c209049d 0x15cc31d46398ae6 0x158610785608c77))) (q (q (w 0x1232180c20d0601 0x82c146448d873a 0xa461058290851b 0x932147c20b051d) (w 0xe641e5424d8412 0x18de2b986368797 0xbf217fc20d05fd 0x15cc4be42fd841a)) (q (w 0x18f62b9863c92fb 0x17521ffc39b07fd 0xe6c1fe45718ae2 0x16be2b785ae87fb) (w 0x16ca2d8c56f0b61 0x8344c645b38ade 0x26364e889728bab 0x29ea4e8c0b915c1)))) (q (q (q (w 0x12945214a7b841e 0x1e3e33a878e9487 0xef2311c56b0c45 0xe4c1f943bd8722) (w 0x16962b385a487e7 0xbaa312c56b0c49 0x81417442eb840a 0x11e61ca847885d3)) (q (w 0xa1223dc39508f5 0x80411c42858406 0xeee1c883ba8473 0x262a2aec2070ab9) (w 0x19dc37e498b8a66 0x210e4218aba8dfb 0x2d6a570c537169d 0x19d44c04b4f8a5e))) (q (q (w 0x252633a89489303 0x14a208ac20d0229 0x145c2a945298cf2 0x29fe1018a7e96b7) (w 0x2d725b9c52f16e5 0x14cc4a14b5d8a5e 0x1d0e33b87429287 0x25dec1f115c1)) (q (w 0x1a2400046878d0e 0x19fe33f80008d13 0x2341c6830001 0x1a9c07c40018d0a) (w 0x3e635480f88d0b 0x84a353c6c30425 0x1b1c10946a98d8a 0x1b0e38283a08427))))) (q (q (q (q (w 0x19b21d0c7090741 0x1eac33646c58f5e 0x1ace3cd86b28cdb 0x1ab2350c7730d41) (w 0x1d2435a46ad8e92 0x1a163a486848d6b 0x3e2352c7010d49 0x1e4c3a640f98e02)) (q (w 0x1c063c9870e8d8f 0x1b42367c7930d9d 0x1e5438c46d18f2a 0x19fe3ca867e8e0b) (w 0x1a0a361c7950d85 0x1e2c35446838f16 0x1c1e3c587068d53 0xe82000c76b0001))) (q (q (w 0x1cf438943a18ed6 0x1a1e39e86868e13 0x1a7a385c73d0e15 0x1bfc36a469f8dfe) (w 0x1a2637f86888dab 0x52104c2090029 0x83c00a42198432 0x7fe0ff8014841f)) (q (w 0x52105c20b0029 0x85c00a420d841a 0x1bfe42d8014842f 0x52387c81f0029) (w 0x219400a471390c2 0x1cf63ff80148e33 0x523a4c8690029 0x1c11340158f72)))) (q (q (q (w 0x360068226800f 0x89a008c011044d 0xe5c2ae42279096 0x23144ed455d8aca) (w 0x1dae1cf855e8e9b 0x29ea2b0c56d0ac1 0x15cc52147738ada 0x83e1cf820e8f17)) (q (w 0x1bfa0ffc84903fd 0x231411346ff9186 0x1c3e414870e844f 0x1c62389c8c90e25) (w 0x202439e4719919a 0x1d2646887488e7b 0xae200ac7c30029 0x14dc59d42b98716))) (q (q (w 0x1e563398b728f27 0x1c7a3cdc6731285 0x5dc1b0471f944a 0x1ebe19585d48f57) (w 0x181a3dcc105095d 0x154a3ffc8750abe 0x21fc1d987ff094a 0x21fc1d9847f10ea)) (q (w 0x8323ffc69710ea 0x2db240fc00d000e 0xfb45a04849944a 0x216e27386629097) (w 0x218600281070f21 0xdb4432c29d051d 0x230e005810b10d3 0x17c24a1c3b50889)))))) (q (q (q (q (q (w 0x1a1c37249db92be 0x137420885548dcb 0xc92521c4850a0a 0x127c5964a7b8de2) (w 0x18242508610965b 0x2d0651581da9677 0x5ac0f24b738866 0x20825e0c08b177f)) (q (w 0x163c2554bc383b6 0x2f1e5d88876978b 0x2f2624f8bc51659 0x2f2e5a48ac90cd9) (w 0xecc3ff8bc90aa5 0x15c23ffc87510fe 0x2eb65d68bc9854a 0x72a5e6c4470aad))) (q (q (w 0x2f3e0c581e500d6 0x2e7a5e8c4f516a1 0x1a5c3ff4b9f88e6 0x3ec18d811e8fff) (w 0x10ba08fc1e30396 0x1d414749a99352 0x2f4e0f2836d06e2 0x21da5eac67d0cc1)) (q (w 0x1a243954bd78bae 0x440038a4497b3 0x11cc3054bdb801a 0x11545a0842e97bb) (w 0x171c5bd4b41812a 0x2f7e42484d296f7 0x276a5f0c1f11681 0x97c19849db8b8e)))) (q (q (q (w 0x2f961e484b297c7 0x1d525f3c9ef0cc5 0x171c5d5865f13de 0x139c25583b50ab6) (w 0x1ffc4418615093e 0x21fc1d98515110e 0x2eae442888110ea 0xfb432f8a1d0859)) (q (w 0x12ac43b83b50b8e 0x111c44384e71762 0x127c44288870c2a 0x140c43c8bab0a2a) (w 0x220c43a887f0766 0x2f1a50ec5570ffe 0x2eac50e88790a6a 0x21fc1d98503093e))) (q (q (w 0x12943734a1d90ea 0x287443a887f0766 0x2f1e2c484aa9757 0x129424f8bab0ca2) (w 0x287443a887f0766 0x2eae15f8b86943b 0x154a5f3cbe716d9 0x48c4e54a1d943a)) (q (w 0x2fae0ec882097d3 0x25ba5f6c1230961 0x184c2fc496f85b2 0x1d76385875c97df) (w 0x2e0a5f8c0ad03cd 0x40c5224bf388fa 0x1ec5fac4af006a 0x11f45fbc4dd09c2))))) (q (q (q (q (w 0x17442e7895097f3 0xe3415f85f28ba3 0xb5a321c3390c86 0x193a5fdc38d053e) (w 0x19243b6878d0c86 0x67452246438f1a 0x257c2f64bfd8342 0x30062e385ec97ff)) (q (w 0x18c4601cbc90cd1 0x301e0b584e2980b 0x12ba604c3e909b9 0x184c5ca4c0b88e6) (w 0x30361a58656972b 0x303e0b984f509a1 0x2ebe3098615175d 0x2182608c6971439))) (q (q (w 0xc7431c4861821a 0x30563cb86629827 0x12ca60bc36f0601 0x18545f34c198062) (w 0x304e60986689837 0x13bc60ec3851001 0x308623984aa983f 0x30962678c23876a)) (q (w 0x11ea5edc87f17b5 0xfb4267447b95ba 0x309e01083bc95bb 0x24fa614cc1f10f5) (w 0x4ec257493f88a2 0x147c29083b29857 0x30b60f78c1c8a43 0xdfc1c6835117b5)))) (q (q (q (w 0x16642f982bf0706 0x7444104c2f88a2 0x134c217854b1856 0x289439189a508e6) (w 0xfb45b689691096 0x30c65a384d483a3 0x10bc2168711184d 0x30ce25d853f0d86)) (q (w 0x248261ac5c70cbd 0x9441094c25984a 0x12ac083848c986f 0x30ee1e08c398962) (w 0x220261ec6150cc5 0x7443ef4c2f985e 0x7464428451097e 0x30fe1a8834d17b5))) (q (q (w 0x10b2620c13b0961 0x24fa613c42f184e 0x307c44341d183a2 0x188a0e8c1d109da) (w 0x181a311c64f0616 0x192260fc62d08fe 0x18bc30446238c46 0x1024202842c8c5f)) (q (w 0x18c00e86889887 0xff2622c431085a 0x18543304415882a 0xdfc16a8bda988f) (w 0x31263dd8383071a 0x1ce42804c4b83f6 0x11cc30347398e0e 0x17e407b8478989b))))))) (q (q (q (q (q (q (w 0x65c5224c4f8bf6 0x314626e84e3090e 0x12ca629c37d0019 0x38262ac3c9027a) (w 0x12145fb4c57882e 0x311a62cc4e717ef 0x31644418c478b8e 0x27bc0e88879110a)) (q (w 0x312c60e4c5b96da 0x1534443864d0672 0x1f7a62ec969134a 0x30fe0fc8c4b187e) (w 0x2ebc1528c1d983a 0x153444384e718ba 0x22144b489a508a2 0x4f45b54baf98b6))) (q (q (w 0x12cc53bca770292 0x11442a6842d076a 0x137427083e900f6 0x26945d78883090a) (w 0x21e427389690e46 0x5345f24b6b83a2 0x48c09d8bea975f 0x17fc2dd8b8097cb)) (q (w 0x21c44e58c4505ce 0x29145fe81a71042 0x2f9425883b50792 0x138c239848702d6) (w 0x1c3461983e909ba 0x139c41e887310fa 0x14fc2a084b50976 0x1b1436084bf0fbe)))) (q (q (q (w 0x25a439187a914c6 0xb7c14245bb9102 0xa542fe86d10426 0x168c388870900c2) (w 0x309c2e084730c82 0x2d142f685f1085e 0x16ec200840f080a 0x108c41e887d10ea)) (q (w 0x1ea4531853f0976 0x25a43918b6d15aa 0x22145b5866d0ee2 0x16ee0e8887909ce) (w 0x15f4368c3b50961 0x103c20285bc9867 0x17cc2e58c36988b 0x1864320857f0bda))) (q (q (w 0x1c2c5008727189e 0x1dc42dd855b188a 0x19b43ab8a6315aa 0x21cc43e87a916da) (w 0x12d425d81d1107a 0x220c4428b6b0a7e 0x74443c84e717ee 0x2dae1e084aa8b77)) (q (w 0x2f6261bc5bb127d 0x17e42fd8c4f01ee 0x160c02b8641046e 0xed4522886f0afa) (w 0x12bc2558035027e 0x12d441e8873174a 0x30225d2c4bf0fbe 0xed41e0892113da))))) (q (q (q (q (w 0xb8c5c24bd98956 0x20025c2c13f10de 0x304c62885d3187e 0x24844f683b307d2) (w 0x21d41da83c90782 0x19142fe45d390fe 0x4fc5c2886f0dd6 0x11f42e984b10246)) (q (w 0x21fc43a8bd908e6 0x12fc3ef81d110f2 0x1c8c3d48a63186e 0x11444b489a50a96) (w 0x27bc4418c3d110e 0x30bc44285bb16da 0x1f7c4418c3d110e 0x27bc4428c37097e))) (q (q (w 0x16ec336877116da 0x20040cb8ae88ba7 0x208449081ef07d2 0x12ac6158a77076a) (w 0x152c2e98485095e 0x11444b48723134a 0x1f7c0e888790b76 0x7464428c37097e)) (q (w 0x10ba2ddc02d1489 0xc7431e45d387d2 0x2e161e484b08c8b 0xdb2604c30f0601) (w 0x13f43814c17982e 0x30be2a081db0136 0x7621e1c3c30765 0x4d452249b19362)))) (q (q (q (w 0x4241994c37827a 0x182c0b589e0987f 0x4344614c4b89c2 0x59c4fd81689187) (w 0x316e1ed8c3893f7 0xea461d4c5d8752 0x317e62e85569877 0x17f2630c1231815)) (q (w 0x154c43d4c6388e6 0xfa42714c6583a2 0x27bc42d8c6498cf 0x220c442861516da) (w 0x212c43c485b910e 0xf6c2558473090a 0x1ffc2a9855709ce 0x74443d885b18cb))) (q (q (w 0x106c1d68c1290b7 0x27342838c5e98d3 0x216c43f88750aa6 0x21ec63281d110f6) (w 0xbdc19841d183a2 0x5a407d812090b7 0x28ac21740fb82ce 0x144428683b29457)) (q (w 0x319630986528a23 0x12c2635c1491709 0x11445ce4c6d8292 0x1eea638c4e718df) (w 0x29dc3ef80a703fa 0x20840f1899703ca 0x30761c18c1c932f 0x13dc27d875d0b49)))))) (q (q (q (q (q (w 0x152c2a6825907ae 0x1dc44d285ed0be2 0x78a2d2c66d12d2 0x11442a5475d831e) (w 0x29c0a18a4498e7 0x1eec0f181e5005a 0x128c08f4c7588a6 0x41c03b85ba823f)) (q (w 0x1d7427084e303ca 0x13fc5bd45bb831e 0x221c41085bb1002 0x20040c789968b77) (w 0x31e604581e498ef 0x16ee43d85bb10f1 0x138c23983e91585 0x31e42174ac389c2))) (q (q (w 0x31ee43c84e307d2 0xcdc19a830d0605 0x31fe0a3824518fb 0x21c463f8acf10dd) (w 0x5ac0d18bfd033a 0x19b44dc89a718f6 0x31ee43c888316da 0x21bc0a38aef066d)) (q (w 0x21c41b082d905c6 0x2ff60b581a317fa 0x298c4dc8ad51586 0x22042ad87a916da) (w 0x21e4441845118f6 0x16ee410887b0b76 0x26e42a58bfd18e9 0x31d64b489a516da)))) (q (q (q (w 0x26e463a8bfd132d 0x2ff6273882116da 0x31d632b83550fbd 0x21ec4418bfd0b75) (w 0x5345c245bb90f2 0x31ee1aa838c97fb 0x2bea640c4a515f5 0x5c41b14c838b4e)) (q (w 0x321e31d8654990b 0x31c2644c3550cad 0x31c6289880103de 0x1f7c645c5971911) (w 0x16943b681f30bda 0x18fc439887d127a 0x5540ee45a58aea 0x163419a415581a6))) (q (q (w 0x323609f86570962 0x74444384510b49 0x323e0c984e08b4b 0x31441fc8a45090e) (w 0x221c2e385a498a3 0x187416f85fa8b4b 0x21f436a868b050a 0x186c32f46d5907a)) (q (w 0x167436a870d09ee 0x16fc2f685f1052a 0x171c1f783eb0eea 0x21cc43e8bcb08a2) (w 0x24f43cb876d0ab6 0x2db456a87a914c6 0x220c44385a51102 0x16962dd887b07d7))))) (q (q (q (q (w 0xed42fc8b050af9 0x48c25784b108e6 0x744561816b1396 0x2b543d48a630eae) (w 0x2204616855b16da 0x200464288708dab 0x2f6c2db838706f2 0x19a430986330bf2)) (q (w 0x165c2d485ed0b8a 0x984196824686f3 0xe1e25885950066 0xb940b583d7185d) (w 0x21bc27185ed1002 0xcdc1f485b518a2 0x164c25489210766 0xe1c1da83c90782))) (q (q (w 0x184c2fc85fd05b2 0x11cc1bc86570ca2 0x2fe43908bd9013e 0x21fc2a6854b092a) (w 0x1cfc41e887310fa 0x1c8c4f8893d0eda 0x26e43d48a6312d2 0x15842d2845116da)) (q (w 0x220c43c85bb10ea 0x169461681d110f6 0x220c36a887b0b76 0x21e42d285bb10f6) (w 0xde463883ea86f3 0xde62dd887b10f2 0xfae1d483e115f5 0x155a2d2c55306f1)))) (q (q (q (w 0x141450e887f07d6 0x7441bc88790b4a 0x1a9c36782848b4b 0x16ee28385528b6f) (w 0xde61bc88790b4a 0x16963d48a630bf1 0x1f7a367c4731855 0x11cc6158bf516c6)) (q (w 0x152c4cb816b09a2 0x25a439f873508a2 0x20841bc84ed127a 0x1e8a36ac88710f6) (w 0x21ec44386d508a2 0x160236ac1d106f2 0x2c142f647218b2e 0x27bc3a287710cbe))) (q (q (w 0xc7431d47a38e82 0xde461486d4960b 0xea41d68a1c8dab 0x16c410e863a943b) (w 0xa0c23b868897b3 0x2dc438688711862 0x21cc43e84eb09d2 0x2082438c5c3107a)) (q (w 0x1cd46124b71985a 0xde41f689690e46 0x304236ac6d510f6 0x28740e8887f1906) (w 0xed461c4bf98daa 0x30a62cb88469823 0x1ea43ab8c110afa 0x13145fc88810ab6))))))))) (q (q (q (q (q (q (q (q (w 0x28740e883791106 0x27342a94bf98daa 0x21fc43a85a7185b 0x30be0e88bf90daa) (w 0x27341da8b7d0aa1 0x25a43918c3b070e 0x21d42b084c510fe 0x195c5fc837907da)) (q (w 0x2df60e886d5185e 0x10b42be85e10b79 0x2db4391875715aa 0x156c60889690f52) (w 0x1b5450e8b7d1102 0x220c1bc84c507da 0x48c0a58bea86f3 0x2df624586108dab))) (q (q (w 0x2fae510872f1849 0x2fe618a838317b5 0x2e52608c12b03b1 0x11442c386070b8e) (w 0x21d42cb83dd1706 0x12ac27388870846 0x309620c83b2972b 0x21ec600c4511801)) (q (w 0x165c443893d0eda 0x2e5e5cb8650985f 0x21ec27681d1185e 0x30be443893d0f2e) (w 0x2e5c2428b9517ed 0x21e4443887b03a2 0x24f43cb8379185e 0xde4617887918b2)))) (q (q (q (w 0x19541378bf8972b 0x2e541bc8b978c4e 0x2c5c3ff4b9583a2 0x17ca58bc379172a) (w 0xbdc5c64bf992be 0x19443098be6985f 0x2c5e44381d1162e 0x2c5c618c4e70aa5)) (q (w 0x189c5dd4b17972a 0x31c6001814e98a3 0x19442d384230bb9 0x2e543ff8b170c4e) (w 0x7920e8c1d106f2 0x31dc4104379816a 0x79a58bc1f303f2 0x1eec5b180b514ee))) (q (q (w 0x7cc0fe8821132e 0x1eec0c78378932f 0x7e40fe88211002 0x1a438b4b6383e6) (w 0x197c2df861b00d3 0x21dc4cb8b3c8c37 0x27445e1471783a2 0x50c2404b958116)) (q (w 0x50c0c481e28903 0x18d631a86549787 0x1b9a63bcb7b110d 0x31d2641c3a90c62) (w 0x8dc43747178e2e 0xfc41a5868918eb 0x265c2a585e10b7a 0x1b0c39687170986))))) (q (q (q (q (w 0x17e423a84770e1a 0x166c20086130cae 0x160c1d986e70b2e 0x30e41da83bf0afa) (w 0x175c440855b1906 0x1cfc3ab8a6315aa 0x21d449e87a916da 0x20f4439887d10fe)) (q (w 0x131431f81d110ee 0x11d643d8c771106 0x130e05880ab1489 0x17e42ff83090c49) (w 0x1cb60e88bd68e2f 0x19425ebcc050765 0xb943444c0587c2 0x1c542ff886f00ae))) (q (q (w 0xeec239813f14ee 0xf3c01184ab0962 0x21cc2be857f076a 0x1f7c6458c85907a) (w 0x2c5e2a58547162e 0x21f45e585c70c35 0x24f43cb81d110e6 0x2cf230dcb6d15aa)) (q (w 0x111424b83fb14ee 0x1c442fc84c30d86 0x12c41dd8473090e 0x15fc1da80230956) (w 0x21dc439887d0afa 0x1ea4531875703a2 0x12ac56384dc892f 0x184c1f485f908e6)))) (q (q (q (w 0x165c2f086510b7a 0x1eec30d8887092e 0x111c22b845908b6 0x1d5c5318ad5162e) (w 0x24f43d48b6d0e7e 0x21dc43f88750ab6 0x2204441887903a2 0x11d643d84750e5a)) (q (w 0x17ea24bc51109c5 0x30e230dc61d05ba 0xeea53bc3a9077e 0x15fc36180230e22) (w 0x166422c84570c2e 0x21cc43e87591752 0x1ea43ab888103a2 0x24f439f855b0a8e))) (q (q (w 0x208258bc8851102 0x4ec5f2837b86f6 0xed464288870962 0x7443ac8599187a) (w 0x27c449e87970ab6 0x1ea4531875712d2 0x1f7c43c88831102 0x220c4428b17097e)) (q (w 0x1c4422b86c297cb 0x3214011854b0776 0x17e4320857d0afe 0x12fc5d287df08e6) (w 0x131458b84bb096a 0x744439887d17ca 0x1d5c49e873f0ab6 0x221444087a914c6)))))) (q (q (q (q (q (w 0xa542df4b179106 0x94c10985cb0bde 0x1864327857f0e16 0x166422c84570c2e) (w 0x20f4439887d1752 0x24f43c6876d0ab6 0x2db456a87a90eae 0x1b0c388483d9102)) (q (w 0x21ec3968b16974b 0xce4624447588ea 0x2c5e2a3864f08b6 0x15fa5d4c3a90a49) (w 0x91a2cfc59f045e 0x18ac5ed4be5805e 0x322432a829f04d6 0x265c3ef8355071a))) (q (q (w 0x152444281d110ee 0x265e23a887b128a 0x2c5a5edc10909c1 0x166449e873f0f1a) (w 0x265c63b872d1102 0x514257499790f6 0x18a43034b178912 0x31da642c47f1893)) (q (w 0x2e5e23a8885172e 0xeea5b8cc2b16e1 0x16d43ac857f0046 0x1c445b88473099e) (w 0x152c2f685c90d86 0x22042cc887310fa 0x1cd449e876d0e7e 0x7443d4875712d2)))) (q (q (q (w 0x77411b80a496e3 0x208443780570b02 0x48c09f8c37076a 0x21be25784ab1856) (w 0x111425481e906f5 0x133c261816b07d2 0x21bc239848909a2 0x115c3dd870d0d3e)) (q (w 0x2dc4223854508b6 0x22042cc887310fa 0x1cd44f884bb096a 0x1f7c3d4875712d2) (w 0x1cb40e88877097e 0x24745638bf686f7 0x21e2261c87f10ea 0x2e5c63b84c306f6))) (q (q (w 0x21ec0e88877132e 0xcac306437b88ea 0x130e24484ae88eb 0xdb22a2c07b03c9) (w 0x1cc40ef469f85f6 0x1eee2098af88e63 0x1e22174c6e305d1 0x1dd403446e38e16)) (q (w 0x2f2c56a87710b7e 0x21f42ad8b6d0cda 0x1a62e381d110e6 0x21dc03485d71101) (w 0x13b427d84f703a2 0x221c441887b06f6 0x29145f48af680d3 0x5ac0c781931042))))) (q (q (q (q (w 0x139c2428a3b09c2 0x74443b84ff1002 0x221c276887900d2 0x323a034c87b06f6) (w 0x40c5ac41938916 0x8c2be448b8216 0x16f443885e10afe 0x156c41e8717098e)) (q (w 0x25a439a88810cb6 0x1d5c5b6877b15aa 0x116438587890f52 0x13ac274887310fa) (w 0x1cfc2a6837b10f6 0x1cb443d8069127a 0x31d241ec8791106 0x132425788710daa))) (q (q (w 0x184c2fc8473098e 0x22142cb83d70ca2 0x21ec3ac857d0b06 0x1cd44f8855b06f6) (w 0x2db43bd8ad512d2 0x131e44087a90eae 0x15fc2cc8c210e2d 0x1c043c483bb0046)) (q (w 0xed41e78a010e16 0x196c439887d098e 0xdec27484eb00d2 0x1dec2ad81d110f6) (w 0x22043d4875716da 0x74443b883d0bae 0x2082263c8791106 0x5ac5ca81db033a)))) (q (q (q (w 0x28ec5fa44c98116 0xefc3ac8bb48dab 0x17e42228613076a 0x21fc36a847309b6) (w 0x2f22380c1d110ee 0x17e430986690836 0x132436a870108e6 0x27c456a877b1586)) (q (w 0x22042ad896916da 0x21dc44184c70e5a 0x1a41bd84e703a2 0x20041c28068898f) (w 0x21e41bd887b09de 0x131c62c837a80d3 0x31ec442406980d2 0x17b42f88599057e))) (q (q (w 0x22042e3893d0eda 0x21e45b187df0bae 0x74443b888709da 0x21ec1bd80690a86) (w 0x1a643d8069183a 0x78a1bdc4890955 0x6bc2ab44c78282 0x150e4db83628993)) (q (w 0x21fc0348a1d0991 0x1a60e8887710ea 0x12140e8c3bf0955 0x1c064e685548dab) (w 0x21ea396c2d90661 0x127c5c147598cf2 0x20f609589e49043 0x1d623b3c7230ecd))))))) (q (q (q (q (q (q (w 0x1a2437c0690aae 0x1a541b148718ce2 0x1ffc3138c0490fb 0x1a42a987588fff) (w 0x265c62e89cc932f 0x221c43f88750ffe 0x1a43ac886f10e2 0x1d6433a88848eb3)) (q (w 0x19c4443475980d2 0x199c32847ff80d2 0x21ec33c806890df 0x1d642dd87fe80d3) (w 0x1294582406980d2 0xc7432947598caa 0x21c605a81e68fff 0x187e310861f0ba1))) (q (q (w 0x82243ac17709a1 0x279a4cbc033020e 0x10fc27249b78312 0x1f8221fc4870966) (w 0x12fc3ca49e58276 0x227425f89e4943b 0x16842d185d093cb 0x2b1e0a481e68ba3)) (q (w 0x1a224dbc18b136d 0xeca5acc17902fa 0x279a5b1c51b0a2e 0x1c44b8011001a) (w 0x138c08584dc96e3 0x2e5e511842e972b 0x2dc2311c6e30c45 0x11942aa46e3912e)))) (q (q (q (w 0x2ed61a8838c96e3 0xdf43714bcb85aa 0x30ac3f04be98702 0x2fd60f781f91046) (w 0x22344f3897916f9 0xbcc315860897ef 0x2e7e5cf8b4885e7 0x30161b8836f0dc5)) (q (w 0x21e0e582a3010d 0x297260ec2c90561 0xd443714c2182ee 0x14dc0ed4c37869a) (w 0x1cc42b4c5982e6 0x31de2ed8ac498eb 0x2572645c5d71069 0x9a41c64c8f8bae))) (q (q (w 0x17e455b883a9923 0x19ac3bb878315d6 0x324e0fd87fa956f 0x12c264ac3371575) (w 0x32664ae8c97878e 0x2c6255bc87d156d 0x25cc41483b308fa 0x117c2318a4d12ba)) (q (w 0x40c42b4b1992ba 0x252429e8b789937 0x1664335855b150a 0x13744b9453d9072) (w 0x2bdc01684449293 0x292c12b4c9d878e 0x69408488250c22 0x2b9264fc16b12e6))))) (q (q (q (q (w 0x2094650ca5d154a 0x157c64f8857034e 0x20a44b9866b0b8e 0x139c272816b148e) (w 0x157e2ed8ac51292 0x25cc5268abf1076 0x2c6464e85d71052 0x326c272494992ba)) (q (w 0xefc25984450156 0x25cc4ae8c9d1292 0x171412b49499632 0x69c21088251937) (w 0x2e3a64ec16b09b2 0x16fc42387630b2e 0x9d441d85c70a7a 0x21464e807f139e))) (q (q (w 0x176c1d98ac51496 0x2ac22283b5077e 0x291c4178829149a 0x11f458c895d0bae) (w 0x25cc4a48485106e 0xf1c05884448a7b 0x25cc2438948971f 0x252429e88569293)) (q (w 0x14f658c895d171e 0xaca4a4c9ed09c1 0x53442b4c9f8452 0x7444ae4ca3828a) (w 0x2b543bd8ac2994b 0x329e2cb83e69587 0x8cc01c8ca31575 0x1d54653857f0452)))) (q (q (q (w 0x291c5628a4b1586 0x2c402385d70bb6 0x121426b8857106e 0xefc652848709b6) (w 0x25744b983fb1632 0x40c25740478a7a 0x138425583c710ae 0xecc4f6847d194b)) (q (w 0xfd44148a4d008e 0x25744b9853d07f6 0x14f421e895c808f 0x32ae24384aa9953) (w 0x1d8c656c7570afd 0x2aec6538b490466 0x328c0138a4b0766 0x12ac258891d08fa))) (q (q (w 0x32ac42b85db158a 0xfa458c8829149a 0x25744b983fb07ea 0x32a4023883b0a7a) (w 0x1942023cc8f148e 0x157c4b9453d9902 0x12ac1e3883b0aea 0x2574255843d12ba)) (q (w 0x2bec5ec86e68abf 0x17e453685ec9633 0x19ac41c8a850b32 0x2f661d38b1894db) (w 0x2f62640c6e1193d 0x11f42428575149a 0x9e43454bd992e6 0x1c542ed8ac5045a)))))) (q (q (q (q (q (w 0x17e4011861d0776 0x1d7c533857f0b7e 0x2de42f6876d1252 0x20744ae84230cd6) (w 0x11c3da845b1062 0xf3461485c7105e 0x20a45268bd90766 0x1ed422d8a6d08fa)) (q (w 0x20ec2e3882f008e 0x25cc24288371496 0x27122afc55f08e6 0x17242e5830904ba) (w 0x17fc069854f1566 0x26943b685bf0bf2 0x24d456a877b0d46 0x19ac4bb86d90dbe))) (q (q (w 0x116c4188827103a 0x976412827f0592 0x44c0ba82e70d09 0xfcc38d86830e0e) (w 0x184c2fc86f50f02 0x16642e488390ca2 0x20743358ab30be2 0xb2422d8831104e)) (q (w 0x1aa438d411384fe 0x17242e583f30612 0x170c2fc85ff045a 0x1d7c53382af0b7e) (w 0x153e3bb876d0dc2 0xf8408981231309 0x22c04884450a9e 0x108c412827f04ba)))) (q (q (q (w 0xf341648831103a 0x21bc41c411383f6 0x17fa12ec5970b32 0x299c13a86859602) (w 0x974559876d0a9e 0xb2441b8831103a 0x17142a785f084bb 0x1fec12e81128a9f)) (q (w 0x139c26c89ed0a26 0x11cc41484c50846 0x2ada089c485106e 0x69c412827f0a9e) (w 0x15c08984e302d6 0x207426284230cd6 0x121441b84731062 0xc9a089c2c908b6))) (q (q (w 0x184c19c85f914e2 0x15fa12ec6510cae 0x9742cb8ab30ea6 0x2aec11986911072) (w 0x4f40a681231572 0x2b1408988571932 0x20bc4ae8a4d0bb6 0x121c23980470f6a)) (q (w 0x25cc2428a4b106e 0xb2455b41138abe 0x11cc64e84470836 0x209413f806d02d6) (w 0x11c3da84e3034e 0x215c2428a4b106e 0x157c4f68487078e 0x257408983bf0766))))) (q (q (q (q (w 0x20a4526897308fa 0x2572089c95d18ee 0xdd4412441b8bb6 0x19a430986f504fe) (w 0x116c16485f10b8a 0x2b14561876f0cd6 0xfa426d84d70836 0x121441b8a4b0226)) (q (w 0x11c3da882f08e6 0x3292023c55f12e6 0x11c4b9895d1476 0x44c0e889ec8227) (w 0x20a44b9895d149a 0x12c2023c0470abe 0x322a089c4ab132e 0x215a023c95d008e))) (q (q (w 0x328445381a7034a 0x137447f816b09ce 0xefc21e8abf09ca 0x293433584b315ee) (w 0x11c29988bf12e6 0x106e4ae85db158a 0x69c2a7c03510ad 0x157e20d89730206)) (q (w 0x25cc272843d0955 0x2ac42b469192ba 0x27b465088fe8d53 0x157c45384ab077e) (w 0x25cc526866b09ce 0x2b140238533117e 0x1a440b5895d0bb6 0x157c51d854e8abf)))) (q (q (q (w 0x257420d86910206 0xaa42df441b92e6 0x254c56485ef0afe 0x32522a7c66b0ee2) (w 0x175c52382290466 0x157e4ae85db158a 0x1a46575827f12cd 0x8cc347825d11f9)) (q (w 0x229c0d38ca31576 0x1f2448f80931642 0x11cc22383e108c6 0x25cc20d848511f6) (w 0x5ac56280470a66 0x25741df84b10246 0x11140168c748d1f 0xefc258868f0deb))) (q (q (w 0x25cc20d848712ba 0x257425486f48d1f 0x1bd64b9841b090e 0x69c2108c9b114d) (w 0x12c41e3885700da 0x5ac56284870dea 0x1214525868f0766 0x176c27185d7148e)) (q (w 0x25cc20d847d12ba 0x11c29988bf149a 0x7b411981d48843 0x664651880f1576) (w 0x24c59088a7034e 0x12c43e4891f0246 0xecc210843908be 0x2b140b58a4b0d1e)))))))) (q (q (q (q (q (q (q (w 0x175c2ed84e3148e 0x14cc45f895d149a 0x106c23e8485008e 0x10dc4ae41d592e6) (w 0x2d2447f442183aa 0x15fc3aa8ad51586 0x291c5628a4b0466 0xf9c2eb85db0b2e)) (q (w 0x328c0138abb0842 0xecc42b83bf0962 0xfa41fa83fb09b6 0x22fc4ae8a4d03aa) (w 0x121447d847d090e 0x11c29989730836 0x9fc60b88a683ab 0x14cc4ae85db158a))) (q (q (w 0x13642428487008e 0x9d44b9841b03aa 0x165c328892e8843 0x1d5c2fc857f0c26) (w 0x2a8c36c86db0ef6 0x27b41df84450116 0x23ec23988bf149a 0x8cc0238533090a)) (q (w 0x175c52385db158a 0x106c0ea84d712ba 0x22c4a1468f92e6 0x1b843ab82b50b06) (w 0x171c2df87690ec6 0xc7c210868f11fe 0x2b1411980470a66 0x25742eb8a470bb6)))) (q (q (q (w 0x25cc20d81d509ae 0x165c606892e863f 0x2aa2347c0470a66 0x17fc13a827f05b2) (w 0x1b843bd82b50deb 0x11cc2bf875b0eaa 0x292c0ea84d911f6 0x106c24280470a66)) (q (w 0x229a383ca4712e6 0x2ac1b6891f12ea 0xb642af8ca300ea 0x1d54370877b0bfe) (w 0x136447d84730eb6 0x106c2428a4b03aa 0x14cc0458a4712e6 0x25742ed8ac5008e))) (q (q (w 0x9fc1ba88a68abf 0x1aa238dc0470a66 0x106c243895d0162 0x45c0dc46a992e6) (w 0x1a2c359806700ba 0x172c36c83f30d86 0x7b41588a8f080e 0x1aa43e4891f14c2)) (q (w 0x1c4438a87050e36 0x8d42af857d0776 0x2b143478707045a 0x203c22285db0116) (w 0x27b428983cd077e 0x22f42628423149a 0x2aec273885511ea 0x14cc45f8a4b063e))))) (q (q (q (q (w 0x175c5238485008e 0x106c0ea84d712ba 0x1a14453405d92e6 0x153c13a827f0efe) (w 0x136447d847314c2 0x11c2998a4b03aa 0x291c4b9841b090a 0x45e354808b158a)) (q (w 0x45c2cb853d125d 0x23fc2e38485149a 0x7544ae85d700ba 0x11c299841b12e6) (w 0x30f42a7879e822f 0x2c6447e892f0b8e 0x2b1408b8445077e 0x23ec23e8a4d0cd6))) (q (q (w 0x291c2428a4b09ce 0x75426b895d0bae 0x17447f89730836 0x25742ed80470a66) (w 0xac41a5842080bb 0x184c2fc87830dc2 0x17cc49786570ca2 0x111c47d84730cd6)) (q (w 0x2b14049891f07c2 0x121452584630f92 0x10641d985d7148e 0x106c23e81d500ba) (w 0x14cc45f8a4d12e6 0xac208bc95d008e 0x1db43708a670dea 0x291c52581170eee)))) (q (q (q (w 0x2b1448f80930bae 0x136424288fb08e6 0x10641d984630f92 0x25cc20d847d03aa) (w 0x257402e88bf149a 0x25742ed80470a66 0x1760a18a1e808f 0x2ab208bc14315e5)) (q (w 0x79c0f28a69033e 0x8320dcc8a7008e 0x127c61241d5820a 0x79218fc4e509c6) (w 0xc4c17e43f38342 0x258a20dc6110c0e 0x173433044218912 0x153e0c581e489af))) (q (q (w 0x7940a481a115ad 0x29e4023811703ce 0x2f402e8ad68abf 0x29e4023855f016e) (w 0x1a1624286108b9b 0x121430383130c21 0x1a3c17e86108d1f 0x176c2e646a9890a)) (q (w 0x1ace1458c168b9b 0x11c0d0819d15ad 0x50c42946f594f2 0x175c53c47058292) (w 0x2fc08487908e0f 0x52c0f381e3131a 0x1c1c53c85cd008e 0x42c22184b28e37)))))) (q (q (q (q (q (w 0x263438281e30ea7 0x1d5653c80470172 0x274c452827f1545 0x48c19c83270dda) (w 0xd8a3adc23303ce 0x9fc15747638556 0x274c4dc875b0ec6 0xce419386ed0dd2)) (q (w 0x79c09188790466 0x1d6e45281e502d6 0xafc13f8b1f055d 0x22943ad876f871a) (w 0x7940a4816b1422 0x2244119875503ce 0x21e43838ad90e36 0x21ea3aac5cd008e))) (q (q (w 0x14bc0dc85cd0ede 0x11c0f2816b0eaa 0xabc3b18aa28eb7 0x1ba44e989b904fe) (w 0x1d6c19c83270dda 0x27540f281b902d6 0x29e421181490286 0x14bc43d8233008e)) (q (w 0x26320dcc5cd0eaa 0x1ba60f381e30ea6 0x6e60238a790372 0x29e40dc81230dd1) (w 0x2b6438d8893008e 0x6e63aa852f0e0e 0x229a374c1a11519 0xcdc54d46ed84fe)))) (q (q (q (w 0x1c6e548835e8e0f 0x21ec13f87538562 0x2ba454c8aab0b9a 0x1d6e2e6891e8eab) (w 0x157c0a48ad7014e 0x1d5402381e30286 0x1d45748c17114e 0x5240a18ad700ee)) (q (w 0x22c0f1814b1536 0x1d560dc80470abe 0x1d5437a80ad0eb5 0x1c1a3adc0470abe) (w 0x26e41b28aa105b2 0x9fc3ad82b10db2 0x5ac04585cd10f6 0x2a6401781a3114e))) (q (q (w 0x1bd401884b3090a 0x11c2af875503c2 0x285c15847078372 0xb8c5458aa08eab) (w 0x6e455781e48eb7 0x17023b1c04703ce 0x50c0f147618ec2 0x26fc0dc86e90edf)) (q (w 0x1c1c3b180bf0172 0x1a4c4e04707808e 0x2fec5e982330672 0x85410687190e26) (w 0x2e44e880b50bae 0x1a4e0f1802d0116 0x21dc13f82c90ea5 0xb8c38385310b9a))))) (q (q (q (q (w 0x1d43e28c171146 0x1a4c4278a99014e 0x41c574814b1086 0x1c1c29885cd09ca) (w 0xb40dc8adb0116 0x2b5a349c04703c6 0x1a4c22080770286 0x1a4e02381e3005a)) (q (w 0x210c13f82c90ea9 0x12cc2428c7d1532 0x2b401780310f8a 0x173443b86f51146) (w 0x5ac04587070a62 0x7840dc819d0346 0x1c6237ac0470d26 0x210c13f82c90eaa))) (q (q (w 0x27041078a0f0d52 0x274405a80bf002a 0x6840ce81e10dea 0x11c349816b0346) (w 0x2702349c08b0372 0x50c3ee46f585c6 0x11c34981e68e0f 0x9fc3ad87188ea7)) (q (w 0x68c11989c10d52 0x175c0f2871302d6 0xfcc52289e7041e 0x1d560a4814b0246) (w 0x157a3adc3c10765 0x173402387530eaa 0x1a4c08b86930372 0xcca023c1b9008e)))) (q (q (q (w 0x92c10e82610606 0x8b453e41b998fa 0x156c2fc455f846a 0x1a4e16487be8b9b) (w 0x242a3a9cbd50bdd 0x2e941dd475594ae 0x1dec2fe47638722 0x1e0637082ae8eff)) (q (w 0x240a191c2e30645 0x159453e47838bae 0xf742584565872e 0x210e04b82b28f3f) (w 0x31f242bc6671609 0xad2437c1b9005e 0x139c271471b8e36 0xd7c114872c90ef))) (q (q (w 0x1cb63708695055e 0xd7a43cc23311f1 0x145c0d7493585b6 0x19824b1c55712bb) (w 0x156c2fd49678b8e 0x25c05087b492e7 0x20ac04987c492ef 0x11542f9498d92ee)) (q (w 0x1b7636e82b4932f 0x27aa4e2c0a10f59 0x21e444949eb8466 0x11445cb854c90f3) (w 0x12143034a178cf2 0x20ac0b8880a943f 0x11442174a459146 0x292e33c8b60948f))))))) (q (q (q (q (q (q (w 0x1b4a3bec77d0d89 0x1f42142c2850d0e 0x1c38c46d385a2 0x1a526c907001a) (w 0x207a530c2cd0596 0xa42534c2cd0596 0x1c4e04a6d853a 0xdb2538c8ab001a)) (q (w 0x2f40f34a798346 0x932546c1371517 0x2d12126c2bd0bb2 0x445384a8f8bb6) (w 0x136424f848c94e3 0x1c006870e89b3 0x1c742174a919066 0x2a6622a83ed15d6))) (q (q (w 0x2a4641980111521 0x2a6e3048b3b12f9 0x131a550c4870959 0xff2551c3370212) (w 0x2aa62728b350182 0x98613382610579 0x2aae27684ef1035 0x229c0cf819b137d)) (q (w 0x66c4558010955f 0x2ade24281b09567 0x1f7a55cc14b03cd 0x12ba400c80103f2) (w 0x1dcc3044abb8216 0x206425f87d6957f 0x23c425f87ea9587 0x7f422d8742958b)))) (q (q (q (w 0x229c277880495af 0x2bce0a18afe95b3 0x2c06126803303cd 0x1d4634587510ab9) (w 0x10ba58fc3ed0859 0x1e41484b6187da 0x9325bcc1e504c2 0x66c3b74b9784c2)) (q (w 0x139459a83fc8edf 0x52405e81e887fb 0x121c5548116974b 0x68c56d8ba50416) (w 0x52c5074aa98516 0x29c0568a0e97a7 0x21745074bd58296 0x13fc479485d833e))) (q (q (w 0x2382555caab101a 0x18543e84adf95be 0xc041b64bd98faa 0x30a634b852a984b) (w 0x163c5c14c758aa6 0xea424f8b2d0956 0x156c44c4c7798ea 0x39c20e8088991f)) (q (w 0x3256056841d81be 0x59a64cc075182d 0x2b1a64dc1370092 0x9a40b04c9d817a) (w 0x2f763098bdc993f 0x2b060058ac107f9 0x328e1d383a90a55 0x154a52ccaab14b1))))) (q (q (q (q (w 0xd4c1c64ca59946 0x12bc01a814e994f 0x8f405782bc9953 0x11a41d940af859e) (w 0x1e9432b42cf88ce 0x119e32a863b0752 0x102655c6710cc1 0x11ba00dc3d90036)) (q (w 0x1c3a020c46d074e 0x17ba058c0ab0162 0xfb44d443d98b32 0x1ec0d4446d8a6a) (w 0x26a61a7865488df 0x26a2657ca630bfd 0xfb44164cb18c66 0x32d61f684d29967))) (q (q (w 0x123461c80050795 0x19c42e38bfe996f 0x32e613f85be97ff 0xcca65dc4ed1059) (w 0x169c1d94cbd9536 0x23fc33b891a997f 0xd2c1984a2f945e 0x330e2eb85b09983)) (q (w 0x25562ad89550cd9 0x16ca5efc17717bd 0x12fc3ec45b387c2 0x331e1a3838c998b) (w 0x52c19a4cc9859a 0x2a8e0a08aa29997 0xc4c301810d0605 0xea41d6846a999b)))) (q (q (q (w 0xccc66684ae999f 0x2e0a668c34b1776 0xc0a669c4ab07ba 0x335619a8331020a) (w 0xcd266bc3e300a5 0x336e12f8cd9827e 0x33761c0837d1521 0x195a608c1eb1821)) (q (w 0x296266fc4ab07ba 0x14a670c4e709c2 0x12c40b3803707be 0x3396228888e99c7) (w 0x339e16982d50dc5 0x223a674c5090aa5 0x2643444ceb8142 0x4dc4f34ced8e1a))) (q (q (w 0xe7c2b04cef8266 0x1dce1cf87728ac3 0x215a01ec03d008d 0x42c26c4857894a) (w 0x1e962b787a489b3 0x6a61bc349186d 0xe743dd401b84aa 0x2c605a80b084ab)) (q (w 0x24aa09cc13919dd 0x19c457547bb8a6e 0x207e008881e9257 0x2b92575c66f1879) (w 0x4dc5f84c3d8ce2 0x2d4629a8b5099df 0x2ee2607c537181d 0x14d45e84bb98a72)))))) (q (q (q (q (q (w 0x25c629b897097a3 0x31ca2b2c2070ac9 0x277c5a24c738cf2 0x2e865288ba099e3) (w 0x320a23dc39508f5 0x1463f4c838762 0x300633c8c0098ff 0xc7a650c6711941)) (q (w 0x80c142431f95b6 0x2b060ce8ac0850b 0x2ca25c5c6751715 0x19bc4a04b298006) (w 0x2d4e29a8b529283 0x2d0249fc679127d 0x159c2e84b418a72 0x187e2b4861e8ba3))) (q (q (w 0x190a2afc2010abd 0x19c43d146438cea 0x31c00180c88f47 0x326113881e818f) (w 0x291a3bac6790ee9 0x14c4639481f8a62 0x285e2988a16948f 0x24fa359c00b0d65)) (q (w 0x14d4425493f8a62 0x2f8629c8be09097 0x292348c6710d21 0x206a639c6830d3a) (w 0x29c2679c8ff03de 0x18f43044a719156 0xb460c4cf59676 0x2c0658082bc9833)))) (q (q (q (w 0x26da3ffc34f0ffd 0x139c2704cf78292 0x33ee2ad857e99f3 0x33f647284530fa9) (w 0x33fe3d984531015 0x92a680c30f0665 0x12c2681c303000a 0xb419a4d058796)) (q (w 0x1d044f78c3c9a0f 0x342e0c484c69a13 0x343600682270411 0x246a41fc4e7107d) (w 0x131a687c9150b32 0x153a0a0c141187e 0xdfc54844c7816e 0x344627a8c3c987f))) (q (q (w 0x2362689c5910c11 0x79a68ac7c908aa 0x194c41c4d178166 0x24442cc89169a33) (w 0x3400887129a37 0x347616682cb14c2 0x1c00680110e91 0x3402690c90b1a3f)) (q (w 0xfb42e14d018686 0x75c1f68a2a9a47 0x28ae09f833283af 0x1daa3b2c7650b85) (w 0x216c692ccf50482 0x97c42d4d2785ee 0x18544874c2f985e 0x2932694c90b120e))))) (q (q (q (q (w 0x443a489bd0c2a 0x34ae6948007001a 0x1c0068011041d 0xbb40644d2d8ada) (w 0x34c600882089a5f 0x18ea699c227001a 0x13d44784d358942 0xb341c64d379032)) (q (w 0x34ee30a889c9a73 0x192a69ec4a51631 0x121401a4d3f8b32 0x5bc0b686889a83) (w 0x5be6848a4682db 0x24aa684c19909c5 0x1cc387467d8cfa 0x35161b88a909a87))) (q (q (w 0x195a017c02f1a0d 0xdbc6a24d0787c2 0x350e0168d429a8b 0xe326a3c25f0719) (w 0xb243da4d4994d2 0x35361f484e49a97 0x34ba67cc47319f1 0x353e19983350482)) (q (w 0x198a60dc66f1835 0x1e5c5eec4d117ba 0x35464b4893d0e6a 0x2dea6a9c7971879) (w 0x20bc27f80470ce6 0xdcc3fd83751076 0xd4c2d486569aab 0x154c13489fa9aaf)))) (q (q (w 0xd4c3294d59871a 0x357617183249ab7 0x194c6ad834f1a59 0x357e01e87d89ab7) (w 0x2c6a6b0c557008d 0x2c546b04d63893e 0x2c5602387e70fe2 0x2c543f485391abd)) (q (w 0x1c1e0a48706962b 0x1fc400680110fb9 0x82a6afc7f1000e 0x33d26b2c011000e) (w 0x359e1a583471a5a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1188999232510689289),(23,101167351849095),(26,1720455),(28,7637699726526800527495),(30,1302623),(31,15101239446),(32,123159329751184),(35,1835103),(39,7822338328240803946633),(46,14698143891),(52,11677712430),(55,792727552393306248),(67,66498447057536491931697290),(87,788223404620783751),(88,932325396946477086),(99,927837191354318991),(100,1026919683100868776),(124,130869245464505973024653331),(125,7822248248550802792584),(137,108864671637642),(138,102266796662930),(139,120407194755214),(143,544757393989323757898312097932),(156,716156463526002742),(160,101167351980179),(170,389328223416177169592316521737857825644558),(182,123615100178952994481725446),(183,563003285909921824),(200,707150362641645626),(201,1094495670428213395),(214,981886983952629915),(215,8412728724089973891266),(220,599232499111764944048062873734),(224,121508115734677),(232,14094557385),(234,873796744135131270),(235,1906771832011838081049535115870222),(255,80273610948643),(260,873790146729820294),(261,873792345753075846),(262,873796743799586950),(263,124804368777350),(265,14905419600110310195234),(266,873791246241448070),(267,873793445264703622),(268,873797843311214726),(275,107214464712872),(284,10847144907794660253702),(291,819750800968704134),(292,1035927981531660455),(293,1035923583082487942),(294,55012618834602977764950150),(295,1035927981531652230),(298,1026942225236975816),(299,486442639785582618),(302,616564261504849560192244039702),(304,833262149740863630),(311,16712106153),(322,163425616307353245215308726278),(326,102266259734699),(327,95669055742090),(328,102266125508746),(348,125356607938735),(359,8412728724089973784721),(372,14757656497436332810258),(373,11289920815357093109778),(377,1121529913046163637),(382,837769598330101906),(383,1089973376620331187),(384,1089971177462849682),(385,1089973376486105234),(392,116560246309013),(399,8412701700842472407194),(401,11437499272096421175334),(444,113810125045905),(445,16309076115),(451,8560329705973257543854),(464,14794739153262386675778),(477,1468216364308684806),(478,1468229558448218118),(481,8412670172896100368519),(485,1035941177416278150),(492,13577380165530235494448),(501,9298280542513038762185),(505,120407194714251),(510,986403780940742794),(511,119860459298954),(522,130305953980554),(525,8966135548799832473746),(526,53199082445646305766228104),(528,133605830647955),(538,115462748365003),(543,8080606234080112173199),(563,623997044361362754161677336743),(566,576510785451843598),(567,7490215850328657715346),(570,73753441132041179422449815),(572,1522266157712302098),(573,34458075586179676921987090),(576,14295490707),(581,127007485812883),(582,1089990970819895442),(587,68916852301775236653883546),(609,16308682899),(611,96217939026059),(612,1026944424327372994),(619,1711438235534524461),(620,133055739748507),(648,8412710713539151020189),(656,9335079443521531822237),(659,1135030266232520860),(660,12986944728738331623441),(670,9298280542513307353309),(673,190769227186202),(674,111611101692043),(679,87421711663243),(686,194621209362531),(687,2089335797133173826439968242941962),(688,1982691),(690,29922832695026112912244742),(696,15906472108),(719,13208413748962376736809),(722,4722888963654916227154),(727,136355080093864),(728,128108541313192),(729,136355079921832),(731,2028384577127457100133599765872650),(733,16980386011),(742,1666395641519857746),(744,309521583849251543470790049826),(745,12323339323644752551950),(746,837771247731761298),(781,13651153627726985224245),(783,309521584144417456451582492706),(785,4192714342501109059612010883309064809450373186),(786,13724936103172250435636),(791,1139544311555596466),(794,136903493353653),(795,1135043461982863540),(796,1117027414004367540),(797,1135041812513849524),(798,1135043461982617780),(801,1855549573910167632),(802,138555110105300),(806,4722911482202540408888),(812,15369183352),(822,28455207006),(829,14351864145614343323654),(830,209465354354736),(831,14499438098204019736582),(832,297135835857880420980431011864),(833,14647012050793696149510),(834,133605831172274),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,229252134158362),(839,133605831172277),(840,4612046338836392173582),(841,837748699420827695),(842,3547451),(843,1843405),(847,1094477525197996179),(848,3481873),(849,3514641),(850,3547409),(851,14315123789751604543522),(852,8966135553747634798738),(854,3514649),(856,8043708237934213775455),(857,8929066404873044705419),(858,3514653),(859,3383583),(863,4722789838828884672526),(864,3547423),(865,14499591248083033849922),(866,28992077918),(867,3187043),(868,990912328437547147),(871,10671562835),(872,1228871),(873,1089968428347703312),(874,133605361311945),(875,87421510361227),(878,4722789847075960176654),(880,3547439),(881,819754099772031030),(882,11326598117525976858630),(883,1121530463070748872),(884,8265127720761850642528),(885,4722789852024635015190),(886,1008908577555210283),(887,1292563883072208918),(888,3547447),(889,1507501),(890,56220437682920203387068467),(894,13872496542762679066649),(895,80273610948709),(896,9335079445721091997890),(897,2028448957264014187361744988487686),(898,981872140075745370),(899,716155913770188824),(900,3318087),(901,14942313105852063088706),(902,15052993570294320398402),(903,711649014735487006),(905,1035908187906162790),(907,921139219441970303187357958226),(908,1089951383434608754),(909,2176941006520437751822),(910,3023183),(911,2842959),(912,1612416766616059942),(913,3514703),(915,3187027),(918,130873009199293903900368938),(919,3383643),(920,12802463742563576889358),(922,3514715),(924,2515266406971510306941989988876316),(926,702641815480746012),(929,299612622926008835875686055961),(931,3023201),(932,1116972981198831736),(934,125903880405126),(936,282281160255261575416230772770),(937,4722929496601989546032),(938,15369437304),(939,3449191),(940,1135044011537178808),(941,8523422699330777702594),(942,120407194837142),(943,3383659),(944,166583259971626),(945,30226244894692669781499910),(946,190771844694058),(947,2974031),(949,1884387),(951,12550660243),(952,3481969),(953,1859759),(954,1657384043413250121),(956,3121523),(957,3416435),(958,576512433309761578),(959,1878064824006098994),(960,1950085030084952102),(961,15369625702),(965,16645005533),(967,1693419988130259032),(968,8486326530506415587462),(969,27808651491856696322809878),(970,563003285842886688),(972,576529479565672542),(973,4612122917624390877215),(975,15638012054),(977,13024522781072883941456),(978,128108541313191),(979,4722929496601989464156),(980,28186771550),(981,1414180314733232157),(982,4722789838828884639758),(983,837771247530205330),(988,14094327955),(989,12765561280205473407007),(1006,684627416971264024),(1023,16712007861),(1024,6420169582762187407393),(1039,1504255607157899278),(1040,8486497686535857045698),(1054,232749654376493142173167067150),(1055,15100256337),(1057,11142189231282564939793),(1059,1135044011537268948),(1060,23287824478),(1061,576511335945879631),(1063,927821796849270862),(1065,981864992377716826),(1067,16443654365),(1069,1094477526137757862),(1070,56524034291472454583992463),(1072,1035943925054292115),(1074,11678343306),(1076,842270998531358858),(1078,1135006073687965820),(1079,599232499111764944048062873743),(1080,113810125013137),(1082,104575551798932480008347677),(1083,120410080493661),(1084,8486511180284925698087),(1086,238048227180570),(1121,116011027513491),(1166,16309248198),(1167,1008901983707070513),(1168,1504255607157899334),(1169,196819561537603),(1170,196819561537571),(1171,11142049619144025038865),(1172,3383655),(1173,202318528774192),(1174,2941231),(1175,1117019166458323040),(1176,9150621011629736509529),(1177,3449209),(1178,1414162722278776874),(1179,8486484160886587252763),(1180,2892063),(1181,13023824671998182866958),(1182,27717009502),(1183,53332488683599),(1184,4612231017210527285304),(1185,936862535503691847),(1186,23690477662),(1187,4722803383716452892704),(1188,76472970792326687394119834),(1189,3383611),(1190,1035907085978312785),(1191,711647912471961630),(1192,2028448957264014187371642338213922),(1193,3481959),(1194,4722884453457950457894),(1195,564564738657350872650042851470),(1196,25301090398),(1197,133605428519114),(1198,68917073748277462763585693),(1199,24764219486),(1200,8412670175645416308881),(1201,8412728729037641891997),(1202,11142297321521979711530),(1203,208915800236148),(1204,28723642462),(1205,19261292638),(1206,2482463),(1207,101167351095319),(1208,10551947470165694996494),(1209,1666395641519857714),(1210,1360119526280519694),(1211,711647911263723535),(1212,8965991420966902775942),(1213,100615985512590),(1214,1135043461982617785),(1215,1711436585998581813),(1216,1657391190573965353),(1217,109962371203209),(1218,14027399318),(1219,15503515798),(1220,11179150264627227738126),(1221,10551974489564368805902),(1222,927828394320977935),(1223,1139547611231568050),(1224,10537107514),(1225,10671571097),(1226,10671562894),(1227,13577380156182440050705),(1228,92919001415816),(1229,113811198828698),(1230,10671538311),(1231,76168193357941247314985006),(1232,1302663),(1233,86871955701790),(1234,3514721),(1235,3481935),(1236,16712106165),(1237,93693927983656080322551830),(1238,2744623),(1239,3449143),(1240,2596388618048186500197491214073878),(1241,3121499),(1242,2892123),(1243,6715331001493094449206),(1244,3416379),(1245,2580767),(1246,1134987379708313724),(1247,1008886590141939808),(1248,837749804301860922),(1249,6862904954082770862138),(1250,38689094571364202219560982),(1251,68917073748282960456048834),(1252,1139536065151492290),(1253,4722789838828884672534),(1254,9335079445721964413122),(1255,1139531116141191322),(1256,932332543839166510),(1257,3481903),(1258,67705712620638843091812430),(1259,1396217593001721878),(1260,878304192523108507),(1261,576529478089048112),(1262,64080595611984007657504902),(1263,14765744323),(1264,172635338530842),(1265,16980418780),(1266,74960116147105199498666038),(1267,819735405792378934),(1268,932332544376094859),(1269,38689426680315922522431502),(1270,9335079443522806939842),(1271,3416445),(1272,3514655),(1273,139104933011640),(1274,1121529910227468455),(1275,113810125045899),(1276,113812004135051),(1277,121508384153736),(1278,1135006074023149614),(1279,56523997397979358288265270),(1280,14315123807345938333762),(1281,1008905283852796000),(1282,96217939001483),(1283,87421510426771),(1284,102815008759955),(1285,16309330098),(1286,14698070163),(1287,824241204979908742),(1288,842260551895662682),(1289,842269348257251467),(1290,1597590),(1291,3579064710502537232398),(1292,2580791),(1293,1139547611231699122),(1294,4612231007314720849945),(1295,134156727894235),(1296,3383631),(1297,2892111),(1298,3416411),(1299,1134993976173994014),(1300,139104933011688),(1301,101167352135833),(1302,10588854480660022738958),(1303,138555109933185),(1304,16644833409),(1305,138548666703896),(1306,954862087452139666),(1307,14832279698),(1308,927837191353917486),(1309,990912328639307915),(1310,1117012564959494239),(1311,1612355193964904486),(1312,1117005967889727583),(1313,133605764063437),(1314,7600896314770914394139),(1315,1585320401323024416),(1316,1089957978155278366),(1317,1657384043480358991),(1318,8929034874177625145458),(1319,8265123215508995563547),(1320,16309330130),(1321,232747236229651964539936358414),(1322,8486340030308973068315),(1323,16711983288),(1324,1135030266030686301),(1325,123159598211216),(1326,172627285368858),(1327,1116994424628682904),(1328,1026919682966675591),(1329,3449203),(1330,3039547),(1331,3383667),(1332,68915929865480813361356946),(1333,8486484158686758821927),(1334,12483649674),(1335,4706083594901575758522055013187720),(1336,837768498281513018),(1337,1135009373095297180),(1338,15200693644016407478328),(1339,133055538389193),(1340,986391134678106271),(1341,1950089428668399638),(1342,2028404384168011861222355525255174),(1343,247607957051772772851671777286),(1344,6862832853051513225232),(1345,13208332681418425950255),(1346,9298275992726473170974),(1347,1360119526213337102),(1348,13651153631026661179442),(1349,96217938968711),(1350,96217938993287),(1351,8117553796213009563823),(1352,810742502202261534),(1353,9298167940976341516444),(1354,138550948733084),(1355,1116994973847191595),(1356,316950432457318064393302450190),(1357,9298276039463032791218),(1358,11437445227251558113302),(1359,14094090311),(1360,120409812025491),(1361,100616455315603),(1362,3121467),(1363,113810125013127),(1364,986391134476787871),(1365,1135026963334570077),(1366,8264857500385557954656),(1367,8264857502583775559738),(1368,13577380156183648002065),(1369,54408008319311827923263546),(1370,1666466560019808306),(1371,73450028905343130795131018),(1372,12282224782),(1373,10403102867),(1374,94018915745931),(1375,1099011912761753775),(1376,120410348970131),(1377,9150287705671201398812),(1378,9150566928848098377817),(1379,10671472775),(1380,3481963),(1381,10671513742),(1382,76473708765686722736128212),(1383,1414193508872806426),(1384,1630362443702558767),(1385,486429445646008346),(1386,3416427),(1387,36573806509522561362239505),(1388,8264979100320718872634),(1389,14698438810),(1390,12765570287955625001039),(1391,9298248997517256466510),(1392,10551947470165694996502),(1393,7416487435123968778406),(1394,208915800236124),(1395,13893181590),(1396,133605361270938),(1397,1711436585998639196),(1398,8412728729038447247554),(1399,11208409223),(1400,68916852346815081822617794),(1401,1302675),(1402,136901547139241),(1403,115462613680263),(1404,8412710709141372993730),(1405,9298280542513307353300),(1406,116009148268691),(1407,10671538323),(1408,55012618834602977765089422),(1409,16616688732438838669006218255830958086),(1410,138554908754132),(1411,16711614569),(1412,233653469265962),(1413,1035935120370294823),(1414,1094477526070542490),(1415,1035929630799093894),(1416,1507377),(1417,195),(1418,121506236194840),(1419,16308953235),(1420,76171514204267914326606024),(1421,15101214927),(1422,113810125013131),(1423,12322848429636101726278),(1424,265738769448255502),(1425,1482928),(1426,12148129936),(1427,515043508832489561450664263814),(1428,62871522033746114272919691),(1429,16309248150),(1430,133605831188693),(1431,1094498968963555482),(1432,6715398548333900587023),(1433,2596388618048186536226288233037846),(1434,120410617782426),(1435,806231205188165770),(1436,1094498968359362743),(1437,133605831123122),(1438,4722803383716721393696),(1439,4722789871818260496410),(1440,2914918847612801204241),(1441,563003285842837578),(1442,8117553796213143863490),(1443,916185041101049062167285293083),(1444,199019994038346),(1445,109412682498185),(1446,109413823348873),(1447,12765709902292852490266),(1448,12765561280205808721949),(1449,3615976219646072840234),(1450,86441664356061815668711446),(1451,5756068777307792465944),(1452,123615100291544634567647238),(1453,15101239453),(1454,316941969902793790644325449754),(1455,120407194837134),(1456,12322848429636101726222),(1457,8412728729037172129949),(1458,871548476862227118711013711904),(1459,871548477747684348347361263641),(1460,12349415569),(1461,15503868105),(1462,27918336094),(1463,38690238350587407785787421),(1464,123709823770769),(1465,232756606401022273084432007182),(1466,11812544649),(1467,1855553423610380396),(1468,56221876695612033290461326),(1469,70377133555804),(1470,1094498968963268755),(1471,576512433309761562),(1472,4722789853673566847002),(1473,1035943376842195138),(1474,15503376519),(1475,1441849),(1476,1950088878576943126),(1477,544999333499224152),(1478,8486331036855090659496),(1479,936862535503716487),(1480,1612355193965133894),(1481,100617260703910),(1482,120960977551507),(1483,55919534564749182701256838),(1484,1139547611231781084),(1485,11584965138294637936671),(1486,4722803383716721328160),(1487,13356541721273845833802),(1488,9298276039463033012434),(1489,133603213631641),(1490,96217939001479),(1491,986403780672577675),(1492,8265136760399987286172),(1493,466993),(1494,1139544861244563660),(1495,127007687368839),(1496,15503868111),(1497,10671538315),(1498,11812544665),(1499,8966144564247102292162),(1500,10551893412126692425745),(1501,16712106167),(1502,86441553675596823252877329),(1503,10671472667),(1504,10670530575),(1505,10671595667),(1506,15504007378),(1507,15638257874),(1508,1941708),(1509,11342651537),(1510,1843281),(1511,990879339733221515),(1512,12765709898993511948317),(1513,824246152782233734),(1514,824246152782291087),(1515,76473745596115677668245698),(1516,9298248963432396005392),(1517,990912328639078547),(1518,63145348115199028455494670217797918746),(1519,38689094629935189449990173),(1520,2914918847062709837841),(1521,828762948696940713),(1522,819750800968704143),(1523,576529479565557852),(1524,100066833702966),(1525,124825169966949710556684362),(1526,1622039),(1527,1666466560019808338),(1528,87421241925767),(1529,8486488679336602304706),(1530,7748452219420131205149),(1531,601707171482019217629267410998),(1532,576517933216956464),(1533,101166748074128),(1534,15503646855),(1535,68726456827984),(1536,1657393389329195087),(1537,139104597278924),(1538,102816552386614),(1539,120960977551387),(1540,133053122240658),(1541,1228883),(1542,16712007863),(1543,12765709898993713274909),(1544,86441664338046867269173273),(1545,9335169527061367455956),(1546,1855553423610380380),(1547,8929066404872709161106),(1548,14094033031),(1549,563016481593081948),(1550,1360112928807854094),(1551,139104530219221),(1552,1414180314733207581),(1553,680007),(1554,73146911988722732079726738),(1555,827042477460491789297842208840),(1556,9298172444576438714524),(1557,14094164121),(1558,1139536065151434946),(1559,73450729886136926427553966),(1560,1843293),(1561,1612371136950886498),(1562,1711438235534524508),(1563,101716369547318),(1564,133055538430150),(1565,133056410894537),(1566,25502392412),(1567,1139505275000307742),(1568,13288857753),(1569,12322848430735546228806),(1570,199018182058061),(1571,1711438235534565491),(1572,1121529913046376658),(1573,94909679945352030904270907),(1574,134156727894099),(1575,111838108835827811588194388),(1576,139104933011639),(1577,1026915284316037259),(1578,127007687123079),(1579,7674768884196946591880),(1580,10551947455322220896270),(1581,1089990970819879113),(1582,133055538405577),(1583,133056008241353),(1584,679959),(1585,1666447868389384242),(1586,136904768422005),(1587,120960977158219),(1588,9335169527060293624013),(1589,15503450247),(1590,13288857735),(1591,4722803383716721319968),(1592,6715326495144419672203),(1593,1582191371073917348503010435743750),(1594,1135030815786959004),(1595,623995230345403495819062558876),(1596,10671570959),(1597,16711549081),(1598,8929061901822569136274),(1599,8929264565456209174663),(1600,1950150451093954574),(1601,139104932905173),(1602,136905506963669),(1603,9298280542511964815540),(1604,16712007833),(1605,113810057510942),(1606,1121523313157791897),(1607,1035927977571672118),(1608,12349415561),(1609,5829873742162616893457),(1610,435806883505464542524366454919),(1611,13892763783),(1612,73146911988708436817862795),(1613,828755250840281223),(1614,11745353863),(1615,6789199049178161004692),(1616,563000534915997722),(1617,1135028616763613340),(1618,1135030815786868892),(1619,16711549097),(1620,945855987910377618),(1621,208915598835820),(1622,1896072624640639014),(1623,1896078671618916402),(1624,16980582581),(1625,981871585487577118),(1626,12765570287955624976410),(1627,73148498570860252624437448),(1628,1630362445313171503),(1629,8043492053604476100638),(1630,76171477315281164491440278),(1631,75264229494205887253414082),(1632,136901480038566),(1633,128106997809320),(1634,5829855740962542395422),(1635,12282364073),(1636,12282355881),(1637,101167352037535),(1638,134704335896755),(1639,117112015798416),(1640,136901681406102),(1641,1049465171109068994),(1642,8929061902373466046630),(1643,941344690761965702),(1644,101167352037529),(1645,828762948629766297),(1646,92369581219870),(1647,136903292166328),(1648,9298167934925336166493),(1649,6789158515682003042448),(1650,927841585306673206),(1651,819754100107386934),(1652,15101288605),(1653,7600878243190485016591),(1654,136126905203972540194209550650157849239558),(1655,87421443252359),(1656,990912328639299788),(1657,9298167905236373741599),(1658,9298276039463032750258),(1659,6715331001493094588470),(1660,120406858768467),(1661,1612351895497400358),(1662,9298086833846011830353),(1663,7600761199081552486428),(1664,12282405014),(1665,599232499111751435999570624679),(1666,1035941177415876742),(1667,136903225057464),(1668,990912328102273181),(1669,100615985537171),(1670,68915413320611904489668742),(1671,1135043460975263849),(1672,208915598630941),(1673,1099011915244781735),(1674,1008919575893114961),(1675,96217938968721),(1676,9003056044249485082654),(1677,1117025763930816617),(1678,8486529193589360418918),(1679,9150611980242568675448),(1680,1116991675178483832),(1681,1630356947285434410),(1682,623996742166589643080634540199),(1683,623996742166607659678502912169),(1684,1135043461781430389),(1685,76171477310752275358351477),(1686,124806650757288),(1687,8412557571359201657000),(1688,564559297457987292910505246854),(1689,8412526040113757872262),(1690,1135041812513841332),(1691,9150566931049000927325),(1692,12349464745),(1693,9150404784419448447030),(1694,623997044472097262901927846088),(1695,13872528070710125191224),(1696,16309248135),(1697,5829869268257387700254),(1698,102815612780574),(1699,12349415591),(1700,68915929883495761760870546),(1701,711647909250457630),(1702,120410617364555),(1703,69823878640316744065187990),(1704,601692661014597149105536589850),(1705,27649876060),(1706,123157852962846),(1707,16711999657),(1708,123707407540377),(1709,1121530463204958380),(1710,11437499272096421175318),(1711,810742502202212376),(1712,1704031),(1713,123709890928847),(1714,68915929865476964667949194),(1715,76171292586608009307111596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x440068007109d 0x8cc4474d6991ba 0x5c44064d6b91be 0x35be0ed89711adb) (w 0x1d8613f876112e9 0xd7a6b8c6e112e9 0x1ae44dc8d7384fe 0x189c3294d759ade)) (q (w 0x2b4e13f8ad29aef 0x35e646c83ed11cd 0x22aa6b6c1811ad9 0x127c01a4d7b86ea) (w 0x23826bec0090766 0x9fc4444d7f812e 0x19dc25f8b3c9b03 0x360e02388a70fc6))) (q (q (w 0x1cf44df84ef10a5 0x3400880071b0b 0x4400389be9b0f 0x7ec00a4d89801a) (w 0x7e43d84d8b8e7a 0x19dc4a34d8d83f6 0x5dc0c087fa9b1f 0x14d429b882a9b23)) (q (w 0x36560b988049b27 0x1f225b0cb61111d 0x25c26cbc1f103e6 0x524b6c2b112da) (w 0x23dc6c44d99801a 0x4400387129b13 0x36764818d9b801a 0x10ba526c0111499)))) (q (q (q (w 0x1b124d6c2b1135a 0x8cc48947818f02 0x35c43624d9f913a 0x368e1ee891c9b43) (w 0x334a6d2c3db1239 0x161c082820d07f6 0x2cb46a0891d0c16 0x2ba46d183b3094a)) (q (w 0x138459a8adb1656 0x28449d4da7890a 0x14e45b94da9948e 0x36ae338866c96e7) (w 0x78a6d6c1711821 0x36c60f28daf805a 0x15ac129830b0425 0xf8c06b80528617))) (q (q (w 0x15cc2b7865081af 0x36d62e38cb89b67 0xe7c1ce83a51741 0x19c422a89da9b6f) (w 0x150e2a184d29b73 0x36ee0c0809303b5 0x1c2a4acc9590c95 0x13dc3864dbd89ee)) (q (w 0x12ec5b244f789f6 0x36f627d8dbc96cb 0x1d426dfc74f0ab9 0xde23a8c6150c42) (w 0xfa43dd4dc1831a 0x37160c48a069b87 0x371e2cc82330afd 0x16fa6e4c0b303c9))))) (q (q (q (q (w 0x13b42a54dcb9592 0x373e34484f69b9b 0x19ea6e8c18b0dad 0x372c6d54dd382fa) (w 0x21f43624dd58b8e 0x375e232855690fb 0x155c2a98517059d 0x48c11483289bb3)) (q (w 0x19942dc84d29bb7 0x27bc5128bdc8b73 0x37766de821297bb 0x77a6efc2290579) (w 0x36aa6f0c3631376 0x18ac4d44de38ee2 0x19c422d8dcc9353 0x379616785569b9b))) (q (q (w 0x19ea6f3c1310cf5 0x37a60bc817d013e 0x3ac00e83d30e05 0x198c2068059093a) (w 0x76c0ec85490a96 0x26943cb81bd0376 0x1bec4a586b513e2 0x14cc0b884ff06c2)) (q (w 0x13b44d840598ce6 0x3ae33985330302 0x15420ddc31b02c9 0x13bc43a41bd835e) (w 0x10363098c628637 0x184c24ec6751a7d 0x252e4b58bb88d6b 0x2b4a5dcc4ef1739)))) (q (q (q (w 0x157465c4c6387da 0xad40e983289bd7 0x374e0bc8dd29bdb 0x2c0a6f3c12f1bcd) (w 0x9dc13e82310456 0x37c625d85469bdf 0x1df26f9c4ed0cc5 0xb1c30f477d84fe)) (q (w 0x27404c86868c3f 0x37de08682fc9beb 0x19526fcc96b03bd 0x15842ca4dfb86aa) (w 0x37fe1bf82fc9bfb 0x2784276818117b9 0x156c6ea4e018302 0x195418984669c07))) (q (q (w 0x3816177862e8627 0x381e18783150661 0x2b424b8c0a112e1 0x18cc66a4ad187da) (w 0x8a409183349c13 0x11a44e64e0b83ba 0x383e2ab8e0d8aa6 0x384640b86151035)) (q (w 0x23c2175c6e505d5 0x61a372c91b09da 0xbaa0c3c6830d5e 0xeca175c20501ea) (w 0x16b432b46af8802 0x28946074e138766 0xf961f280529c2b 0x385e22d84510f89)))))) (q (q (q (q (q (w 0x1952599c1731665 0x114c46b485790ae 0x38662a4854d09da 0x208a70dc4ed17cd) (w 0x2840ee4ceb99d6 0x89c0068d649c3b 0x4400681aa9acb 0x100c04e8cec8357)) (q (w 0x134c62c84770922 0x28941e986c109a2 0x2db45ce86c5167a 0x2cca23bc17309de) (w 0x29444834b3389de 0x29364838a4c99db 0xcc220ac07d0829 0x14944f14e1f8412))) (q (q (w 0x388e276884a9c43 0x38963ea84ed0f8d 0xdb265dccbb1075 0x1ce2713c0c91aca) (w 0x13e43864e2991d2 0x320419a44f989fa 0x32063608c5889fb 0x13f2715c1811395)) (q (w 0x13f63d686c50246 0x202a716c2d916fd 0x3352717c8d702ee 0x9fc43e4e318482) (w 0x15ac2b386489c67 0x38d616c8a2a8c93 0x134a71bc9f118b1 0x2db45ce8a250806)))) (q (q (q (w 0x446cc4e3989d6 0x6044444d99800e 0x18c631886549c77 0x28aa70fc20d1c3d) (w 0x2dca1a2c34505de 0x17ca5b9c3910726 0x20407045d18ba2 0x38fe1718b7e9c7b)) (q (w 0x37c2720c04b02c1 0x129c0b14df1889a 0x1c008873c9c87 0x6143434e45801a) (w 0x320c70941838306 0x391e31586529c27 0x2d425cdc27f1735 0x1d943dd4b5189de))) (q (q (w 0xfc426a476584fe 0xa6c6b24e4982fe 0x39360f788049c97 0x1cda727c23319f5) (w 0x2d440f78c819902 0xfb40b98b4096a3 0x2840f78d6e9683 0x229446b882d101a)) (q (w 0x22b469f88b09ca3 0xe0c1bf8d2c9a7f 0x1eca72ac5a91ca7 0x348272bc1ef03ea) (w 0x352a72cc38306fe 0x1b8436082b303b6 0x397618e86089cb7 0x22c440c8c2111e1))))) (q (q (q (q (w 0x397e0b88a5c9843 0x398645888191072 0x20ea731cc591ca1 0x25c3484e6599e6) (w 0x399e46c87c91a2a 0x1ed2640cc8117a1 0x2092649ce571926 0x20ea734c8a30142)) (q (w 0x1a4441d4e6b9256 0x9fc38d4e6d904a 0x39be16487c48e37 0x2012738c1ef16a9) (w 0x39ce6b78e639cc6 0x1eca73ac1ed101d 0xb2473bc7bf02e2 0x39ee2ad8cb89cf3))) (q (q (w 0x1f6273ec1f501d5 0x1fa43f587e312e2 0x3400388529cff 0x2ccc40c4e818022) (w 0x7bc3eb4e8391e2 0x7e43fd4e8583e6 0x238a743ce850fb2 0x3942744c7e9097e)) (q (w 0x15343a586c107da 0x3a2e0508451142e 0x22c2746c451128d 0x3a02747c8f10302) (w 0x12fc4584e8191d6 0x3a2473f89711d23 0x382c1594e7f958a 0x1f4c25f87b09c17)))) (q (q (q (w 0x15242a58e8908a6 0x1b0435281549d27 0x1a963e68d9882ab 0x36343eb81fd0f65) (w 0x357c0fc8e449b1b 0x1fe425f891a9d2b 0x20947348e629d2f 0x3a6652c8b3c9cc7)) (q (w 0x2062748ce910fc5 0x13fc4724e9b89fe 0x13b467e4e9d9016 0x3a5a67ec54d0a92) (w 0x246a74fce9309da 0x3a7c67e4e9b9d36 0x287650e883899fb 0x303274fc2d5194d))) (q (q (w 0x28462c4ea184d6 0x3a22751c81b11ca 0x3a962a4854b08a2 0x7f43ec4ea7928a) (w 0x7cc3d84ea983ea 0x1f1a755cea90f6a 0xaca756c8d7012e 0x3abe3e38ead0592)) (q (w 0x202a758c5c711c9 0x1fe2759c7e903f2 0x38940fe87eb09da 0x3ade4a08a4c9d6b) (w 0x3a546af81f91025 0x3ae67038cd49d2b 0x322572cae511c9 0xdf45264ebb8eaa))))))) (q (q (q (q (q (q (w 0xe041be8e809d7b 0x394c0648a1a9d7f 0x271452289ca9d83 0x3b1624c86229d87) (w 0x2caa763c6f30191 0x24e47524ec98656 0x13740b584e703b2 0x3b2e2c886109273)) (q (w 0x3b3660685891239 0xcd42c9c5930965 0x3b2e76583309d9f 0x3b1a49cc93909c9) (w 0x3b465288ecb05de 0x3b4e15385dd090a 0x7740ec80a11489 0x3b5e1d48b829dab))) (q (q (w 0x2a6c76cc58f1239 0x3b7619584ae9db7 0x25f41d684a519e1 0x3b7c764860a9dbf) (w 0x3b26769834b090a 0x1b040ee8b691319 0x13842738ea50e96 0x24e46db81d500f6)) (q (w 0x3b3c76581231d9a 0xd1c15385dd175e 0x7cc0a88ec9090a 0x116c16486909d93) (w 0xe6c5784ecd8126 0x2944763868495e3 0x1372763c68f090a 0x1214596891d087a)))) (q (q (q (w 0x2e841a58ec6887b 0x12142eb876b087a 0x2ba40e284dc9d8f 0x337c54a8af1090a) (w 0x175c3b5843d1742 0x7161a3848514a2 0x3b1a21eca3b03a9 0xcd20e2cec9038a)) (q (w 0x1e4a578c14d15de 0x3a044368a7109da 0x3b266668bba9d8f 0x3304767c58b1819) (w 0x3b862ee8ec91da7 0x17745e3cbc71819 0xfb47634ee19dc2 0x2292763ce811ad2))) (q (q (w 0x1ae445988051c2a 0x1e4a6bace731aea 0x39a403f88d707d2 0x6b46ba808b0142) (w 0xe04151829d14b2 0x83419a81231d8e 0xb641778af10496 0x11cc29d82a7171a)) (q (w 0x388c4364d758912 0x386270ace811ad2 0x33f471288f3158a 0x2d9c6104cfd9d26) (w 0x1ae435b89b90e7e 0x2d725b3c53b14b2 0x39fc7318e510302 0x54429d8a5916ce))))) (q (q (q (q (w 0x397467a4c2183e6 0x2d7270cc3310b22 0x2d762768181097e 0x3a044368a711d76) (w 0x386417786f303e6 0x7141538ee108e6 0x29c45ae8d209c33 0x2d760f98e8110da)) (q (w 0x308470c83430702 0x7141538ee108e6 0xd0c1c08e149c33 0x11cc6108e191aea) (w 0x7140f98ee11b6e 0x35d67688c21854e 0x35d476e8bc51535 0x2f1661082a71dc2))) (q (q (w 0x2f143b58ed71741 0xa9c7708db71842 0x263449d8cfc978b 0x30861538bfa9277) (w 0x355c49dcb691275 0xd1c12083350246 0x86c4fa8b929aeb 0xf2c25549f5868e)) (q (w 0x5344fa8ec919be 0x333432949f5868e 0xccc19a84af04ca 0x27d66ba834713ea) (w 0x27d41a381231275 0x27d66a383349277 0x5445e283471276 0x11ea49dc1c503e6)))) (q (q (q (w 0x152407b84b7097a 0x289439f8b9b09a2 0x1ae435b84031372 0x7cc570879301d6) (w 0x389207bc18109da 0x1e4e2a6854908b6 0x2f16459818111e5 0x3b2466f8cc31819)) (q (w 0x35d615385d7171a 0x3a5c25f8ecd0fa5 0x158c07b4e159d22 0x324740886d14e2) (w 0x3a447388ac281ef 0xe0452c8b67167a 0x175c5c682ef01ee 0x7cc0a8853b054e))) (q (q (w 0x3de49d81c50bea 0x2d9e1c0837d1a19 0x48c49d8d7501ed 0x2b146e687d281ef) (w 0x35d60a88e97097e 0xcd42eb8af10495 0x3de49d82a701ee 0x2a6a578c5d71275)) (q (w 0xd2c1958af10ed6 0x35d43c94af181ee 0x7140f989450f27 0x32f63b58cbc9aeb) (w 0x294270cc3811d31 0x2d760648b5d08e6 0x12c25a6cb4d0961 0x20c0714e238872)))))) (q (q (q (q (q (w 0x325c5078b4d0156 0xbe45ae82d31c46 0x2bc42eb8d75197a 0xd0c49d81c502a2) (w 0x329a07bc0f70696 0x2bc6606893b84d6 0x24c3e381810f7d 0x1b045aec1dd03b2)) (q (w 0x48c57887930e96 0xd1c5b481c503e6 0x3dc1a389f501ee 0x8746928b9281ef) (w 0x1e4e1a18d66838b 0xbdc1a58ed31719 0x32f60a6820e93eb 0x349667a83711a59))) (q (q (w 0x27d617b836f13ea 0x349a65ec1451979 0xd1c5c98265181a 0x3dc17b836f13ea) (w 0x3b3c5c640f7854e 0x27d6660834b054e 0x349e27f81711941 0x359e4e089bd0e7a)) (q (w 0x4146bac30f0605 0x34824fac0f713ea 0x3a2272ec86d1d6e 0x386472e4e63938a) (w 0xe046294e198a76 0x39ce4e288dc98a7 0x5147398b671d85 0x175c019812303e6)))) (q (q (q (w 0x2d9e1538331171a 0x1f443e989410fa9 0x3b0a749c1dd0126 0x385274cce5d0702) (w 0x25ac7494e1582a2 0x385609181f31c2a 0x347c6d483811d35 0x3a6425f8e891216)) (q (w 0x38a68fc1f302a2 0x251c22384451696 0x359c1fd80ab0106 0x397470c82d30702) (w 0x359e54b8e029697 0x3a5c25f8931122e 0x53468f85d71696 0xce41a18e15028a))) (q (q (w 0x54429d82a716ce 0x27d409180f703e6 0x2d2e0cb84de93eb 0x4141978e070605) (w 0x1f424fac0f713ea 0x35d25b3c8e108a6 0x4346ba4d1f800a 0x16341a583330966)) (q (w 0xccc19a8c0d0626 0x12ba189c34b14ae 0x12fc72e458d821a 0x16341814d759a42) (w 0x114474e4e038666 0x285a70ac5490a9a 0x34047014a178142 0x3a6a680c0f713ea))))) (q (q (q (q (w 0x25147528e15097e 0xce41a18d750702 0x7cc4fa83131a02 0x34062eb80f702a2) (w 0x193c70884ff1a1d 0x193e3d489330c9a 0x92a70ac27f1165 0xa9c19983351a3e)) (q (w 0x15243278e9a9a3f 0x5c474d8ca08c9f 0x3a4474b84bf1586 0x35d41c089450c9e) (w 0x340468f83390686 0x7cc0a889f50626 0x359c489431381ee 0x23924a2c91b122e))) (q (q (w 0x236c42688b51b9e 0x283a4fac45108b2 0x38c2122cc7d048a 0x171c73d4d01843a) (w 0x14a43e887d50f7e 0x2db44a689a515aa 0x119c4a28d8f12d2 0x340410f81f316d2)) (q (w 0x3dc10e8cd5054e 0x12ba68fc313068e 0x48c0dc8d6790c2 0x30343e980930f5a) (w 0xa9c66a823f04ca 0x2da41a38d01043a 0xc4c68f84bf068e 0x238a0dcc0f703e6)))) (q (q (q (w 0xdc0894313938a 0x35d268fc24b0006 0x373e19c834306e2 0x3b4c70cc3711a5d) (w 0x3432718c34b14ae 0xdbc70c833106e2 0x5340a28dcf1ce6 0x6e40f98e310246)) (q (w 0x3a3446e4d0d81ee 0x34346e783331c32 0x7cc07b81b91c62 0xea46434d0d8bae) (w 0x2e341768c0d0b62 0x1e3c4814c878696 0xbb46908d2f1a56 0x25345ec878e9a5f))) (q (q (w 0x88c70c478f8fa6 0x34be6438b8d1a5e 0xd0c6ba83810c9d 0x25a44d28d2f0672) (w 0xa9c643893d0f1a 0x6e407b81f31a1a 0x271474e8b3c8c9f 0x48c2eb8d0d86e6)) (q (w 0xd1c10f821b1a9e 0x35d60918d0c9a5f 0x2cf4092812913e9 0x15c0f98d0d128e) (w 0xccc11f82f5141e 0x193c1a38d75066a 0x38a4fac1f30372 0xfd410a8089004e)))))))) (q (q (q (q (q (q (q (w 0x1384271886107f6 0xb541b98a5913be 0x5ac04580930f1e 0x14ec09189cb0f5a) (w 0x139c4a384470436 0xa9c49e878d167a 0xda43648a588f1f 0x8fc17a8a0f06e6)) (q (w 0x139c3c783350666 0x34bc57889f5167a 0x6e432783470a76 0x1c0a11fc1f301ee) (w 0x10cc218840300ce 0x4a40ed84b1076a 0xc4c0508123024a 0x12f425b81f31d12))) (q (q (w 0x242443388cf02a2 0x12845e34313897e 0xd2c32a836f0c76 0x269c2e984e28c9f) (w 0x3a6c35e8ac50322 0x36a40ee84e709da 0x11440508e9706b6 0x15c2438a0e8323)) (q (w 0x13fc2768187158a 0x1b0439f81db1d4a 0xed421887251442 0x49409484af0962) (w 0x28422881910246 0x233c4338e8917fa 0x7cc0a8864f1d2e 0x12fc0dc835b01ee)))) (q (q (q (w 0xf1425845d3847e 0x174e2eb85d2878b 0x160c2f884570ec5 0x171c2df82ad0556) (w 0x48c3d6809d0ab6 0x2b5449e876d1212 0x108c3d4875716da 0xb642ad85fe8c9f)) (q (w 0x12c423983c70f22 0x1dec189864f095e 0x25a45b689f10e46 0x321c74b8931122e) (w 0x54429d82a70ba6 0x12dc0dc80f703e6 0x174e11f84bf097a 0x6443c7c5d711c5))) (q (q (w 0x355c6a78123029a 0x6461a3821f0436 0x198c48c89731229 0x24f45b687970ef6) (w 0xda425082d919c2 0x184c31d8cc106e6 0x87429d865508ce 0x255231dc347043e)) (q (w 0x12c419a83b50452 0x27c439183130c9e 0x3a5c498891712d2 0x174c1a381910c76) (w 0x8fc25b84bd097e 0x54429d80f70372 0x1c3c840f783e6 0x6e61c181918192))))) (q (q (q (q (w 0x3411380071a61 0xc4e49e8a74847f 0x3b0a2e9c37f0605 0x1ec0ea463b870a) (w 0x1214765893909c2 0x193e0a6812313be 0x114446b8b331015 0x15242a684e70c9e)) (q (w 0xe1476a86b70e7e 0x193e4f985d70246 0xcd249cc3ed142d 0x193e3278973930e) (w 0x235a4faced90d09 0x7640508e690302 0xe0c6c34a1783ba 0x152427389e3070a))) (q (q (w 0x27d450b86b70e7e 0x175c29d81230656 0x27d632783470686 0xe0c6b483851d15) (w 0xd1c4fa84af090a 0x5442eb864f0686 0x1772327c0f703e6 0x277c21e49f5854e)) (q (w 0x1a1450f86270f16 0x2ccc476443d890a 0x248c3114a75902a 0x2e2c2cc86490932) (w 0x1e343ab845708b2 0x2cf449e87a9128e 0x27cc1c28e8314ea 0x27d43b5814d087a)))) (q (q (q (w 0x188e09185f50cb6 0x346908b8b0e25 0xe043268e8295e3 0x15cc0a6868515e2) (w 0x184430488610c26 0xd2c1a3832b0ed6 0x48c31183390686 0x193c07b81f3054e)) (q (w 0x2bc632789f48c47 0x2cce00183c70225 0x38c042807112ad 0x21650a8e230156) (w 0x2ccc071cd470495 0xa9c19a8af1142a 0xc4a4abc6230c9e 0x2ccc3c84bc78b32))) (q (q (w 0x388219bca15066e 0xe141c180c9075e 0x307c2578485066e 0xd0c1a38af10ed6) (w 0xa9c327862312ae 0x25ca19bc0f70a76 0x3a2405087ad0246 0x2802311c5d713e6)) (q (w 0x19ec23f83c10d5e 0x49409484af0962 0x85c3d680570246 0x34845fe8b170142) (w 0x233c43389091d12 0xd2c1a3890b11a2 0x5442eb86230686 0x12fc25e84b703e6)))))) (q (q (q (q (q (w 0x48c4f98e628c47 0xd2c1a38e588c9f 0x1ae2327c64f0d5f 0x60457087918d1a) (w 0x53421e8957958a 0xa9c4f98e91152e 0x255a21ec76b0246 0xcac7488a970d0a)) (q (w 0x193c3b5843d0696 0x39fa21ec2a70246 0x114424283b5145a 0x3a2425784b10142) (w 0x193a4abc9f30c9f 0x1f4a327c9570696 0x27c412f8dbb010a 0x1bec4c187490496))) (q (q (w 0x307c5cd83bf078e 0xb6417c8ac50962 0xccc19a8b2b1d22 0x1dac15389f30eaa) (w 0x188c21e86af0c9e 0x7cc0a88337097e 0x162c704408581ee 0x18ea19bcc0d0caa)) (q (w 0x175c07b81f30246 0x162e1bf8e02887b 0x188e07b843d010a 0x18ee6b489391d01) (w 0x12bc243898718f9 0x193c1c1863a8c9f 0x7cc3118343068e 0x175c21e80f7010a)))) (q (q (q (w 0x340419b8e58887b 0x10f425f86af097e 0xc0a19bc08501ee 0x9941258b8d000a) (w 0x303432a863319aa 0x10f619b89f484cb 0x822311c2a704c9 0x5ac19884e307f6)) (q (w 0x5340a289cb0ba6 0x2f6a31dc9df0246 0x18ec19985d310c2 0x2d640b688048ba7) (w 0x249449184990e1a 0x192422c85991716 0xe1404e8e8314ea 0x24f43c689cb0f5a))) (q (q (w 0x2cf420487a90eae 0x2b64452463b928e 0x18ec091858a8c9f 0xa9c59e84e70ba6) (w 0x2d622c5c1f30c46 0x48c4e587ad013a 0x1e2438b8473095e 0x170c203870b0e1a)) (q (w 0x156c56a877b1972 0x219c4848a9716da 0x3a444988917119e 0x12f425f8265080f) (w 0x54429d858b096e 0x162e153865b03e6 0x273c27084a914dd 0x272c0ac816b0076))))) (q (q (q (q (w 0x277c4b486ad0246 0x29d201dc9e30372 0x7cc1c28e83178e 0x230423b88128373) (w 0x2934740864910b2 0xe141c18e590322 0x139c01d81b90246 0x251c59e878d088e)) (q (w 0xce415381f3127a 0xd2c1a385af0686 0x12fc203403b8b16 0xd2c01d84b7097a) (w 0x21419b843d0b16 0x7cc0a8853b054e 0x3dc1ba80f70cb6 0xec746882a8077))) (q (q (w 0x3de74f8cdc810b 0xec0c8cb6919b9 0xd1c1c08a908373 0xec0dc83378686) (w 0x2147438ea90f6a 0x20aa042c03b02a2 0x2fe20dcc03b18de 0x13fc3fd80f71a96)) (q (w 0x11442cb883b0372 0x21425f8839181a 0x1ed20dcc03b1056 0x101e7438ea901ee) (w 0x21425f88390372 0x2fe2042c03b02a2 0x165c6a587b508b6 0x337a0dcc03b181a)))) (q (q (q (w 0x2da45c685b1199a 0x303432a85d70372 0x6e604282a70696 0xf646de82c30425) (w 0x197422c876d0682 0x2cf449e83130c42 0x20d42cc8b8b1b1e 0x20c440e88270bae)) (q (w 0x10f641c84bf1076 0x3aa43da83370321 0x2140dc843d1d0e 0x30fa042c03b02a2) (w 0xd2c6288d010706 0x9920c8c03b010a 0xa9c1a5819118a2 0x12fc6c74191810a))) (q (q (w 0x20ac22881911072 0x3a1a0dcc03b0bae 0x5440dc8265870a 0x116476241b9810a) (w 0x2cf45c5878d08ae 0xcde2cc893d1b1e 0x12fc32d8831104e 0x6e441a80850bea)) (q (w 0x99401d81911072 0x2a4221ec08502a2 0x11de1a183470706 0x84c13b82c30e59) (w 0x185c30c83410e16 0x16645c584590626 0x209c6c78b3d0812 0x1b1425f8831103a))))))) (q (q (q (q (q (q (w 0x20d4412843d106e 0xec0c888390372 0x11dc042815104ca 0x3552042c03b010a) (w 0xee01d80850a76 0xe04042c37d1abd 0x1f8c3fc8d270fae 0x441048cc08323)) (q (w 0x1f341be8d988373 0x9960fa8e570413 0x9de40281731149 0x8a41a0c27f0f01) (w 0x10f666a8a71057e 0x11de1be8381071a 0x1e622c5c5d10be1 0x4fc67145af8b8e))) (q (q (w 0x1ae44dc8a5c8b63 0x59425183108ba3 0xc4609f8a2b095e 0x1f8c3fc8ecd0f61) (w 0xcd412085b08ba7 0x6422d8c5d3027e 0x64601d85b116d2 0x188e13f872d0d89)) (q (w 0xe3415f82d514e2 0x644188838106fa 0x33520c8c03b0b62 0x2e322d8ca5708ce) (w 0x1664558463b861e 0x197666d838c8c93 0x1f5c02c896f1ce1 0x1f943ed87ef1d0a)))) (q (q (q (w 0xe045b4808480b3 0x1abe2cc8bf8810b 0x1dee5c68d0319a9 0x1f6e54a8b8d061e) (w 0xec042803b0ba5 0x174e0b885d0810b 0x1fe404287d700b2 0x29c202cc03b0fc6)) (q (w 0xb641c080858efa 0x19741538b8d05de 0xb6417780848fcb 0x1f923f7c2a7171a) (w 0x1fba3f2c0590322 0x1f9454a838d053e 0x311c48847e58322 0x4640b047ef922a))) (q (q (w 0x98c5158303065e 0x16423b821d19aa 0xa9c3ed40598fca 0x16602c87e50322) (w 0x1ed43bb845b1255 0x337415f82d50e5a 0x32208cc27f071a 0x28ac1a283350482)) (q (w 0x46441d4191827e 0x35ca08cc059104a 0x30f43d086951c6a 0x1f6408c87fb09fe) (w 0x164412883b0076 0x4663098bba80b3 0xd1c1a183811abd 0x98e01d80590692))))) (q (q (q (q (w 0x1f5c23bc1711c65 0xd243ec87e304c6 0xe1402cc03b00b2 0xd1c1c18d5e84c7) (w 0x9fc1b247db8686 0x48c34a833305b2 0x5c474289cb0d8a 0x1f8c3ec82630fae)) (q (w 0x16401d87db0076 0x1afe0b886be80b3 0x1f6e1a4813f12e5 0x1f965aa8ae11019) (w 0x642413c3491919 0xc42430c3490706 0x98c02c89238692 0x1f5c27f8c3c80b3))) (q (q (w 0x1fe449e879706e6 0x30f201dc0590076 0x24f43cb83731d36 0xec41382639236) (w 0x30bc1c6482780b2 0xec1a48827054e 0x119c66c492580b2 0xa9c52b8c87043a)) (q (w 0x249413180590692 0x98e413803b00b2 0x13f2233c3731031 0x164467a48278126) (w 0x164617b885b06de 0x204a3edc7db0075 0x2e8c01d485b89fe 0x216c575492580b2)))) (q (q (q (w 0xdc4526886d0192 0x2e34176893d0f2e 0xec1a48373054e 0x98c3ed892500b2) (w 0xec1a4865c84c7 0x2624158403b84c6 0x19764098e4484c7 0xee02c83750075)) (q (w 0x387a02cc14b03c5 0x1eca3edc39b07f6 0x62c4fb485b88b6 0x2fec12f8cca924b) (w 0x24e6153803b071a 0xfca4abc2d5044d 0x2f5455c43f3814e 0x2cf449f8eb292df))) (q (q (w 0xec0a0896e92e7 0xbc50749399272 0xec6858bd2805f 0x1660c580589307) (w 0x1644c181471339 0x2b4440540598076 0x360c4584147901a 0x3142458a0e9307)) (q (w 0x2adc5d7498780e6 0x79c0398987000a 0xec153814b03c6 0x92c551498980b2) (w 0x121460c424b800a 0x1cc0d88a0f145b 0x92c0a581e303ce 0xec15380591312)))))) (q (q (q (q (q (w 0x15202cc939068e 0x15606f80e507c6 0xec02c8b1712dd 0x78c4c381e680b3) (w 0x262663f89878296 0x29be02c803b054e 0x52c125886f03cd 0xec1538a6f14eb)) (q (w 0x16602c8939068e 0x25ba49ccd0b12dd 0xec02c814b15fe 0x29be6bf87d080b3) (w 0x350a06bc02501ad 0x4ec3834a9583c2 0x2ac62b78da68e0f 0x3472185c2010615))) (q (q (w 0x14d458f4ad19206 0xc6e297831a95e3 0x356258fc5371c91 0x14c45b24b3386a2) (w 0xf6633a83d896cb 0x37c25c5c52f1b99 0x19d43244ba38cee 0xfae1d583ea8c93)) (q (w 0x1d422dbc2030b6d 0x8146f74751840e 0x22e645c8e28975f 0x352a5a0c1ed1681) (w 0x2b6c24b4bd59cf2 0x14ce29989b0892f 0x386a102c2051605 0x14e44e249b18ce6)))) (q (q (q (w 0x2c0e10d8b78938b 0x5524a5c5391295 0x19bc2c5415583e2 0x2de62978e008b17) (w 0x2d9254ac1031529 0x14c45d14b658cee 0x2e8e3398df28a63 0x2eb229ac5351969)) (q (w 0x15ac3a84bad8c5a 0x276e33889da8ea3 0x2de2297c52f1361 0x21740f349b18ce6) (w 0x52c02c876f03c6 0x13bc3d9403b8076 0xb5466340598f8e 0x21bc1a3814090bb))) (q (q (w 0x21be0a581e714ea 0xdd44378abb0489 0x52c0f181e700e6 0x1cc0a0802e848b) (w 0xbe0a581e303ce 0x121453ac3850361 0x79c0398a0f1832 0x130c5bcc14b03c6)) (q (w 0x9160a5824506ea 0x1f2448f80931c15 0xbe42374bdb854e 0x2fe630884e109ba) (w 0x25a44e989f117b5 0x16c25edc82f0cda 0x181a2d8cbbb063a 0x257c1ec4c1f873a))))) (q (q (q (q (w 0x37444df495f8b8e 0x19f633e8aea987f 0x2012637c1771035 0x343a646c8a509ea) (w 0x1eca65ac3131282 0x7b462c4cc783e2 0x1f54479881b0126 0x6045904ccb9076)) (q (w 0x2d5e5ab87d8999b 0x336641d81eb1035 0x336e1b8836f1a41 0x338e1b8836f1499) (w 0x2f6c0f68373101d 0x2f6e01d882f0f92 0x2d52681c37d1b11 0xdf46904d0d83d6))) (q (q (w 0x2064693c3811a3b 0x2d5c0f58cc69a5f 0x1c00681b8998f 0xdbc75082271d76) (w 0xa7c1a58a570c7e 0x34c62e383d88373 0x30ba6a1c4550d21 0x5dc65045918b22)) (q (w 0x20540bb88ec985f 0xba600082e89a8f 0xc4e1898cb51a35 0x324c3e48e75105d) (w 0x155c66b8168996b 0xb341658d1c99af 0x257c47f4d1d871a 0x20e24afc8f911fa)))) (q (q (q (w 0x17ca413c7d3104e 0xafc3f78599179a 0x353e49e87970eda 0x20e442e81eb104d) (w 0x353c3fb8cdb1032 0xafc01d895f005e 0x18543a948278716 0x220444185990b8e)) (q (w 0x243a3a9c885110e 0xe641d98d2917ce 0x145c2848c5d1872 0x1a5c2ab855309ce) (w 0x1d4c1b988269103 0x311c47f4753857e 0x8c3b1482791f6 0x34ac2d748878afe))) (q (q (w 0xdc41a3886d0b5f 0x1d4e3a98b23071a 0x306a4afc1eb101d 0x24bc4ac4d4f9862) (w 0x23ec47e88ff0c2a 0x35661b78cf492b3 0xe326bac2c90f9d 0xbdc1b887930b22)) (q (w 0x5cc0eb45918ea6 0xafc6988ad083af 0x24f43b6836f0ea7 0xbb46a44793871a) (w 0x15fc114833105ea 0x235448a8d0f0ab6 0x1ea43ab8919121e 0xcc41b484e285db))))))))) (q (q (q (q (q (q (q (q (w 0x30f411d84e71a6e 0x2d241f4837319b6 0x1e4c48b89130ab6 0x24f43cb859105da) (w 0x3672176cb6d15aa 0xbd6695864b0b32 0xbd22c8c3b517d9 0xce449e878d06e2)) (q (w 0x336c17683470686 0x3562176c2ed068e 0xbb63b582ed05ee 0xbb41a483730621) (w 0x285412f8d1e85db 0x1dea17ac13f066a 0x18ea188ccd504be 0x18ee1c68311043a))) (q (q (w 0xa9c4fe8de30ea5 0x1dee38a83ba8ea7 0x18ec3a982250571 0x176c47142b985da) (w 0x246c3e98db90f27 0x18ec15f82d10572 0x256215cc38d05da 0x17b425f84470aae)) (q (w 0x1db430a85c70fea 0x24f43c6864b0626 0x52c6868a848c77 0xed470884b10246) (w 0x156c4ac8b911102 0x24643fc88b31d2e 0xd242cc864b0c76 0x24f43c686c50d82)))) (q (q (q (w 0xbb418987a90eae 0x1fba31dc2b90672 0x18ee31d893d0f2e 0x311424c861d12a1) (w 0x16742cd86650cc2 0x171c48488cf10ce 0x24f43cb82930ab6 0x1e4a24ccdab1592)) (q (w 0x12645ff857d084a 0x156c4a98ac90b7a 0x25146908dab0b8e 0x18ec48b891b1226) (w 0xbb415c8343068e 0x171c58883d88573 0x3854588872c884b 0x1db436284251166))) (q (q (w 0x2ef441d4499927a 0x23cc3fc81230296 0x1a3c1a287d50666 0x1dac3a982d105de) (w 0x1b14360838d1166 0x1db424c8069084a 0x109615c82ed127a 0x20d224cc27f0e59)) (q (w 0x1fcc091814b177a 0xd143e7833311da 0x2b4416882ef0d1e 0x1b0415f849900d2) (w 0x109445686c5071a 0xd1615c82ed0ed6 0x23b4212c613143d 0x187633284f50cc2))))) (q (q (q (q (w 0x12ba24cc49900d1 0xe046c4447588ea 0x30f452c853f0c77 0x192c3098a1f0aae) (w 0x2ffc3c68797088e 0xae43b5893d178e 0xd141a383430672 0x11fc23a472d8b32)) (q (w 0x1a5c2a983810a56 0x192c47f8613143e 0x24f45e3878d1d2e 0x1dac2cc872d10da) (w 0xd241a183390572 0x366a23ac345068e 0x1e5c30e88150702 0x245448185c7127a))) (q (q (w 0xd0c15c876b08ea 0x34da1a2c345068e 0x10963328661084a 0xe3468e82bf0931) (w 0x348223ac8b10d8a 0x11d41a183470702 0x171c49e8797084a 0x2ae441c44259236)) (q (w 0x109223ac08b0126 0xbb43b582b9068a 0xbb623585568573 0x6c21a2c2d90f55) (w 0x20aa212c1e31766 0x12666a587b51b72 0x187649e8797104d 0x29146dc8bd912cd)))) (q (q (q (w 0x1b043cb81db17aa 0x2634362893d0932 0x1cb61648d428cc3 0x20ec3ea81711295) (w 0x1984459881b11ca 0xd1c68046618bae 0x7141b78d248ea7 0xfa44ad41c585ee)) (q (w 0x328456984e714b2 0x229c41781710b8e 0x115473642f7901e 0x26346a587b51056) (w 0x174e2e98d6e8f1b 0x2b542e985c7028d 0xd820a3cd6f0d72 0x13d461745d382e2))) (q (q (w 0x1e4e41287fb105a 0x181c3f7c58f0965 0x209e76d8edf0656 0xec6c482d517b5) (w 0x254634b82ec928b 0x90413585950782 0x16ba4acc38d17f6 0xbc4a2895910ba)) (q (w 0x175c1b7838d053e 0x25622d7c2b90ac2 0x16bc4a2886d05aa 0xdbc2b085d700d2) (w 0xe3414f802f0572 0xd061a088248b5f 0x1f8c73481eb09f9 0x7ac40b44fd900a)))))) (q (q (q (q (q (w 0x188c27e49458fea 0x28ac03485d70682 0x3ae41c48229061e 0xe3415f829f0b5e) (w 0x20ea1a0c2b9005e 0x353c52644998932 0x11aa27ec61d06e2 0x16be34b8557130a)) (q (w 0xd0c27e837110d9 0xd04034803b068e 0x2a8c085859289fb 0x52c0f1898712de) (w 0x331c330462398fe 0x1e6224cc5d70932 0x20ec41b85c7150a 0x5c40508b208cc3))) (q (q (w 0xb4c32e8d6914e2 0xfc1674799857e 0x75c477403f942a 0x306c40b88e1128a) (w 0x1dc273807309ca 0x154c254808b0196 0xcb40a6859500aa 0x111c2d9803f0246)) (q (w 0x29cc15182230aae 0xd1c1a483430f32 0x188c2b085d700d2 0x38540b8887c865b) (w 0x198419688b31036 0xae430e86230932 0x1a401d83410692 0xbdc47f432d89fa)))) (q (q (q (w 0x381c18e8d1285ef 0xe3414f838905de 0x1455b8c188683 0x2c5c507449980e6) (w 0x78c0f380730932 0x36e43df44998296 0x1e4c4c681471146 0x2f542e88d6e828f)) (q (w 0x331c0a384fd8d26 0x23ca0a3c98d0f26 0x20ec47287d51682 0x209a0a3c1471036) (w 0x7ac0eb45b3890a 0x20143f188a3114a 0x269c2188ae483af 0x187635c86bd13de))) (q (q (w 0x75c30e8d6d03bd 0x154c25584e7076a 0x32c00782cf08fe 0x48c0a680550116) (w 0x88c2ab8447007e 0x1e4c3cc8a730546 0xbdc1a383490686 0x3a8a065c0690076)) (q (w 0x23cc0b88cd90f22 0x206c70a883b0ff2 0x16cc0a380cb1166 0xd041a484990bae) (w 0xcb4065c1c500d2 0x51e15c85d90572 0x51a0ebc8811b11 0xb246d042f786e6))))) (q (q (q (q (w 0xe341be843c865b 0xd041a181d68683 0x1a415c87530076 0x75e0a3838105ee) (w 0x78c0c58b85141d 0x229a1a0c14b1a16 0x2d6c5d0443d9cce 0x12aa24cc5950952)) (q (w 0x10f424c858f0c0a 0x23cc0f8896c8933 0x22cc70a87f90faa 0x23fa24cc4990c0b) (w 0x65c2708509087a 0x26343c68499090a 0x5346db85d71c3e 0x9ac0c8833505f2))) (q (q (w 0xafc10f82411726 0xd041c68bfb0702 0x2a64452419180d2 0x3afa120c7bf1146) (w 0x2dac1d9443d999a 0x263421e82408933 0xd1c2eb878d0b66 0xae41a0803b0322)) (q (w 0x604631424180d2 0xb243e3861d8b8e 0x16cc12086931cde 0xec0c885d70f1a) (w 0x90603482b90682 0x9043ea82c90c09 0x1e342d9898d0692 0xd0401d81910bae)))) (q (q (q (w 0x301a0c8c0690572 0x10f459083e90a12 0x35a42e380a10ec2 0xafc538886d1b12) (w 0x9061c0838d06fa 0x21b46b4861d1d01 0x9041a185b314e2 0x21741c08cdd0bae)) (q (w 0xec0eb83410322 0x51c15c82f700d2 0x336a0a3c2b90bb2 0x336a0c8c959068e) (w 0x15842eb819110ba 0x48c01f85548323 0x5c46508de109ce 0x28439687d31a5e))) (q (q (w 0x2a5c2eb883911c6 0x1d4c442890b0c46 0xae448d81911162 0x51c442803b11fa) (w 0x11d4396878e8323 0xae4065819083af 0x75c3e9885d1a4e 0x22140c881c51162)) (q (w 0x17640a3891b0572 0xe0468140cb8572 0x205c72f88ae828f 0x71627a8aea8323) (w 0x20143df809318b1 0x2cb45d041d7914a 0x21f2120c48517f2 0x9fc0a581e302d6))))))) (q (q (q (q (q (q (w 0xbde0c085d08573 0xc421a0c3750195 0xd04065837f0716 0x172421587628623) (w 0x13040ed81290ad2 0x32e45c885c30972 0x156c5e381711a1a 0x2934548865d04fe)) (q (w 0x29c46ce8d211abe 0x2db456a896913e2 0x1542094c7a90eae 0x10f625583438872) (w 0x11d631c84a10a2a 0x2a4432e81eb0251 0xce41a483471abe 0x21bc1c683850706))) (q (q (w 0x1a4065831106fe 0x7ac35f41298682 0x35a4548865d0142 0x141c5fc43119abe) (w 0x17465f18b8c8b67 0x239c302c2d91735 0x192c3098a1f0c12 0x1b143d486951266)) (q (w 0x229c47e882f125e 0x12142d9461d8ed6 0xcac30184ae8b67 0x20bc23b880e8c07) (w 0xb540eb4477914e 0x209453889f103d6 0x1df44b487e3100a 0xbd423b82d90b66)))) (q (q (q (w 0xe3437983850ba2 0xd04034803b005e 0x75e3b580cb06fe 0x2722125c24b16f1) (w 0x15cc3018611073a 0xe0c16c808485eb 0x92c30e82f50c12 0x17740eb8339068e)) (q (w 0xd04034803b0ed6 0x216065837f0252 0x2d5c3fd81f70f69 0x176c6b44129998e) (w 0x166449e864308a2 0x33245018d9d1a42 0x21432d837f0706 0x8a451f41d78196))) (q (q (w 0xd242588335076a 0x9cc064413f827e 0xe0c6d183df14d2 0xcac19783cb0732) (w 0x350448e8a51095e 0x2c5c70284850d0a 0x291c4da85348497 0x4fa17ac17709de)) (q (w 0x12fc6af87a90eae 0x33245018d9d1a42 0x196c0eb837f0706 0x20b209fc0cb010a) (w 0x12320ebcd911ada 0x154c0a285070a2a 0x2e441da84b10956 0x1ea43ab8a4d0ab6))))) (q (q (q (q (w 0xcd60bb8534865f 0x139c28e8e810cba 0x176c6b485530496 0x34844b48735065e) (w 0xe0c6648d9d14e2 0x2143b5834106fe 0x3622042c13f0196 0xbdc4b8413f8706)) (q (w 0xdfc3a9813e8497 0x217409f432f8076 0x2caa09fc37f123e 0x92c0ee88e70246) (w 0x92e2eb88d90142 0x7ac42e863b101d 0x1b7c4f8824b1b2e 0x2364050813f12ea))) (q (q (w 0xcbc43085d70fda 0x23dc4538245105e 0xdfc1ba80690076 0x2f8201dc0cb010a) (w 0x138426e816b07d2 0x2d0445284850a0e 0x20143f187bf1146 0x32f4259413f904a)) (q (w 0x138426e858f00f6 0x91624285070b66 0x25bc1c182b91565 0xdfc0a5898903c6) (w 0x2143a980cb00d2 0xae61c18a708497 0xe1449183830621 0x1d4c2eb824b0572)))) (q (q (q (w 0x2141ba806906fe 0x164c551424b8196 0xc460a58b790912 0xe1409f885d0571) (w 0x175c1bf88ab10c2 0x11541f689ac827f 0x20ac3da8d4b105a 0x35b413142b9931a)) (q (w 0x263413f82b909fa 0x4fc49182450252 0x175c1ba80690622 0x32c125803b010a) (w 0x7ac17b8d6e8573 0x357c5488e810142 0x21741c18d690cba 0xe1449182450572))) (q (q (w 0x92c2eb8311027e 0xec1bf837500d2 0x2142ec80cb010a 0x2160a28a0c8077) (w 0x2a8a065c4471285 0x125a09fc141161e 0x11445784141832e 0x92e2da857c848b)) (q (w 0xae61df89cf0765 0xbde0cd818d0e79 0xc464518e2b11ad 0x182a197c19d17a5) (w 0x134070434188fe 0xbe617c8b7c809b 0x11de0cd819f0e91 0x341227ecdd10e91)))))) (q (q (q (q (q (w 0x164e257848d0752 0x16c2197c1a1065d 0x14e446b45b18696 0x325a2dacd93105a) (w 0x14e446e4603829a 0x11f41e1461d9066 0xf0e00480350962 0x188e41a853911bd)) (q (w 0x180c30e86970785 0x2a9a1e1c14d008e 0x68c4bd4639829a 0x1412180bd18fa) (w 0xf0c31c85dd029a 0x20d20a6cbfd1a82 0x20ea121c8ed0a6e 0x16d21e1c8f30a6e))) (q (q (w 0x23aa0a6c14d0c06 0x532301c8330a6e 0xf42da414d807a 0x19ac61a89bc8c73) (w 0x19860d089e88c77 0x276435fccdf0765 0x141428185091742 0x1f6c57484dd0a0e)) (q (w 0x534023814b0656 0x2ce430882f914a2 0x1b7e24284af090a 0x1d4e3878539109d) (w 0x2cbc28386571741 0x12140238ab109c2 0x140c35f82408ec3 0x65c26e85b30a0a)))) (q (q (q (w 0x1d4c007876100f6 0x1b7c257814b0656 0x11c17c86111672 0x65e2428a51029a) (w 0x90641d853911c9 0x214a0cbc76b032d 0xd0217cc70f0a6e 0x11fc0de432b8c5a)) (q (w 0x11a1a0c00f008e 0x16d41a084ab0686 0x180c0a6814505f2 0x13221a0c1970296) (w 0x3c0238341165a 0x52c17c85b50c06 0x1dac0a68197028a 0xd0e31486e68683))) (q (q (w 0x2eda2d9c701008d 0x28540238ae70c06 0xd0425781970682 0x18b623f84ae8683) (w 0xf41a046bf835e 0x32aa0cbc1970c72 0x171c5a4875f0f2e 0x6a44e743418ab6)) (q (w 0x11d43348571070a 0x277c10b821906ea 0x5343a980470a0e 0x320c0de4475832e) (w 0x277c0a6875308ea 0x214023850713c6 0x5142ed8d6688eb 0x11d417c85b5028b))))) (q (q (q (q (w 0x11f40de4475829a 0x6f602389df09ba 0x299c5c88c230b99 0x15c62ad87971252) (w 0x1d340de83e90681 0x18ec2738615029a 0x5344de86150ae2 0x11f421a84dc8683)) (q (w 0x11c4ef8551035e 0x44c1068cc0886b 0x14f458c83dd0746 0xd043a484350a06) (w 0x1c64389874d0ea6 0x11d40cb814d008e 0x51417c4085810a 0x21604285b5029a))) (q (q (w 0x141c4f183fb0379 0x2f246094113808e 0x11c2838b4508fa 0x11c283855118d2) (w 0x69c1818cc0828b 0x1e941fc863309c6 0x30341f08bd70dce 0x2c00781450aa2)) (q (w 0x44c023850713c6 0x21fa089c197010a 0x176c2ad85c704ae 0x240c483890f1156) (w 0x69c271816b037a 0xfec089819709c6 0x13240234145810a 0x2baa0dec085001e)))) (q (q (q (w 0x34a448582578ae2 0x6f44818907121e 0x16c20dec4e7032e 0x16b422280bb190e) (w 0x6bc1d98afb077e 0x3c0cb81bd1b66 0x141404283fb0226 0x51602381450a06)) (q (w 0x34a448585710cbd 0x243c2e389070cd6 0xc0e1fc84dc837b 0x156c1a0c53911c1) (w 0x1db43af8b491492 0xf7633585c70bda 0x17321a0c341106d 0x1db426e8a6708e6))) (q (q (w 0x18541ee85ed07d2 0xd042e3866b0b32 0xfac5f98b1887bb 0x154422383dd1482) (w 0x904311861d008e 0x65c0898085001e 0x185412b43dd828a 0x197c3bc85cc84af)) (q (w 0x334c23981190cd6 0x21400785c70a7a 0x139c12b8a410c3a 0x9040cb834107ba) (w 0x44e0a286230226 0x180c042800f1391 0x46608980470b6a 0x20da0a2c553008d)))))))) (q (q (q (q (q (q (q (w 0x95a1eec8ef0a6e 0x4640a283c309ce 0x65c1ee8243147a 0x6bc2d941198226) (w 0x10f221ac0471906 0x10d458c84a50942 0x21400781190dce 0x11c2da8a770c06)) (q (w 0xbe2042c1970226 0x78a089c00f0026 0x4660a6814b065e 0xfac23542f9810a) (w 0x79c060813e865f 0x52c0a68a0f029a 0x2140a58b1d010a 0x12bc57e8592827f))) (q (q (w 0x21417c813f0296 0x138a042c14d032e 0x21209fc3f9034e 0x4c3a941978bae) (w 0xc0c67842f9801e 0x42c03986b08607 0x1ed221ac1e303ce 0x19f221ec7c50a72)) (q (w 0xd045208a390592 0x10f46d283eb0bb2 0x140c12082cf0766 0x51427385070a0a) (w 0x11c30e85b505f2 0x35842238085029a 0x46608c8197832e 0x12bc0cb814d0869)))) (q (q (q (w 0xf140cb814b0232 0x2160cb80850296 0x2144118539111d 0x53600482f88233) (w 0x65e2cb82290b29 0x224217cca650bfd 0x21604288230a6e 0x6ba089c0090225)) (q (w 0x192a21ac45d175a 0x1bc44998327032e 0x2bac09187a10f3a 0x139c33583c10962) (w 0x90430a8119028a 0xcfc4fd8b14832f 0x14141d983e30672 0x65a21ec0470a06))) (q (q (w 0x188a0cbc3410ac2 0x290421e819704ae 0x4641a084e707d6 0x5341d985070482) (w 0x11c0a285030a0a 0x1e0a08ccd610c3a 0x2c4c4e38db3037a 0x464023850709ce)) (q (w 0xeca08ccd61028a 0x12146d28b1314a2 0x140c2828d610232 0x90a08cc047028a) (w 0x28f427385d704ae 0x29dc4e683c307ba 0x51430181130b6a 0x335a0a6c119008e))))) (q (q (q (q (w 0xce419f8b151666 0x4640428145008e 0x17b416c877714f6 0x90c3b585990c1a) (w 0x48c1e18bb10b8e 0x272423f84a7094a 0x11840d786bf1afa 0x3584223845d08ca)) (q (w 0x16d40a280470cd6 0x28f408980850c06 0x1b9a042c119029a 0x2ec4373414d9a7a) (w 0x6bc0cbc49f094a 0x2146b081bd88c2 0x4642da86030226 0x1cb2023c047028a))) (q (q (w 0x5245f84085812e 0xf601e80468227 0x345a023caa906d9 0x50c26141198276) (w 0x9060a18216828b 0xff2121c137154d 0xa840444257890e 0x1d6a070c0e101ce)) (q (w 0x31b2150c91d1626 0x29744444341878e 0xf1e5b185528787 0x12aa0cbcdb3032d) (w 0x297c53943dd87b6 0x4c20d443d871a 0x2bb223ac39f073a 0x2fc0f444c99b4a)))) (q (q (q (w 0xc5c09041e98292 0x2b3a18bc16302ce 0x242a29bcd5d1432 0xf449e45399b66) (w 0x239429a88f28a7b 0x15c663788f28ac3 0x12c22d6c8490a69 0x1f1a2d8c031005a)) (q (w 0xf471587ad012a 0x20b4425882a8b67 0xf42d983108b6b 0xf40c084d08623) (w 0x173604a87d48b67 0x20ba301c8490b65 0x183675587ed1b2e 0x2122132c2651b11))) (q (q (w 0x150a30ec535007a 0xfb42a1c03d02ee 0xf43388b7a8c47 0x18e60a481d48c67) (w 0x354231dc03d0075 0x188a325c03d1c5a 0xea4291462384fe 0x16c40624523874e)) (q (w 0x4ec0f181e70316 0xf411986dc8cbf 0xf42d688d88cd7 0x126652884988b5b) (w 0x2bc233ec5d900d1 0x26741e546b1876a 0x192e0bb864a8dbb 0x16d236fc4731095)))))) (q (q (q (q (q (w 0x139c31945b58b66 0x2f9c3208bfe8e03 0x1cb601e8451127e 0x30a23a6c4690aad) (w 0xbf23a9cb83093e 0x328c3a9475b8912 0x36cc65f86508ea7 0x1eba3b0c5170a36)) (q (w 0x1b742584777820a 0x36cc37346dd8296 0x30f44d985348dcf 0x341c30083868ef3) (w 0x30521c3c5a70782 0x161430446018a7a 0x1e365dd8651022a 0x1d8424c83870aad))) (q (q (w 0xe1e28b851b16c6 0xdea3b0c9b91361 0xdee328878d0b12 0x161e32885870c0d) (w 0x156434a86050c11 0xfb429a87650e6e 0xd3c3ad46058302 0x2eec32a86070c12)) (q (w 0xd4c57a8ca68ecb 0x17646d983868f1b 0x1e3e01e8bea870f 0x170c2ac8b2d18e9) (w 0x38541f687331592 0x239427385710ac2 0xd6c2ec806911e6 0x19d44254571807a)))) (q (q (q (w 0x126448d84730f23 0x15c428b851b070e 0x1c0447288f309ce 0x197c0fe87f8870f) (w 0x62c6e88a050faa 0x146e0a28c6b137a 0x269c40f80a10cf9 0x146c41d87bb0e66)) (q (w 0xfb43c7873f148e 0x139c1c3852711fe 0xf438088e511e6 0x146e33a891a870f) (w 0x26f40c58a050bb9 0x12ac24489850292 0x243c5b1855707b6 0x25439885b28ae3))) (q (q (w 0x11cc2b8883b0302 0x26143ea84ab0246 0x2d8c2ab82cf07b6 0x243c27387530a2e) (w 0xe1c38088f311ca 0x8cc4d54571807a 0x16c44cf81230cd6 0x5ac0f281e30116)) (q (w 0x1b1451286f109a2 0x139c36e889f16da 0x20ea2eec03d122a 0x11cc24485dd0c06) (w 0x148c47f8b830cf2 0x23cc27383870ae2 0x2e721c3c03d0e02 0xec17e4571807a))))) (q (q (q (q (w 0x180e626884a8bbb 0x235a32fc2cd194d 0xd4469c467d88a2 0x1cc61f68b488dbb) (w 0x1d4e4738971105d 0x514257814b0835 0x1e4e1ed8c408f1f 0xf44738ac51679)) (q (w 0xed4490880e8f33 0x11cc29a84ab02ee 0x25a44258a250e46 0x1e7601e83ed16da) (w 0x1e966bc87bb105d 0x12bc20d81050c21 0x1f6e01e8adc8f5f 0x20ac23d80f316a9))) (q (q (w 0x14d401e88db1016 0x152471c83d30922 0x26943d285b50a96 0x2db44b48a2513e2) (w 0x7622dac03d1b22 0x2ea2377c03d0dde 0x114441547a5874e 0x21266c88b3e904f)) (q (w 0x239c46c8605105d 0x394433b896a90c3 0x21be01e835b11e2 0x218443785f50b69) (w 0x182424485dc8b6b 0x15b4528890b0cea 0x177601e89cd044a 0x1e76518879d11b1)))) (q (q (q (w 0x1e3e255858f0f1d 0x1e7470b8d8d1739 0x1e623cec03d1462 0x2ca43ce88e71b1a) (w 0x163c10784b10276 0x107c1bf82fd0c12 0x1e3c24f85250832 0xec1ad84e718d6)) (q (w 0x149601e81451462 0x14943b58dff0c11 0x28c401d835b028a 0x4d417e4525807a) (w 0x26623c7c4af0c16 0x4843048e530096 0x1e3c244849f05fa 0x21842da8cb51d0e))) (q (q (w 0xf401d835b09ce 0x2e0c3ad8abe8b6b 0x14942da80690bb2 0xd6c2ee8a310076) (w 0x149601e838706fe 0x16d601e8e2f1c65 0xcb22eec27f16a5 0x16d442587c71d5a)) (q (w 0x19d4471432d807a 0x1e7633a88f08b6b 0x1a419685b50bba 0x11cc3048abf0ab2) (w 0xf6c0a584ab05fa 0x5142ab8425059e 0xeac1d4837f06b6 0x1d6c303432d807a))))))) (q (q (q (q (w 0x1d6e2ec876b157e 0x182c3c78105029d 0x21223c7c4af006a 0x2846fc4849807a) (w 0x212446b882d1ada 0x181441c4849807a 0x212433a85b511e2 0x1dac1e084b10246)) (q (w 0x11cc24482fd0c12 0xd6c3ad80690f1e 0x1daa302c03d06fe 0xe9c30384998932) (w 0x1774034478f8752 0xf43048abf0ab2 0x1f6c39b869513c2 0x1e3c239879d1b22))) (q (q (w 0xcb4302803b0b6a 0xe1c27385250f4a 0xe141c3432d807a 0x22c4ca432d865a) (w 0x126624c87ae8a4b 0x522eec6751071 0x1e2c196460583da 0x1e3e33a8912865b)) (q (w 0x1d923edcd9106c1 0xcb4313826f1ca6 0x1082196c38706b6 0x10940f184890fde) (w 0x2eec3ad43878276 0x356a3adc62706fe 0x1fbe3b587658b52 0x2e7a196cb130659)))) (q (q (q (w 0x2f9c4258ad50c26 0x212601e83ed16da 0x304228dc6710a35 0x206441c889d02e6) (w 0x20aa430c03d0fee 0x149a437c80b18b2 0x8cc3de452798ee 0x1ee4654487f8f9e)) (q (w 0x260c367884a9103 0x25e443448859146 0x24a62398a9e9247 0x24f647285c70b7d) (w 0x21224a1c5c711fd 0x139c45188b30ce2 0x2566145820a9093 0xcb429383731091))) (q (q (w 0x22941b985269093 0x23fa293c32d1092 0x10ba424c6790ce2 0x1efc0348097179a) (w 0x1e444584967807a 0x269c3a689670eb6 0x11cc1f684cf0e66 0x146445284e70932)) (w 0xf445589cd0a2a 0x126619688a30a4e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1188999232510689289),(23,12349530271),(26,1720455),(28,7637699726526800527495),(29,136351723815006),(30,95),(31,1026944424125579409),(32,123159329751184),(35,8080516175283382116506),(38,7674750842310646415500),(39,7822338328240803946633),(42,53198934853679317580349574),(44,8043483056850581823504),(46,14698143891),(52,11677712430),(55,792727552393306248),(66,562993388090417169),(67,66498447057536491931697290),(87,788223404620783751),(88,932325396946477086),(99,927837191354318991),(100,1026919683100868776),(101,932356183070220359),(107,114910240563337),(112,62871669594184056575180936),(113,1035929081043280006),(117,309514329630138465305336471574),(123,1121483179171127326),(124,130869245464505973024653331),(125,7822248248550802792584),(137,10671497351),(138,102266796662930),(139,120407194755214),(140,96217938993297),(143,544757393989323757898312097932),(148,711654513233231905),(156,716156463526002742),(159,990912328303599755),(160,8412701696994047139979),(162,16308756627),(163,123156577886304),(166,76171514204267914326679752),(170,8782516118010110126727959729545230),(182,123615100178952994481725446),(183,563003285909921824),(193,122407096840672632358789126),(195,1825580289944514897476308764278790),(200,94909605901635365886091295),(201,1094495670428213395),(203,1121517817546006728),(213,564566551012904980684949651611),(214,981886983952629915),(215,8412728724089973891266),(220,136901748514993),(221,101167217713302),(222,75264044999739703901675714),(224,121508115734677),(226,14020088512500852285469),(232,14094557385),(234,873796744135131270),(235,981871590654828571),(244,113810125045895),(255,80273610948643),(258,2028404386284037923462673126735878),(260,774711505421729808),(261,873792345753075846),(262,873796743799586950),(263,124804368777350),(265,14905419600110310195234),(266,873791246241448070),(267,873793445264703622),(268,873797843311214726),(275,107214464712872),(284,10847144907794660253702),(287,1026919682631073959),(288,7158115910756150100102),(289,113810125037703),(290,1504255607963246662),(291,819750800968704134),(292,1035927981531660455),(293,13208359706316939812934),(294,55012618834602977764950150),(295,1035927981531652230),(298,1026942225236975816),(299,986401578427768970),(302,616564261504849560192244039702),(304,833262149740863630),(305,232747236229669978938445873166),(306,67706487500997273770532895),(311,16712106153),(315,8043618171433854951451),(322,163425616307353245215308726278),(326,102266259734699),(327,95669055742090),(328,102266125508746),(336,8966158076695788814540),(348,626466576730749234180510990490),(359,8412728724089973784721),(372,1338782651207984607975840436797446),(373,282270278373146871828672757766),(374,1013423179547869328),(377,1121529913046163637),(378,3579078221300412710941),(379,6899798441129537486876),(380,1418697111117643826),(382,837769598330101906),(383,1089973376620331187),(384,1089971177462849682),(385,990912328639299723),(389,1819518574713471015),(392,4422075381112613579960434238414870),(393,5111781311528204660937307819016248),(395,7822122132917426733192),(397,12765583798204147130397),(399,8412701700842472407194),(401,11437499272096421175334),(405,139104530112690),(406,1094496220117319739),(407,76171514204256367978053776),(410,12765561280205808951325),(411,174245177351909002993616636807084042108960),(416,13892837511),(417,9187573049875947495624),(418,1414228695392411677),(444,113810125045905),(445,1121530463943188666),(451,73450766919237760195985561),(464,14794739153262386675778),(477,1468216364308684806),(478,1468229558448218118),(481,11585393047879471718426),(482,15503843478),(483,1026944423521960093),(485,1035941177416278150),(492,1657391190574424112),(494,14094573769),(498,1049431081818857606),(501,1135044011537080521),(505,120407194738827),(510,986403780940742794),(511,119860459298954),(515,9187190201017874784286),(518,1666466566462398514),(522,130305953980587),(525,8966135548799832473746),(526,53199082445646305766228104),(528,133605830647955),(530,8043618173089700036754),(538,76473524235189542268297410),(542,76171477058551796005568664),(543,8080606234080112173199),(563,136351992184860),(566,576510785451843598),(567,7490215850328657715346),(570,133603750527158),(571,9150427321111833264248),(572,1522266157712302098),(573,34458075586179676921987090),(576,14295490707),(581,127007485812883),(582,1089990970819895442),(587,8412701696994047139994),(588,601706869324490915053158482102),(590,1693419988130259000),(609,16308682899),(611,96217939026059),(612,73450656270317760810721474),(619,1711438235534524461),(620,133055739748507),(635,123315045737123898500644930),(636,123314123386407213708361757),(638,74959267587867864047075448),(648,8412710713539151020189),(653,16913465473),(656,9335079443521531822237),(657,1135030266232520905),(658,10671562767),(659,9298253509369731334338),(660,12986944728738331623441),(663,68727262158939),(664,12987052816778924777545),(665,316941969902744220258676195350),(666,1558296054712623130),(667,4243016880121228509206),(668,1876088),(670,3383424),(673,3394610777814538207261),(674,111611101692043),(679,87421711663243),(686,194621209362531),(687,2089335797133173826439968242941962),(688,104581381537576550012780570),(690,29922832695026112912244742),(696,576514084792041504),(707,9187577560622601748679),(709,7464236255726741517752486557253666),(710,12013715603),(712,581655),(713,73148498570856949995421830),(719,13208413748962376736809),(722,4722888963654916227154),(726,67707446533491137155129370),(727,123708883779728),(728,1171591),(729,12765561280206010277919),(730,136353267327054),(731,247605539200129040543652315146),(732,7708172342585058581325695276113946),(733,16980386011),(742,9297807599670978142223),(744,8486331036855090684078),(745,1414162721943052317),(746,837771247731761298),(750,136350046101534),(768,70377133736028),(769,73753441131996093203832911),(770,44131105699797611298676765),(774,1008893188151312417),(781,13651153627726985224245),(782,576511335945855002),(783,2535600817311067803251364384333858),(785,3394610780563317317661),(786,13724936103172250435636),(790,16309198998),(791,1139544311555596466),(792,139104932765880),(793,1024092),(794,136903493353653),(795,1135043461982863540),(796,873796744672108682),(797,16644497536),(798,1135043461982617780),(801,1855549573910167632),(802,138555110105300),(804,13577348630436500594705),(805,73446966471072129072193565),(806,4722911482202540408888),(807,8265123232005697019962),(812,15369183352),(814,810742502202245148),(815,16711540905),(816,986402128519151755),(821,4722830383870988599310),(822,28455207006),(829,14351864145614343323654),(830,981897974974726225),(831,14499438098204019736582),(832,297135835857880420980431011864),(833,14647012050793696149510),(834,133605831172274),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,229252134158362),(839,133605831172277),(840,4612046338836392173582),(841,837748699420827695),(842,3547451),(843,1843405),(847,1094477525197996179),(848,3481873),(849,3514641),(850,810742502202146832),(851,14315123789751604543522),(852,8966135553747634798738),(854,3514649),(855,4722911475055714762800),(856,1504311683056271439),(857,8929066404873044705419),(858,1693488158186725432),(859,3383583),(863,73450656270311162935525526),(864,3547423),(865,14499591248083033849922),(866,28992077918),(867,3187043),(868,990912328437547147),(871,10671562835),(872,1228871),(873,1089968428347703312),(874,133605361311945),(875,87421510361227),(878,11745435801),(879,950329896294113359),(880,3547439),(881,819754099772031030),(882,9298276025712023183453),(883,136905574105288),(884,8265127720761850642528),(885,4722789852024635015190),(886,1008908577555210283),(887,16926990787607296603275286),(888,3547447),(889,1507501),(890,56220437682920203387068467),(894,13872496542762679066649),(895,80273610948709),(896,1810557),(897,2028448957264014187361744988487686),(898,981872140075745370),(899,87421308977176),(900,3318087),(901,14942313105852063088706),(902,15052993570294320398402),(903,711649014735487006),(905,1035908187906162790),(907,921139219441970303187357958226),(908,1089951383434608754),(909,265739868959981582),(910,3023183),(911,2842959),(912,1612416766616059942),(913,3514703),(915,3187027),(918,4722929499350030319695),(919,3383643),(920,1630371791162269775),(922,3514715),(924,2515266406971510306941989988876316),(926,702641815480746012),(929,299612622926008835875686055961),(931,3023201),(932,1116972981198831736),(934,15101141137),(936,37783396502000237560561704),(937,5801323809674264364125649811922976),(938,15369437304),(939,3449191),(940,1135044011537178808),(942,120407194837142),(943,3383659),(944,126039482375448200147853343),(945,30226244894692669781499910),(946,9187577554025263235241),(947,2974031),(949,1884387),(951,12550660243),(952,3481969),(953,1859759),(954,1657384043413250121),(955,102266997989527),(956,563000537063743514),(957,1837511533753065478),(958,576512433309761583),(959,1878064824006098994),(960,4722789847626051567654),(961,15369625702),(965,16645005533),(966,2039977),(967,136354877939814),(969,114912455286937),(970,563003285842886688),(972,614085967374912069239392911392),(973,4612122917624390877215),(974,136354072633434),(975,15638012054),(977,13024522781072883941456),(978,1008927827197239452),(979,4722929496601989464156),(980,28186771550),(981,1414180314733232157),(982,4722789838828884639758),(983,1094498968359354550),(988,14094327955),(989,12765561280205473407007),(1005,11585266932798737309746),(1006,684627416971264024),(1010,708167594684214036332414230550),(1015,1121530462868963497),(1023,16712007861),(1024,6420169582762187407393),(1039,1504255607157899278),(1040,8486497686535857045698),(1043,927828391167139870),(1054,232749654376493142173167067150),(1055,15100256337),(1057,11142189231282564939793),(1059,1135044011537268948),(1060,16913268865),(1061,576511335945879631),(1063,927821796849270862),(1065,981864992377716826),(1067,136905439813816),(1069,702640713217220636),(1070,12282306705),(1072,708176662587380121594640662619),(1074,11678343306),(1076,842270998531358858),(1078,1135006073687965820),(1079,708163967980821409511898349582),(1080,113810125013137),(1082,104575551798932480008347677),(1083,120410080493661),(1084,8486511180284925698087),(1086,576512433309696026),(1087,8486322008206566809616),(1088,945855989319712920),(1090,41210611639171127137022863343624863776),(1091,59485062437019639940388342522091995207),(1116,539779337260333621221463228444),(1121,116011027513491),(1166,16309248198),(1167,1008901983707070513),(1168,1504255607157899334),(1169,73449401720558119835222150),(1170,113810125070475),(1171,11142049619144025038865),(1172,10067009607),(1173,202318528774192),(1174,2941231),(1175,1117019166458323040),(1176,9150621011629736509529),(1177,3449209),(1178,1414162722278776874),(1179,8486484160886587252763),(1180,100615985537169),(1181,16712016041),(1182,13356577729728087703594),(1183,53332488683599),(1184,4612231017210527285304),(1185,138553498378336),(1186,8928926776787827171359),(1187,4722803383716452892704),(1188,76472970792326687394119834),(1189,4722722284834474115089),(1190,1035907085978312785),(1191,711647912471961630),(1192,123708884189328),(1193,3481959),(1194,4722884453457950457894),(1195,878300895263424657),(1196,7158178969948368552070),(1197,133605428519114),(1198,68917073748277462763585693),(1199,8264843959342521901081),(1200,8412670175645416308881),(1201,8412728729037641891997),(1202,11142297321521979711530),(1204,28723642462),(1208,86441553765684210439553055),(1209,510078449900928356288882770008),(1210,1360119526280519694),(1211,711647911263723535),(1212,8965991420966902775942),(1214,1135043461982617785),(1215,1711436585998581813),(1216,1657391190573965353),(1218,14027399318),(1221,10551974489564368805902),(1222,927828394320977935),(1223,1139547611231568050),(1224,10537107514),(1225,10671571097),(1226,10671562894),(1227,13577380156182440050705),(1229,113811198828698),(1232,1302663),(1233,86871955701790),(1234,3514721),(1235,3481935),(1236,16712097973),(1238,232756908816962640674497576974),(1239,3449143),(1243,6715331001493094449206),(1244,3416379),(1245,2580767),(1246,1134987379708313724),(1247,1008886590141939808),(1248,837749804301860922),(1249,6862904954082770862138),(1250,4722722293080878473238),(1251,68917073748282960456048834),(1252,1139536065151492290),(1253,4722789838828884672534),(1254,9335079445721964413122),(1256,932332543839166510),(1257,3481903),(1258,67705712620638843091812430),(1259,1396217593001721878),(1260,878304192523108507),(1261,68725785624624),(1262,64080595611984007657504902),(1263,14765744323),(1265,16980418780),(1266,74960116147105199498666038),(1267,819735405792378934),(1268,932332544376094859),(1269,38689426680315922522431502),(1270,9335079443522806939842),(1271,3416445),(1272,3514655),(1273,139104933011640),(1274,15436726319),(1275,113810125045899),(1276,113812004135051),(1277,121508384153736),(1279,56523997397979358288265270),(1280,14315123807345938333762),(1281,1008905283852796000),(1282,96217939001483),(1283,87421510426771),(1284,102815008759955),(1285,16309330098),(1288,842260551895662682),(1289,842269348257251467),(1290,1597590),(1291,47524322924691855586246767918727815190),(1293,1139547611231699122),(1294,614066016667546311823536144409),(1295,134156727894235),(1296,3383631),(1297,2892111),(1298,3416411),(1299,1134993976173994014),(1300,139104933011688),(1302,133605360787591),(1303,138555109933185),(1304,16644833409),(1305,138548666703896),(1306,954862087452139666),(1307,14832279698),(1309,990912328639307915),(1311,1612355193964904486),(1313,133605764063437),(1314,7600896314770914394139),(1315,1585320401323024416),(1317,1657384043480358991),(1318,1089970077414260850),(1319,8265123215508995563547),(1320,16309330130),(1321,232747236229651964539936358414),(1322,8486340030308973068315),(1323,16711983288),(1324,1135030266030686301),(1325,123159598211216),(1326,172627285368858),(1328,1026919682966675591),(1329,3449203),(1332,68915929865480813361356946),(1333,8486484158686758821927),(1334,12483649674),(1335,8929151952371149299727),(1336,837768498281513018),(1337,1135009373095297180),(1338,9335034388280784339082),(1339,133055538389193),(1340,986391134678106271),(1342,2028404384168011861222355525255174),(1343,247607957051772772851671777286),(1344,6862832853051513225232),(1345,13208332681418425950255),(1346,9298275992726473170974),(1347,1360119526213337102),(1348,13651153631026661179442),(1349,96217938968711),(1350,96217938993287),(1351,8117553796213009563823),(1352,810742502202261534),(1353,9298167940976341516444),(1354,85222285762590),(1357,9298276039463032791218),(1358,11437445227251558113302),(1360,120409812025491),(1362,3121467),(1363,113810125013127),(1365,1135026963334570077),(1366,8264857500385557954656),(1367,8264857502583775559738),(1369,54408008319311827923263546),(1370,1666466560019808306),(1373,10403102867),(1374,94018915745931),(1375,1099011912761753775),(1376,120410348970131),(1377,9150287705671201398812),(1378,9150566928848098377817),(1379,10671472775),(1380,3481963),(1381,10671513742),(1382,76473708765686722736128212),(1383,1414193508872806426),(1385,486429445646049306),(1386,3416427),(1387,36573806509522561362239505),(1388,8264979100320718872634),(1389,14698438810),(1391,9298248997517256466510),(1392,10551947470165694996502),(1393,7416487435123968778406),(1395,13893181590),(1396,133605361270938),(1397,1711436585998639196),(1398,8412728729038447247554),(1399,11208409223),(1400,1504252308690165830),(1401,1302675),(1402,136901547139241),(1403,115462613680263),(1404,8412710709141372993730),(1407,10671538323),(1408,55012618834602977765089422),(1409,6863022057569626873998),(1410,138554908754132),(1411,16711614569),(1412,233653469265962),(1413,1035935120370294823),(1414,1094477526070542490),(1416,1507377),(1417,195),(1420,76171514204267914326606024),(1421,15101214927),(1423,1558295504352436235),(1425,1482928),(1426,12148129936),(1427,515043508832489561450664263814),(1429,16309248150),(1430,133605831188693),(1431,1094498968963555482),(1432,6715398548333900587023),(1433,15100879001),(1434,120410617782426),(1435,806231205188165770),(1437,133605831123122),(1438,4722803383716721393696),(1439,4722789871818260496410),(1440,409870998880624657),(1441,563003285842837578),(1443,916185041101049062167285293083),(1444,199019994038346),(1445,8117553796212875042955),(1446,101715027345545),(1447,12765709902292852490266),(1448,3579078221298533638158),(1450,86441664356061815668711446),(1452,123615100291544634567647238),(1453,15101239453),(1454,5801308944721869864786460504481814),(1455,120407194837134),(1456,827006212637382408263510179854),(1457,8412728729037172129949),(1458,12987052816778052313120),(1459,8929151952371149709393),(1460,12349415569),(1462,27918336094),(1463,38690238350587407785787421),(1464,123709823770769),(1465,2914887322415409610766),(1466,11812544649),(1467,1855553423610380396),(1471,576512433309761562),(1472,4722789853673566847002),(1473,1035943376842195138),(1474,15503376519),(1475,1441849),(1476,1950088878576943126),(1477,12987070831177366765585),(1479,936862535503716487),(1480,1612355193965133894),(1482,120960977551507),(1483,55919534564749182701256838),(1484,1139547611231781084),(1485,11584965138294637977631),(1488,9298276039463033012434),(1489,1711436585662947419),(1490,96217939001479),(1491,986403780672577675),(1493,466993),(1494,1139544311488749772),(1495,247607957310063223079140941863),(1496,15503868111),(1497,10671538315),(1498,11812544665),(1500,38689205319406831364472861),(1501,16712106167),(1503,10671472667),(1504,10670530575),(1505,10671595667),(1506,9298140900131283918875),(1507,4722911475055714828344),(1509,11342651537),(1510,1843281),(1511,990879339733221515),(1512,12765709898993511948317),(1513,824246152782233734),(1515,76473745596115677668245698),(1516,9298248963432396005392),(1518,8458366497383761163935109322858522),(1519,38689094629935189449990173),(1522,819750800968704143),(1524,100066833702966),(1527,1666466560019808338),(1530,7748452219420131205149),(1531,601707171482019217629267410998),(1533,101166748074128),(1535,68726456827984),(1536,1657393389329195087),(1537,139104597278924),(1538,102816552386614),(1539,120960977551387),(1540,133053122240658),(1541,1228883),(1543,12765709898993713274909),(1544,86441664338046867269173273),(1545,9335169527061367455956),(1547,8929066404872709161106),(1549,563016481593081948),(1550,1360112928807854094),(1551,134156727894211),(1552,101166345224239),(1553,680007),(1554,73146911988722732079726738),(1555,827042477460491789297842208840),(1557,14094164121),(1558,1139536065151434946),(1560,1843293),(1561,1612371136950886498),(1563,101716369547318),(1564,133055538430150),(1565,133056410894537),(1566,25502392412),(1567,67705712670180088998838368),(1569,12322848430735546228806),(1570,199018182058061),(1571,1711438235534565491),(1572,1121529913046376658),(1573,94909679945352030904270907),(1575,111838108835827811588194388),(1576,139104933011639),(1577,125355601141899),(1578,127007687123079),(1579,7674768884196946591880),(1580,10551947455322220896270),(1581,1089990970819879113),(1582,133055538405577),(1583,133056008241353),(1584,679959),(1586,136904768422005),(1587,120960977158219),(1589,15503450247),(1592,6715326495144419672203),(1593,1582191371073917348503010435743750),(1594,1135030815786959004),(1596,10671570959),(1597,16711549081),(1600,37782289526180541676888078),(1601,139104932905173),(1602,136905506963669),(1604,16712007833),(1605,113810057510942),(1606,8043618171438351753274),(1607,1035927977571672118),(1608,12349415561),(1609,711654512695975969),(1610,435806883505464542524366454919),(1612,73146911988708436817862795),(1613,828755250840281223),(1614,11745353863),(1615,6789199049178161004692),(1617,1135028616763613340),(1618,1135030815786868892),(1619,16711549097),(1620,945855987910377618),(1621,208915598835820),(1622,1896072624640639014),(1623,1896078671618916402),(1624,16980582581),(1625,981871585487577118),(1626,1008893188419747873),(1627,73148498570860252624437448),(1628,1630362445313171503),(1629,9298140884736309698590),(1632,136901480038566),(1633,128106997809320),(1634,5829855740962542395422),(1636,12282355881),(1637,708177872841365309530366246959),(1639,117112015798416),(1640,136901681406102),(1641,1049465171109068994),(1644,9297870667660967288857),(1645,136351992578168),(1646,92369581219870),(1648,9298167934925336166493),(1649,133053457694834),(1650,927841585306673206),(1651,819754100107386934),(1652,15101288605),(1653,7600878300365559554063),(1654,15369650290),(1655,87421443252359),(1656,990912328639299788),(1657,9298167905236373741599),(1658,9298276039463032750258),(1659,6715331001493094588470),(1660,120406858768467),(1661,1612351895497400358),(1662,479159448337125967234458777065634606596128),(1663,7600761199081552486428),(1665,1008900885806555232),(1667,136903225057464),(1668,990912328102273181),(1672,208915598630941),(1674,1008919575893114961),(1675,96217938968721),(1676,9003056044249485082654),(1677,1117025763930816617),(1680,1116991675178483832),(1681,1630356947285434410),(1684,1135043461781430389),(1685,76171477310752275358351477),(1686,124806650757288),(1689,8412526040113757872262),(1690,1135041812513841332),(1693,9150404784419448447030),(1695,931005871429762087546587136056),(1696,16309248135),(1698,102815612780574),(1699,8486484144393913065499),(1701,711647909250457630),(1702,120410617364555),(1704,601692661014597149105536589850),(1705,27649876060),(1706,123157852962846),(1707,16711999657),(1709,1121530463204958380),(1710,11437499272096421175318),(1711,810742502202212376),(1713,123709890928847),(1714,1026919682631098536),(1716,927840490828922958),(1717,8486430115490425069607),(1718,981870484633411611),(1719,708167594684214036332414230542),(1720,1950091077466054670),(1721,172627285393455),(1722,1035907085977919535),(1723,1139547611231748280),(1724,1008926177123631179),(1725,16980418618),(1728,837769589873303595),(1730,67707889381477186628796509),(1731,564568365803622983227350941789),(1732,1008905284121591904),(1733,47153494062834282639663137),(1734,702645114417979425),(1736,711654509138894875),(1738,6862891406993494630427),(1739,1008885483583037465),(1742,1035926881885814886),(1743,9150620988537844391975),(1746,133605361328329),(1749,28455182430),(1750,86441664356074460052430873),(1751,87421510344839),(1752,10671571079),(1753,2040037),(1754,1630371791162007599),(1756,563001635769810961),(1758,122408351372412926619615298),(1759,222109000056931),(1760,932347937874485393),(1761,12766061180315008196639),(1762,87421711753363),(1763,13208413748962376736815),(1764,96217939001489),(1765,233653469462570),(1768,87421711687819),(1769,117570471193471488694116358),(1770,68726054174762),(1771,15101190289),(1772,1026944423119003793),(1773,1396207703839662130),(1774,20771215915288153484462606280588328994),(1775,792729753094307879),(1778,1026944424327266449),(1779,117570471175457090184601610),(1780,963141229284199191599173033999),(1781,109420847483397864667177007),(1782,6288294709540321106910483858055195),(1786,122406174417886809864421391),(1787,950361788171845811),(1789,16712106137),(1790,1089998668676251814),(1795,12282405030),(1798,9335079445721159057553),(1799,1139536065151385745),(1801,626472923997202636549723193513),(1802,1135009369000632363),(1803,113259362132049),(1806,86441664446142054620454934),(1810,9298140877039728304144),(1811,8412557569709464420506),(1813,38689094625413994817773590),(1819,15827716260403152658446),(1820,38689205319406831163146266),(1821,6863008500583537827867),(1822,7674552679528794251400),(1823,4722884448507799199770),(1824,6789163011584847675537),(1825,995412625906122888),(1827,1121529913448792245),(1829,1026919682966642856),(1830,6862891410292029530143),(1831,13208386727914703872047),(1833,16980402344),(1834,1139547610560651491),(1836,139104865288312),(1837,8782674590958385179438610970263566),(1840,94909827262565352731508783),(1842,9298167906338033598497),(1844,7600896314764337471503),(1845,13577938632223115051038),(1851,6862891436128740794384),(1854,309514329630138465305269288977),(1856,981883686357368922),(1859,711654513232846881),(1860,9150512885652569923662),(1862,4722803383716452884512),(1863,9150566947541339070491),(1864,9150422813660022513722),(1866,54408008319310178454085665),(1869,9298275991627162722397),(1871,16711491729),(1874,7140022261010161634711677545709600),(1875,614080524773645482245093031968),(1878,8043708236831480209423),(1879,91281943089141334170525734),(1880,138552290418766),(1881,7600761203479598972961),(1882,76170370100764090078830625),(1884,1089973376754573478),(1885,6789212565475876470904),(1886,1089965679099224178),(1887,119858043002970),(1888,76473745663674068514472104),(1889,34231393810884068181906870472183898134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d42301c76b0c05 0x1cce45188251cd2 0x22140fc83870fc5 0x22942ec80690e66) (w 0x201445388b10cee 0x1b7c5c14387807a 0x228c45284e7070e 0xcb445388b10cee)) (q (w 0x149c1c284990f4a 0x139c1bd8602870f 0x19e431388a3114a 0x229c1c3832d0a4e) (w 0x1ea21bdc32d0932 0x1b043b44387807a 0x180e01e8ea68933 0xdea36fc03d167d))) (q (q (w 0x27ca1bdc52706ea 0x19d401d473384ce 0xdec196803d1162 0xdec628852706ea) (w 0x32da01dcb130a4e 0xcb601d8b831042 0x1eaa1bdcadf11c5 0x2baa0e2c1c5154a)) (q (w 0x762293c361154a 0xf40ee41d9807a 0x153601e854c83bb 0x76a2a4c03d0a91) (w 0xf40ef41db807a 0x134e01e84d283bf 0x133a268c03d09a1 0xf42a544cf807a)))) (q (q (q (w 0x151e01e85468a97 0x10ba26ac03d09a9 0xf4218442f807a 0x10b601e842c8863) (w 0x1eb2219c03d0865 0xf4529475b807a 0x1e4601e8b3c8ed3 0x2502294c03d0a51)) (q (w 0xf45aa47a5807a 0x1d0e01e87428f53 0x1932375c03d0dd5 0xf4362464d807a) (w 0x1eb601e8b6c8d8b 0x19b2410c03d12d1 0xf4613466d807a 0x250601e8b80910b))) (q (q (w 0x310a4b3c03d1395 0xf40344969807a 0x251e01e894680d3 0x21d24b5c03d17bd) (w 0xf45ff4875807a 0x255601e895492db 0x2b5a2d2c03d0b49 0xf4608496f807a)) (q (w 0x260e01e8b6092f7 0x1e9a4c3c03d1359 0xf46b747a7807a 0x266601e8c1a9313) (w 0x35424cec03d16fd 0xf46d6499f807a 0x26b601e8db89357 0x37524d8c03d1b55))))) (q (q (q (q (w 0xf42dc49b3807a 0x1df601e877c8b73 0x2f724dac03d13b5 0xf45dc49cb807a) (w 0x1e0601e8780939f 0x38e24edc03d13d5 0xf443e49e1807a 0x27ae01e8ea490fb)) (q (w 0x396a0aac03d02a9 0xf441e49fd807a 0x283601e8e3e907b 0x98a19bc03d066d) (w 0xf41894263807a 0x283e01e8bc68627 0x2d723f2c03d0fc9 0xf467e4a19807a))) (q (q (w 0x28e601e8ec29457 0x2dba50bc03d142d 0xf44b94a3d807a 0x290601e8e8c92e7) (w 0x38aa357c03d0d5d 0xf470e4a49807a 0x294e71b8820807b 0x3af2196caed0659)) (q (w 0xd3c31a4a5f8702 0x29961cf8c1e8c6b 0x2b6a177c2ef1d75 0x215c2a849d993b2) (w 0x7645708d9490af 0x6ae0d58e2694cf 0xd3c53dc67110d9 0x2540ee4a9786a6)))) (q (q (q (w 0x2fec06a8c7a9533 0xd5409d899502ce 0x16462c8843081ab 0x317254fc0810395) (w 0x12f43864aa38a0e 0xed42184aa5896e 0x5240a187189553 0x11ea558c54f03ce)) (q (w 0x103c2f84ab78922 0x115c39f876d0a96 0x115e0508430881f 0x2ae622484eb0a95) (w 0x76a069c45b01a5 0x4943444ad182e2 0x13dc033868895af 0x1c0a56ec54b085e))) (q (q (w 0x152a24dc49b01da 0x3b40ec4adf9446 0x1c62076c12502ae 0x1c62092c1e30312) (w 0x2442572c0ad014e 0x4ec3fa4afb9aae 0x37443e881fd15fb 0x4dc0998718961f)) (q (w 0x1f445728ab08267 0x2c3c09987f503fa 0x7e457e4ab18286 0x3af2558cab1102e) (w 0xd345264afd85aa 0x2bf41c68b0f86a2 0x1fd43e888170702 0x20dc0f981f503de)))))) (q (q (q (q (q (w 0x2da45264ab19562 0xe04587811b15fb 0x5840258ebc962b 0xe045878b15162f) (w 0x7d40f787d1102e 0x2c5655881e3106e 0xe040df8b0f162d 0x2c767208a4c962f)) (q (w 0x7bc3e88b17102d 0x2c5e58a8ab103ea 0x940b38381161d 0x79c03981890e32) (w 0x199430f82b2804b 0x1b843cb8baf0a62 0x21f44ce852f134a 0x2084362853d1136))) (q (q (w 0x246451789170c76 0x2414169838318f6 0x220c29d88631196 0x2c3c0b2453189de) (w 0x67445788ef0a62 0x2b94470819b01fa 0x7ec3e88d17016a 0x79c0458025102e)) (q (w 0x2c540b58b17106e 0x2b940f340259562 0x1f4440b81e30312 0x7cc0fe81f9106e) (w 0x9655880250fea 0x1b120c4c16b03bd 0x187e0ef85318d82 0x28be273853d1aa5)))) (q (q (q (w 0x23ec28e87011231 0x9447d8553004a 0x28be51785529563 0x23ea572c02511f6) (w 0x38340128b158aae 0x9447d88cd120e 0x2ac440b81f70fa2 0x2b9657289190fea)) (q (w 0x241c3388e0f1231 0x2c5e01288fb119a 0x2b92590c5d71221 0x205c0fb87d1162e) (w 0xaca558c7f51562 0x267443e86e1175e 0x24145378ae58d8a 0x7040b14b299196))) (q (q (w 0x88406b8b398aa6 0x79c55881e30436 0x23ec2ab802511f6 0x2cf6558813b004a) (w 0x27ea59fc13b1561 0x154c2ab8b3301ae 0x2cf45878b3f03ce 0x2cf6558802511f6)) (q (w 0x9447d8b331561 0x2cfc0dd8a4c967f 0x2cfe558838d053e 0x1c6439a8dc300fd) (w 0x43c41080d70086 0x127c47781ad02c6 0x11a41678aed094e 0xbfc40b81ed0fa2))))) (q (q (q (q (w 0xa8c14e8381115e 0x20dc466890706e2 0x19d42a9855709ce 0xd541a68b0f122e) (w 0x23ec59f834906a2 0x43e59e8ab1004a 0x1f4406f808b0c3d 0x22bc40b817103da)) (q (w 0xe2c1b882a30702 0x2c3c0af89170cea 0x2cf441b8ab106aa 0x642087c10f0246) (w 0x220c67186c50d2a 0x1f443698b1705aa 0x2cf441b881703da 0x29320d6c10f071a))) (q (q (w 0xa7c0d6837d1666 0x9447d810f071a 0x2ac71e40259562 0x6b622888e0821f) (w 0x12b21a4c27f1281 0x288c2184aa99552 0x249a511c4510a9a 0x68c27149278592)) (q (w 0x2c5e08383fc9563 0x1c742174b3d834a 0x2cfe1da84568e3b 0x2d1614f82a301d1) (w 0x2d4639286c103b5 0xd8a5a9c7350a69 0x16143b54b55852e 0x2d5e28e85528b0b)))) (q (q (q (w 0x58a5aec2e30651 0x1f46124b618242 0x2d442174b6b8016 0x2db624f8c2a96a3) (w 0x22225b7c09303b5 0x2de64ba88ad13b6 0x1f963f28a671149 0x19b2533c4e70a95)) (q (w 0x13d43254b7b8ee2 0x2df633888e48c97 0x1eb24e5c4f51395 0x5cc4bd477f8efe) (w 0x2c26584866c92f7 0x20b25b0c3a916c1 0x20ac412882f05ea 0xd3c7234b7f8ff6))) (q (q (w 0x2e36564866c9703 0x171c338853d16ed 0x2e4e2768a4696ef 0x152a5cec10d0601) (w 0x11442a64b9f88b6 0x2ede27784d29753 0x20825dcc33b05d5 0xfb45844bbd8e46)) (q (w 0x774098816c9613 0x289c41c416d83b6 0x2f1e1f684d4944f 0x154a5e4c3850a35) (w 0x9fc3494bd595da 0x1c0a5edc2b3056a 0x1eec079849100c6 0x7439a89e110ea))))))) (q (q (q (q (q (q (w 0x259c41089f103b6 0x15c43c883d302e2 0x7413d8a7c87a7 0x259c0ed836300c2) (w 0x1eb44dc882113e2 0x113c225870c8923 0x121c24283008897 0x1c0e0bb84d2889f)) (q (w 0x1eee33984ff0ae1 0x1e9a43ac177176d 0x2cac4234bb78c2a 0x1cc1b6479f8f3e) (w 0x170a5eec28b04c2 0xdbc0d54b8d971a 0x2f863c584e097bf 0x25025c4cb890d89))) (q (q (w 0xcfc3e94be385c6 0x6e41c64be78f62 0xe5c2de41b98696 0x9fc3c04beb8726) (w 0x1ac0444bed915e 0x17c2044c0e701d2 0x104462b40e78e3a 0x69446183fc8823)) (q (w 0x4ac524471d8016 0x2fc67488ba89187 0xf9a131c09304c5 0xac25845ab8b56) (w 0x1d0e228874297e7 0x1da25fcc0a10865 0x207c47247698126 0x2a4c2724bfd91fe)))) (q (q (q (w 0x32b41c34a9389c6 0x303622889b497ff 0x1fca608c679105d 0x305641a88f903e6) (w 0x20ea60cc55b11f1 0x123260dc82b1802 0x309632a8c1f8942 0x3452613ccbb105d)) (q (w 0x20c02a4c299c2e 0x200443d40838006 0x21ee2988ad09003 0x1da2617c2d30719) (w 0x7343e4891f0c1a 0x26e416c87da8ed3 0x203a3edc6b90662 0x229c47388d90c46))) (q (q (w 0x36cc6f2462394b2 0x310622a8430986b 0x259a621c2d10719 0x29a2626c75b1bd2) (w 0xb2c1c64c519c0e 0x318e668863a98af 0x315e31d834b18ad 0x8ec32a831d1ad1)) (q (w 0x8ee62b863b0696 0x22dc1a58a5718a1 0xe3431d8cc1020a 0x318c31d834b0476) (w 0x175c071423b8bb6 0x38e019863b0696 0x21741c6829f1a65 0xb4c1778eb898a3))))) (q (q (q (q (w 0xd2c31f838d05aa 0x30f2177c63b1982 0x1e345fd4c5794b2 0xd2c07182ef18d3) (w 0xa7c75d40e38c76 0xe3412f8bfa85df 0x38e0718c6284bf 0xe3442e830f05dd)) (q (w 0x31a2177c34b0c7e 0x318e31d823b0696 0x35a45ddc31d1775 0x318c1c6885d053e) (w 0x18ec1a5823b01c6 0x23941bf8c5081c7 0x8ee1a58a570ce2 0x310c1c685d70ba1))) (q (q (w 0xccc019823b0696 0xce071834b1982 0x8ee1c186751a41 0x146c42e833386fe) (w 0x174417780328ba3 0x23444e4403381c6 0x19d410f851b1462 0xbbe071878d0b6a)) (q (w 0xbbc07183330a35 0xbbc0198bfa90bb 0x35a2628c85d0696 0x31442ed838306fe) (w 0x176c5fd4c5185de 0x21741a58c5116fa 0xce071803305de 0x98a071c6711231)))) (q (q (q (w 0x1eec39e426382e2 0x18ec1ba851a85df 0xcc0dc803310bb 0x6e6049882e8067) (w 0xbda023c1a3008d 0x189c30342f7833e 0x2eb61d68bac98a3 0x2ea25cfc679173d)) (q (w 0x28ec1814ba98cf2 0x65e1d481968607 0x2cf2207c679081d 0x86c0414a3b8016) (w 0x2cf65898b828107 0x285a5c1cb1319a5 0xea41a14a17839a 0xae61cc82b88687))) (q (q (w 0x2d825b5c07b16d5 0x19c43004b6187c6 0x28f63398a3c8c03 0x2c62357c6750d5d) (w 0x36cc0a64b199b66 0xcb6589832c829b 0xc4a33bc6770e59 0x19cc56e43138cea)) (q (w 0x2a5e54b851a8e5b 0xd0a507c675141d 0x19e451143438762 0x2b763378bb69447) (w 0xc4a520c6791481 0xd3400343138c7e 0x16a43b54bb786a2 0x2f411e82bc98c7)))))) (q (q (q (q (q (w 0x31b60bb880e847b 0x146a637ca310c75 0x154c637863b0a0e 0x5c44584c6f98de) (w 0x1f4a63bc6751032 0x332411d4c7d8cea 0x146c04b837f00d2 0x31fe01985d118fa)) (q (w 0x321e35280951521 0x206263fcc7f0c75 0x2f2431d4c978cea 0x328633a88b09793) (w 0x3162017c347005d 0xbc2ee81ed0fb6 0x97c5e48c9718fa 0x31fc1a385d11942))) (q (q (w 0x31bc3ce885d1992 0x146c1bf823b0c76 0x8fc198402f8c76 0xd2c31f87551d76) (w 0x173441d423b805e 0x97e338881a847f 0xe3414f8bbb0475 0xbc3c6802f0696)) (q (w 0x1f2448f8842805f 0xcc622887ba8477 0x2ffa1a3c31d0ca9 0xd2e47c88fb1832) (w 0x161a2e6c7770c15 0x257c3f645878c52 0x287441d45d19d0e 0x18ee3ec882d105e)))) (q (q (q (w 0x1f6e3f5812b1121 0x23f419f812b0dd5 0x210e449882f0fda 0x228a42ec33f0c99) (w 0x257e41588d70302 0x229a50ec181178d 0x239c44987ed1186 0x9dc0ed48c3905e)) (q (w 0xbec30842779312 0x14c40ed42fb8912 0x262661385708a63 0x259a5ddc3ed11e5) (w 0x2f2644987ed0256 0x239c46c89431611 0x2eec5fe4bff9092 0x7d43cd4bfd91ca))) (q (q (w 0x1e6e41588d70f8a 0xbaa62cc12b0eb5 0x31be1948327060e 0x25ba1e9c4ef07a5) (w 0x20e43ec87b5067e 0x25be41788351046 0x3452152c2a51731 0x10ba5ccc42f103e)) (q (w 0x262441747678ece 0x31fe27688e49313 0x1f223a1c33f0e85 0x303a656cd971532) (w 0x31fc46b4c0f88e6 0x32de0b5896698ff 0x17cc2f784511d61 0x32fe1be8cb4997b))))) (q (q (q (q (w 0x16020a0c3fb0281 0x22c2f48445076a 0x111c33589650466 0x14602880fa9983) (w 0x13da07dc6290765 0x331e2a4854d089a 0x332641783731d0d 0x20ea666cc311879)) (q (w 0x2a441a98a27145e 0x33241b783711886 0x1b746a24a2786ea 0xb8c0e24a27944e) (w 0x2734380883a838b 0x1cf2664c8331052 0x3c00988290c0a 0x7b440940098012))) (q (q (w 0x244e488330f9a 0x33464048de48c0b 0x2a4435281ed0cb9 0x1444e64cd386fe) (w 0x147410e821f06a2 0xec62f40518a2a 0x334c11189cd0a0e 0x4a4004860500a2)) (q (w 0x2d043de421d8a3a 0xfb421746059006 0x317e6438d689683 0x321e0b98d911009) (w 0x147440988091399 0x35b464388a499a7 0xb540278088990f 0x226313826e809f)))) (q (q (q (w 0x2242137c27f10f9 0x2247604cd59c76 0x221e443857c99af 0x337e19f802f1005) (w 0x1c3267ecae90075 0x102c2de4d01879e 0x94c2bf44038806 0x379c34c425b84b6)) (q (w 0x6c0ed880300b6 0xbc06980d10566 0x1a844e9815513e2 0x24c3ad88210d8a) (w 0x1ff416489b1128e 0x216c3fd881b100e 0x24c43d401b819a 0x20ec22d87ba80b7))) (q (q (w 0x20ba00dc01b00b6 0x32d400d880f00b6 0x34200dc849019a 0x1a8c4d28b9f036e) (w 0xc54760405b88b6 0x2264f980891b66 0x2592068c55b1159 0x22c41e40d384fe)) (q (w 0x6de1ea849a82ab 0x22218ac74d15d9 0x2ebc43e4089854a 0x25342b843d5933a) (w 0x9c613883e48937 0xf960c78daf16bd 0x155a2bfcb7b0be5 0x2f5234ccdb3007e)))))))) (q (q (q (q (q (q (q (w 0xfcc39e46a18e9a 0x14f43cb8c468d47 0x201e40c87fd8cea 0x25d44b28df51b7d) (w 0x19ac2ae485b84fe 0x1a9c10986c71bea 0x36d442d82c3058e 0xec62d46a784fe)) (q (w 0x216e15f80d28d8f 0x20ea43dce551ab5 0x50c3a4497592da 0x1e2c3054baf8292) (w 0x25c5a04bd5822a 0x15446144c4788aa 0x7f400a4c5b888e 0x34160a181490e0e))) (q (q (w 0x18a425785cd0ca9 0xf7459e45cd88fe 0x1cfc510842c87bb 0x182424481149a17) (w 0x83a686c62718a2 0x2cd40a481430342 0x20a687c4851656 0xe040084083814e)) (q (w 0x161c2554d1386fa 0x2f44e045878766 0x348a68ac1e5140a 0x15c268bc203040e) (w 0x2c3a68ec67309da 0x67c38c4d1f86e2 0x34960f381e50292 0x78c0cf85b10e31)))) (q (q (q (w 0x1c62693c76f1a4a 0x349c0f0802d1932 0x3266017876f1a4a 0x24622c5cb7b0b15) (w 0x1c62517c0e3145e 0x2dee0898dd11786 0xdbc017876f0601 0x2c864ed8b209a4b)) (q (w 0x349e33883751231 0x24c017889b1642 0x8cc57d4b218592 0x1aec4d7832919c6) (w 0x20f419f803d122e 0x1aee017889b0256 0x592029cc9100a5 0x9435d87f51a3e))) (q (q (w 0x1f440498b2111c2 0x349441b82d91106 0x2c7235dc0ff020a 0x2bf241ecd1f06e2) (w 0x55420e4afb86e2 0x9b41b987f5128a 0x226c19c8a4d05aa 0x20f457d8371005e)) (q (w 0x41417880ff0d76 0x349441b82d90016 0x1b120aac02f1812 0x245c1ba89190cde) (w 0x2da467142f18d82 0x2dba35dc371161e 0x945b7483d83da 0x220c17886bb0fa2))))) (q (q (q (q (w 0x1b14370892685e3 0x9d448b866f0fa2 0x246444186bb06da 0x554178816b06ea) (w 0x347c64d8ce285e3 0x28244c9819f0e32 0x338a178c2f1106e 0xbc41aa8c7b15ea)) (q (w 0xbc62c889a85e3 0x326441b466f8fea 0x9469382f10cde 0x1aee1b988168cdf) (w 0x226c36286c112f6 0x1fd464c8837005e 0x24624a2c8ef05e2 0x19e433888fb1392))) (q (q (w 0x2bee466890715eb 0x2dac4f788770cc9 0xdbc43487ad0b8e 0x25141ba8919196e) (w 0x226c095815515f6 0x28401288e1005e 0x220c3378c99106e 0x29320aac2f10fea)) (q (w 0x245c1c1837f0f1a 0x37aa178c0e30cea 0x8143438b550e9e 0x7940b5894105c2) (w 0x22c049808d106e 0x34c15882310456 0x241446588630f02 0x1b8413f802f1136)))) (q (q (q (w 0x19b456486c50d2a 0x205c1c28a2e8cdf 0x22bc477826f02ee 0xce41ea832690ef) (w 0x2b9415f83d5871a 0xf524a0c6c50de2 0x25c21eac6c50de2 0x21dc4414945804a)) (q (w 0x9ba43bc2f102aa 0x20dc17888830302 0x2b964778155115e 0x122c488827f0cd5) (w 0x22c05c81e30e32 0x226c4ca82430276 0x11ea245c8e1005e 0xc6c4f0834905c2))) (q (q (w 0x208439a890502ee 0x2bf452f881695fb 0x12f425b89170f1a 0x1fd4017889b097e) (w 0x205a25bc8ef004a 0x1e4448c84ef070a 0x122c01284b70f2a 0x22bc4418ae511de)) (q (w 0x21dc47d82f102aa 0x1e442268ab68917 0x241427789cf0636 0x20844d28ab90e6a) (w 0x13b41c28918896f 0x108c5bd8b670ae2 0x3cc4a044bd804a 0x273c18d84b7084e)))))) (q (q (q (q (q (w 0x205c0bb84ef12d6 0x24144658025097a 0x208439a802f1136 0x5544a288ae896f) (w 0x122c41089f111de 0x20da25ec2f11106 0x23ec24584bd096e 0x220c47782f110ee)) (q (w 0x2ca2178c155115e 0xb543e88a6f00b6 0x205c1bf82bf149a 0xe0c5878385071a) (w 0x9433c802f1136 0x205c0c7899280b7 0x220c02d891909fe 0x16e1788155115e))) (q (q (w 0x24641c18cb11499 0x1e3452f88170f76 0x16c3fa84bf122e 0x942118571128e) (w 0x16e22886791042 0x125420283cf1401 0x290440f8a4708ae 0x76c6e980a108a2)) (q (w 0x27c439189a50262 0x28401288210eb6 0x218c33c805b106e 0xbc44d89051196) (w 0x16e4418155115e 0x1d3448c80850fa1 0x23342a98aed0a0e 0x16c47d88af120e)))) (q (q (q (w 0x16e441815505e2 0x22bc1648afb0cdd 0x220c0aa805b11c2 0x1eb40b5868c8917) (w 0x9fc05a8afb03ca 0x246449a86a6896f 0x5c40bc8817070a 0x259c4e98ac91372)) (q (w 0x4ac57d866d0f5a 0x232c43184b7106e 0x94017889b120a 0x141c5b844b784fe) (w 0x12f633c88fb01c6 0x220c24584b70fa1 0x16c4708155115e 0x16c2eb88e08917))) (q (q (w 0x6440f38836896f 0x2c3c19383810246 0x22c15f838d0672 0x2444119866b12ca) (w 0x1b843788695096e 0x220c25e86c504fe 0x554457802f1136 0x1fd4178805b11c2)) (q (w 0x48c19441918916 0x23441b820503ce 0x19ac04580930122 0x26bc16282c104fe) (w 0x2444119838717da 0x226c44189051196 0x1f440aa88af005e 0x6844fb408d8322))))) (q (q (q (q (w 0x23842eb808c8123 0x23344838af500b6 0x1c3202dc05b11c2 0x1e444a384e9089a) (w 0x20844d28ab9154a 0x259c07984d4811b 0x3ce410873502f6 0xfa42738adf085d)) (q (w 0x13720aac4e509c2 0x1adc1f4873f14ce 0x5540b581db16a2 0x131c099812482ab) (w 0x305a092c05b151a 0x4ce145800b005e 0x67c41b8d2712cd 0x646091802502d6))) (q (q (w 0x6460c8813300b5 0x40c46681d506d9 0x792145c1910e32 0x5cc35d42c18206) (w 0xb1641089f103b2 0xb1441b82bb0581 0x48c0128a3b11de 0x1c64693805b0516)) (q (w 0x64602d85db0322 0x1b4c1b983710839 0x2382145c05b0fa2 0x27c454c82c18bb6) (w 0x20dc091805b1042 0xb414580250292 0x349c0c88003004e 0x1c640818b168323)))) (q (q (q (w 0xb165c383268517 0x21f2178c5d91a35 0x2932071c65b01c6 0x16c16682cb06fe) (w 0x17ca245c0e31232 0x329c52644b79a36 0x2464245837f0706 0x3cc34440e381c6)) (q (w 0xfb45a0809b013e 0x2bc4680866d134e 0x218c160866d134e 0x125402d89051196) (w 0x942b884eb128e 0x1ac461c448b8cf2 0x17642ed8c8311c2 0x12fc48b84c500b6))) (q (q (w 0x122c41b81250fea 0x13b42778919102e 0x251c2b8866d134e 0xaf2092c0250cf2) (w 0x1c64071803704ea 0x16c55881a1115e 0x2b5c55240e382d6 0xf5c12587748917)) (q (w 0x27c0ec848b0d02 0x138c0b580e3106e 0xfa41f7808b172a 0xed4490843112d2) (w 0x1d5c48288cb10c6 0x269c29e876d070e 0x139c41089f10cda 0x19e44a38571092a))))))) (q (q (q (q (q (q (w 0x18fc09288ef004a 0x15dc52540e39222 0x92e2e48969188a 0x5d408882e101f1) (w 0x226c14580570cf6 0x313441b814b0292 0xee43408a010e72 0x24144658863079e)) (q (w 0x23bc32d8495004a 0x644457812311c2 0x5240d0828a81f3 0x138c0b58967106e) (w 0x11cc07c892107d2 0x38c25884ab0246 0x18fc27389470d8a 0x24442ed88e10496))) (q (q (w 0x16c09288ef0bb2 0x269c56480250ae2 0x19e429e876d0cda 0x137423e8acc81c7) (w 0x3e62e2890707d2 0x4ec4578c4d106d 0xed425881230322 0x292c50080f91242)) (q (w 0x218c4888d1b0496 0x14f43b689051196 0x139c3368ac9134e 0x4944778571092a) (w 0x245c25f87f50976 0x17640128679128e 0x16c16080e300b6 0xeb42508a8e81c7)))) (q (q (q (w 0x16c4668651108e 0x165c09288ef09ce 0x38c48c896d0ae2 0x25b417880250cf2) (w 0x9602d80e31232 0x1db402d85d9096d 0x9415f86790a7a 0x17cc1a78b0681c7)) (q (w 0x16c16582cd149a 0xafc33c853d0eda 0x6b2012c0e3004a 0x96012805b0bb6) (w 0x38e2ab85d708d5 0x2dda02dc5d900b5 0x241c61640f98c26 0x28bc01288fb119a))) (q (q (w 0x2c52088c02511f6 0xfac68d4125804a 0x2464092844712da 0x30e202dc11100b6) (w 0xf6c02d83a90b76 0x49401288fb0222 0x2a6404a8590804b 0x4460f88a9880b7)) (q (w 0x1e02092c18103bd 0x19b44a98cfb0bc6 0x64616489ac82eb 0x184c0d6c4851895) (w 0xec2a9424b804a 0x129424f860a8517 0xbc65de8af08583 0xf5e3fc89990049))))) (q (q (q (q (w 0xdcc01d8d6318e9 0x1f9c3f883d70992 0x1fdc2ab855309ce 0x132401d43d786ea) (w 0xd3c1b88d5e896f 0x1e340de84b70eb2 0xf5c3f387f10aae 0x154a1ebc55306ea)) (q (w 0x1f9c3f884bd896e 0xcbc551846a8993 0x5dc50645778832 0x1f5c3f587f90ce2) (w 0x1d346ec8aed139a 0x132401285530aee 0xbc3f087e70fe2 0x13262ab83d70fc6))) (q (q (w 0x178e4d4838319ad 0x19be2ab81bd0aa5 0x13263f387f10992 0x118422e846501c5) (w 0x1fac0e287f881c7 0x1f5c2a98aed139a 0x1f9c3f883a916b6 0xf5c3f1802f0fc2)) (q (w 0x37f222ec4c90fee 0xf6c1f089851bb6 0x1a3634b846a88cb 0x1bc422e82cf08ca) (w 0x1fc401282e30d8a 0x19d41eb87e30fce 0xbc3f084c90fee 0x1fc407184bd01c6)))) (q (q (q (w 0xd143eb40e38fce 0x6bc3f58b630582 0x154c25b89c708c2 0x1f9c3f886c50d2a) (w 0x1fdc33a83d70fc6 0x7143eb43458992 0x271c5b187f90fd6 0x1f9c3f884611392)) (q (w 0xf5c3f1802f0fc2 0xd1401284c90fee 0x2a243fc41c58aa6 0xf7462e84730a0e) (w 0x9417187f1065a 0xd141c38a630fc6 0x19d401787e107ae 0x154c07184c90fee))) (q (q (w 0x2802071c557038a 0x1f720e2c4e909d6 0xd166e881131786 0xb8c16d82e10d4d) (w 0x19b43be86e11592 0x1a1401243d78d8a 0x117616c82e307bb 0x18dc24281931951)) (q (w 0xe041be8d5f1d3e 0x11961a28385005e 0x1e2c1be8e9f1abd 0x2f52232c4650702) (w 0x12140d6860b0f72 0x17f40b58cf8835b 0x18541718a0d1332 0x1a5453181ad004a)))))) (q (q (q (q (q (w 0x3a7c3fb86c5070e 0xe041be87e31abe 0xbc3f0846506e6 0x1fb41c287f90ce6) (w 0x169c54487f6835b 0x37f4272849708e6 0x8a411983b50fe6 0x1c8c53183290862)) (q (w 0x20841c382e30de2 0x305c33987e30d8a 0x2ba422987f9004a 0x1fa409187df070a) (w 0x1d40f18a0500ee 0x63c3ee808b0172 0x1ec41f2805d16be 0x1fb43f881ad0c1a))) (q (q (w 0x1f7203ac02f0fc2 0x36341f9811300ba 0x1d63f680751d0e 0x14d439b86950f55) (w 0xbc3f082e309de 0x1f7c33c8348835b 0x5ac0d687e90bb6 0x940cf87e305c6)) (q (w 0x29c0f2802f0fc2 0x371c3fb41ad8fda 0x15643b9898f0fbe 0x1fe4239841b022a) (w 0xe1c32586df0eae 0xbc3f987e30fc2 0x1f740f2819f02d6 0x175c30e87e888cb)))) (q (q (q (w 0x13bc33c81ad08ca 0x7940b587ed0fd6 0x6b608987dd014e 0x114441087231551) (w 0x22c05a810b0fd2 0x6b40a181e703c6 0x1fb433c87d71d0e 0x1d8401241ad80ea)) (q (w 0xe1450687f908cb 0x1eb41a287d90302 0x1f840d680750fd6 0x125e01787ed0cf2) (w 0x223a25ec0e30fd9 0x238a264c7bd012a 0x224a30ec7d3012a 0x19e43f646378cf2))) (q (q (w 0x1a1633c88e68ce7 0x16629480590a91 0x3282294c6790dd9 0x28a461c46a784fe) (w 0x14544e683e107b6 0x154c45588a10a0e 0xdd413f86a70aae 0x1d641b88a9687c3)) (q (w 0x154c6d981bd096e 0x1a9e28d8b130aae 0x227a358c6710fa9 0x1a9a35bc02f0ce2) (w 0x19c470a46a787c2 0x21221f0c3e10d4e 0xf861f0852906ea 0x2432294c67111a9))))) (q (q (q (q (w 0x19c441d46a78ce2 0xbc33a889c8d77 0x25944968e4e8ceb 0x1aec0f58a328da7) (w 0x4ac07146ed84be 0x155428c804e8e33 0x19c448a404f859e 0x454082858c8a33)) (q (w 0xdc454b838c8b1b 0x31422c6c02f0b1a 0x2dba39ccd7718c6 0x31f4094835f1376) (w 0x13c2ee8ca118ee 0x29440648bb5194e 0x4240868bad03c6 0x45417f8013020a))) (q (q (w 0x16341ba83850706 0xc3c16c83e1005e 0x31f40948262809f 0x5842ee8c971942) (w 0x32416a82690e72 0x43407f81e314a2 0x45417f81050212 0xf840178375070a)) (q (w 0xa7c1c582bf061e 0x1e3428d40ff809e 0x13c14f80ff14f6 0x141c270404f861e) (w 0x1dac3b28d2c81ff 0xbfc086862718a2 0x21241ba8383022a 0x426187802f1462)))) (q (q (q (w 0x2eac191404f809e 0x1bdc4e989af12ca 0x8cc171835f0df2 0xbfe54d802484c7) (w 0x92191c28b0049 0x1d9c2e0458d8c22 0x1ce66d280248bbb 0x203a3b0c679114d)) (q (w 0x17942e047658cf2 0x8141af45e5885e 0xdbc6ab886c8ecf 0x1eae28d88b306e2) (w 0xa4c5928ce90711 0x2eec3d5835b0ece 0x1154469898707de 0xa9c4dc86710592))) (q (q (w 0x8c411586a707c2 0x8cc28c85d716fa 0x1d9e35888490d6e 0x1ac43b386d91839) (w 0x19c45dd476787c2 0x261c2f385dc8f57 0x30d422385030f56 0x2df43b385530aae)) (q (w 0xf8411985190bae 0x212429486b70a36 0x179e2ab88488bbb 0x154c34b80fb0eb1) (w 0xce46838a570caa 0x14a435b851b064e 0x36cc57c40fb9092 0x12bc4c285530d2e))))))))) (q (q (q (q (q (q (q (q (w 0x26bc2f380fb0246 0xf842ee82b50db6 0x3ee42485290a36 0xac22eec6670aa5) (w 0x179e37c89d31622 0x161650d85851aed 0x19e46c446db804a 0xb8c2f3835e8eb3)) (q (w 0x1d641a98585004a 0xf8401786370ec2 0xdfc1c18375009e 0x17ac218458581f6) (w 0x269c6fe82b1076a 0x1c6c37c822913a6 0x286c01282e306be 0x29c472986e31ad2))) (q (q (w 0xf8401785d71aae 0xdfc1c18375009e 0x8cc38d45e781f6 0x29c43718d9d05c6) (w 0xd4c2ee86528bd7 0x1dac50d80250bd6 0xdd4027802f0bce 0x161407d837f0706)) (q (w 0x9449d85ea8bbb 0x13c017876b1436 0x3ec1bf838306ea 0x1a5c5eb45e78bba) (w 0x16a42d38227139a 0x16142ee856f0bce 0x161607d837f0706 0x5dc2d4c5bb0f39)))) (q (q (q (w 0xfb42d445dd9462 0x1e3c2eb85b50bca 0x269c56482b50466 0x17741b186f913a6) (w 0x28c433a8ca1192e 0x3ec1ba83850b0a 0x154c51840fb87c2 0x11cc131858c8b0b)) (q (w 0x175c268876b0f1e 0xfb437d85b50e6a 0x1e740bb854306c6 0x32842c284e70a0e) (w 0x325c33a804f07c2 0xdd428d8a31070a 0x16163c685438a36 0x16a635880930d75))) (q (q (w 0x35a42eb82631b39 0x2a4450d80a1004a 0xdd453886e31a5a 0x13c1f0802f06fe) (w 0x98e2c2854301f6 0xd1e54b834714f5 0x98e2c2854304c6 0x295c3188de517f5)) (q (w 0x1bdc4d78d5d0672 0x286c01282e306ca 0x29c437182271a5a 0x48c1a3837f06ea) (w 0x98c0f281e702d6 0xf84153802f0b0a 0x150c07d808b009e 0x6c42818c3484c7))))) (q (q (q (q (w 0x37641b882d30106 0x2df404b86b10aa6 0xd541c185290cde 0x22c56581e50de6) (w 0x98c111854301f6 0x2846eb8b7c86cb 0xd941c186bb0b52 0x1d62131c0fb04c6)) (q (w 0xd9642483831d3e 0x1b4c56a85df0b7d 0x259401286d91832 0x175c3b588f91436) (w 0x247c3e4809711b2 0x13c1f082a70cf2 0xd94017863701f6 0x150c131884906fe))) (q (q (w 0x3ee33c88f8809f 0x3b02131c67911b1 0xd9650d86270fde 0xd921f0c679117d) (w 0x29ea2a1c0251416 0x1616112821f0446 0x16a656581b103c9 0x2cf22dac6711165)) (q (w 0x14da2efc39d0746 0x19d41c685dd0672 0x179651b81648a6f 0x922f3c34f0eb1) (w 0xd4c2f345eb931e 0x18c652b8e128bcf 0x19ca31bc5db00d1 0x341c346466f976a)))) (q (q (q (w 0xccc3ac85db0aae 0x1a416682d10716 0xcce1bf8383009e 0xd8401282d9157d) (w 0x14d439b8695159e 0x199c2838e8102ee 0x89c1c2865d09ce 0x13c03485db1ad2)) (q (w 0x89e2a9838306fe 0x89e1138333194d 0x154a1c5c3330719 0xbc2ea8abf0f16) (w 0x13c034839d06ea 0xe2e113838b0912 0x184420d87770985 0x17643b58375005e))) (q (q (w 0xe2c1c6804f00d2 0x48c257438b8666 0x89c1c28c970a6e 0x14de1c580250666) (w 0x1e3c567855b05f1 0x1a464b85d90bba 0xb8c1138385009e 0x14dc239838b004a)) (q (w 0x189217cca31044f 0x1c2c6ae87890676 0x98c25983b70246 0x165c2be85db076a) (w 0x196c31886530802 0x1be44a983e10c7e 0x15ac1ca8473135e 0x184c33785ff0926)))))) (q (q (q (q (q (w 0xb8c37b8a630bf6 0x2b3c2ec80fb0ab6 0x42410f8365004a 0x1d642f3804f00d2) (w 0xdfc1c1822705f2 0xfe410a40fb8666 0x143c59a84e3090e 0x1a146088631174a)) (q (w 0x3ec0b5817702e2 0xf843b287590bb2 0x1a411382f90bce 0xdfc1c28383009e) (w 0xb34653867481f7 0xe0c371804f00d2 0x3ee01780fb06fe 0xdfc1c1865f14e1))) (q (q (w 0xdd407d804f00d2 0x3ee1ba80fb1942 0x92084ccf50049 0x3ec28d42278c12) (w 0xbe618e865504c7 0xb34199c2cb068d 0x98c07d804f00d2 0x329c0178b008677)) (q (w 0xd1e131804f00d2 0xd1c05e80b70481 0x13c034838d152e 0x85c57f80fb0a52) (w 0x2a5c1a380bd016e 0x1a429486bb071a 0x90619d80fb009e 0x8dc1418b7314f9)))) (q (q (q (w 0x22c28c8b7d045e 0xb6c17085d90bb6 0x8041b18361057a 0x1ae437789b90452) (w 0x1bb42da89ab02e2 0xa4c1c0837104be 0xce454b8a330e32 0x13c034838d18f6)) (q (w 0x212412081cd04c6 0x90607d86a70d6e 0x90416680fb0665 0x906131804f00d2) (w 0xe3416682f91c95 0x13c034829d152e 0x13e07d85850482 0x23c207dc1a11409))) (q (q (w 0x2f82120c04f08da 0x206212fca1f089e 0x7140b988fd1bb2 0x12ac239884b09aa) (w 0x27c1da83b70cf6 0x233c12082f10c3a 0x234448588671212 0x238c1f680f31226)) (q (w 0x13c410873511e2 0x11442a988fc84c7 0x238c12f803b04c6 0xdbc1b685db0ee6) (w 0x377a12fc057161a 0x1bc41948cdb059a 0xb64586889d0d8a 0x284c09180b706da))))) (q (q (q (q (w 0x97e027825f1072 0x119a131c6dd19b5 0x20e413187f703d6 0x1d6a12fc25f140a) (w 0x206405781eb0c3a 0x13c2ed837319b6 0x227441c87f70256 0x29845da8cda815f)) (q (w 0x2c341b7890b015e 0x298411e8cda815f 0x97c4bc80af1216 0x2be468836d06de) (w 0x14057802f1811 0x23440ea84ae847b 0x4cc11e8749021a 0x11da057c36d015e))) (q (q (w 0x43453c4133817a 0x1154120423d87fa 0x4cc04582bb047a 0x2f43a480c111c6) (w 0x4ce05987d3016e 0x9211ecbb50fed 0x130c01242418d3e 0x20e40f8823c84bf)) (q (w 0x1a84145423d8fa6 0xa2e01282639bae 0x14c2131cb1304c5 0x174216dc04f0142) (w 0x1f72170c1cd0702 0xb4463d42f983fa 0xcee027857e8667 0x13c27985cf0f4d)))) (q (q (q (w 0xd865c888ac868f 0xd961fd85111695 0xe2e74082d31d59 0x197427a8bbf0ef1) (w 0x21b46b4808b06e6 0xe5616a838b05a6 0xe54538827f1611 0x21b42e38d690716)) (q (w 0xe2e02782d305aa 0x2b4c3b884271255 0x68c5388a5d0df2 0x171c1c581e502d6) (w 0x21b46b4808b057e 0x2e221c5c2d305aa 0x13c5f182e3055a 0x79c0b58123072b))) (q (q (w 0x30d21dbc08b03ca 0x195a1f0c6351626 0x331441c44018e42 0x119e2428024889f) (w 0x92236c62b0049 0x182c01244858c0e 0x13ce30780248987 0xc0228cc9790049)) (q (w 0x17d424643018bea 0x146e027854c891b 0x92294c04f0a91 0x11fc01245318c4e) (w 0x120e241802488ff 0x17c2244c4890049 0x13c2f64537809e 0x153602786648a93))))))) (q (q (q (q (q (q (w 0x152a2bfc04f0bdd 0x13c2a3454b809e 0x161602786628a8f 0x17ca2dac6290049) (w 0x13c3ad45cf809e 0x177657480248bab 0x922f3c04f0f21 0x2e8401245ed965e)) (q (w 0x17c602786ea8bdf 0x304a2f9ca430049 0x17d461c46078bea 0x14f6027853c8c13) (w 0x1b12305c04f0c99 0x13c1c3460f809e 0x184602787ac870f 0x19b230ec04f1041))) (q (q (w 0x2cb40124625809e 0x18a659d80248c4f 0x92315c04f12cd 0x17d461d4631990a) (w 0x194e48e80248c9b 0x31721f5c5f507d5 0x17d453b46638bea 0x199e36a80248ccb)) (q (w 0x920c9c1930049 0x1a3c012466d8d52 0x19c602789468cdf 0x92339c5f51631) (w 0x17d460b42f385e6 0x19e62fa86b28ceb 0x92342c5f51609 0x17d426c468d97ee)))) (q (q (q (w 0x1a3e027895489b3 0x265a2d2c04f0b49 0x286c012469f809e 0x1aa655f80248d4f) (w 0x92358c5f517b1 0x287c01246b39a82 0x15c602785708d6f 0x34a2299c04f0a65)) (q (w 0x17d469546b98bea 0x18be31780248d77 0x267220dc41b0049 0x267c01246c5809e) (w 0x2cac01246d3809e 0x16e602785b88dab 0x9236cc04f0ef9 0x13c4e746eb93e6))) (q (q (w 0x1bbe027894a8ddb 0x276a379c04f0f01 0x13c4e246f7809e 0x1bee02789e08df3) (w 0x27aa38dc04f10f9 0x13c69f4721809e 0x1d6e0278a0c8eb3 0xc4a19bc04f066d)) (q (w 0x13c51543138bea 0x1d960278a388ec3 0x923b3c04f12e5 0xcac01243438686) (w 0xcbe2fa832e8657 0x923bcc04f1491 0x17d42c946bf8d7e 0x108621080248b27))))) (q (q (q (q (w 0x19aa01dc03b0049 0x13c3cc466b809e 0x1e063d780248efb 0x923c4c95b0049) (w 0x13c36f42a18542 0x11d623a80248dbf 0x192a0a2c1450049 0xc42325c025009e)) (q (w 0x17d40a64311809e 0x1e2e4918024829b 0x921bdc5f506f5 0x13c55c47338e66) (w 0x1e462fa8dfc8f1f 0x215a3ccc04f16f1 0x3144012479d8bea 0x1eae53280248f4f))) (q (q (w 0x923d6ca290049 0x17d469a47af9352 0x124602784908fa3 0x39a3ebc04f17e1) (w 0x13c52940e7809e 0x1f9e5c080248fbf 0x2c223f7c04f1719 0x13c1e947f5809e)) (q (w 0x187e027861e87a7 0x272a40bc5f51849 0xd2a410c025009e 0x1dfa1a5c04f0bea) (w 0x282c012477f809e 0x211e2fa8c1e906f 0x9226bc04f09ad 0xa9401248499892)))) (q (q (q (w 0x180e0278602854b 0x92425c04f1981 0x13c1a4485799fa 0x2176027885c8693) (w 0x331a421c04f1085 0x13c4c44863809e 0x21de02788c290cf 0x9243ec04f1791)) (q (w 0x13c65e42fb85f6 0x226e68680249107 0x9ba1eac04f07a9 0x13c2d6426f809e) (w 0x126e027849a8b5b 0x162a2c3c5870049 0x13c046458b809e 0x2260448024811b))) (q (q (w 0x922e6c5cd0049 0x13c4a0462d8c5a 0x230e2fa8b9c915f 0x9221ac4350049) (w 0x28b401248cb9a1e 0x5560278154919b 0x5d2079c04f01e5 0xb040124175809e)) (q (w 0xbc602782f08583 0x15da25bc4b70049 0x178c01245778bea 0xf5e02783d68bc7) (w 0x92027c04f00b1 0x26345ed402584c6 0x98e23986de80b3 0xb645a0804710a5)))))) (q (q (q (q (q (w 0x18742f884550e46 0x279c19f8015109e 0x4cc3b781230e0e 0x78c04580b70182) (w 0xbc64e81e51b92 0x155c19784b6808f 0x1a5c6d98b130aa6 0xdcc17741339b92)) (q (w 0x26f44df8d051852 0x28143b781e31b92 0xdd40238133193a 0x4ce2b888fe808f) (w 0x1872023c99b008d 0x26f2177c4f516a6 0xbdc0b582ef06ea 0x67c2ed884f1422))) (q (q (w 0x11e023819b193a 0xff2197ca250c21 0x2f4c4f345f588ce 0x13d42dc8362919f) (w 0x114419d436382ee 0x238617185f08b73 0x23be312855b1b95 0x1fd445248fb91be)) (q (w 0x1a3c45647f59146 0x241e5648624920b 0x35ca484c7710a6d 0x2446307869505be) (w 0xc6e47e831b1031 0x222248bc59919f5 0x30fa48cc8ad1c9e 0x1784443491d8226)))) (q (q (q (w 0x229c52088a29247 0x916122888e925b 0x279a49ac2e30691 0x24ee5e18dd10226) (w 0x7cc0fe88230f7a 0x251626c84ae9283 0x22724a3c4ff1331 0x2584363494b9332)) (q (w 0x1ef4289851f0a42 0x224c0f781f51006 0x147e4118897111a 0x223428f8e0f0439) (w 0x35c4ca451f912e 0x129c721816504da 0x147c09d87930766 0x147e20c8897111a))) (q (q (w 0x273440181f91125 0x148644688970a42 0x208c3de893b1005 0x1b1e0f981fd03f2) (w 0x200c0fb874d0f79 0x148436388930a3a 0xdfc67345218fc2 0x1b1e1c18c37071a)) (q (w 0x7ec3c9c5571125 0x148436387bd0a3e 0x14861c288028a3f 0x383c449451f8a3e) (w 0x223444b880303f2 0x1b1e1c286c70fc2 0x7ec49dc5531125 0x1ef41c2880312ab))))) (q (q (q (q (w 0x200a28fc51f0d8e 0x279c0f1810b17ea 0x7e43f08cef0272 0x7bc41181fb0f7a) (w 0x2652363c8031126 0x208c363c6c7014e 0x1f840fd87bd03de 0x1a5c4adc89303f2)) (q (w 0x154c36349659006 0x1f840fc893a8d8f 0x1ef2363c8030d8e 0x1b1e40186c712aa) (w 0x1b1c41181ef1275 0x256c40146c79006 0x37461b816892ab 0x2db41d940dd85a6))) (q (q (w 0x1a5c44b888d0e9a 0x1a624adc9550d8e 0x16a405689e70286 0x30143718aed0106) (w 0x225c2ab8ca708d2 0x256c4aa86c7111a 0x266425b40ad9646 0x227c44688970aae)) (q (w 0x255436384e70a3e 0x25546eb80ad113a 0x155c223858a815b 0x222c420852b091e) (w 0x2554363851f113e 0x339c18282bf12ca 0x225c18a889d015a 0xf844aa86c7111a)))) (q (q (q (w 0x2b64aa80ad19ce 0x1ef40fb89950fc1 0x2552182c803015a 0x2ce44c943158aae) (w 0x35c4fd834d0276 0x1f8418283151666 0x1b1c05687bd03ee 0x252a056c9551006)) (q (w 0x129c06e838d06aa 0x225c1458557059e 0x139c28f889f111a 0x1f840f687bd0d8e) (w 0x208c401895503d6 0x35e0e380ad815a 0xdf467340dd82d2 0x37606e80df015a))) (q (q (w 0x37606e80d90719 0x5a406e80d701d1 0x2b40b4811b19ce 0x2b41a88be881af) (w 0x2fa405640d781ae 0x58206bc0d70096 0x2ed45e782690272 0x208c0fa893a81bb)) (q (w 0x1ef40568be901ba 0xe0461b40dd81ae 0x37605680dd01d3 0x39e2e383ed01cd) (w 0x11ac1f180e902d1 0x37420c80d7015a 0x2d7c05c813881d3 0xf8c291882302c6)))))))) (q (q (q (q (q (q (q (w 0x147c449847103ea 0x25743de8419015a 0x2b4446889701d2 0x279a074c0dd01ae) (w 0x371412189b713ee 0x155c44981f51046 0x2b406b87bd01d2 0x58e0c589928237)) (q (w 0x155c44981f51046 0x35c3de80ad01d2 0x1d744a2803a860b 0x46c182813903c6) (w 0x155c44981f51046 0x1ef405680dd01d2 0x78c0df80dd81ae 0x2b40b180ad0272))) (q (q (w 0x3740e4855281d3 0x3a441181f51126 0x35e06b87bd015a 0xf1a06ec2d90985) (w 0xea074c55707d6 0x3a42a9850912c6 0x147c0568897111a 0x11844cc803a81d3)) (q (w 0x22742738b630a12 0x225c07485530aae 0x2b428f889f111a 0x46e3c686e281d3) (w 0x2b407489411125 0x154a056c0d70fc2 0x33dc0f240d792c6 0xea074c08b03ce)))) (q (q (q (w 0x2d8c23085090cc6 0x155c44b888d0aa6 0x58e284803a8273 0x193c2b843058aa6) (w 0x111c2a34315914e 0xf860b8875a878f 0x244a20cc08b0ded 0x1bda230c8b101a6)) (q (w 0xc6c47844698126 0x11c663688e68637 0x123e1a683510019 0x129e4df81ef0e79) (w 0x148e4df81f50029 0x162e53881811269 0x187a34cc6dd1521 0x7ac40946c7872a))) (q (q (w 0x7ac668475d8fe2 0x174428a875d01c6 0x1d761c281cd0252 0x2b1c0f38d05137d) (w 0x25060a18aac9277 0x251653881770eb5 0x89410f881306ea 0xe0c017851f070a)) (q (w 0x14541cc86089297 0xe664a58e0f0a0e 0xe6447588bb1c1d 0x198c2ab43998a0e) (w 0x1f343e189cd0a2b 0x14524a5c50703ee 0xe644a58cd30a0e 0x3a1c417439981c6))))) (q (q (q (q (w 0x44c02e873c8a2b 0x5ac362494b87e6 0x256e0f1895585c6 0x7e43b78143100a) (w 0x37e5ba80de92bb 0x1b41bf8e9505aa 0x257439e80a703ca 0xe0c017851f0226)) (q (w 0xe141cc851503f2 0x1744df495d8eba 0x26fa4b1c11307e6 0x44c4b2c94115fe) (w 0x20041ca88ae92cf 0x22f447a802f0a3e 0xb445cb838c9003 0x1e455781231002))) (q (q (w 0x29c0f281e702d6 0xbc4ae811312ce 0x1d741c283990a2a 0x1e61c28399035a) (w 0x1f243f681f7101d 0xe141cc80791b1a 0xd441a68a0280f3 0x70464f43998cb6)) (q (w 0xe341c1837f1b12 0x1e409d81e30732 0x78c0e081648733 0x19720e0ccb50276) (w 0x7020fdc6a503f6 0x7ea0e0c07906fe 0x7041a8834d0706 0x70603c8cb50732)))) (q (q (q (w 0xe0c16b8b3300f1 0x1b7a16bc2a70382 0x197453881770d9e 0xb5c03486dd1d02) (w 0x141c1bf838309ce 0x197216bc0790382 0xb5c5da8e81128a 0xbc28f837f0706)) (q (w 0xdd403c81c10a0e 0x1d6a0e0c1c1043a 0x23ac1ba8a7102e6 0x14470782250446) (w 0x334c017851f0a0e 0x332458980790e9a 0x239a028c1c10e9a 0x362210ec80d03de))) (q (q (w 0xf8445342d786fe 0xf8617186d88733 0x1b5228fc9a70c49 0x41633683dd020a) (w 0x2b42288d0b0a95 0x199c1da888f0f26 0x139c1f487390ca6 0x13842ee8b350766)) (q (w 0x1dac233888d0bda 0xda41ee45ed912e 0x199e233810509c2 0x119c59a82a10bd9) (w 0x1acc34645ed912e 0x17b2336c105034e 0x17b6333866d0c4e 0x1daa06ec61301b9)))))) (q (q (q (q (q (w 0x17b62f686530b1e 0x16e2333c385113d 0x2c8c15f87ff0b2e 0x223c52088928b73) (w 0x1240b0466d815a 0x58637288fc8093 0x1a360ce81a11381 0x23ba367c50713c5)) (q (w 0x37dc67647398b8e 0x1a23aec225106e 0xb8c2ed87938db2 0xbc44b875d0fff) (w 0x37240e048019156 0x23743c984e7148e 0x5ac0b888331002 0xb8c29e875b0e7e))) (q (q (w 0x22ac01788970eba 0x278c1c2881306ea 0x27740cf86d68f27 0xebc1d58cef1412) (w 0x21b2400c8c50762 0x88c10f87930c66 0xdcc4094833844a 0x1e4c436883309fe)) (q (w 0x204e1128223043e 0x18da419caeb0d6d 0x1d743c1855b1b6a 0x22ac43689b11592) (w 0xbc11188130f26 0x37723c1c21f044a 0x19dc4bf85a109ae 0x21642b1890b0d72)))) (q (q (q (w 0x303412c87971182 0x1db43c188dd1496 0xbc409875d0a7a 0x87c3c9886d0b8e) (w 0x9666d982250446 0xd622b1c2bf0ded 0xbc112821f1b66 0x11a616484688cef)) (q (w 0x11a4352870116e1 0x87c11285d71b3a 0x23dc01788970446 0x87c548863704b2) (w 0x1d7235cc2250446 0x18da380c375005e 0x1b3c47587010b16 0x2a4435c890f06ea))) (q (q (w 0x225c111821f044a 0x162e12c88f7005e 0x1c0444b89551335 0xbc2c583751156) (w 0xedc3358d9c8d73 0x1ae403485d704fe 0x8941ba87011156 0xbc44b8223043e)) (q (w 0x2f344b643b78b16 0x36cc485858b8b32 0x96447b83b710da 0x87c11185d71b3a) (w 0x10a437b43b7844a 0x2c442cc8a3f0676 0xe1c3ab82330eaa 0xedc46e8069112e))))) (q (q (q (q (w 0x1b4451f4429805e 0xc9c32c81230d73 0x1d5c21483390cee 0x8cc30783870de2) (w 0x10a60178069112e 0x1aec32ccd5d1af5 0x8942f882d9106e 0x1bc444b8223043e)) (q (w 0x277233bc02f0c1e 0x78c5d986d91566 0xeac11281230642 0xec41d78223043e) (w 0x1aee0178897118a 0x2ddc41b8659121d 0x1aec2f8867705b2 0x225c3f8833f0792))) (q (q (w 0x183c37885390c7e 0x15bc1148595005e 0x6443e646598ada 0x8941ba880110da) (w 0xedc46e8223043e 0x22ac1f0875c8cef 0xaca35dc02f112e 0x2c445fd838d0716)) (q (w 0xdd433b83590cb2 0x1b8429c863f0d76 0xedc03482250c1e 0x87c01784291206) (w 0x1a941b9841c8717 0xc15f82c91156 0x2f9401482b3150e 0x2a440508229048e)))) (q (q (q (w 0x1b8411282230716 0xedc46e80690c1e 0x20ca014c21f005e 0x1b3c2aa886d09ce) (w 0x2fe422383ed11d6 0xa42ca83b508ae 0x269c21489030a72 0x15b429e86250f2e)) (q (w 0xe2c548856f0ae6 0x23741128223043e 0x96447b8069076e 0xa42123c5d90053) (w 0xb4415e841d06e6 0xac17680290446 0xf2c00180370062 0x96447b83af0756))) (q (q (w 0xbb2018c3b7048e 0x96447b83af0756 0x1bc1264037876e 0x4f40af89dd0152) (w 0xb441ac84b1026a 0xeac01880371886 0xbc46283b1075e 0x89410f8db30052)) (q (w 0x48c0c48a948053 0x19ac46740318116 0x274405c802d0116 0xdc2eb8d9c806f) (w 0x8541b68a7104fe 0x75410582170432 0xe7401680b913a2 0x25842224037820e))))))) (q (q (q (q (q (w 0x24c2ea406f8156 0x1c403d81ca8153 0x1be014806e8313 0x1f3a10fcc070c55) (w 0xc02111c7bd1c9e 0x19d4434828f0442 0x21e0438cb48443 0x1ed44ba845b105d)) (q (w 0x352c0928692844b 0x91e43c8768824b 0x1bd2126c5230e1d 0x1c4c2ad85ff0cea) (w 0xb4018820b13ce 0xc60838473073a 0x279c38984690029 0x139c2b842598e1e))) (q (q (w 0x87e0348247043e 0x8cc123c59704b9 0x352c41a833b0ab6 0x183410f882312de) (w 0x25840348259027a 0xc422285db088e 0x18741c389f114c6 0x41c23981230bae)) (q (w 0x12a423e8467005e 0x20e2018c029073a 0xcec2ad8233048e 0x253c6a588350c92) (w 0x87e41187b5105e 0x165c2d28c650fa5 0x11a4111855b122e 0x275c11983870eae)))) (q (q (q (w 0x91e30786f10466 0x1f3c47c81f50151 0x97659885d48153 0x87c0548247015a) (w 0x1a42eb853d0eda 0x48c018806f0bb6 0x12a40178473073a 0x972018c46708fa)) (q (w 0x2a409e82470c1a 0x11cc091806904b2 0x3d4174421f820e 0x17fc5a3805f0612) (w 0x5c2ea862b0b4a 0x222c4f380ad191e 0x2b541c38a631082 0x176c10f40f58c22))) (q (q (w 0xbc01883fb0bae 0x2d1c49a421f88ce 0x91e38989c10ab6 0x1fcc32a833f1b3d) (w 0x17f419c82330c26 0x24641718d5d0652 0x9c09e83e70b2e 0x176c1108069048e)) (q (w 0x1bc43ab8a6315aa 0x183c1c3861101ea 0x11cc091821f12c2 0x136c1f484a9020e) (w 0xe7423e83f50766 0xbc01883fb0bae 0x209207ac02908ce 0x170c17182750cea))))) (q (q (w 0x156c5318ad50bfe 0x208c41a83870c22 0xfa426d85d701ea 0x41c23984670062) (w 0x180441d4031805e 0x1bac30980f59976 0xcfc41c88170caa 0x1a411983270672)) (q (w 0x1c3c09e85db0fb2 0x1bc441781070246 0xbc41188350c1e 0x352c2e7421f8062) (w 0x176c037844700d2 0x247888a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(4,878288799226003489),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,76170591488721166876925969),(18,125359426248818),(20,229),(23,183),(24,8265127749352642822295),(25,1499214),(26,1720455),(27,7785458331649806885007),(28,7637699726526800527495),(29,121510666289266),(30,10551893420373096783894),(31,1026944424125579409),(32,123159329751184),(35,12550791327),(36,6789163011584847675527),(38,7674750842310646415500),(39,106393515609144217955926048),(40,76472860120840854135791649),(41,900821090208653446),(42,53198934853679317580349574),(44,91281500277219272799150118),(45,100955857835763100998164497),(46,14698143891),(52,1425454),(55,64080706301457851414093963),(58,1008926723255050264),(60,1139532211961094177),(65,6494033124102673408139),(66,562993388090417169),(67,4543804506496306407394236171370529),(68,139104932823154),(70,1010189298781438891347935494169),(72,120410416078987),(84,69521499417760624013467670),(86,12214255649),(87,74961887160650264221007992),(88,932325396946477086),(99,927837191354318991),(100,1026919683100868776),(101,932356183070220359),(104,1035930176594927674),(105,11142297323721472737327),(106,1121491976002461849),(107,1026944423991722141),(110,115456573587507),(111,792726452881703052),(112,62871669594184056575180936),(113,15100739608),(115,4612095889979245723662),(116,819742553892372495),(117,309514329630138465305336471574),(118,708186330525489717430808944659),(121,409868250168680467),(122,9298140884737584799774),(123,1121483179171127326),(124,2007165),(125,120408268595339),(127,1139534415481421978),(130,1017933924792713330),(132,9298276030114096889970),(135,7674777866107433869448),(136,10551893411576533925905),(137,10671497351),(138,102266796662930),(139,120407194755214),(140,96217938993297),(141,1121496374854385718),(143,544757393989323757898312097932),(146,5801229708096874849636764373663758),(148,711654513233231905),(153,9298167887642040598560),(156,123707273224246),(159,990912328303599755),(160,8412701699742826209419),(162,10671513714),(163,123156577886304),(166,9298280535915499159667),(170,542281209391555010140188172302),(176,9298276029017134923869),(177,1013431426018943090),(182,8296213649545309759541139105619982),(183,563003285909921824),(186,4243242085940583546918),(193,122407096840672632358789126),(195,1825580289944514897476308764278790),(196,990903528989032587),(200,68724778721297),(201,990912325082046578),(203,136904030462159),(213,564566551271195428713596698780),(214,8264843990136363687960),(215,8412728724089973891266),(219,136128400686889749762659555718424179056646),(220,8264852966542716051471),(221,101167217713302),(222,75264044999739703901675714),(224,9335047882586253582369),(226,117269494288334069109948482),(232,14094557385),(234,873796744135131270),(235,981871590654828571),(236,1288047087694594070),(237,1288047087694594062),(238,1288047087694561294),(239,1288046537603203086),(244,113810125045895),(253,54408008319310177917214753),(255,80273610948643),(258,2028404386284037923462673126735878),(260,774711505421729808),(261,873792345753075846),(262,873796743799586950),(263,124804368777350),(265,14905419600110310195234),(266,873791246241448070),(267,873793445264703622),(268,873797843311214726),(270,8265123215508592926751),(271,569520125702631676787230326814),(272,56523997465537751551131763),(273,886434588078223542410834993168),(274,9298167906337228128286),(275,134155586650226),(284,10847144907794660253702),(285,747783489994383614051980009510),(286,74959894831216162702819361),(287,9297870661063897899023),(288,842266599142613106),(289,113810125037703),(290,100952906816088369026089014),(291,500930872848468694069472563686359731863582),(292,1035927981531660455),(293,11585546190611995836475),(294,67705675727151245697269793),(295,1035927981531652230),(298,1026942225236975816),(299,986401578427768970),(301,1612345298024603689),(303,10067533938),(304,833262149740863630),(305,116004651491354),(306,67706487500997273770532895),(311,3959808026),(312,128102769434758),(315,86446239720617418101612558),(322,163425616307353245215308726278),(325,1026944423118905458),(326,102266259734699),(336,8523422703179605311602),(338,1139547609687761010),(348,76472970792327787375550618),(352,121510330515570),(354,1396212645199396886),(359,8412728724089973784721),(363,1139533862571147360),(365,355810211233259546),(368,1008901434487611423),(373,282270278373146871828672757766),(375,562999986502213658),(376,50033148420166),(377,1121520564580032626),(378,3579078221300412710941),(379,842260551895662620),(380,45944568216195854193926161),(381,124257364500594),(382,837769598330101906),(383,9298276030114432434290),(384,819754100241612915),(385,120960977617035),(386,123708883837042),(389,1819518574713471015),(392,539804123670973299462550839318),(393,9298194907592080949304),(394,67707889516590669115113504),(395,7822122132917426733192),(397,856729468851422472749632340027),(399,8412701700842472407194),(401,123709689544818),(405,139102516559986),(406,8486529218331325087944),(407,347),(408,563003285037121565),(409,136900942962833),(410,12765561280205808951325),(411,2515318406800500533305395351404576),(413,6979977264),(416,13892837511),(417,136904634441842),(418,716158662616424472),(419,68727262109773),(420,32438948847642),(421,8486511143451823439910),(432,108207347195519275251580986),(433,114860719424487787185266717),(434,564566854351322172346376364171),(444,113810125045905),(445,9298276019114752237646),(451,420),(458,34758794277445106273533967),(460,67706708605181391133728797),(464,14794739153262386675778),(477,1468216364308684806),(478,1468229558448218118),(481,11585393047879471718426),(482,15503843478),(483,1585381974309830744),(489,2028481148238286038349670804348957),(490,435785119409180182841259147286),(491,309515235402071394801548541983),(492,1657391190574424112),(494,124259512238194),(496,63225878470703),(498,120407194837127),(501,1135044009322422387),(505,120407194738827),(510,986403780940742794),(511,119860459298954),(512,13208990254245236752422),(513,199018181959757),(515,9187190201017874784286),(518,1666466566462398514),(519,1855536377958367264),(520,923349533773119624),(522,130305953980587),(524,644071375254192175),(525,8338874179505261527154),(526,53199082445646305766228104),(528,124255217016946),(530,8043618173089700036754),(534,1504246261309063238),(535,1504246261309063182),(536,1504246261309030414),(537,1504245711217672206),(538,76472970819347735872290930),(542,76171477058551796005568664),(543,8080606234080112173199),(549,15052993570294656000066),(551,9150296712870456139806),(555,12322785372643577421855),(558,1017933916268847155),(560,747790745615525802459376517167),(562,126035128894307208792596511),(563,14698569842),(564,463901001343295505),(566,136905640812658),(567,7490215850328657715346),(568,8265123215508995792923),(570,107214867447922),(571,9150427321111833264248),(572,1522266157712302098),(573,34458075586179676921987090),(575,14295916658),(576,14295490707),(577,120410819158130),(578,134155586912370),(580,14161174642),(581,136129065463146919049809389030130734678022),(582,981901281160478835),(583,1026922431410020491),(584,16616688732437931568768097267818381330),(587,8264825971883792146456),(588,2973983),(589,8486150848334338424864),(590,1693419988130259000),(595,67705601940171652054917151),(603,68917073748277462696476786),(606,10201333784),(609,134154512908402),(611,96217939026059),(612,7600878292668978028559),(615,1558296054712647754),(616,1558296054712647706),(617,1558296054712582170),(618,1558295504352788506),(619,208915598835757),(620,121510196109427),(633,1099002567986659442),(635,123315045737123898500644930),(636,123314123386407213708361757),(638,74959267587867864047075448),(648,8412710713539151020189),(650,8264852999535111446558),(652,7158178972145177116786),(653,1585320401054597152),(655,335),(656,139100435169308),(657,67705232996282978609143839),(658,10671562767),(659,37783396492987538063376410),(660,1585320401323098144),(663,68727262158939),(664,139104933027954),(665,29319845686869884500394006),(666,1558296054712623130),(667,202317387923504),(670,413),(673,9335173996572241657970),(674,111611101692043),(675,1585320401323098192),(676,202317388120144),(677,1585320401323032608),(678,208915598770268),(679,87421711663243),(686,194621209362531),(687,2089335797133173826439968242941962),(688,104581381537576550012780570),(689,797193762584780814),(690,29922832695026112912244742),(696,53332488618016),(699,75263934301254265863274611),(703,202317388120112),(706,208915598835804),(707,616563963442863287431515881586),(709,123703447724135),(710,124258908258418),(712,1504246261308645390),(713,69521278336081311319507059),(719,13208413748962376736809),(722,63779392733266),(724,8043618173089699971210),(725,8523332621290513440904),(726,8265069139327850340378),(727,123708883779728),(728,1171591),(729,12765561280206010277919),(730,136905641074802),(731,247605539200129040543652315146),(732,136901345157199),(733,16980386011),(742,136903493369970),(744,8264852999535111446559),(745,1414162721943052317),(746,17594266599438),(750,120410080493682),(751,15436726467),(753,139104932888690),(754,995396682987520146),(755,53332488683552),(757,1139547609016713330),(758,120408737988662),(759,9298276030116244635762),(760,30790016974870),(761,123709756645490),(762,986401578427695218),(768,8389558364),(769,9150512885652569948192),(770,55011880825185004251693087),(771,9335169523761758765171),(772,119860996128883),(773,66528238829624),(774,1008893188151312417),(775,432),(776,416),(781,13651153627726985224245),(782,428),(783,17044175241230),(785,623989487689438337708596133935),(786,424),(787,124259646742642),(788,124259109585010),(789,17594266632214),(790,14295416946),(791,1139534962686836850),(792,136904366006386),(793,1024092),(794,16711852213),(795,1695790),(796,873796744672108682),(797,623996741465770982170255687710),(798,1135043461982617780),(801,1855549573910167632),(802,138555110105300),(804,13577348630436500594705),(805,563012631691485213),(806,127008224387187),(807,8265123232005697019962),(809,14698463346),(814,810742502202245148),(815,16711540905),(816,986402128519151755),(817,119860794826867),(818,119860660609139),(819,100066095235126),(821,463901001343385614),(822,1008919578443186230),(823,124259512262770),(824,53332220182560),(825,9298280535914895179891),(826,6899902032168378056819),(828,6899902034917157068915),(829,14351864145614343323654),(830,981897974974726225),(831,14499438098204019736582),(832,297135835857880420980431011864),(833,14647012050793696149510),(834,138554908508275),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,8080511661237051899962),(839,63228831383590),(840,4612046338836392173582),(841,837748699420827695),(842,3547451),(843,1843405),(844,6641616091038832861214),(847,1657381842778980369),(848,1026944424797028497),(849,66194555391158202903085084),(851,1139547610090455154),(852,1098984973653106802),(854,3514649),(855,66527366348848),(856,9297807598024261525520),(857,14697947250),(858,1693488158186725432),(859,134155586986098),(860,1612371138091737126),(863,68917073694233166850736242),(864,3547423),(865,14499591248083033849922),(866,3959832602),(867,34758794277445106609111062),(868,990912328437547147),(872,1228871),(873,6567603902872359231514),(874,14698070130),(875,87421510361227),(876,3959832623),(877,1139547607271882866),(878,11745435801),(879,50583642456090),(880,3547439),(881,819754099772031030),(882,9298276025712023183453),(883,136905574105288),(884,8265127720761850642528),(885,139104932528242),(886,436899197002973213),(887,355801964828901393),(888,3547447),(889,26391433527334),(891,463901001410535438),(892,355810211233259542),(893,436899196801646618),(894,13872496542762679066649),(895,80273610948709),(897,12765561280205473407005),(898,981872140075745370),(899,87421308977176),(900,3318087),(901,14942313105852063088706),(902,15052993570294320398402),(903,711649014735487006),(905,1035908187906162790),(907,921139219441970303187357958226),(908,1013393482733314071),(909,3959767066),(910,986401580642582675),(911,2842959),(912,106394622638973019944091680),(913,3514703),(915,3187027),(918,2158003661430264906565246617357488003359393888857611157510),(919,3383643),(920,1630371791162269775),(921,1139547606802047090),(922,3514715),(924,68727195099178),(926,702641815480746012),(929,36573806509514314957979673),(931,3023201),(932,1116972981198831736),(934,15101141137),(936,37783396502000237560561704),(937,5801323809674264364125649811922976),(939,3449191),(940,113648177664765879021682744),(941,63225878470682),(943,3383659),(944,7140032177226632345236223594078240),(945,30226244894692669781499910),(946,510087517066062468189822115862),(947,7600761203479599087704),(949,1884387),(951,12550660243),(952,3481969),(953,1859759),(954,1657384043413250121),(955,102266997989527),(956,409860003831472150),(957,1837511533753065478),(958,74961665939320318536138784),(959,63779392602162),(960,1017928976990388338),(964,120960977551474),(965,58639802117304089165480050),(966,2039977),(967,12986944727088460570656),(968,1044962120431878259),(970,563003285842886688),(972,91282385720947998554710030),(973,539804122637955667623062143054),(974,1121520016233529459),(975,9298280529867581235350),(977,13024522781072883941456),(978,563016481593032760),(979,1139547610090717298),(980,10551803340134145040406),(981,16376160370),(982,139104932921458),(983,16711590002),(988,14094327955),(989,563003285104230429),(1000,1135041810433212531),(1003,871584747920597216432744775712),(1005,8043600154838469697559),(1006,684627416971264024),(1007,409845160357371918),(1010,86446239720617418101612566),(1011,136904768397426),(1015,6577274922),(1018,8043708259922432442410),(1022,8389599347),(1023,113807171477559),(1027,1116978477884399644),(1035,9187460449436949430387),(1039,1504255607157899278),(1040,126037084298727963754733594),(1043,927828391167139870),(1054,10551749296388726538257),(1055,15100256337),(1057,74961665777194034512265266),(1059,1103501769634365555),(1060,1121520566325100658),(1061,7261850416460390495037289012781098),(1063,927821796849270862),(1065,981864992377716826),(1067,995408780903792754),(1069,11142630614283422457903),(1070,544999332492271641),(1072,708176662587380121594640662619),(1073,8276094665860160089353458796740640),(1074,11678343306),(1075,76170591758938245439946782),(1076,842270998531358858),(1078,1135006073687965820),(1079,708163967980821409511898349582),(1080,113810125013137),(1082,12765583798203610259485),(1083,554663030920027897868583698464),(1084,8486511180284925698087),(1085,9335174031760170967212),(1086,67706561197861986126520346),(1087,8486322008206566809616),(1088,945855989319712920),(1089,13577938658613005131824),(1090,100957333674368742474727496),(1091,7261360160768999016160686343028808),(1101,9335174021861546049650),(1111,247607957310063220878708228110),(1116,539779337260333621221463228444),(1121,950359589014364275),(1125,1022437525694963826),(1126,120406120915058),(1136,517946396499173398),(1143,63229167198250),(1149,8486430078658799058986),(1154,8486340006663701348390),(1155,363),(1156,233653469315120),(1160,63225878454319),(1163,1612355194770481190),(1164,886434588225968631786351575087),(1166,8264857503684092895328),(1167,1008901983707070513),(1168,1504255607157899334),(1169,59485163849067658198740463907750117448),(1170,113810125070475),(1171,1360112928807968785),(1172,10067009607),(1173,202318528774192),(1174,8265069188805604884512),(1175,1117019166458323040),(1176,9150621011629736509529),(1177,3449209),(1178,517946396431999002),(1179,8486484160886587252763),(1180,100615985537169),(1181,67705712620639393384841249),(1182,13356577729728087703594),(1183,53332488683599),(1184,1008893737839968352),(1185,138553498378336),(1187,563016481593106461),(1188,76472970792326687394119834),(1189,986375740038717468),(1190,1035907085978312785),(1191,711647912471961630),(1192,123708884189328),(1193,3481959),(1194,85219869155383),(1195,878300895263424657),(1196,7158178969948368552070),(1197,716154811841994807),(1199,8043708259925788049435),(1200,8412670175645416308881),(1201,1008926723725729888),(1202,1008893736967520352),(1206,8389460048),(1208,86441553765684210439553055),(1210,1134993974495936542),(1211,711647911263723535),(1213,10551947467966604615705),(1214,1135043461982617785),(1215,1711436585998581813),(1216,1657391190573965353),(1217,100952906816085069752877070),(1219,24181431311148993462222862),(1221,10551974489564368805902),(1222,927828394320977935),(1224,10537107514),(1225,10671571097),(1226,10671562894),(1228,68727597850716),(1229,113811198828698),(1232,1302663),(1233,86871955701790),(1234,3514721),(1235,3481935),(1238,68724778729489),(1239,3449143),(1241,8389410858),(1242,8389263408),(1244,3416379),(1246,1134987379708313724),(1247,1008886590141939808),(1248,837749804301860922),(1249,6862904954082770862138),(1251,68917073748282960456048834),(1252,1139536065151492290),(1254,9335079445721964413122),(1257,3481903),(1258,67705712620638843091812430),(1259,1396217593001721878),(1260,986395533261389980),(1263,14765744323),(1266,74960116147105199498666038),(1267,819735405792378934),(1268,932332544376094859),(1270,9335079443522806939842),(1271,3416445),(1272,3514655),(1274,15436726319),(1276,113812004135051),(1278,1072103831903888079218748375054),(1279,56523997397979358288265270),(1280,14315123807345938333762),(1281,1008905283852796000),(1282,96217939001483),(1283,87421510426771),(1287,66527366414392),(1288,842260551895662682),(1290,1597590),(1291,708167596529302768272017711126),(1292,708167595791243854139286085654),(1294,12765556771658379255839),(1296,3383631),(1297,3579064710502268796942),(1298,3416411),(1299,6899870500373311791134),(1306,954862087452139666),(1307,14832279698),(1309,986401580642394259),(1310,563003285641101341),(1311,1612355193964904486),(1312,53332220174368),(1314,7600896314770914394139),(1315,1585320401323024416),(1317,1657384043480358991),(1319,8265123215508995563547),(1322,8486340030308973068315),(1324,1135030266030686301),(1325,123159598211216),(1329,3449203),(1332,68915929865480813361356946),(1333,8486484158686758821927),(1334,12483649674),(1336,837768498281513018),(1337,1135009373095297180),(1338,9335034388280784339082),(1340,986391134678106271),(1343,247607957051772772851671777286),(1344,6862832853051513225232),(1345,13208332681418425950255),(1346,9298275992726473170974),(1347,1360119526213337102),(1348,13651153631026661179442),(1349,96217938968711),(1350,96217938993287),(1352,810742502202261534),(1353,76170591763467142023053466),(1354,85222285762590),(1356,10551893412126692392977),(1358,11437445227251558113302),(1359,8117274542246028517515),(1360,120409812025491),(1363,113810125013127),(1365,1135026963334570077),(1367,8264857502583775559738),(1370,1666466560019808306),(1373,10403102867),(1374,94018915745931),(1376,120410348970131),(1377,9150287705671201398812),(1378,9150566928848098377817),(1380,3481963),(1383,1414193508872806426),(1384,10551803340134145040398),(1386,3416427),(1388,8264979100320718872634),(1389,14698438810),(1390,563016481593196636),(1392,10551947470165694996502),(1393,7416487435123968778406),(1395,13893181590),(1397,1711436585998639196),(1398,8412728729038447247554),(1399,11208409223),(1400,1504252308690165830),(1401,1302675),(1403,115462613680263),(1409,6863022057569626873998),(1413,1035935120370294823),(1416,1507377),(1417,195),(1421,15101214927),(1423,1558295504352436235),(1425,1482928),(1426,12148129936),(1427,515043508832489561450664263814),(1432,6715398548333900587023),(1433,15100879001),(1434,120410617782426),(1435,806231205188165770),(1438,126457931743432),(1439,12323321301549594304543),(1440,1504252308690165774),(1441,563003285842837578),(1442,114360820310152),(1444,199019994038346),(1446,101715027345545),(1447,12765709902292852490266),(1451,16980385949),(1452,123615100291544634567647238),(1454,11437499272096353927190),(1455,120407194837134),(1456,63173790476715710720688274),(1457,8412728729037172129949),(1458,12987052816778052313120),(1460,12349415569),(1463,10551749296938616569873),(1467,1024116),(1471,554663031657915675215743156254),(1473,128108541395150),(1474,15503376519),(1475,1441849),(1477,12987070831177366765585),(1479,936862535503716487),(1480,1612355193965133894),(1481,12987070831177367150624),(1482,120960977551507),(1483,55919534564749182701256838),(1484,100953571006987251344818190),(1485,11584965138294637977631),(1487,1585320401322639377),(1489,1711436585662947419),(1491,986403780672577675),(1492,1585320401054588960),(1495,1116980128896860280),(1496,15503868111),(1497,10671538315),(1498,11812544665),(1499,1026922431410020487),(1500,18942837722587165978532398015749111814),(1501,1135026961186938955),(1504,10670530575),(1505,10671595667),(1506,9298140900131283918875),(1507,1558295504352829466),(1509,11342651537),(1511,990879339733221515),(1512,12765709898993511948317),(1517,11142671169219251716110),(1518,6899915547366716153995),(1519,68916815340717699916611740),(1523,9150269686871960772624),(1524,100066833702966),(1525,24294293571),(1527,1666466560019808338),(1529,10067452039),(1532,12322780866295170981919),(1534,100954604105760862825840654),(1535,9298167939326737645610),(1536,1657393389329195087),(1537,139104597278924),(1539,120960977551387),(1541,1228883),(1542,68725986943024),(1543,12766097227253968789533),(1546,8486511167094544711713),(1548,1035951067315855456),(1549,111230473491387425324015646),(1552,101166345224239),(1553,680007),(1555,9298167939323516395550),(1556,123159127916625),(1557,14094164121),(1559,12349448337),(1560,1843293),(1561,1612371136950886498),(1562,1121520016502046865),(1566,25502392412),(1568,1504245710948802574),(1569,12349464721),(1570,199018182058061),(1571,1504252308622794769),(1575,111838108835827811588194388),(1577,125355601141899),(1578,127007687123079),(1579,14020660526285289914493),(1581,120960104661073),(1583,62266321312731443424788495),(1584,679959),(1587,120960977158219),(1588,136901547114640),(1589,15503450247),(1591,51509897194785923004818461721001803782),(1592,6715326495144419672203),(1593,1582191371073917348503010435743750),(1594,1135030815786959004),(1596,10671570959),(1597,16711549081),(1599,9298140911124588765262),(1600,37782289526180541676888078),(1601,139104932905173),(1603,8043618172539943247899),(1604,16712007833),(1605,113810057510942),(1606,8043618171438351753274),(1607,1035927977571672118),(1608,12349415561),(1609,711654512695975969),(1610,435806883505464542524366454919),(1613,828755250840281223),(1614,11745353863),(1615,6789199049178161004692),(1617,1135028616763613340),(1618,1135030815786868892),(1619,16711549097),(1620,945855987910377618),(1621,208915598835820),(1622,708169407630230618701450911766),(1623,1896078671618916402),(1624,16980582581),(1625,981871585487577118),(1626,1008893188419747873),(1628,1630362445313171503),(1629,9298140884736309698590),(1631,1008905832937685025),(1633,128106997809320),(1636,1013431425616298014),(1637,708177872841365309530366246959),(1638,25503211645),(1639,117112015798416),(1641,1139534415615557660),(1642,8043618185727237677083),(1644,9297870667660967288857),(1646,92369581219870),(1647,702628066148712473),(1648,9298167934925336166493),(1650,927841585306673206),(1652,15101288605),(1653,7600878300365559554063),(1655,87421443252359),(1656,990912328639299788),(1657,9298167905236373741599),(1661,1612351895497400358),(1663,7600761199081552486428),(1665,1008900885806555232),(1666,5866744738157469376545),(1667,136903225057464),(1668,990912328102273181),(1672,208915598630941),(1673,125355601141907),(1674,6862977012776253407290),(1675,199017712181283),(1676,9003056044249485082654),(1678,563003285842821152),(1680,1116991675178483832),(1681,1630356947285434410),(1686,124806650757288),(1693,9150404784419448447030),(1699,8486484144393913065499),(1701,711647909250457630),(1702,120410617364555),(1705,27649876060),(1706,123157852962846),(1707,16711999657),(1710,11437499272096421175318),(1711,810742502202212376),(1714,1026919682631098536),(1716,927840490828922958),(1717,8486430115490425069607),(1720,1950091077466054670),(1721,172627285393455),(1722,1035907085977919535),(1724,1008926177123631179),(1728,837769589873303595),(1730,67707889381477186628796509),(1731,564568365803622983227350941789),(1732,1008905284121591904),(1733,47153494062834282639663137),(1734,702645114417979425),(1742,1035926881885814886),(1752,10671571079),(1758,122408351372412926619615298),(1760,932347937874485393),(1762,87421711753363),(1764,96217939001489),(1768,87421711687819),(1771,15101190289),(1772,1026944423119003793),(1779,117570471175457090184601610),(1782,6288294709540321106910483858055195),(1789,16712106137),(1799,1139536065151385745),(1802,1135009369000632363),(1803,113259362132049),(1810,9298140877039728304144),(1830,6862891410292029530143),(1831,13208386727914703872047),(1833,16980402344),(1836,139104865288312),(1840,94909827262565352731508783),(1842,9298167906338033598497),(1844,7600896314764337471503),(1845,13577938632223115051038),(1851,6862891436128740794384),(1854,309514329630138465305269288977),(1856,981883686357368922),(1859,711654513232846881),(1860,9150512885652569923662),(1863,9150566947541339070491),(1864,9150422813660022513722),(1866,54408008319310178454085665),(1869,9298275991627162722397),(1871,16711491729),(1879,91281943089141334170525734),(1880,138552290418766),(1881,7600761203479598972961),(1882,76170370100764090078830625),(1887,119858043002970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc12cc3850ff5 0x166412383e9099e 0x11cc1ce86a71072 0x14f43b6876b105a) (w 0x20d407a861d0e6a 0xca4119863681eb 0x48c07a824785b2 0x183c378882f0952)) (q (w 0x87c0188823106a 0x89a07ac47f005e 0x184c4118123048e 0x183c378876b01ea) (w 0x1bda07ac02f106a 0x2ec05880691a96 0xce468c40b18116 0x393c19389170b2e))) (q (q (w 0x211c2ed80690466 0x48c10f80b101ea 0x1d5c30786f1020e 0xbc4118835070e) (w 0x1f92058c5d70062 0x111205dca19153e 0x2a7c0c4806b14b6 0xe5432740f58396)) (q (w 0x321c10e81df09a2 0x62605d80ad01ea 0x1b9c36f85990dc9 0x22b445389191806) (w 0x77c0568395114a 0x1d5c0c4816b03b2 0x18741c389f10e6a 0x11cc09185db00d2)))) (q (q (q (w 0x41c42386650162 0x182424f84a3075a 0xbc2eb80310952 0xe1c1718cae8313) (w 0x77e38989c10ab6 0x183c06d86f10589 0x174403482330396 0x4f45c785db182a)) (q (w 0x48c056808703be 0x127c25180b108e6 0xeb41ff802f0bae 0x6240d984a90c12) (w 0x2b12043c031020e 0x1b9c5e286711a3a 0x111c31588771806 0x48c016813d088a))) (q (q (w 0x6ce0ef89e681b7 0x6241ff808701b6 0x211c33280b108e6 0x182424f83ad020e) (w 0xbc2eb80310952 0x18ac0b58674810f 0x18ac0b5822081b7 0x2c408381230bb6)) (q (w 0x17420c4c087005e 0x87e09e81cb86e6 0x62410f8373094d 0x62604381070162) (w 0x33ca0cac19501e9 0xdd40ca8a591aa6 0x1f406d41958a7a 0x152c6018a5880fb))))) (q (q (q (q (w 0x293c03e8445088e 0x22c315853d0e7e 0x18ac0b580f50baa 0x127c0438189032a) (w 0x182442383ad0946 0x12a401781070246 0x31ba03ec0b10062 0x24c04e87c110fe)) (q (w 0x15c2ed80691662 0x18ac2ea86f106b6 0x1341d940878c1e 0x2ac03783f700e2) (w 0xe7406dc96100e3 0x175c04340f58052 0x11fc058812301ea 0xc0a784a900fa))) (q (q (w 0x952043c107005e 0x2ac0378081009a 0x136014839d12c2 0x18744f88a190c6d) (w 0x18ac643804d0103 0x3854493404d88fe 0x28640ad810e8157 0x321c2ed80690176)) (q (w 0x187431589f102d6 0x258404040bb8246 0x2ec014847f073a 0xc40918087009a) (w 0x53c254807d0162 0x136083802f0006 0x1f2c3db83d70fa9 0x229a043c7bf0f82)))) (q (q (q (w 0x24c05582c90d22 0x183c370808703ea 0x32d41c285db00d2 0x11fc058844712c2) (w 0x134056839d00fa 0x21a055c029005e 0x1a40548469070a 0x175c0388cb50bb6)) (q (w 0x11fc05881230156 0x53c1ce84a900fa 0x13405681070006 0x1f1a038c029005e) (w 0x32d2055c7bf0b66 0xa406d40bb86e6 0x36c05d807081b7 0xe74001814f009a))) (q (q (w 0x11fc254802f020e 0x4f4306404d80fa 0x48c04040718a46 0x2c402680710062) (w 0x24c31b4081820e 0xc9a05dc0150baa 0x1f043d883291772 0x17c59880930466)) (q (w 0x183c31585d50de2 0x4f42ed80690152 0x2041ad80bb002e 0xbc083812300e2) (w 0x1f402685d70162 0x2e3c20883fe80e3 0x1340188027005a 0x11fc1ce807112c2)))))) (q (q (q (q (q (w 0x1e2a040c02900fa 0x1de40b589c10bb6 0x48c04088530c56 0x1340588031020e) (w 0x1912040c07d073a 0x330c1138c89070a 0x9a40a781d5094e 0x105c20880e5004e)) (q (w 0x41c22283ff074e 0x2c401884a9005e 0x258402685d70ed6 0x1f423f839d00e2) (w 0x2702013c0290102 0x129c335827f06e6 0x9c045802d0e26 0x175c058810700d2))) (q (q (w 0xbc04080ad009a 0x127c0d740278bb6 0xa41ce85530aae 0x1b9a013c0270063) (w 0x52c013404d8942 0x24ac3a38b8a80e3 0x279c43481de80fb 0x136c2eb86390bb6)) (q (w 0x11cc1ce846707f6 0x9c0a48071020e 0x22437e8e588103 0x2d0c1c389bd1266) (w 0x1c1411384130c26 0x279c10a820f07fe 0xe744a086390e0e 0x1c4018810708e6)))) (q (q (q (w 0x9c040814907d2 0x2ee18d88b08163 0x224440184ef173d 0x151206dc8930f7a) (w 0x182405880f58172 0x2c601380810952 0x2c41d680f507fd 0x1772040c0270102)) (q (w 0x41c23989e703be 0x34a058c5d700e2 0x1f2447c88a70592 0x183c2b886e11126) (w 0x9c0a480b081eb 0x88423340b18102 0x1c42ed81070162 0x21e40ba85be8163))) (q (q (w 0x15c456a8c1911f2 0x19d4223861104ea 0x41c2548467088a 0x1a427184e70062) (w 0x1c404085d70bb6 0x1bc22380f48297 0xc41ce84a9088a 0x1c424f84e70102)) (q (w 0x175c03480b10296 0xdc04084e30bb6 0x24d41ee4037804e 0xe740ea89e70d1a) (w 0x176c034816b020e 0x175c3b581a30342 0x5240388027006e 0x1e8c2a54037804e))))) (q (q (q (q (w 0x1bac29789bc8163 0x1bf41938baf0672 0x184c1c38933135e 0x1c4c11982270e0e) (w 0x7544f3820f137e 0x41c1ce812310a6 0x1a401b80710062 0x52e2eb80270bb6)) (q (w 0x2e42b8854f14b1 0x2c444eb88928313 0x62443c89430a6e 0xe1c29e89af0eda) (w 0x2c44357418980d2 0xce416c86db11fa 0x23e443c83270652 0xe1c4d780691126))) (q (q (w 0x21fc3148960832b 0x2e1c2f8832705b2 0x26bc3b582bf0592 0x9ba10fc029070e) (w 0x1abc32387591a8e 0xdd42308613070a 0x14dc19d85c50cd2 0xe1c4998447043e)) (q (w 0x183c370853d0eda 0x15c4273867100d2 0x139c04489e5088e 0xe740ca85710ce2) (w 0x2e422284470312 0x20425485db0bae 0x9c0188071006e 0x5240a541958246)))) (q (q (q (w 0x26f20a5c027032a 0x6244a087051a3a 0x5242ed80310246 0x300c03885d7004e) (w 0x123424f83ad108e 0xde08380370296 0x78405c82210365 0x175c01b8447088a)) (q (w 0x12a42ed807108e6 0x41c0a581490102 0x2440134037804e 0x341410a8b268103) (w 0x105c09d81491282 0x79403d83ff074e 0x9c083839d0882 0xda03dc0370062))) (q (q (w 0xb44ea80b51a0a 0xc42118027020e 0x12a4222802d8172 0x9a03dc02700f6) (w 0x12a4222402d805a 0x136c0f2402d805a 0x9c03d802d0882 0x18a44b08d8a805b)) (q (w 0xe740ea89bf03be 0x1dac056803108e6 0x68c5af80810bae 0xdc016843b03ca) (w 0xa40838071004e 0x118c026896080f7 0x1ea026c029073a 0xf5203dc0270292))))))) (q (q (q (q (q (q (w 0x23d447c8aaf10b6 0x183c370816b117a 0xc4c24f8c028103 0x11fc05d84bf19be) (w 0xe740d8806f0942 0xbdc30e873508e6 0x117c02681ad03f2 0x4ec0a480811b1a)) (q (w 0x2b401881070246 0x176c03485d700e2 0x10ec0f28439086e 0x1ec0138037005a) (w 0x1341c2810880f7 0x2504682821903be 0x1ec0c5818d0c72 0xb421d81e50292))) (q (q (w 0xdc05685d70ed6 0x41c013803100e2 0x1e02013c39d08e6 0x1f2016c76b06e6) (w 0x2ec4016403788b6 0x8cc347402d804e 0x1c64f38713009b 0x24141578b5d1b01)) (q (w 0x1f60148c5280f7 0x3744654810f0096 0xed401680710872 0xd42ed80690956) (w 0x1ea025c0271762 0x352c41a88230466 0x286402680ac80f7 0x18744f8807b0152)))) (q (q (q (w 0x183c3708387135e 0x1c4025854f06e6 0x1a41da8443005a 0x48c2ed84ab006a) (w 0xd92016c0271762 0x12e014800f03a2 0x2452026c02703a1 0x23b445687cf1cfa)) (q (w 0xb203dc83511f2 0x35c013804b005e 0x227a016c029001e 0x224c448888901d6) (w 0x5a2025c823015a 0x57c64840819922 0x2460178003029e 0x1f2054c48d0075))) (q (q (w 0xe0424740918122 0xc0a7809102d2 0xaca048c029005e 0x1c8c37084311ad6) (w 0xf9c1da861d0c1e 0x2ee01782bf04d6 0x89411182a9124d 0x263432980590f32)) (q (w 0x183c37083870eae 0x8cc0928eae80b3 0x164025807b0dee 0x187430789f10dc2) (w 0x2ec57182730b2e 0xc091802f049e 0x1a44c6807d070a 0x154c614804106e6))))) (q (q (q (q (w 0x12c1e085aa8097 0x1062a9804100fa 0x12e1fc828d00fd 0x2ff4217879b11b1) (w 0x1fc1f4861d0e46 0x1a44c680c7051a 0x1041d9804b1852 0xe1400780c70aa6)) (q (w 0x1b7401483730702 0x4740ad815d005a 0x1f40178003029e 0x2da404881c70392) (w 0x53c048815d00fa 0x202016c02f0006 0xe0403e81bf091e 0xa46ec40418052))) (q (q (w 0x53c020802c8097 0xeca016c02f0006 0xa44e440418052 0x1ee01489cc80b3) (w 0x6ba040c02913d9 0xa400840918052 0x36014800c8023 0x1442003c029000d)) (q (w 0xa418f40bb8052 0x32601480c8818f 0x29a2075c0291291 0xa416741078052) (w 0x47601489c6821f 0x3592092c0291b0d 0xa401f414b8052 0x56e01486be807f)))) (q (q (q (w 0xa820aec0290571 0xa4576415f8052 0x6560148b628313 0x383a0d5c0290355) (w 0xa419641af8052 0x71e0148bde8367 0x2eda0e4c02912c1 0xa40a041d18052)) (q (w 0x78601485868283 0x10d210fc0291a25 0xa42f142218052 0x89601486a08447) (w 0x92123c0290515 0xa40de40258052 0x93e01484b6837b 0x123a06bc02901ad))) (q (q (w 0x5ac13740298052 0x956543808b03ca 0x2e644df805d1af1 0x22c05b80bd0166) (w 0x2de46c861d0e46 0x357435480f91405 0xe3409187771606 0x224c45f81e71646)) (q (w 0x229c1c389af005e 0x45431788fe81f3 0x48c08189ad1aba 0x176c3b981e711b2) (w 0x3624453802f1126 0xb4416589af0f92 0x3e41c382bf059a 0x3e406080b681f3)))))) (q (q (q (q (q (w 0x266c05b40c1808e 0x2de06081e50182 0xe0c1c682cd05ad 0x3e605b83390183) (w 0xb444da85db1851 0x3e447f838d057e 0x340a05bc0b70672 0x3e61c0838d059a)) (q (w 0x21f2081c53d0ed9 0x203c1b888a702e2 0xd4c6c4838105c2 0x976017834f06aa) (w 0x165c1b783990fcd 0xb2c407857f1b12 0xe3407c82bf059a 0x224c4a1810304ba))) (q (q (w 0x3e605b882f005e 0xe0c1a783531b11 0x24c207cc0f90182 0x18543d2849d0bb2) (w 0x24cc1bf88ff0d52 0xd3418c830d070e 0xce407c88fd117e 0xb642e988a68207)) (q (w 0xe040848371101e 0x183c34a882f0ee6 0x3e40818d890706 0xe0c47f87fd016e) (w 0x3e447e81031b12 0x72e0e585d48207 0xdcc46c841d1959 0x2f740e5808b0bb6)))) (q (q (q (w 0x1b0416c82e3114e 0x86c07c860f1086 0x1fb4095826d04ce 0x2dc417810306a2) (w 0x89a0e5c02f1126 0x24cc16c88f90d6a 0xe1c42185d90ee6 0xce408183510396)) (q (w 0x3e447e802f016e 0xf642ec88f8816f 0x250c1c688fd057e 0x2dc060853d0eda) (w 0x6dc0ac40b781f2 0x222060c40902ae 0xdf434c40f989ce 0x355441241038702))) (q (q (w 0x6de4838b4882af 0x72e5d880270789 0x8cc2c189530c49 0x97646383970722) (w 0x6da133c1230da9 0x1f020dbc3970726 0x248404b88bd035e 0xe4431289a70866)) (q (w 0x972134c38f0726 0x234c13488b50bae 0x176c0dbc873036e 0x10b42f08bea84bb) (w 0x1d5c4d38ac90afa 0xe4c1c883870c4a 0x231c12e88b5072e 0x9742ec81b684bb))))) (q (q (q (q (w 0x6dc017888a836f 0x97662d80e6836f 0x33c2134c3c10081 0x5fc0ed426b8a5a) (w 0x43c2a8426d8136 0x15f449485fe84e7 0x5240a189bc8517 0x138c5ca81a8851f)) (q (w 0x2f0c08984fc8353 0x179a150c7d30523 0xa740a542a9897e 0x23fc02587d4855f) (w 0x20ec66c81f303e2 0x13bc33e42b991aa 0xc92167c5e70ce2 0xa142db813104b6))) (q (q (w 0x13343f785bd052e 0x184456a855b0bee 0x5fc1c38757135e 0x13ca12dc1b702f6) (w 0x2c216bc61308e6 0x1dac08240b18b8e 0xbb620a860685d3 0xb64184c613044d)) (q (w 0x9b46f381c4861b 0x19c42f389f1089a 0xbc2189c1b70c3a 0x6dc29f81c5079e) (w 0xc6e62180688633 0x42e503810b1855 0x16d4087809108d5 0x37ec2ab86971a0e)))) (q (q (q (w 0x4d4257410f86aa 0xc960db8a7e863f 0x2196c1b70d05 0x6dc3434001836e) (w 0xe2e0db868886cb 0x1c2a1c7c1b70741 0x6dc5004391836e 0xe560db870c8727)) (q (w 0x19ea1cbc1b70d85 0x6dc33f43a1836e 0xeb60db8b588757 0x157a142c1b70509) (w 0x6dc6de43af836e 0xece0db84f68763 0x8121dbc1b71bcd 0x6dc27c4205836e))) (q (q (w 0x61e0db8186878b 0x60a175c1b705d5 0x6dc19b4183836e 0xf2e0db872c866f) (w 0x5b21ecc1b70921 0x6dc340416d836e 0xfd60db844a87cf 0x31ca1e9c1b707a5)) (q (w 0x6dc43143f7836e 0xf560db83d487ff 0x22ba046c1b70119 0x6dc1eb4411836e) (w 0x7160db81c487af 0x30220ac1b70915 0x176403440c1836e 0x105e03b81e4836f)))))))) (q (q (q (q (q (q (q (w 0x37630580dd0be1 0x1742214c02f17d1 0x7346434433839a 0xb6005802c886b) (w 0x452219c4330a29 0xbc33a4437805e 0xf4e0f783d28873 0x10f221dc1cd0ec9)) (q (w 0xd6c188443d805e 0xb9e17383488623 0x6221a4c4471369 0x2e7c3de444195ce) (w 0x21c3da444b9126 0x6c0688360810f 0x5040a68e61010e 0x11141da83bf02ba))) (q (q (w 0x176c03480f5088e 0x1a540138661093e 0x112c1c387570c1e 0x13942eb861d134a) (w 0xbc1fd84e309ce 0x3d64938a848037 0x57660c855b0935 0x3d607a86b10fa5)) (q (w 0x1a407a879f0ce5 0x1984271849f0bb6 0x175c30786e1004e 0x16941ba83fb09ca) (w 0x6c33a827502ba 0x138c27384730016 0xfec272802f0bae 0x6e1fd84e508ce)))) (q (q (q (w 0x7d46a5894f1cd5 0x20bc23488f881eb 0x14f4043876d01ea 0x2b465a851306e6) (w 0x138c2ed80690036 0x9c330802f0bae 0x9c22083fb09ca 0x3c1fd84e509c6)) (q (w 0x1392043c3f30037 0xa6c07240f587f6 0x2a4c20f807f051a 0x1b2405d8081018e) (w 0x3c2ed801b07f6 0x3c0c484e280ff 0xa42f240bb87f6 0x212c09940298016))) (q (q (w 0x1b84319889f122a 0x9d41c387570c1e 0x31e273800b0cea 0x20406380290865) (w 0x138c0a085d70512 0x9c05d807f0cea 0xfec005808701ea 0x176c0078069005e)) (q (w 0xea41df806e8053 0x6c1fd800f0052 0x155a00dc3fb0bba 0x110c2584029823a) (w 0xfec27280270036 0x1fec3dd883a8037 0x24d43df406f905e 0x27c40ed8b6f1662))))) (q (q (q (q (w 0xba203fc0690c3a 0x21e017801b034e 0x183c34a816b0785 0x1a4017801b034e) (w 0x1dec34740bb8bb6 0x2464119838b0b36 0x31e49a88ad108a 0x76c00e80bb025e)) (q (w 0xe1c31589f10eae 0x15c21180870c3a 0x69c2ed806902d6 0x41205dc02f0036) (w 0x208c41280e5926a 0xb9419440f58ed6 0x22b404e8233018e 0x183c37886c70c3e))) (q (q (w 0x31a08ec3870eae 0x1d5c08e812f0262 0x2ec0568087070e 0xbc02b842301ea) (w 0x69c0b585db00d2 0x6e2eb801b0342 0x41202bc46709c1 0x147c5fe408785f6)) (q (w 0x31e14b82848177 0x3d61f68d230b7a 0x15fa08ec0290aa5 0x14f4379876d0af2) (w 0x3b400c81868267 0x302076c05f02b2 0x14a428d801902fe 0x26940ac81d91316)))) (q (q (q (w 0x4ac0f986ad13e2 0x30617c80148033 0x506471833f0fd1 0x5a20acc3810411) (w 0x48c50a415d86ae 0x7d62ec886482d3 0x16320aac45102a9 0x82c107839d06ce)) (q (w 0xa260ba88ee8413 0xdd44de87390e25 0x29b410481f504ea 0x277c28989d883eb) (w 0x2d941db81c48413 0x24344f889a504da 0xfda146c4ed10d6 0x5cc5cf84d300c6))) (q (q (w 0x2134405886f09de 0x10bc2028570852f 0xa6e30e87230892 0x841e783a10389) (w 0x5ec265842d085e 0x12d42f342e984da 0x12d41c942f98726 0x27c413683b70626)) (q (w 0x4ac37c43138c3a 0xd86171852686af 0x20e21dfce4d1049 0x268a1e1c7f703e6) (w 0xcfc74381f30f4a 0x130a1fbc02f015a 0x184c65d84671102 0x113c415885d127e)))))) (q (q (q (q (q (w 0xe140f980ad0786 0x3a1c1e1844f07ee 0x1d9a1fbc02f03e6 0xfee29d8ac314b2) (w 0x3744089893f109d 0x107e5e185471c2e 0x44c4de84ed10a5 0x10b65e18e251ba2)) (q (w 0x10b420f84bf0541 0xfdc0fc81fd07f6 0x83a150c53d0e7e 0xdcc272810500ee) (w 0xbc0c78b5f07ca 0x1a8a1fdc05d08ce 0x1741fd8d8d0226 0xa861fb81f90542))) (q (q (w 0x794034816b07a9 0x109405386a90246 0x2044404873d086e 0xb541ba8145100a) (w 0xdfc42e8e950c26 0x206408983831296 0x2b40fc8d8d1586 0xe141fb82a1005e)) (q (w 0x12fc42e42a18542 0x21721eac7d30d62 0xa444de84bf0c2a 0xe141ea81131ba2) (w 0x7f401780ad1786 0x256a1eac2a107ee 0x20146ae841f8246 0x183c40d86f106ea)))) (q (q (q (w 0x2b0c40c833f0f4a 0x7e41fb82a107aa 0x2a72150c02f015a 0x175c30788150de2) (w 0xcfc09185db00d2 0x10cc6c6881910e2 0xbc05681f90a76 0x238406e43d58542)) (q (w 0x48c01384bf067e 0x44c43882911382 0x3764928bc31b82 0xa4600a8d05154d) (w 0x7f45e1892501ba 0x20d21fbc02f015a 0x7cc22785d7141e 0xf541fb83c3067e))) (q (q (w 0xa8601780ad0542 0xf0e30680f71d0d 0xf5615081f3080d 0x171c38981331365) (w 0x3443685d704fe 0xb4403482d3057e 0x4cc23684c28267 0x70c53941338bd6)) (q (w 0x4cc1c680550546 0x10dc74f875b0bd6 0x794013814302d6 0xd6c05a811310e2) (w 0x2f0c49282908267 0x270c40241c39b1a 0x44c09981e505ee 0x2b41ea81c3016a))))) (q (q (q (q (w 0xa840fc81fd005e 0xdc41b78e948387 0x29c2148ce9f100a 0xa441be838106e6) (w 0xa461508e9f03f2 0x1a415f84510d21 0x8ac14c820487ab 0x153419382b10462)) (q (w 0x1b84378818506ba 0x183c2f884110f2e 0x214c21681858a7a 0xe3419c88e107f6) (w 0x1a41c289bd07aa 0x7946e481230116 0x2f0c6e886ff03c6 0x1d6c2c643d58226))) (q (q (w 0xbc05686df08e6 0xfdc1c2842c87ef 0xf540b5818f10a6 0x37440648d691a5a) (w 0x2b41be8bc30702 0x44c0e181fd005e 0xfde15082911d3e 0x2d340a983c71689)) (q (w 0x1cf40348143030a 0x296419c808b0166 0xe3402a80831036 0x197415182d30706) (w 0x2b429e85b90e7e 0x3a7c089853b005e 0x70c75982a10522 0x7e44a5880d1022)))) (q (q (q (w 0x153c682418587ee 0x1e340ac41c383ce 0xa840c28d8d03f3 0x7cc15083c303fa) (w 0xf8405641858a76 0x125c3f141fd805e 0x1834743818506e6 0x6b46c642918a76)) (q (w 0x3ad44cc41ad8a76 0xa863fb83850ff2 0x16c4060878d00f9 0x2f0c29d80750542) (w 0x6140d683450386 0x2fc06042a18522 0x47c25542a3924a 0xed40358073179e))) (q (q (w 0x1c8c2d884310182 0x1fa401d84530c3a 0x70c04582a10546 0x6b45e183450f62) (w 0x14ec0c280750522 0x1d65e1891c80d7 0x24944a08aa7137d 0x21445340c19786)) (q (w 0x1a41c288ff023f 0x62c4df893b017a 0x1d43e48bc3031a 0x2f603580c111b2) (w 0x23fc03a811f0f91 0x25042638069070a 0x30446c80bd03c6 0x26fa05ec37300d6))))))) (q (q (q (q (q (q (w 0xd6c3b78aaf0dae 0x1d6c36940c18226 0x11c4473880f09ea 0xdfc47f4185914e) (w 0xb541698d89030a 0x61406f8054830b 0x29c0f2806d022a 0x44c01780ad0016)) (q (w 0x7dc3e480c112c6 0x1ac25e80bd101e 0x7dc3e4811312ca 0x1ac25e80bd101e) (w 0x6c454a8aba80ab 0x392036c1cd0b52 0x2b402e868d041e 0x1d6c18240a782d6))) (q (q (w 0x29c03689c31bae 0x15401780ad02d6 0x2d4191406d8226 0x12c1c08956814f) (w 0xce439e837d071a 0xb8c3ad85f102ee 0x27040918705014e 0x1e72053c1430226)) (q (w 0xcfc1c6874901b2 0x41417185f10672 0x50c10789c1014e 0x1b40f181e50246) (w 0x1ac25e802f015a 0x18e2036c11300aa 0x68c53c81e315b6 0xdd41b98c74814f)))) (q (q (q (w 0x78c0538639074a 0x44c3b781f506da 0x2f6177884e816b 0x214c1ba89bd1bae) (w 0x5ac3b781f5014e 0x1b408980b505ee 0x354c459406d80aa 0x139c01d875b0a7a)) (q (w 0x375c0b5819f0aa6 0x3c1f986d7035e 0x15401780ad00da 0x1efc0fb880480db) (w 0xb040488556814f 0x29c3ad85530076 0x2b40b5818b0342 0x1b403584bd005e))) (q (q (w 0x1540058437001e 0x15442b85528017 0x2c0f280770172 0xce46348be680ef) (w 0x29c03b82e30be2 0xbc05681b503ee 0x1b4153806b097a 0x2d600581e30246)) (q (w 0x206205cc1f917cd 0x17c419c833f18d2 0x2b415380a705c6 0x8cc6ba40d9805e) (w 0x198c0ca40df97b6 0x154c2ab80e58a12 0x12f405a807701b2 0x48c007806d00d6))))) (q (q (q (q (w 0x2e005805503c6 0x1f3c21e808b0ac5 0x4740e581970b52 0x155c04880590aa6) (w 0x16a420c8814801f 0x7dc164811d0396 0x12f401780ad001e 0x2c036805500d6)) (q (w 0x704042881a801f 0x202c2ab8553049e 0x1b405380550f66 0x1de007806b097a) (w 0x29e3ea89990fa5 0x139c12781c10aee 0x1dc0fb85530aae 0x1ac25e806d00aa))) (q (q (w 0x7dc404400f801e 0x1ac25e800f0f86 0x26645d7400f80da 0xf6c2bb84ad051e) (w 0x6540b185090152 0x155c5ab84e70a2e 0x2f0c58980d70aa6 0x1b402a800b001e)) (q (w 0x1f540fb881a8017 0x266427a8806801f 0x30c431940778c7e 0xdcc1ba800f0153) (w 0x12f4036800b00aa 0x7dc3e9400b80d6 0x3940b1406d9032 0x35c2a980b58aae)))) (q (q (q (w 0x15dc4cc806c81b3 0x3641278079001e 0x155c03584bd1626 0x176c02a855309ce) (w 0x2e5a007c00b00d2 0x12c0d78a73053a 0x44c62182d10166 0x1a40238b13001e)) (q (w 0x2e01780550016 0x375c3a685d90365 0x1ec2a9400f8aa6 0x20a40f887c280ab) (w 0x17c416c82fe80db 0x1efc1c6877311c2 0xdcc1c282cd194e 0x7c409580b902b2))) (q (q (w 0x1ac25e802f015a 0x1e6005800f0252 0xc143d2815311c1 0x329c1c6823d0672) (w 0x268c66e8825059a 0x1b406b807906e6 0xbc056800f0252 0x2dc005806b097a)) (q (w 0xf5c47f407980d6 0x1a41b98385114e 0x2b441788f510aa 0x1e4005806b005e) (w 0x2e6589804a80f3 0x1d340d9407980f2 0x1d3466440e58aa6 0x18cc15c41438aa6)))))) (q (q (q (q (q (w 0x50c0f5880900f6 0x1ac25e800b0866 0x1d342a984e700f2 0x1e600580790866) (w 0x12f403680d70169 0x1e4306812900d6 0xeac388406b8016 0x1834035855280db)) (q (w 0x58a005c00b00f2 0x362035c1950cc6 0x201c40d40799626 0x29e0f680a6816b) (w 0x332423581bd016a 0x139c2ab86971946 0x1e42a980510012 0x20e44cc883a8253))) (q (q (w 0xa42bb80b5014e 0x2427385570252 0xa603c855300a2 0x154c12780311635) (w 0x2401480318aae 0xdc40e3400980f2 0x39a430f4029844a 0xa421a81b70d8e)) (q (w 0x89401281431666 0xfc0918dd70366 0x963a685570aa6 0x2b400580091626) (w 0x2600480b9005e 0x21b2014cbcb0015 0xe1401fc37d0702 0x13b40a340518052)))) (q (q (q (w 0xa400480511d7e 0xd543d28d2080a3 0x4142a0838d0672 0xe0401f8d2d1b12) (w 0xbc028838506fa 0x14601480090016 0x73c3788b871ab9 0x348457585270f42)) (q (w 0x29c408282e318f6 0xe0466e803f1a5a 0x2b4005838506fa 0x29e0288029005e) (w 0x348413183610b19 0x6041c68d2d06aa 0xc245d140b994e2 0x1cbc34a8797159e))) (q (q (w 0x60469685b30e6e 0x2e401f412994e2 0x337410f8ebf022a 0x29c1c2837d0702) (w 0x2c01780ad00a2 0x412028c3730052 0x29c401780ad07c2 0x11cc2c640a79a5a)) (q (w 0x13b40fe81290173 0x34b46c480a71d02 0x87c08a803f14e2 0xdcc1c2837d19ba) (w 0x14416882d300d2 0x2401780ad0052 0x2a440f78d88807f 0x13fc31940518cba))))) (q (q (q (q (w 0x1ae40918326814f 0x29c3fd41298466 0xd4402883831cca 0xfc004882f0016) (w 0x45409a86d4814f 0x161423386130986 0x14f43258797105a 0x51e0538c2e822b)) (q (w 0x29c0a38b691521 0xfc0148050814f 0xe6440740298012 0x7bc63d80b4828f) (w 0xb4c053803f0016 0xdc40a380290706 0x2401780ad0052 0x3992014c0a7007e))) (q (q (w 0xbc056838307ae 0x29c45388f510aa 0x2401f80b700d2 0x1465e58050814f) (w 0xfc004800b014e 0x139c1258a58814f 0x183c3198b770d2a 0xefc00483831cca)) (q (w 0xfc00580a700a2 0x142014c0290012 0xfc005802906e2 0x119410e40298012) (w 0x2d4261861108ce 0x14673281ef077e 0x20e427f89470229 0x29e41787fb104a)))) (q (q (q (w 0x2084261846711cd 0x229c0b886110eb6 0x2b40538051101e 0x24732800b005e) (w 0xdfc18e830f0caa 0xfc0058029069a 0x32fc014c02906de 0x124003403f8012)) (q (w 0x932024c13d03a2 0x32d40058135005a 0x3372016c0090052 0x32d41c0835104ca) (w 0x1c006824c80a3 0x12c40158270814f 0x4f4016402b82ce 0x3894055402d8016))) (q (q (w 0x12c41ef80528157 0xa4005802d02ce 0xb4005816717e6 0xa401f800b00a2) (w 0x35c430740098012 0x12242594029914e 0x26541218443002a 0x1dcc082402d8276)) (q (w 0x2dc1c281fa807f 0xe1409040518dba 0x1bda029c0050092 0x1dac21087130592) (w 0x14c06285d7005a 0xe0c1bf805100d2 0x2b43168a150062 0x1cc045813b005e))))))))) (q (q (q (q (q (q (q (q (w 0x2c0048993132a 0xdd43ad89c0805b 0x2ed41a88c9e80a3 0x14207ec0fd0022) (w 0x5ac4ca80730486 0x326c00340519326 0x3f402880c503a2 0x264c4ca80730276)) (q (w 0xdfc01780ad0706 0xb6016800b0012 0x6c46c585bb0dd1 0xe0c54680fd070a) (w 0x1cc09d802d008e 0x241bf8993132a 0xf7453a402d8016 0x83c4e082fd0eb6))) (q (q (w 0x44c1ba838301fa 0xbc056837f005a 0x5ac4ca80730276 0xb600580091326) (w 0x14610780b90dbd 0x26fc1ee8e8109da 0x83c4de820d042a 0x264c0b5807301fa)) (q (w 0x265450a82470226 0x51410b40ad8276 0x264c03980ad0173 0x4ec4ca8113142a) (w 0x83c1068108815b 0xe041b881b0822b 0x264c03988cd000a 0x28d40244121932a)))) (q (q (q (w 0x18b44c980050242 0x6fc0b240498276 0x25f413184f28243 0x7ec276812106aa) (w 0x8544df83dd1d02 0x3f410789bd041a 0x264c0b5899500e6 0x285405680310c5a)) (q (w 0x2401680490276 0x1cc02480b90016 0x4ec50a8993132a 0x6ea024c00b0012) (w 0x2c1a680090276 0xe22024c0490173 0x86c10a876f1b8a 0x4d64c9899500e6))) (q (q (w 0x13d44cc80d508ed 0x1cf41c480471422 0x4d409089bd1326 0x3f44ca8073142a) (w 0x264c09d838d053e 0x24085800a81fb 0x154c29789be8243 0x1cc4298c2b09b2)) (q (w 0x63c53941358c2a 0x1d2410b81350346 0xd5450a8121137a 0x2654039813b01fa) (w 0xb400580091326 0x26542d880b90092 0x154a004c00b0012 0x1a2005c0d700d6))))) (q (q (q (q (w 0x134573402d857a 0x13634583948093 0x142005c00b0aad 0x63c429816b086e) (w 0x1460898dd11786 0x1c1c09d813301b9 0x452035c93913ce 0x10b402840b98432)) (q (w 0x5ac0c7875b070a 0x24e44f380cd07aa 0x2f0c4e0806b109e 0x1c6a028cdd10226) (w 0x4b4093838b04fa 0x1d6c056406b811a 0x1ac1a2837d070a 0x24e44f380090822))) (q (q (w 0x2f0c6e881ff0dfe 0x213c42980690226 0x5ac0c7808b0166 0x1440f181e710e2) (w 0x44c5e18dd11382 0x18ac63086de80a3 0x2b609e8af680d7 0xeb206ec33300d1)) (q (w 0xed420040fd813e 0x9c19384ab0672 0xea40af41218246 0x18aa096c1e1024f) (w 0x84347413382f6 0x19c3f74135803e 0xa1c034406580ca 0x1eb42d38080827b)))) (q (q (q (w 0x120c42440898112 0x54e2158b48828f 0x56611c83650d99 0xeac04d817d0c3d) (w 0xca419e82390d96 0x183c37882e31aba 0x59e52088de82c7 0xad20bdc4590ce1)) (q (w 0x29a0c2c2030402 0xcdc44e40a78022 0x200a0cac899112a 0xfd20cbc88f0662) (w 0xf4c44841a18716 0x225442088891006 0x15c421384d2835b 0x6b60d688928363))) (q (q (w 0x22c44448b650625 0x18744d2878f1152 0x13b4146889e8367 0x76c31581b102c2) (w 0x229a0b0c61d13e2 0x12c4c641b18366 0x6d66118af08097 0x6ee22484fb0a95)) (q (w 0x1874360872300b5 0x292a02dc4530c1e 0xffa0dec5670ad2 0x6ec5b28395096a) (w 0x83410783dc837f 0x119c28981930606 0x70609881dc8327 0x3f62ea80fd0c55)))))) (q (q (q (q (q (w 0x3f4098812f0715 0x774025843a8387 0x12e30e89f1039a 0x71e281850502bd) (w 0x76a0e7c5ad11cd 0x6040b041d18136 0x16fa0b0c61d0e6a 0x15220f5c27b0532)) (q (w 0x32aa0f6c4030b92 0xba452341f18c2a 0x2f1c44741f588a2 0xc0c10641f79122) (w 0x13b403541f98b1a 0x7f658f83b683f7 0x7fe2e484090a91 0x86e74082f11ad1))) (q (q (w 0x87639d829b0a01 0x70210fc4511145 0x9b41d041c1813e 0x27c418c83b901e6) (w 0x19c4178857107da 0x22b4451821f0c3a 0x77211cc8a9108a 0x28843a586c10b22)) (q (w 0x3e4459423d8e7e 0x229410f8d1d0ae2 0x92e27384de81f3 0x49a044c2090111) (w 0x2e0c3284127874e 0x1b9c2398bee849b 0x125410e4263967a 0x81c4d9886a843b)))) (q (q (q (w 0x2c4c02a42078406 0x127c29540558c9a 0x12bc2a986970016 0x1f92132cb130246) (w 0x27c458982650016 0x2e19180550c3a 0x12c42a983c10311 0x56202acb130246)) (q (w 0x5e40acc2530402 0x18ac6ae83290136 0x2c4c02a804b0baa 0xe1c4d782e30aea) (w 0x2c30e89f10382 0x18ac6748a448313 0x2c0c481cd00aa 0x228402581b68313))) (q (q (w 0x12e0c4800b00aa 0x15656882250991 0x222430e880313e2 0xbc0258139111a) (w 0x71c2a9404b8016 0x202a005c00b0096 0x17cc096404b86c6 0x3a7c75f412d88ce)) (q (w 0x62657087e50f8e 0x14c444d82a510f5 0x87c0584253805e 0x94c45988a509da) (w 0x2c600588a70076 0x27c418880cd0311 0xd5461742718c3a 0x1f6c740805b0156))))) (q (q (q (q (w 0x12bc2398a1d11ce 0x1cd401787af1aae 0x16ca055c1230c3a 0x235c46c88e509da) (w 0x48c25780ab08e6 0x2c430e873504e2 0x2ae005803b04a6 0x235c058c6f9036d)) (q (w 0x2c445142538ef2 0x2dc034425384a6 0x742143c75304fb 0x23cc0df81c3075a) (w 0x584478885111d2 0x18744f8853d0e7e 0x2841c2827683a3 0xa1c0e885d900d2))) (q (q (w 0x27c409881cd005e 0xe1447241d18c3a 0x257c1e981fb1016 0x235c46d88d9109a) (w 0x2ac00581cd03a2 0x6c445141d184a6 0x94c0e88845114a 0x2ae055800b005e)) (q (w 0x223c66a82db036d 0x6da055c02f0156 0x74630e89f112e2 0x17642588b3f00d1) (w 0x1c8c0e888e70cfa 0x1d6a0e8c1230c3a 0x73413881d112be 0x1f8a0e8c0ab0016)))) (q (q (q (w 0xe2c3df808d0666 0x1be40998a9900d2 0x27c413688451152 0x40440b408d8c3a) (w 0x1f8c1aa84af02ca 0x70404681230256 0x74445388a51146 0x2ac30e89f10016)) (q (w 0x214400f8162811b 0xca4747895f02f2 0x17543158779142e 0x26bc30e89f1039a) (w 0x1d6a080c2e3070e 0x12d451141658302 0xeb438a8395077a 0x1a405082db0536))) (q (q (w 0x239c46b8b650bb2 0x594478885111d2 0x2c2ba81010262 0x234055853d0e7e) (w 0xe840e282f88157 0x70413681b10266 0x22944518b650f1e 0x22a442288b1114e)) (q (w 0x1cfc4f8808d0156 0x2c017853d0c3a 0x6b41c28160811b 0x222444788911126) (w 0x1c7c12240ab805e 0x11cc1da889103ee 0x40601784af0962 0x200a099c02f19c9))))))) (q (q (q (q (q (q (w 0x4cc29984ef0852 0x2ac6ab81010246 0x234449889119aa 0x2a22046c00b005e) (w 0x203a055c2e31816 0x1a40508ad1070a 0x48c05588ff0bb2 0x5e40b140ab914e)) (q (w 0x704055862b007a 0x18741c389f114c6 0x15d447e88a710aa 0x1b640db40ab8016) (w 0x87c1e5410185c6 0x5865b288451152 0xf045fc808118cd 0x58445984b1076a))) (q (q (w 0x1a473482db02d6 0x187439f87230bb2 0x4c409781cd0a7a 0x4044588123142a) (w 0x9a2055c08d0156 0x58625784b108fa 0x228a055c0ab0161 0x232055c0ab0202)) (q (w 0x58e09180ab0daa 0x14340af41658162 0x29142338057166a 0x5940e6862b02d6) (w 0x2ae04680ab02c6 0xd5432a840d095d 0x229c3f682e302bf 0x1a410f8b3e82c7)))) (q (q (q (w 0x1f8c3df83330962 0x4ac0b1805b0202 0x1874391800b0246 0x58e055838714c6) (w 0x35740bc81590651 0x58c058415985c6 0x4ac0af87e88163 0x57e45182e30246)) (q (w 0x7c0ac82ad06bd 0x1754315832900be 0x2c445182e302be 0x183c4d78a630d2a) (w 0x2c60558575070e 0x175405882670119 0x57e2ec80690142 0x9fc0ec84991279))) (q (q (w 0x7842ac8b3502d6 0x119c0828089024e 0x1a40178475039a 0x57c13388a30bb2) (w 0x22604680ab0162 0x17640348ce508ad 0x1c8c44784b1076a 0x224c091802f0c3a)) (q (w 0x2ae044802f0016 0x1ea40df86671005 0x1cfc4f880ab01fa 0x224c44e853d0c3a) (w 0x222444a888f0016 0x2c601780891082 0x1b042738c0703b5 0x115c11e87250a96))))) (q (q (q (q (w 0xfe42ec806919d6 0x12bc1da848713ce 0x7345c281610962 0x4cc017888f111a) (w 0xef400b814e81fb 0xf9c243871102a2 0xf3c20284ab072e 0x125422b842f076a)) (q (w 0x1af42a5851b134e 0x1a4675803d047a 0x15d40e680fd0bb2 0x18fc44a888f011a) (w 0x2c44980b10266 0x175c0558089005e 0x9c0ea858c8017 0x28944dc804a802f))) (q (q (w 0x32fc053404b93de 0xe3416682d10596 0x165c1da87908113 0xacc34f8c410452) (w 0x29c2046c6930f7e 0x30f445940a79796 0x2e004800a8157 0x323c6c089b3113d)) (q (w 0xf7c22240b187c2 0x143c04581c901c2 0x6a4568850b0102 0xfa43de83851006) (w 0x9fc64785c3124e 0x183c370861d13e2 0x2c4104861115aa 0x6c0e6802f0016)))) (q (q (q (w 0x8cc1c288148103 0xb8c49a8ded02e2 0xe1c4d7827f0102 0x2c058860f0dc2) (w 0x2b442904081805e 0x3860e6802f19d6 0x59c52380a10439 0x21e41198d6b0386)) (q (w 0x37b40b8817d0402 0x20407082e3126a 0x27c429e873f04fe 0x1b841c389af0c3a) (w 0x2c058865b0c1e 0x9ba040c4c5005e 0x37b2058c02f19aa 0xb8c49a8b9b14d6))) (q (q (w 0x1a5400480810162 0xe1c30789af0dc2 0x20613f800b005e 0x38616382c30409) (w 0x3f63b5802f0209 0x20603480810016 0x2c604080b100d1 0x23a46f6809d01c1)) (q (w 0x5f406982330cd6 0x26bc13f89370302 0x9bc30786e1070e 0x204034800b0162) (w 0x30f4239824a8103 0x2d241ae83e90bfe 0x5ac44c8c8f0e72 0x298c29e8797020a)))))) (q (q (q (q (q (w 0x1dac3088ad5070e 0x2c6017889f0016 0x16643f08c7b1139 0x30040dd841505a2) (w 0x176c447866d0992 0x20405b87390506 0xbc42088951132 0x2c29e876d0e7e)) (q (w 0x18ac0ed8105003a 0x18744f8889f0162 0x2c6005802f0ed6 0x38601781710a41) (w 0xb7c1ec859d1865 0x226464786c501e2 0xbc42088950016 0x18ac09183870eae))) (q (q (w 0x1dac05880e1020a 0x227a058c02f0016 0x335404080b703f6 0xe1401780b11122) (w 0x2c601780b1035a 0xd54199802b0cad 0x171c0f889130057 0x1e5c00589150fe6)) (q (w 0x124c23c40e18a7a 0x156c078c5ff0bf6 0x4ac1d6872b01c2 0xe1c53181230262) (w 0x81c17181790302 0x172c13d88ee81c3 0x5642ad85fb0616 0x3574194801f06ca)))) (q (q (q (w 0xa9c10380e10baa 0x5f41c38a63135e 0xbc08282e302f2 0x2c05880810ed6) (w 0x1e5c1d98c3c803f 0x3a3a070c8e90a7a 0x23c0108189147e 0xeb409882370baa)) (q (w 0x21442e3877501c2 0x60400f8937178a 0x14f43b68081016e 0xe1c3ab861d13e2) (w 0x41200fc00b0162 0x2452010c02f0eb6 0x292047c8ed03f6 0x1a741d98a47173e))) (q (q (w 0x1702052c32d0716 0x23a4052806300c2 0x1cfc2e381fb0eea 0x184456a853d0eda) (w 0x18e30e89f103b6 0xe4a015c1230055 0x12ec25a847b03fa 0x1bec015891b066e)) (q (w 0x18c479890d0ff2 0x2dc15382070eb6 0x4c4097861d0e6a 0x84047862b0256) (w 0x20405b876b003e 0x295200fc00b0162 0xae00581cd070a 0x15c4523840b1245))))) (q (q (q (q (w 0xf341f484e70b7a 0x124c07584e509c2 0x17fc2fd84730ad6 0x14f439f82e30ab6) (w 0x2b541c38a630eae 0x82401781050c22 0x1dac015816b039a 0xe1421a402b8016)) (q (w 0x1b746ce402b8056 0xf4c40a837d0702 0x240442f88ed0fe6 0xe2c1e288b880c7) (w 0x2d942cc84b503fe 0x23c45208a470136 0x1cfc42888e911ae 0x35a2070c53d0eda))) (q (q (w 0xa5c3f483810dba 0xa9c0e680e1143a 0x1cd44f8853d0e7e 0x226c20d84730c3a) (w 0x1d6c1bf85db04be 0x4c4095802100c6 0x18ac0ed8123025e 0x27c400f865b0056)) (q (w 0x1dac01780b10c3a 0x7e04080b70016 0xd4c1a782e11abd 0x860e6808906aa) (w 0x1b9a00fc009003d 0x18d42578c830fa2 0x12ec0bd402b8752 0x206273844a80c7)))) (q (q (q (w 0xf12044c02f0bd9 0x291c0c38431079e 0x228c11c821f125a 0x14f439f88a71152) (w 0xe2c0e9861d0e46 0x194444812f0262 0xeea058c84501a2 0x22b44828cfb07a2)) (q (w 0x84414287ee81c3 0x17fc078825b099a 0x108c07083210bf6 0xeac39487110162) (w 0x22a4098812f0002 0x1d5c44488ad108a 0x344032838714c6 0x16f417280c68003))) (q (q (w 0x11cc1f485ff0fde 0x229427384e109c6 0x22244518239148e 0x298c29e873f114e) (w 0x3443088ad5070e 0x22b401785d5026a 0x42ed800b003e 0x2c01780d100ca)) (q (w 0x60b582a7003e 0x211445180f90365 0x31e2ed80b1914a 0x7d427380571149) (w 0x22a44518a41148e 0x27c429e873f108a 0x176c0b5861d0e46 0x600f88a70002)))))))) (q (q (q (q (q (w 0xccc1c98b651161 0x1efc24a8c45076e 0x24b43778a470136 0x229c42288a91146) (w 0x184456a853d0e7e 0x1f8c30e89f103b6 0x2224000862b0256 0x7c00580d1005e)) (q (w 0x41406340e18bb6 0x229c000862b01c2 0x7c005802f0ed6 0x4bc03683ba8003) (w 0xb74192406d8262 0x1754194809d05ca 0x1f8a063c387135e 0xa24063812b1912))) (q (q (w 0x245c2cb859d1162 0xe1c3ab88a91232 0x22b401788890466 0x1b42c040c78016) (w 0x171c68e87750bd2 0x10d40bf86f71322 0x1db4453884503a6 0x8cc1c387570a7a)) (q (w 0x222408288a5115a 0x31c005876b005e 0xe0c053406d803e 0x1b40fd88b306fe) (w 0x41445280b10846 0x1dac453812b0fc6 0x2c45684690f7e 0x1a4063802f1112)))) (q (q (q (w 0xbaa036c01f0002 0x27404c80a7860e 0x18ac2ea8329064e 0x1a411980c700da) (w 0x26bc44488ad0002 0x7c005802f070e 0x29c19340018012 0x17c119809d0652)) (q (w 0x76c033881e8017 0x484015401f8136 0x76400581dc8057 0x2005c6c10de2) (w 0x28540184067823a 0xc5a036c1230002 0x11ac1f183db1542 0x1e42ab8697199e))) (q (q (w 0x48c0008719044a 0x15602a88028137 0x147403d801116c1 0xc8c00040a786fe) (w 0x31e06b80008163 0x39da070cce90001 0x17545228095044a 0x19c00081cd0c56)) (q (w 0x154444409581c2 0x27c407080950136 0x19c01780010c3a 0x375c00040558012) (w 0x1b42ed807e80cf 0x19c21a802f0c56 0x19e00480c700aa 0x1c62036c0790001))))) (q (q (q (q (w 0x40e6862b004a 0x1e602a806d086a 0x187439a8c310a69 0xbc03c8891111e) (w 0x1b421a80670002 0xe0c053407980aa 0x1a5c36e8ccf0a56 0x1c6403f85530aae)) (q (w 0xbc31581230162 0x1b421a80670002 0x223a03fc07900aa 0x1e403f88910c0a) (w 0x1b40338055005e 0x235c02588e480ab 0x15600480548097 0x22ec404850909bd))) (q (q (w 0xe740b5818102e2 0x5a431540678736 0x15400488a100ce 0xe1431d40018002) (w 0x1a6a02ac10301ee 0x19e00e80a30756 0x44128a8103c9 0x17c077806680db)) (q (w 0x17c22e832880bf 0x1a413f82330cd6 0x108c066806d0bb6 0xde40008835103a) (w 0xb12033c76b02d6 0x34c33582bf00be 0x154034827f0466 0x1b8441a806703ae)))) (q (q (w 0x334036860f0de2 0xde4000881d0846 0x120c270405582d6 0x1562eb805480bf) (w 0x3f2033c5c71075 0x209449a806d8bae 0x176c03480550002 0x1fe089868c80f3)) (q (w 0x1dac03f89350835 0x9c2ed8069005e 0x175c1bc819d10e2 0x209203cc05500f2) (w 0x1fe31b800104de 0xdf41bf8ad90155 0xe3416a82d314e2 0x12b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(3,98967590600839),(4,33),(5,8782565639842110285384908540207126),(6,98967590600843),(7,15100928145),(8,98967590600851),(10,657604719695413264),(11,68311946634054414225162354),(12,71281879755114352782148243267682295833),(13,14698537099),(15,100955857912324294663462923),(16,9187487451233369972760),(18,68009235401678003683598391),(19,14161666199),(20,8264979067332349779982),(21,59489240974915777988269291424719495206),(22,792727004046802990),(23,183),(24,15101083762),(25,1499214),(26,1720455),(27,4612122917622243393553),(28,7637699726526800527495),(29,121510666289266),(30,10551893420373096783894),(31,986390585190768754),(32,116561924391106),(35,12550791327),(36,1695945),(37,126039814835736220011184187),(38,247613398103517349159771635746),(39,106393515609144217955926048),(40,837756952402600033),(41,9335007363385626140807),(42,67707483688214998513090587),(43,120960977158258),(44,139103322104002),(45,436892596711972881),(46,14698143891),(47,990912328840200306),(49,66526963638304),(50,6576889867),(51,138549069193246),(52,1425454),(53,414381195644887066),(54,120410416300146),(55,76170591488721168286089246),(56,569507429583138232027809628207),(58,1008893738242678880),(59,702630269467648091),(60,67707926504670905745465376),(61,1139534415615557826),(62,11275575435),(63,113811937017882),(64,106393737262827972124393504),(65,6494033124102673408139),(66,562993388090417169),(67,1017933924523991154),(68,14697775158),(70,500951145502305123277099262134279519723534),(71,623991301077699336354522193946),(72,1013426478418354370),(74,114856217842505488968409146),(82,3925101312742167661462290285161588563957071878),(84,1843325),(86,115462613704839),(87,74961887160650264221007992),(90,1135043456009134108),(91,15033819232),(92,76171477094560799264915570),(93,9298167939326737874958),(94,510075427069897522642803728410),(96,1008909131539685472),(100,98968060395688),(101,932356183070220359),(104,1035930176594927674),(105,11142297323721472737327),(106,1121491976002461849),(107,123708951249053),(108,15101083805),(109,871577495546406289803884019744),(110,136899466502190),(111,747785303825834871222769672206),(113,15100739608),(114,126458938376337),(115,4612095889979245723662),(116,819742553892372495),(118,214036185039945389884543622185169514101459907418177551),(121,409868250168680467),(122,7342474940275581871033313390575622),(123,1121483179171127326),(125,120408268595339),(126,126458535559282),(127,1139534415481421978),(128,127001311010871),(130,1017933924792713330),(131,7158147446950403104914),(132,9298276030114096889970),(133,10671562899),(135,1121520015293751410),(136,10551893411576533925905),(137,10671497351),(138,623996740358795194363834056818),(139,120407194755214),(140,96217938993297),(141,1121496374854385718),(142,123709756661954),(143,67706708650217389018177553),(146,67707889489577873350295645),(147,127008291496050),(148,108210298381827194577412143),(150,9187519003931035844722),(154,63228830932999),(156,123707273224246),(158,102815948431406),(159,990912328303599755),(160,9150512885651294593079),(161,123705662513182),(162,10671513714),(163,1121520566727778418),(165,98967590625448),(166,9298280535915499159667),(169,13356005713200508624911),(170,66196436693304502038814734),(171,123155905986590),(173,8301976199303892484210),(174,1121489226216669320),(176,1040451924137623702),(182,1012721392360838498943123038222),(183,563003285909921824),(186,4243242085940583546918),(193,14942272559708702466054),(194,166029410197518),(195,222846737750257574251306500102),(200,68724778721297),(201,9335038896278592340082),(202,5030607089134385638524969074212896),(203,62266395027626500630691872),(208,247613398288016305196909019142),(213,65893357062023359596052636),(215,139103321997457),(218,1504252308891500623),(219,1892398),(220,8264852966542716051471),(222,202316918300751),(224,10551893424771143294983),(227,1040455223813562482),(229,1892559),(231,8265123242996786757658),(234,873796744135131270),(237,1288047087694594062),(238,1288047087694561294),(239,569508638508957846656984432695),(240,75264155612640805295505522),(244,113810125045895),(245,1630356945137705005),(246,1657523681457094733),(252,559615396757690455727971287154),(258,247605841542286926641138581510),(261,873792345753075846),(262,873796743799586950),(263,124804368777350),(265,14905419600110310195234),(266,873791246241448070),(267,873793445264703622),(268,873797843311214726),(269,65894058038298160558374982),(271,927843784329928762),(272,9335065926126049706098),(273,16980582514),(274,123709756555409),(275,134155586650226),(285,747783489994383614051980009510),(286,13023761647441990115342),(287,9297870661063897899023),(288,842266599142613106),(289,113810125037703),(291,123708078432370),(292,1035927981531660455),(294,1121530463070601422),(295,8302030243599738224754),(298,1360174502600106022),(299,986401578427768970),(300,139098824359964),(302,544755882278502767572965261326),(304,833262149740863630),(305,111834825828843083432616034),(306,138553566380055),(307,14697775127),(309,623989487726358860651275321500),(310,10551947481160811274251),(311,3959808026),(313,1013430876666085521),(318,15033172014),(322,17531121683048928624328710),(325,916183833466578105988018880562),(340,544988887400054809),(343,12080996520),(359,8043708210992822616093),(363,1017911380173275219),(365,355810211233259546),(371,517946395894956051),(372,30512035821975053840924863109280808301809214152731),(373,34456525915544701768908806),(374,626472621396740794924316057715),(377,1121520564580032626),(378,3579078221300412710941),(379,842260551895662620),(381,124257364500594),(384,819754100241612915),(385,120960977617035),(390,124252666609715),(394,67707889516590669115113504),(396,117269494288334069110087759),(397,12349218862),(399,14094114963),(401,123709689544818),(405,139102516559986),(407,347),(408,563003285037121565),(410,12765561280205808951325),(413,6979977264),(416,13892837511),(417,136904634441842),(419,68727262109773),(420,14026776624),(421,8486511143451823439910),(427,2914833287466285522969),(433,114860719424487787185266717),(444,113810125045905),(445,9298276019114752237646),(451,420),(455,1805998431794724936),(456,1824012830304206920),(457,1747451636638908488),(458,1837523629186318408),(464,1751918947952836614),(471,255045873156951779398740230154),(472,14942425704640249831496),(475,14351814606019314769930),(482,15052993577442286829597),(494,124259512238194),(496,63225878470703),(498,120407194837127),(501,1135044009322422387),(505,120407194738827),(506,1837523629186359375),(509,120407194837106),(510,986403780940742794),(519,1855536377958367264),(523,111611101790347),(525,8338874179505261527154),(526,53199082445646305766228104),(527,716135566630379543),(528,124255217016946),(530,8043618173089700036754),(532,11275575350),(534,76170370132296434296004624),(535,1504246261309063182),(539,12483715218),(540,842266599142604915),(543,8080606234080112173199),(549,106393737087166692446355488),(551,9150296712870456139806),(563,14698569842),(567,7490215850328657715346),(568,8265123215508995792923),(571,9150427321111833264248),(576,14295490707),(578,134155586912370),(606,10201333784),(611,96217939026059),(612,7600878292668978028559),(616,1558296054712647706),(618,1558295504352788506),(619,208915598835757),(620,121510196109427),(652,7158178972145177116786),(656,139100435169308),(658,10671562767),(663,68727262158939),(666,1558296054712623130),(667,202317387923504),(670,413),(673,9335173996572241657970),(676,202317388120144),(677,1585320401323032608),(678,208915598770268),(686,194621209362531),(688,104581381537576550012780570),(690,29922832695026112912244742),(696,53332488618016),(699,75263934301254265863274611),(706,208915598835804),(709,123703447724135),(710,124258908258418),(713,69521278336081311319507059),(719,13208413748962376736809),(722,63779392733266),(727,123708883779728),(728,1171591),(733,16980386011),(742,136903493369970),(746,17594266599438),(750,120410080493682),(751,15436726467),(758,120408737988662),(759,9298276030116244635762),(760,30790016974870),(762,986401578427695218),(768,8389558364),(769,9150512885652569948192),(772,119860996128883),(775,432),(776,416),(781,13651153627726985224245),(782,428),(785,623989487689438337708596133935),(786,424),(787,124259646742642),(789,17594266632214),(792,136904366006386),(793,1024092),(794,16711852213),(795,1695790),(798,1135043461982617780),(801,1855549573910167632),(804,13577348630436500594705),(809,14698463346),(814,810742502202245148),(815,16711540905),(817,119860794826867),(818,119860660609139),(821,463901001343385614),(822,1008919578443186230),(823,124259512262770),(825,9298280535914895179891),(826,6899902032168378056819),(828,6899902034917157068915),(834,138554908508275),(837,15089887040847405711394),(838,8080511661237051899962),(839,63228831383590),(841,837748699420827695),(842,3547451),(851,1139547610090455154),(857,14697947250),(859,134155586986098),(864,3547423),(872,1228871),(874,14698070130),(876,3959832623),(878,11745435801),(879,50583642456090),(880,3547439),(881,819754099772031030),(886,436899197002973213),(888,3547447),(889,26391433527334),(891,463901001410535438),(892,355810211233259542),(897,12765561280205473407005),(899,87421308977176),(900,3318087),(903,711649014735487006),(905,1035908187906162790),(907,921139219441970303187357958226),(908,1013393482733314071),(910,986401580642582675),(912,106394622638973019944091680),(913,3514703),(915,3187027),(919,3383643),(920,1630371791162269775),(921,1139547606802047090),(922,3514715),(924,68727195099178),(929,36573806509514314957979673),(932,1116972981198831736),(936,37783396502000237560561704),(939,3449191),(943,3383659),(944,7140032177226632345236223594078240),(945,30226244894692669781499910),(949,1884387),(952,3481969),(953,1859759),(954,1657384043413250121),(958,74961665939320318536138784),(959,63779392602162),(964,120960977551474),(965,58639802117304089165480050),(966,2039977),(970,563003285842886688),(972,91282385720947998554710030),(979,1139547610090717298),(981,16376160370),(988,14094327955),(989,563003285104230429),(1003,871584747920597216432744775712),(1005,8043600154838469697559),(1006,684627416971264024),(1007,409845160357371918),(1015,6577274922),(1018,8043708259922432442410),(1022,8389599347),(1023,113807171477559),(1039,1504255607157899278),(1043,927828391167139870),(1054,10551749296388726538257),(1055,15100256337),(1063,927821796849270862),(1065,981864992377716826),(1070,544999332492271641),(1072,708176662587380121594640662619),(1075,76170591758938245439946782),(1076,842270998531358858),(1078,1135006073687965820),(1080,113810125013137),(1082,12765583798203610259485),(1084,8486511180284925698087),(1087,8486322008206566809616),(1089,13577938658613005131824),(1090,100957333674368742474727496),(1091,7261360160768999016160686343028808),(1121,950359589014364275),(1125,1022437525694963826),(1143,63229167198250),(1149,8486430078658799058986),(1156,233653469315120),(1160,63225878454319),(1163,1612355194770481190),(1164,886434588225968631786351575087),(1167,1008901983707070513),(1171,1360112928807968785),(1173,202318528774192),(1174,8265069188805604884512),(1175,1117019166458323040),(1176,9150621011629736509529),(1182,13356577729728087703594),(1190,1035907085978312785),(1191,711647912471961630),(1192,123708884189328),(1193,3481959),(1194,85219869155383),(1196,7158178969948368552070),(1201,1008926723725729888),(1206,8389460048),(1210,1134993974495936542),(1211,711647911263723535),(1213,10551947467966604615705),(1215,1711436585998581813),(1216,1657391190573965353),(1217,100952906816085069752877070),(1219,24181431311148993462222862),(1222,927828394320977935),(1225,10671571097),(1226,10671562894),(1228,68727597850716),(1232,1302663),(1234,3514721),(1235,3481935),(1238,68724778729489),(1239,3449143),(1246,1134987379708313724),(1247,1008886590141939808),(1248,837749804301860922),(1249,6862904954082770862138),(1257,3481903),(1266,74960116147105199498666038),(1267,819735405792378934),(1268,932332544376094859),(1271,3416445),(1272,3514655),(1274,15436726319),(1276,113812004135051),(1278,1072103831903888079218748375054),(1279,56523997397979358288265270),(1282,96217939001483),(1288,842260551895662682),(1296,3383631),(1298,3416411),(1299,6899870500373311791134),(1307,14832279698),(1309,986401580642394259),(1310,563003285641101341),(1312,53332220174368),(1315,1585320401323024416),(1317,1657384043480358991),(1319,8265123215508995563547),(1324,1135030266030686301),(1329,3449203),(1333,8486484158686758821927),(1336,837768498281513018),(1340,986391134678106271),(1345,13208332681418425950255),(1346,9298275992726473170974),(1348,13651153631026661179442),(1349,96217938968711),(1365,1135026963334570077),(1367,8264857502583775559738),(1370,1666466560019808306),(1374,94018915745931),(1376,120410348970131),(1377,9150287705671201398812),(1378,9150566928848098377817),(1380,3481963),(1386,3416427),(1390,563016481593196636),(1397,1711436585998639196),(1399,11208409223),(1401,1302675),(1409,6863022057569626873998),(1413,1035935120370294823),(1417,195),(1425,1482928),(1426,12148129936),(1433,15100879001),(1434,120410617782426),(1435,806231205188165770),(1440,1504252308690165774),(1444,199019994038346),(1447,12765709902292852490266),(1458,12987052816778052313120),(1463,10551749296938616569873),(1467,1024116),(1471,554663031657915675215743156254),(1474,15503376519),(1477,12987070831177366765585),(1480,1612355193965133894),(1481,12987070831177367150624),(1482,120960977551507),(1483,55919534564749182701256838),(1487,1585320401322639377),(1491,986403780672577675),(1492,1585320401054588960),(1495,1116980128896860280),(1497,10671538315),(1498,11812544665),(1501,1135026961186938955),(1504,10670530575),(1505,10671595667),(1509,11342651537),(1512,12765709898993511948317),(1517,11142671169219251716110),(1535,9298167939326737645610),(1542,68725986943024),(1543,12766097227253968789533),(1548,1035951067315855456),(1549,111230473491387425324015646),(1552,101166345224239),(1553,680007),(1555,9298167939323516395550),(1556,123159127916625),(1557,14094164121),(1560,1843293),(1562,1121520016502046865),(1566,25502392412),(1570,199018182058061),(1571,1504252308622794769),(1575,111838108835827811588194388),(1578,127007687123079),(1579,14020660526285289914493),(1583,62266321312731443424788495),(1589,15503450247),(1592,6715326495144419672203),(1596,10671570959),(1599,9298140911124588765262),(1600,37782289526180541676888078),(1601,139104932905173),(1604,16712007833),(1605,113810057510942),(1606,8043618171438351753274),(1607,1035927977571672118),(1609,711654512695975969),(1610,435806883505464542524366454919),(1614,11745353863),(1618,1135030815786868892),(1619,16711549097),(1620,945855987910377618),(1621,208915598835820),(1624,16980582581),(1625,981871585487577118),(1628,1630362445313171503),(1629,9298140884736309698590),(1636,1013431425616298014),(1637,708177872841365309530366246959),(1638,25503211645),(1641,1139534415615557660),(1648,9298167934925336166493),(1650,927841585306673206),(1652,15101288605),(1653,7600878300365559554063),(1655,87421443252359),(1656,990912328639299788),(1663,7600761199081552486428),(1668,990912328102273181),(1672,208915598630941),(1674,6862977012776253407290),(1675,199017712181283),(1678,563003285842821152),(1686,124806650757288),(1693,9150404784419448447030),(1701,711647909250457630),(1702,120410617364555),(1707,16711999657),(1716,927840490828922958),(1721,172627285393455),(1722,1035907085977919535),(1724,1008926177123631179),(1728,837769589873303595),(1730,67707889381477186628796509),(1732,1008905284121591904),(1752,10671571079),(1771,15101190289),(1789,16712106137),(1803,113259362132049),(1831,13208386727914703872047),(1833,16980402344),(1856,981883686357368922),(1860,9150512885652569923662),(1864,9150422813660022513722),(1869,9298275991627162722397),(1871,16711491729),(1880,138552290418766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c11985d71159 0x1bc445280950672 0x18dc29e87970c1e 0x1fc13788710246) (w 0x15602a80790c6e 0x1b400087ff1049 0x1fe1a0868c80f3 0x79405f805d1381)) (q (w 0x35ca03fc01b00fe 0x1a5403f809585c6 0x1b42ed80690c1e 0x1bb412c406d80f2) (w 0x1e6000882d129e 0x9fc06980cf0cd5 0x1e441d8d1d1916 0x20bc41687b50c6e))) (q (q (w 0x183c3708001104a 0x245203cc06d00aa 0x1fe119887f1716 0x26e171841f0651) (w 0x103c09a84e90ec5 0xf443498bdb173e 0x24644568a830af6 0x14f4211802f01a2)) (q (w 0x1d5c370861d134a 0x1efc45288a9070e 0x183c34a8069012a 0x1a404a88a70bae) (w 0x15430786950bb6 0x9c20d406d80da 0x28e0f281e70842 0x28c04580df0f31)))) (q (q (q (w 0xbc2ed80690ed6 0x1e402a860f0dc2 0x43421b405580da 0x152036c6a70f4e) (w 0x22c05140558bae 0x1a43b5802f17b6 0x183c370825480f3 0x2e541bc80808147)) (q (w 0x279a040c02f033a 0x441180810682 0x17b2040c01b005e 0x2041f487ef191e) (w 0x1a46c0861d134a 0x1542eb802f0bb6 0xebc0c182e68103 0x172c1f889110426))) (q (q (w 0x225464788ef0b86 0x8b43088ad51082 0x1ef2053c899046a 0x22744f2864910e2) (w 0x208c32d806d032a 0x2ae01788990002 0x2ac44f84ed0c65 0x1a46c080a3014e)) (q (w 0x14f43b6876b0bb6 0x441188931112 0x29e2eb802f1122 0x29a01bc2c9006d) (w 0x30a202ac0550102 0x20630185710232 0x29e5d78a8b0e91 0x214a055ce911259))))) (q (q (q (q (w 0x2f0c22989bd1a3a 0x2c663f8aab085a 0x2fe0f18a8b0d19 0x31e4138c270ae1) (w 0x1a2a066c487063d 0x292c1ca86190b96 0x167c62285fb092a 0x2904523859900c6)) (q (w 0x20d441c82e30ab6 0x20c440e88251056 0x14f43b6861d134a 0x2b541c38a630eae) (w 0x2fc03440cf8c22 0x2ac48b813b0466 0x1f7205fc8ad1162 0x213c23987431856))) (q (q (w 0x29c64e81df0e26 0x2fc04a806901f6 0xe1c3ab860f0d2a 0x2b040008055019e) (w 0x2fe0008055019e 0x87c05585251681 0x221a055c8a51146 0x166427584e900c6)) (q (w 0x236c46b88e30ab6 0x34e1c3875711be 0x1c4c3a487430e0d 0x33c64e8af30b26) (w 0x255450240df8002 0x1a404080d301be 0x187439180ab012a 0x4067860f0d2a)))) (q (q (q (w 0x1a2040c055017e 0x11cc12640ab812a 0x156c2fd85ff0c26 0x209441a80bf85c6) (w 0x237a067c38714c6 0xe1c53188a3017e 0x165c4b68716817f 0x18fc126865108e6)) (q (w 0x16940da8c4e81a7 0x1c9c3c380d30c26 0x98c1e68393071e 0x87c5238495188a) (w 0x1c8c45480d1125a 0xe1c531861d134a 0x932068c61115aa 0x1c4c239855b156a))) (q (q (w 0x327402e80fb03be 0x37e1da821a81a7 0x320c65883830c12 0x2aac26380b081c3) (w 0x291c3c680d301c2 0x298c30e89a508a2 0x40678c9d070e 0x344171809500d2)) (q (w 0x2043078695017e 0x5d465c408180aa 0x3064034887904fe 0xbc45380b711f2) (w 0x206040861115aa 0xfcc045808d00d1 0x1a344e081e51a2a 0x270c63c408d80ba)))))) (q (q (q (q (q (w 0x23445283151682 0x1b8430e872318d6 0x228c29e876d0c1e 0x4040008825043e) (w 0x2aa040c08100aa 0x1a5404088a7016e 0x1ccc65340818c1e 0x11ba036c06d1ca6)) (q (w 0x15c3c48193019a 0x15c422786b309ce 0x20ac413806d1482 0x139c390408d8002) (w 0x1b54465813b19e2 0x18744d2810508ce 0x150a05fc02f0157 0x2b0421b80bf0706))) (q (q (w 0x2041bf8055011a 0x41c28b7e811b 0x30a45e58e88817f 0xe1440586ed059e) (w 0x33e1c188d71ad2 0x4ec36e80df0961 0x1f5c17a8ac281a3 0x312069c385158a)) (q (w 0x3445d9842500a2 0x34c09d899500a6 0x29040a284370656 0xdfc1c180cf08a2) (w 0x23405f861d134a 0x14e040806d00aa 0x247c3e480970051 0x11464a402980d2)))) (q (q (q (w 0x2b041f989bf07ca 0xe14238826e80db 0xe0c6c482d500da 0x2dc46c80690052) (w 0xdfc029882f114e 0x84a014c0550002 0x19041d8897f09ae 0x2d9452385c70b46)) (q (w 0x20e441d8c1b1482 0x2694418881d1056 0x14f43cb876d0c3a 0x401780ab00a7) (w 0x1b6040802900aa 0x1ed4042803f00d1 0x20ec3dd87fb01ee 0xbc412882b104e))) (q (q (w 0x232c135403f8002 0x17341fd810508ce 0x154036803f005e 0x30a201fc0290102) (w 0x235c0258d1d00a2 0x12e30888a311ca 0x26540c585b10161 0x296402887611326)) (q (w 0x12c30e89a5148e 0x20ea029c00100a6 0x44158cbb02de 0x1f44d080b080db) (w 0x14461485710f1a 0x26945558a4680a3 0x1b402580510c3a 0xb4c041404b80a6))))) (q (q (q (q (w 0x15401f804a80a3 0x1d4311403f8052 0x1a408f87c912c6 0x20bc05b88d911fe) (w 0x1540008029007e 0xfe68e88908053 0xb7c12881eb0425 0x245c145833b0722)) (q (w 0x22744f2859900c6 0x298c3ab8841112a 0x31143368495070e 0x33942b8861115aa) (w 0xdfc08d404b9126 0xe0c44c8c8f0096 0x2ecc4f3404b805e 0x19b444989e518d6))) (q (q (w 0x355c3714053805e 0xe0c025805306fe 0x200a025c02f1582 0x224417a898301d2) (w 0x222430e87230096 0x33940008823111e 0x1482025c02f1126 0x14e44883ed10ea)) (q (w 0x12e02a80290095 0x10a40f1835313c9 0xafc448838d031e 0x223c606866d1a3a) (w 0x65c017889319ca 0x15400088231126 0xbc014804b113e 0x1cd404480528097)))) (q (q (q (w 0x223c44988890c3a 0x12c2f64053805e 0x2792036c02f0052 0x1ef421481e31d3e) (w 0x2d3c229880302d6 0xfb43ca8d1d06c6 0x1a543cb806d1122 0x1874307853d0e6a)) (q (w 0x208c44788931112 0x12c029889f0002 0x2c4c017802900aa 0x175c58580a28053) (w 0x24c2025c5db00d2 0x163c32940538396 0x11cc6a687ee80ab 0x1b61c38a630bfe))) (q (q (w 0x13203ac82900b1 0x152432185cb079e 0x185c30c8557088e 0x8bc5c881ed0bf6) (w 0x20c448b855b05c6 0x1db42cc8825103a 0xe1c53187570a7a 0x441a861115aa)) (q (w 0x155c1278552809b 0x4414804d00ea 0x162026c0011072 0x176c03483e11142) (w 0x12e02588a080eb 0x1d402582210aad 0x198c03d404b809a 0x1362a985570b76))))))) (q (q (q (q (q (q (w 0x22b445885991231 0xe1c3ab802f07c2 0x139c3818cd280eb 0x22ec45b855307da) (w 0x16ec02683a31142 0x136025861d0e6a 0x12c02680fd0645 0x15dc111404b8052)) (q (w 0x177c2ab81af0aa6 0x12c589804d80b2 0x4ec2d7404b8052 0xd8c06b87fa80f7) (w 0x1a403a803080fb 0x50c3da40818bb6 0x16644ba84550107 0x23641a88391056))) (q (q (w 0x213c055c45512d9 0x32742cc8015137a 0x1a407d800f014e 0x1dac082805d00ea) (w 0x40178081011a 0x29e168806880bb 0x244c48a87fd0209 0x176017876b00ba)) (q (w 0x154c12384d91855 0x1efa03dc07b1326 0x2ae45988a30156 0x3c06c8ca512a1) (w 0x174040807500d2 0x1740408322801f 0x162c46a400f801e 0xa400788d11192)))) (q (q (q (w 0x15dc2a9400f8096 0x333441d405d8aae 0x1d629e87970002 0x89408e805d01f9) (w 0x22cc6468c3c8103 0x1bc437080790136 0x176c29e87970c1e 0x24541b1881480f3)) (q (w 0x1e41198a6b115a 0x35c2ed8dd700d2 0x1a5430e8735005e 0x1d429e87970c1e) (w 0x17407280798102 0x1e4040832300f2 0x1e466688d480f3 0x12c007853d0f2e))) (q (q (w 0x2140db400f8052 0x20ac2dd883b0106 0x12e0008825023a 0x1f602c807d1075) (w 0x111c5a08977036d 0x187439185570286 0x20b403e882b105a 0x1a5429e87970096)) (q (w 0x209430e87350c1e 0xa9c124404b8002 0x206166806880fb 0x1a2041c0b300d1) (w 0xadc03440858576 0x2c616580688137 0x1a2059c2a71649 0x19e403440b78ee6))))) (q (q (q (q (w 0x3160838068817f 0x1a2067cb0300d1 0x98403440d1972e 0x366153886881a7) (w 0x35206fc2a70f15 0xa9c38e40d5854e 0x396153823a81c3 0x1a2074ca2700d1)) (q (w 0x256403440af815e 0x11e023806881d7 0x1a2078c2a7123d 0x197c03440218042) (w 0x34c09b835880d3 0x20c18d80d103ce 0x33c157802f014e 0x29c041831b1646))) (q (q (w 0x116022841c8107 0x3a014c0090051 0x3a053c0090bae 0x1444e0400f8012) (w 0x30d431a848114e2 0x29c014805d0226 0x12e025802880a3 0x3a069c5bb0051)) (q (w 0x6bc3df40f7836e 0x34c45281b7188e 0x187439180a71146 0x3da07cc029001e) (w 0x183c34a8095812a 0x34c19180f901ef 0x106a069c029014e 0xe7400988a1012a)))) (q (q (q (w 0x183c34a80d3073e 0x30c456e4013805e 0x1efc34989ac812b 0x29c45181b7044a) (w 0xa400780131166 0x3ee03d802881f3 0x2ac22a85a11109 0x187439180830f7e)) (q (w 0x22c405388a30aea 0xe42055c00f0026 0x21741a384b90982 0x2ac4c082790ea2) (w 0x1d3c38480fb0fc6 0x1fd41f687310aba 0x171c04a80f9114a 0x22a445988b11146))) (q (q (w 0x2b5429e876d014e 0x12c00985750c22 0x3dc055c029001e 0x15a41f7820481ef) (w 0x1fbc49e86d90526 0x4242ac83891972 0x184456a82250166 0x2b0421b8ce90026)) (q (w 0x8ac118827f014e 0x6dc055804b0146 0x3e07b8029001e 0x3dc01480a70645) (w 0x2542f7400f801e 0xe941ce839f0b8e 0x4c00788d511a2 0x34c03a400f8052)))))) (q (q (q (q (q (w 0x17400740138052 0x89409680a70052 0x34c014800f00f2 0x37ec25286848097) (w 0x1e46ab80510aa6 0x34c0148013001e 0xa4053804b0646 0x6dc1f083228027)) (q (w 0x3c0698079014e 0x2c4c02580130052 0x224419a888e801f 0x266444f85bb00b2) (w 0x200c446855309ce 0x33a009c02f0272 0x2044c1838d0116 0x3f437184551122))) (q (q (w 0x18dc1c187bd111e 0x4c1bf87230106 0x208c44e861d0e6a 0x3c01788890002) (w 0x5dc13740018052 0x4e440185bb1122 0xa44448001005e 0x30f2000c02f001e)) (q (w 0x444f896d107e 0x227444c80290b32 0x3c017853d0f2e 0xa4446804c8003) (w 0x6007802f0002 0x4025c0a9113d 0x6014802f001e 0x261a009c32f0025)))) (q (q (q (w 0x1ef422382c9012e 0x22441f681af0aae 0x175c6c0888f0112 0x4c000888d036e) (w 0x3c0178889113a 0x3c014804b0052 0xe0c3714013805e 0x12e6ab802f1962)) (q (w 0x139c0258633113d 0x4009802f0aa6 0x532000c029001e 0x3e2ab855307d6) (w 0x89a009c30d16ed 0xa63d5820f041a 0x1262a880491991 0x227a025c46702a9))) (q (q (w 0xec139403f807e 0xd6c000404d8686 0x1d61ba800080a3 0x291c215816d0789) (w 0x20e1b9800080f3 0x22648987391235 0x1e204ac1ef01d1 0x15a444f883b10d6)) (q (w 0x1ce449e87ef1722 0x14f439f855b11de 0x2b244a9860f0d82 0x237a031c0630c4a) (w 0x18c03cc9150662 0x25604a8c9280c7 0x20c05a808900c6 0x431b827504fa))))) (q (q (q (q (w 0x3bc03282848113 0xb404581db0baa 0x8a401182bf052a 0x245c5c88c1b1106) (w 0x14f43b6855b0b32 0x18944a9860f0d82 0x8e031807900a2 0x291a031c0950001)) (q (w 0x18c01188e31d36 0x9f431b8083016a 0x1d4044853d0e7e 0x860f980208047) (w 0x1fbc1f4836b09c5 0x2454523855b09ce 0x9d429e873f11ca 0xcc440a40638002))) (q (q (w 0x18c032c73911be 0x8403a808304ea 0x18dc011815704fa 0xedc3c2406380a2) (w 0x5ac239862b0e2e 0x1fbc1f484e309ba 0x7c2ad84e7092a 0x239448a8a41148e)) (q (w 0x14f439f889f10d6 0x18944d3860f0d82 0x196032838714c6 0xdb405f88c307f9) (w 0x1fe203cc00106de 0x2394095823f01ba 0x4bc0524089913e 0x744018811012b)))) (q (q (q (w 0x223c46d80948147 0x7600e80a30662 0x1dd422c87bb1029 0x80c03085c7003a) (w 0x14f43b6873f00ca 0x5ac0ed862b0112 0x18c041807500f2 0x55c13e80210c6e)) (q (w 0x8c31f860f0d82 0x1ce441d401d80a2 0x8e1b780008043 0x2030c5190001) (w 0x6940004063834e 0x2260cc800080cb 0x204ac1a30001 0xda400040a3833e))) (q (q (w 0x29e0c68000814b 0x2054c19b0001 0x4f400040ab86da 0x33e1b880008167) (w 0x2069c3670001 0xdac00040dd86ee 0x3be4ff800081d3 0x207bca110001)) (q (w 0x2e9c00040f98482 0x3f6179800081f7 0x2080c4390001 0x14455740bf817e) (w 0x41602881868207 0x2083c05105d5 0x11dc000410d827e 0x46e17b80008233)))))))) (q (q (q (q (q (q (q (w 0x206cc0d90001 0x342400040df81be 0x47e0d58000823b 0x2090ca3b0001) (w 0x19d400040e181c2 0x4d617d80008267 0x2057c0af0001 0x3ac000413b94f2)) (q (w 0x11e023800081d7 0x3d209ec9f90001 0x14407640f580a2 0x6060800081db) (w 0x452005c0510015 0x119c043866f006a 0x18f43138302806b 0x19bc35b8467006a))) (q (q (w 0x3241ef815c80a3 0x9ac02080dd0ca6 0x2cd4001814f146e 0x119c2fa86d500ae) (w 0x18c35980608007 0x19bc02881470006 0xe3b5808707ba 0xbc03a8637003a)) (q (w 0x227c69d85f8803b 0x1ce444f4041991e 0x34c08440879132 0x3760de88da8183) (w 0xba201fcce5007d 0x11445208a471a2e 0x14f439f860f0d82 0x1894564861d0e46)))) (q (q (q (w 0x42629e876d01ba 0x23ea07ac0f301e9 0x20c40641159d62 0x4fe46b88f30662) (w 0x291c07983a10631 0x2eec520826d0382 0x183c360886b11ca 0x14f43b680dd0e7e)) (q (w 0x1144758854c81bb 0x4fc06e8d1d09da 0x31c01f853d0f2e 0x2400e80750c6e) (w 0x156c07a401d84fa 0x189456489151776 0xfe30786c104da 0x14d200ec02f0039))) (q (q (w 0x2f407b40c789de 0x2a4051816b0236 0x76023801c817b 0x2fc03c825701d5) (w 0xbb427140798c6e 0x1ff43ea40dd8a0e 0x1c6408880450fa6 0x8c0038bb501c6)) (q (w 0x23467480850136 0x298c06e8041022a 0xe1c239847d13e2 0x9d405983fd0c3a) (w 0x18dc03c80050266 0x17a020c01d017e 0x1dac2f740458a06 0x74022846701fe))))) (q (q (q (q (w 0x1f7c3ed40418082 0x11630e89f103ba 0x23ca010c0211069 0xfa02fc8ed0e72) (w 0x2ed404f886100ee 0x8c05a814b0fbe 0x18744f880b30106 0x45413a805f0042)) (q (w 0x10413a80750c6e 0x1c64401403f8136 0x18744f881dd008a 0x1e6068838c808b) (w 0x20409980230021 0x11203cc0790162 0x20c06180111796 0x33c05f81330046))) (q (q (w 0x4ca008c0790116 0x18dc0468011000a 0x10400e803f00ea 0x8c03a80c0800b) (w 0x17c2008c76b000a 0x223a01fc265067e 0x2244401889f17a2 0x47c5da80e3007e)) (q (w 0xb640118083019e 0x31430e87350156 0x18dc01180f9003a 0x7403a808d0156) (w 0x4431b80af0082 0x1ce43e74005800a 0xfe07480048023 0x894599802318bd)))) (q (q (q (w 0x227a020c1db0e32 0xb2022c89d0ffa 0x10410b829f15de 0x48c0ed808b008a) (w 0x18c0b5801d0c56 0x18dc30e89f100ca 0x2340028075007e 0xb631b8075003a)) (q (w 0x5ac00e82650c55 0x23403a802d000a 0xb631b801d00ea 0x18c0448b3707b9) (w 0xfe002802d0ed6 0x74315807504c9 0x10601f800502d6 0x135423980a50b19))) (q (q (w 0x116415882d1966 0x1cd43b5802d0082 0x140b5803f0c3a 0x52a002c0090c6e) (w 0xb6059802300d2 0x740028075001d 0x31465380c8801f 0xb407c80ab019e)) (q (w 0xb6002800f0046 0x18ac0ed87190991 0x17b201fc61d13e2 0x1c3a020c62b0e32) (w 0x5ac08780410d66 0xb405b80630842 0x10600e8005001e 0x1cd4022804d007d)))))) (q (q (q (q (q (w 0x43c31b816b0c3a 0x104016801d016e 0x11c0048005001e 0x18c3894005805e) (w 0x6dc002400f80ca 0x760b9806a800b 0x15c4391842f11b1 0x2184478402d8c3a)) (q (w 0x29ac03f8878807f 0xfc03b87f88083 0x2f2c0088cca807f 0x5cc4bd883d007e) (w 0x2d400d800d00be 0x21c04180d9019e 0x34c30e89f10042 0x1d413a800513ea))) (q (q (w 0x35d439c87d4807f 0x10415a86f30126 0x18744d28021010e 0x1ee2022c62513a6) (w 0x36418080479186 0x3a7c0a5404d8036 0x24022405f819e 0x24c0084045800a)) (q (w 0x19ac6ba82b08023 0x11406b8ccb0022 0x21c01f804d00be 0x27c403a82750042) (w 0x1431289d30c3a 0x2aa008c00513ea 0x460088133008e 0x21b47408d110cb9)))) (q (q (q (w 0x460118010807f 0x11631289d30561 0x11e74f80cf1ad1 0xe2026c143105d) (w 0xe60218bcb00fa 0x23c47c80d70049 0x1f3c3f98039001e 0x48c5b782db11be)) (q (w 0x76c045862b0256 0x5ac002861d13e2 0x48c368868e801f 0x3c0b5862b0466) (w 0x152a007c0050022 0x27f42f4804d0762 0x183c008816b0dee 0x1a3c1e8861d134a))) (q (q (w 0x8413c82130466 0x20ec2ad861b1062 0x167440e838714c6 0x20d431289531c9e) (w 0x1112012c005001e 0x9404582ab0692 0x2b240108b4907d2 0xed441d855b0c4a)) (q (w 0x3c41a82330d1e 0x54c0124021800a 0x189456480211056 0x8cc347883b0ab6) (w 0x1d4002800f106a 0xfa40658582801f 0x2d2415682ab0a6e 0x14f43b680870b8e))))) (q (q (q (q (w 0x184456a83870eae 0x227c0458899191e 0xb6c0ed888f00ea 0x183c360800f1046) (w 0x3e002801102d6 0x1fe464485890961 0x40401182ae8023 0x20c62b402181c2)) (q (w 0x84132853d0f2e 0x440ed816b1aae 0x48c095861d13e2 0x1400780750baa) (w 0x9601180468023 0x14008898d0142 0xfd41f7842e8023 0x186430b868b0aca))) (q (q (w 0xb0c190806d0efe 0x11cc02282b5058e 0x5840808b3504ea 0x61430e872301c2) (w 0x48c002860f0dc2 0xe413280ba8073 0x4c4097890d1236 0x42400f81048073)) (q (w 0x187439189f10662 0x23f411287d2803f 0xad449383211512 0x40459a827508e6) (w 0x183c37080e102c2 0x48c002838714c6 0x10bc27881a08087 0x23d44738aeb0502)))) (q (q (q (w 0x99447e8bff1af2 0x1e5c391801f0086 0x183c37081850a7a 0x5ac2ea8131025e) (w 0x1430e89f103b6 0x76c0b585d50072 0x32aa00fc61d13e2 0x2394758803986f6)) (q (w 0x7e29e8797003e 0x3ac429e87970071 0x4400f80a111ca 0x460028075001e) (w 0x311c40f804d0f69 0x7e002882d1966 0xe63da8d4b1359 0x14ec413808900dd))) (q (q (w 0x1c8c00f804d0042 0x20ec41580390c3a 0x3c03a8d57000a 0x1bc1f4811c8043) (w 0x13429d8827103e 0xe430e8723003e 0x139c002883b1056 0x20ec0108a850c02)) (q (w 0x1ba010c01100ea 0x13429d88270106 0x44010898d00ea 0x4600785d7000a) (w 0xfa4273811d1005 0x1c9440f8a4709fe 0x139c08640218e96 0x58411e89e70a96))))))) (q (q (q (q (q (q (w 0xf40918487170a 0x33940aa80210d82 0x1ef2010c005111e 0x224c00282250322) (w 0x2e4a010c88f0042 0x224c6728043847a 0x224464088030272 0x33ac447889f0042)) (q (w 0x44411800f000a 0xbc00781cb00ea 0x82c099400f8012 0x213c5c989be8023) (w 0x213a010c853137a 0x40c08d89bd0662 0x45a022c0a90146 0x75406c4047887e))) (q (q (w 0x224202fc0050036 0x18e4478803018e 0x3c0808abd0021 0x39446c4011805e) (w 0x296406d85710082 0x183c370861d134a 0x2bcc00840699852 0x460078db1001e)) (q (w 0x3c00880750089 0x29c03a8068808b 0x446358095000a 0x3c0228113005e) (w 0x364023820c808b 0x7a4002801b00be 0x25340158672808f 0x1d5c30786f10ae2)))) (q (q (q (w 0x23fa015c665070e 0x14f43cb802b187a 0x269406d804114b2 0x1f4a015c02f0c3a) (w 0x13c0298b9f122e 0x13c497834a809f 0x296406d80410056 0xe1c3ab861d134a)) (q (w 0x175c03a8047005e 0x20c1bc8993000a 0x1b7a015c00f008a 0x3dc6c280711846) (w 0x2a405380a302d6 0xac1a085d7012a 0x114017800f000a 0x2f44de402b8012))) (q (q (w 0x1a022c0a90146 0x17401180cf1d3e 0xac0088075008a 0x1dc08c4007801e) (w 0x29c05180f7137a 0x1c03a80110152 0x1160078113001e 0x85410c83591841)) (q (w 0x4405480a3000a 0x114003800f005e 0xaa003c00f1342 0x1e003800f00f6) (w 0x28c10b8215007d 0x14f43cb80a9014e 0xd040078011012a 0x1c00780750046))))) (q (q (q (q (w 0x3e37c8004800f 0x48463840118256 0x3a015c6d50bea 0xaac495400f8e32) (w 0x105c2fa403f8b82 0x15a022c0950bba 0x32a2027c007038e 0x108c0198467026a)) (q (w 0x119c6544033800e 0xbc003800501c2 0xdc01287c480af 0x15c472800511ae) (w 0xc8a012c07511b2 0x440128007025a 0x2e4c02587ea8023 0x140508007047a))) (q (q (w 0x1fe425e802588a2 0x4603a80110fd2 0xac04483310ff5 0x1d441d8007005e) (w 0xfc00f402b9056 0x1d14510875f0ee2 0x20b46598b930e7e 0x1d441d80050056)) (q (w 0x97200fc82b08a2 0xec416898d1a96 0x20ac002812d009a 0x19c00f882f000e) (w 0x224200fc0751076 0x1c22885ed0086 0xb2422a89088057 0x89401e87bd0d7a)))) (q (q (q (w 0x200c640889104ce 0x171c01588930272 0xae675888f113e 0x1d4017801f0022) (w 0x12008c007000a 0x1fb2008c01113ea 0x141ab87f9004a 0x27c4076401f80ea)) (q (w 0x17543158a3d0d56 0x14f430e84bf0032 0x50447288d90256 0x236c42687e911c6) (w 0x660088075003e 0x264083862116ed 0x17c42ea862b013a 0x3c471814111ca))) (q (q (w 0x1403a80190e32 0xbc01580070022 0x3e003800500ea 0x1cfc026844f1751) (w 0x20ac41d853d0072 0x440028075001e 0x1532008c5d7001f 0x20c2e3881509fe)) (q (w 0x4ac005891511f2 0x1e5c3078007000a 0x13b42a640198a7a 0x1fb42e380330fd6) (w 0x1dac03a80190ff2 0x14f43cb800f0022 0xcc613854c8033 0x1e5c00c883b0b8e)))))) (q (q (q (q (q (w 0x3c3b580750a7a 0x89447640198022 0x24c40a87cf02e6 0x1c642ea862b0016) (w 0x2e003860f000a 0x4e00380130651 0x4c091815b0091 0x2c41a883b0466)) (q (w 0x1d40028387135e 0x35c00880070ed6 0x30f2005c00f0032 0x224c019889109da) (w 0x1e5c44f80110ed6 0x3c017800b0a7a 0x303c448401380ea 0x1c09a80331952))) (q (q (w 0xbc09c88031046 0x1dac3088a250026 0xbc005889f0022 0x23b2005c075001e) (w 0x245402988f90f2a 0x1d40038050801f 0x119c59a81e08023 0x4e04a8007024e)) (q (w 0x1fb447e833f0251 0x37c067800c8033 0x8c0028d5718d6 0x44c70b400d800e) (w 0x1f1a00fc54b0042 0x24ac23982c909a2 0x5241e48c290966 0x161430980290226)))) (q (q (q (w 0x1cbc3b889ef0ac2 0x7c39f87450e82 0x340b580a30152 0x4c52c85d7000a) (w 0x3603a80070106 0x3c43e4809701cd 0x236447380011852 0x1d4009800d11fe)) (q (w 0x3600585d7000a 0x1c04a80470089 0x1400689f4803f 0x180422d87d48043) (w 0x9c24286130ae2 0x7a41bc80df13d2 0x20c52c876b000a 0x5c4384025800e))) (q (q (w 0x15c422d8341002a 0x940518007026a 0x560418a590ed6 0x8400a863311fd) (w 0x20c03a801f14b2 0x23fa006c00d0016 0x1d46708c3d0e42 0x1f2200bc09508ce)) (q (w 0x1c8446c8001188e 0x1d452c40018efa 0x2c04180170002 0x269c29e87970e7e) (w 0x600380050c4a 0xbc00840178bae 0x600680008023 0x14400780150031))))) (q (q (q (q (w 0x5c3b5800100ea 0x1d5c4d7802f000e 0x14005800d070e 0x175c00983228003) (w 0x244127400d800e 0x1c2ab86310aa6 0x13a006c00d0ed6 0x1c2eb8323012a)) (q (w 0x1c0088322801f 0xd0405c40118ed6 0x3c008813d00b2 0x4006800715e6) (w 0x2f0403140018016 0x1cfc510872f1306 0x13bc2eb8ce50a96 0x200c44985ed1122))) (q (q (w 0x3601780070106 0xbc0678e9f0dc5 0x3c01b87bc801f 0x1407e8075113e) (w 0x1c44985ed1122 0xaa444e400f805e 0x13bc006876b001e 0x200c3f085ed1122)) (q (w 0x224c003800b0106 0xc8a006c001005e 0x3400380010bda 0xd04077400d805e) (w 0xbc579800d0846 0x6004800b0002 0x7e407d84130a59 0x119c06683dd00c2)))) (q (q (q (w 0x1c0a380010d66 0x1f1c00e87b28017 0x2a006c0090f6a 0x1d4003808300aa) (w 0x33c0118d2c801f 0x144008c0011796 0x1c03a802f001e 0x139c1f4802c8027)) (q (w 0x3154107830301f6 0x4004846700a2 0x26340708075005e 0x1c0098c29000a) (w 0x1d40038003001e 0x33c08f4003805e 0x3e0008bcb0046 0x4e52c801d11ad))) (q (q (w 0x560418003001d 0x20bc46c8a4f05b5 0x6652c8571002f 0x3467f805b0025) (w 0x20c52c80170032 0x1d40018005002a 0x20ac22988668027 0xc009882f0f6a)) (q (w 0xe004801500ea 0x1c10580610275 0x2540f181370216 0x7c00140138002) (w 0x85406a80b8802b 0x144ca899300e6 0x4677810b000e 0x73a00bc00300ea))))))))) (q (q (q (w 0x1d400a8a590ae2 0x264c0b58c290106 0x240018001002e 0x20c008800a8007) (w 0x175c3b5400b80ea 0xbc003800b006a 0x2e001801b00ea 0x3a008c5d70005)) (q (w 0x83a005c0830016 0x18406f83dd00ca 0x119c0568007000a 0xc00d8001000e) (w 0x2e7c0dc82b2801f 0x1b84164844b0082 0x1874307800d134a 0x1d40078a590016))) (q (q (w 0x20c0178011000a 0xb5c29740058012 0x3a04092816b0dbe 0x26f44df80130156) (w 0x82c10a820f0432 0x42c09e8061042e 0xc00280830486 0xc4000800700ea)) (q (w 0xb13000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h53 h55 h56 h59 h61 h80 h94 h95 h96 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3943,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z833 1) 18),Z1905,Z2946⟩,⟨⟨Z275,Z4028,Z275,Z275⟩,(R u53 Z1039 53),(R u107 Z2094 107),Z3320⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,Z2354,Z3620⟩,⟨Z634,(R u96 (R u94 Z1540 94) 96),(R (R Z2619 u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3963,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z910 82),Z1955,Z2978⟩,⟨⟨Z320,Z4052,Z320,Z320⟩,(R u82 Z1114 82),(R u98 Z2151 98),Z3395⟩,⟨(R Z510 u66 66),Z1355,Z2375,Z3684⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),(R u56 Z2664 56),Z3879⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3983,(R Z165 u2 2),(R Z165 u2 2)⟩,Z952,(R u119 Z2000 119),Z3085⟩,⟨⟨Z346,Z4088,Z346,Z346⟩,Z1185,Z2243,Z3467⟩,⟨Z550,Z1414,Z2448,Z3759⟩,⟨Z704,(R u107 Z1780 107),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4006,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),Z2042,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R Z401 u80 80),Z4111,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1247,(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨(R Z612 u80 80),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2539 u117 117),Z3803⟩,⟨Z761,(R u98 Z1837 98),(R u56 Z2871 56),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z298 u66 66),Z4034,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1057,(R u107 Z2106 107),Z3327⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2359,Z3637⟩,⟨Z645,(R u94 Z1551 94),(R u119 Z2626 119),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,Z917,Z1965,Z2994⟩,⟨⟨Z329,Z4057,Z329,Z329⟩,Z1130,(R u107 Z2211 107),Z3410⟩,⟨Z517,(R (R Z1367 u31 31) u59 59),Z2379,Z3703⟩,⟨Z665,(R u98 Z1736 98),Z2682,Z3883⟩⟩,⟨⟨⟨Z175,Z3990,Z175,Z175⟩,Z965,Z2013,(R Z3092 u59 59)⟩,⟨⟨Z351,Z4092,Z351,Z351⟩,(R u56 Z1192 56),Z2283,Z3496⟩,⟨(R u107 Z556 107),(R u96 Z1426 96),Z2458,Z3763⟩,⟨(R u94 Z716 94),(R u107 Z1792 107),(R u56 (R u53 Z2756 53) 56),Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4014,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1008 82),Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z405 u80 80),Z4125,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1256,Z2330,Z3574⟩,⟨(R (R Z617 u80 80) u108 108),(R u94 Z1479 94),(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,(R u56 Z2878 56),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z894 18),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z306,Z4040,Z306,Z306⟩,(R Z1074 u117 117),(R u34 Z2119 34),Z3335⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,(R u82 Z1322 82),Z2364,Z3644⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),(R u119 Z2633 119),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,Z934,(R Z1983 u55 55),Z3003⟩,⟨⟨Z333,Z4063,Z333,Z333⟩,(R (R Z1153 u31 31) u55 55),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3451⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),(R u63 Z2390 63),Z3735⟩,⟨Z669,(R u98 Z1742 98),(R Z2696 u120 120),Z3895⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,(R u18 Z971 18),(R u56 Z2019 56),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z377,Z4100,Z377,Z377⟩,(R u96 Z1216 96),(R Z2299 u61 61),Z3519⟩,⟨Z565,(R u96 Z1437 96),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3774⟩,⟨Z726,(R u34 Z1802 34),(R u56 Z2768 56),Z3915⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1012 82),(R Z2063 u120 120),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,Z2335,Z3579⟩,⟨Z621,(R u96 (R u94 Z1528 94) 96),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z782,(R u53 Z1872 53),(R u56 (R Z2883 u55 55) 56),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3959,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z903 82),(R u98 Z1942 98),Z2969⟩,⟨⟨Z314,Z4044,Z314,Z314⟩,(R u18 Z1089 18),(R u34 Z2134 34),Z3351⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,(R u82 Z1329 82),Z2369,Z3663⟩,⟨Z654,(R u98 (R u65 Z1689 65) 98),(R u56 Z2652 56),Z3874⟩⟩,⟨⟨⟨Z139,Z3979,Z139,Z139⟩,Z940,(R u119 Z1990 119),Z3015⟩,⟨⟨Z341,Z4083,Z341,Z341⟩,(R u119 Z1162 119),Z2239,Z3462⟩,⟨Z544,Z1394,(R u63 Z2402 63),Z3745⟩,⟨Z693,Z1765,(R u53 Z2710 53),Z3899⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z983 18),(R u56 Z2028 56),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z389,Z4105,Z389,Z389⟩,Z1235,Z2309,Z3538⟩,⟨Z590,Z1444,Z2488,Z3789⟩,⟨(R Z747 u31 31),(R u34 Z1814 34),(R u127 (R u119 Z2850 119) 127),Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4024,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u53 Z1027 53),(R Z2086 u43 43),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z429,Z4135,Z429,Z429⟩,Z1277,Z2342,Z3594⟩,⟨Z630,(R u94 Z1535 94),Z2598,Z3833⟩,⟨Z790,Z1887,(R (R Z2933 u59 59) u61 61),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3944,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z2948⟩,⟨⟨Z276,Z4031,Z276,Z276⟩,(R u53 Z1043 53),Z2096,Z3321⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2356,Z3632⟩,⟨Z637,(R u96 (R u94 Z1541 94) 96),(R (R Z2620 u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z912 82),Z1958,Z2990⟩,⟨⟨Z322,Z4053,Z322,Z322⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2152 98),Z3397⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2376,Z3686⟩,⟨Z660,(R u98 Z1730 98),(R u56 Z2665 56),Z3880⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,Z960,(R u119 Z2003 119),Z3086⟩,⟨⟨Z348,Z4089,Z348,Z348⟩,(R u56 Z1186 56),(R Z2247 u43 43),Z3488⟩,⟨(R u107 Z551 107),(R u96 Z1421 96),Z2450,Z3760⟩,⟨(R u94 Z705 94),(R u107 Z1781 107),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),Z2044,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z402,Z4112,Z402,Z402⟩,Z1248,(R (R Z2326 u111 111) u125 125),Z3559⟩,⟨(R (R Z613 u80 80) u108 108),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2541,Z3805⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1838 98),(R u56 Z2872 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3949,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,Z1063,Z2109,Z3328⟩,⟨⟨(R u65 Z450 65),Z4150,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),Z2361,Z3639⟩,⟨Z646,(R u96 (R u94 Z1643 94) 96),(R u119 Z2627 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3969,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,Z1971,Z2995⟩,⟨⟨Z330,Z4058,Z330,Z330⟩,Z1132,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3432⟩,⟨Z518,Z1370,Z2380,Z3706⟩,⟨Z666,(R u98 Z1737 98),Z2683,Z3884⟩⟩,⟨⟨⟨Z184,Z3992,Z184,Z184⟩,Z966,(R u56 Z2014 56),(R Z3093 u59 59)⟩,⟨⟨Z352,Z4097,Z352,Z352⟩,(R u96 Z1210 96),Z2285,Z3500⟩,⟨(R u107 Z557 107),(R u96 Z1427 96),Z2459,Z3764⟩,⟨(R Z719 u80 80),Z1795,(R u56 (R u53 Z2757 53) 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4015,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1009 82),(R Z2060 u120 120),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1260,Z2331,Z3575⟩,⟨Z618,(R u94 Z1481 94),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z778,(R u53 Z1855 53),(R u56 Z2879 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z2965⟩,⟨⟨Z308,Z4041,Z308,Z308⟩,Z1076,(R u34 Z2125 34),Z3337⟩,⟨⟨Z466,Z4156,Z466,Z466⟩,(R u82 Z1323 82),Z2365,Z3649⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),(R u119 Z2639 119),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,Z935,(R Z1984 u55 55),Z3004⟩,⟨⟨Z334,Z4064,Z334,Z334⟩,(R (R Z1154 u31 31) u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3452⟩,⟨Z539,(R (R Z1390 u95 95) u123 123),(R u63 Z2392 63),Z3738⟩,⟨Z670,(R u98 (R Z1745 u66 66) 98),(R Z2699 u120 120),Z3896⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),Z2020,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z378,Z4101,Z378,Z378⟩,(R u96 Z1222 96),(R Z2300 u61 61),Z3524⟩,⟨Z572,(R u96 Z1438 96),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3784⟩,⟨Z735,(R u34 Z1810 34),Z2799,Z3916⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4020,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1021,Z2064,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2337,Z3589⟩,⟨Z622,(R u96 (R u94 Z1529 94) 96),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z784,Z1874,(R u56 (R Z2884 u55 55) 56),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3960,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z906 82),(R u98 Z1943 98),Z2971⟩,⟨⟨Z315,Z4047,Z315,Z315⟩,(R u82 Z1103 82),(R u34 Z2135 34),Z3384⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,(R u94 (R u82 Z1331 82) 94),Z2370,Z3665⟩,⟨Z656,(R u98 (R u65 Z1692 65) 98),(R u56 Z2653 56),Z3875⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,Z948,(R u119 Z1994 119),Z3016⟩,⟨⟨Z342,Z4084,Z342,Z342⟩,(R u119 Z1171 119),Z2240,Z3463⟩,⟨(R u107 Z545 107),Z1397,Z2435,Z3749⟩,⟨(R Z694 u30 30),(R Z1768 u43 43),(R u53 Z2719 53),Z3900⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4003,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z985 18),(R u56 Z2031 56),Z3177⟩,⟨⟨Z395,Z4106,Z395,Z395⟩,Z1236,Z2320,Z3539⟩,⟨Z593,Z1447,(R u53 Z2499 53),Z3792⟩,⟨(R Z748 u31 31),(R u98 Z1826 98),(R u127 (R u119 Z2852 119) 127),Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4025,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u53 Z1032 53),(R Z2088 u43 43),Z3317⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1280,Z2343,Z3595⟩,⟨Z631,(R u94 Z1536 94),Z2604,Z3835⟩,⟨Z792,Z1893,(R (R Z2934 u59 59) u61 61),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z2958⟩,⟨⟨Z277,Z4032,Z277,Z277⟩,Z1044,(R u107 Z2102 107),Z3323⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2357,Z3633⟩,⟨Z638,(R u96 (R u94 Z1542 94) 96),(R u119 Z2621 119),Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3965,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z914 82),Z1959,Z2991⟩,⟨⟨Z323,Z4055,Z323,Z323⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2160 98),Z3399⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),Z2377,Z3688⟩,⟨Z663,(R u98 Z1732 98),Z2671,Z3881⟩⟩,⟨⟨⟨Z173,Z3985,Z173,Z173⟩,Z963,(R Z2006 u111 111),Z3087⟩,⟨⟨Z349,Z4090,Z349,Z349⟩,Z1188,Z2276,Z3491⟩,⟨(R u107 Z554 107),Z1423,Z2453,Z3761⟩,⟨(R u94 Z707 94),(R u107 Z1789 107),Z2753,Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),Z2046,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R Z403 u80 80),Z4113,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1251,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1841 98),(R u56 Z2873 56),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),(R Z2962 u123 123)⟩,⟨⟨Z303,Z4037,Z303,Z303⟩,(R Z1071 u117 117),Z2115,Z3331⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2362,Z3641⟩,⟨Z647,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2630,Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3971,(R u65 Z125 65),(R u65 Z125 65)⟩,Z924,(R Z1979 u55 55),Z2997⟩,⟨⟨Z331,Z4059,Z331,Z331⟩,Z1141,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3437⟩,⟨Z520,Z1375,Z2381,Z3726⟩,⟨Z667,(R u98 Z1739 98),Z2693,Z3885⟩⟩,⟨⟨⟨Z185,Z3993,Z185,Z185⟩,Z967,Z2016,(R Z3094 u59 59)⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,(R u96 Z1213 96),Z2294,Z3505⟩,⟨(R u107 Z558 107),(R u96 Z1432 96),Z2460,Z3765⟩,⟨Z724,Z1799,(R u53 Z2762 53),Z3911⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4016,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1010 82),(R Z2061 u120 120),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z411 1),Z4127,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1262,Z2332,Z3577⟩,⟨Z619,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z779,(R u53 Z1866 53),(R u56 (R Z2880 u55 55) 56),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3955,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z901 82),(R u98 Z1937 98),Z2966⟩,⟨⟨Z309,Z4042,Z309,Z309⟩,(R u18 Z1077 18),(R u34 Z2128 34),Z3339⟩,⟨⟨Z472,Z4157,Z472,Z472⟩,(R u94 (R u82 Z1325 82) 94),Z2367,Z3651⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,Z1985,Z3007⟩,⟨⟨Z335,Z4079,Z335,Z335⟩,(R (R Z1155 u31 31) u55 55),Z2235,Z3456⟩,⟨(R u107 Z542 107),(R (R Z1392 u95 95) u123 123),(R u63 Z2396 63),Z3739⟩,⟨Z671,Z1746,(R u53 Z2706 53),Z3897⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z973 18),(R u56 Z2021 56),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z385,Z4102,Z385,Z385⟩,(R u96 Z1225 96),(R Z2302 u61 61),Z3525⟩,⟨Z574,(R u96 Z1439 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3786⟩,⟨(R Z745 u31 31),(R u34 Z1812 34),(R (R Z2802 u117 117) u120 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4021,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,Z2070,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R u1 Z423 1),Z4133,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1273,Z2339,Z3591⟩,⟨Z624,(R u96 (R u94 Z1530 94) 96),Z2594,Z3831⟩,⟨Z786,Z1880,Z2912,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3961,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z907 82),(R u98 Z1944 98),Z2972⟩,⟨⟨Z317,Z4048,Z317,Z317⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2137 34),Z3385⟩,⟨Z498,(R u94 (R u82 Z1332 82) 94),Z2371,Z3680⟩,⟨Z657,(R u98 (R u65 Z1694 65) 98),(R u56 Z2654 56),Z3876⟩⟩,⟨⟨⟨Z146,Z3981,Z146,Z146⟩,Z949,(R u119 Z1996 119),Z3017⟩,⟨⟨Z343,Z4085,Z343,Z343⟩,(R Z1176 u95 95),Z2241,Z3464⟩,⟨(R u107 Z547 107),Z1403,Z2440,Z3756⟩,⟨(R Z695 u30 30),(R Z1770 u43 43),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4004,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z986 18),Z2039,Z3194⟩,⟨⟨Z398,Z4107,Z398,Z398⟩,Z1239,(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨Z594,Z1464,Z2512,Z3799⟩,⟨(R Z749 u31 31),(R u98 Z1828 98),(R (R u119 (R Z2855 u117 117) 119) u120 120),Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1037,(R u107 Z2091 107),Z3318⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,Z2344,Z3596⟩,⟨Z632,(R u96 (R u94 Z1538 94) 96),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z795,(R Z1901 u117 117),(R (R Z2935 u59 59) u61 61),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z296 u66 66),Z4033,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1051,(R u107 Z2103 107),Z3325⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2358,Z3635⟩,⟨Z643,(R u94 Z1546 94),Z2623,Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3967,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R Z916 u66 66) 82),Z1962,Z2992⟩,⟨⟨Z328,Z4056,Z328,Z328⟩,Z1129,(R u98 Z2161 98),Z3408⟩,⟨Z515,(R (R Z1366 u31 31) u59 59),Z2378,Z3697⟩,⟨Z664,(R u98 Z1735 98),Z2681,Z3882⟩⟩,⟨⟨⟨Z174,Z3986,Z174,Z174⟩,Z964,Z2011,Z3091⟩,⟨⟨Z350,Z4091,Z350,Z350⟩,(R u56 Z1189 56),Z2281,Z3495⟩,⟨Z555,(R u96 Z1425 96),Z2456,Z3762⟩,⟨(R u94 Z714 94),(R u107 Z1790 107),(R u56 (R u53 Z2755 53) 56),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4013,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),Z2052,(R u94 Z3222 94)⟩,⟨⟨(R Z404 u80 80),Z4124,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1254,Z2329,Z3572⟩,⟨(R (R Z616 u80 80) u108 108),(R u94 Z1478 94),(R u34 (R u18 Z2557 18) 34),Z3808⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z1850 u108 108),(R u56 Z2874 56),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3952,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R Z2963 u125 125)⟩,⟨⟨Z305,Z4038,Z305,Z305⟩,(R Z1072 u117 117),Z2117,Z3333⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R u94 (R u82 Z1319 82) 94),Z2363,Z3642⟩,⟨Z648,Z1659,(R u119 Z2632 119),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3972,(R u65 Z126 65),(R u65 Z126 65)⟩,Z926,(R Z1982 u55 55),Z2998⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,(R (R Z1151 u31 31) u55 55),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3445⟩,⟨Z524,Z1381,(R u63 Z2385 63),Z3733⟩,⟨Z668,(R u98 Z1740 98),(R Z2695 u120 120),Z3886⟩⟩,⟨⟨⟨Z186,Z3994,Z186,Z186⟩,Z969,(R u56 Z2017 56),(R Z3096 u59 59)⟩,⟨⟨Z363,Z4099,Z363,Z363⟩,Z1214,(R Z2297 u61 61),Z3517⟩,⟨Z559,(R u96 Z1433 96),Z2461,Z3773⟩,⟨Z725,(R u34 Z1801 34),(R u56 Z2767 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4017,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1011 82),(R Z2062 u120 120),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,Z2333,Z3578⟩,⟨Z620,(R u96 (R u94 Z1527 94) 96),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨Z781,(R u53 Z1868 53),(R u56 (R Z2881 u55 55) 56),Z3932⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R u82 Z902 82),(R u98 Z1938 98),Z2968⟩,⟨⟨Z310,Z4043,Z310,Z310⟩,(R u18 Z1083 18),(R u34 Z2131 34),Z3341⟩,⟨⟨Z478,Z4165,Z478,Z478⟩,(R u82 Z1328 82),Z2368,Z3661⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),Z2647,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,Z937,(R u119 Z1987 119),Z3013⟩,⟨⟨Z340,Z4080,Z340,Z340⟩,(R u119 Z1159 119),Z2236,Z3460⟩,⟨Z543,(R (R Z1393 u95 95) u123 123),(R u63 Z2398 63),Z3741⟩,⟨Z680,Z1752,(R u53 Z2707 53),Z3898⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,(R u18 Z974 18),(R u56 Z2025 56),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,(R Z1231 u120 120),Z2307,Z3536⟩,⟨Z588,Z1440,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3787⟩,⟨Z746,(R u34 Z1813 34),(R u127 (R u119 Z2849 119) 127),Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4022,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1025,Z2083,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z426 1),Z4134,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,Z2341,Z3593⟩,⟨Z628,(R u94 Z1534 94),Z2597,Z3832⟩,⟨Z788,Z1882,Z2922,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3962,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z909 82),(R u98 Z1949 98),Z2977⟩,⟨⟨Z318,Z4049,Z318,Z318⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2148 98),Z3390⟩,⟨(R Z509 u66 66),Z1341,Z2374,Z3682⟩,⟨Z658,(R u98 (R u65 Z1695 65) 98),Z2656,Z3877⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z951,Z1997,Z3071⟩,⟨⟨Z344,Z4086,Z344,Z344⟩,Z1182,Z2242,Z3465⟩,⟨(R u107 Z548 107),Z1404,Z2446,Z3758⟩,⟨(R u94 Z703 94),(R u107 Z1777 107),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4005,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),Z2041,(R Z3198 u61 61)⟩,⟨⟨(R Z400 u80 80),Z4108,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1242,(R Z2324 u111 111),Z3542⟩,⟨Z599,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2537 u117 117),Z3801⟩,⟨(R Z750 u31 31),(R u98 Z1829 98),(R u56 Z2870 56),Z3922⟩⟩,⟨⟨⟨Z244,Z4027,Z244,Z244⟩,(R u53 Z1038 53),(R u107 Z2093 107),Z3319⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1283,Z2345,Z3613⟩,⟨Z633,(R u96 (R u94 Z1539 94) 96),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨Z830,(R Z1903 u117 117),(R (R Z2938 u59 59) u61 61),Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
