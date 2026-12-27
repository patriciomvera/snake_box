import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2577777 : Store4 := (node (node (node (node (node (lf 155655) (lf 133603213598867) (lf 130307900334283) (lf 16643981402)) (node (lf 114909770817679) (lf 35738154827808) (lf 68727597867123) (lf 114909770817679)) (node (lf 3959660571) (lf 8707854109071898132620) (lf 3187075) (lf 3959660571)) (node (lf 1035927981531652230) (lf 53332287332377) (lf 133052584837166) (lf 1035927981531652230))) (node (node (lf 13355835527) (lf 101167352135830) (lf 15906726093) (lf 131957099724906)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 136905574121688) (lf 12013723795)) (node (lf 8117414157133615939732) (lf 62128917192781) (lf 136349106503696) (lf 8117414157133615939732)) (node (lf 1053944579064422538) (lf 53332555817045) (lf 13087752250) (lf 1053944579064422538))) (node (node (lf 11476885643) (lf 136902151184537) (lf 7583965233) (lf 11476885643)) (node (lf 10268893331) (lf 8486430125394151096454) (lf 3293443) (lf 10268893331)) (node (lf 6509830169) (lf 14295916691) (lf 10201563160) (lf 6509830169)) (node (lf 97318524477583) (lf 133606435250403) (lf 128655746220096) (lf 97318524477583))) (node (node (lf 3154239495) (lf 1126003273486450842) (lf 138005152948451) (lf 3154239495)) (node (lf 101715094462601) (lf 129206509478091) (lf 3227973) (lf 101715094462601)) (node (lf 105563922071704) (lf 16443416725) (lf 13825064995) (lf 105563922071704)) (node (lf 106114751783057) (lf 127008761233574) (lf 1015875) (lf 106114751783057)))) (node (node (node (lf 1597575) (lf 7852171315) (lf 138004481728683) (lf 16107044960)) (node (lf 7674566190327676371080) (lf 869298094524989600) (lf 16443654356) (lf 7674566190327676371080)) (node (lf 6107127819) (lf 114912858300559) (lf 95667175669776) (lf 6107127819)) (node (lf 58827831894059) (lf 14564368537) (lf 105565330604086) (lf 58827831894059))) (node (node (lf 7305658333200028598407) (lf 1515577) (lf 925775) (lf 133057014022256)) (node (lf 14161436819) (lf 1679561) (lf 16846315755) (lf 14161436819)) (node (lf 17593931055118) (lf 114912858316945) (lf 100065759117336) (lf 17593931055118)) (node (lf 1941675) (lf 68725718605853) (lf 12483076154) (lf 1941675))) (node (node (lf 86321394720907) (lf 136352328261784) (lf 132506990739664) (lf 86321394720907)) (node (lf 12282159251) (lf 14564270279) (lf 3277077) (lf 12282159251)) (node (lf 53328528777241) (lf 7852433491) (lf 105563585773596) (lf 53328528777241)) (node (lf 96768768688270) (lf 827491) (lf 12885917760) (lf 96768768688270))) (node (node (lf 96216999387271) (lf 35738222026805) (lf 134706483716275) (lf 96216999387271)) (node (lf 119307280490633) (lf 927853687049044106) (lf 3244369) (lf 119307280490633)) (node (lf 417827) (lf 14564352151) (lf 100067235512366) (lf 417827)) (node (lf 16174817457) (lf 66527500754985) (lf 13825253454) (lf 16174817457)))) (node (node (node (lf 106662426919046) (lf 30790016974870) (lf 1062978719843958954) (lf 15704342629)) (node (lf 7674638256168252833928) (lf 106115221553312) (lf 66528238960728) (lf 7674638256168252833928)) (node (lf 85772310036618) (lf 999913480378728590) (lf 13087408144) (lf 85772310036618)) (node (lf 15772016811) (lf 136903762026649) (lf 12214599734) (lf 15772016811))) (node (node (lf 109961364447366) (lf 66524279136281) (lf 876591) (lf 16241361010)) (node (lf 117108525703317) (lf 13893181639) (lf 68727262249052) (lf 117108525703317)) (node (lf 1745010702) (lf 132505178579089) (lf 113259898847256) (lf 1745010702)) (node (lf 1548429) (lf 14832730268) (lf 133053390143546) (lf 1548429))) (node (node (lf 10537279629) (lf 32989308600346) (lf 132506722107568) (lf 10537279629)) (node (lf 48932092846103) (lf 15638077641) (lf 3309861) (lf 48932092846103)) (node (lf 53328528744465) (lf 14832804051) (lf 10469769244) (lf 53328528744465)) (node (lf 35737416622121) (lf 1892455) (lf 1597530) (lf 35737416622121))) (node (node (lf 113811198697607) (lf 68723839311925) (lf 138005018468531) (lf 113811198697607)) (node (lf 119309428007049) (lf 14027432139) (lf 3211625) (lf 119309428007049)) (node (lf 88859811084653856798556166) (lf 14161600663) (lf 13087653934) (lf 88859811084653856798556166)) (node (lf 32439284441139) (lf 136904835915977) (lf 133054732320846) (lf 32439284441139)))) (node (node (node (lf 9597689991) (lf 101717107957911) (lf 68727060930667) (lf 131956831289446)) (node (lf 5570453523) (lf 1630403) (lf 136905641238745) (lf 5570453523)) (node (lf 121506840682651) (lf 53331750412365) (lf 126453501706256) (lf 121506840682651)) (node (lf 102816082649227) (lf 50583642456138) (lf 133053121708086) (lf 102816082649227))) (node (node (lf 10403029131) (lf 66524816023577) (lf 13503521123394619293742) (lf 10403029131)) (node (lf 3691192343) (lf 15503843527) (lf 2056415) (lf 3691192343)) (node (lf 4362346525) (lf 1080978823225868432) (lf 128653061865496) (lf 4362346525)) (node (lf 1433647) (lf 53332488618016) (lf 113262583201856) (lf 1433647))) (node (node (lf 3154255887) (lf 138001394393267) (lf 63779392733266) (lf 3154255887)) (node (lf 101715094462613) (lf 15638012041) (lf 3162419) (lf 101715094462613)) (node (lf 106113677893785) (lf 16443449557) (lf 133051376877596) (lf 106113677893785)) (node (lf 62126769446929) (lf 127008828350631) (lf 15705071722) (lf 62126769446929))) (node (node (lf 927837190414786694) (lf 12685107357) (lf 1126034063570387122) (lf 927837190414786694)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 3285391) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 122060287819926) (lf 11677769774) (lf 127005875298439)) (node (lf 92487031319405306755432466) (lf 136355549880520) (lf 15435874394) (lf 92487031319405306755432466))))) (node (node (node (node (lf 9518817198302440800262) (lf 102266796662930) (lf 130307900334251) (lf 1015898)) (node (lf 97316510998665) (lf 35737886392352) (lf 112434528969722038816768052) (lf 97316510998665)) (node (lf 6107144219) (lf 1695823) (lf 3219847) (lf 6107144219)) (node (lf 3288670247) (lf 66526963769417) (lf 136351119769646) (lf 3288670247))) (node (node (lf 11208417415) (lf 828762948696850582) (lf 16175177933) (lf 133056611369066)) (node (lf 14161207443) (lf 1646787) (lf 136905574121656) (lf 14161207443)) (node (lf 8117414157133615939724) (lf 62128917192721) (lf 9664692240) (lf 8117414157133615939724)) (node (lf 1450155) (lf 53332555817037) (lf 113262180548666) (lf 1450155))) (node (node (lf 13624369291) (lf 105565532897432) (lf 132507057856721) (lf 13624369291)) (node (lf 100615582834823) (lf 5973352521) (lf 3326211) (lf 100615582834823)) (node (lf 4362346513) (lf 133604958691475) (lf 95667980976156) (lf 4362346513)) (node (lf 96218744414351) (lf 128658297348290) (lf 131954281152576) (lf 96218744414351))) (node (node (lf 5301985295) (lf 1126003273486385306) (lf 138005152948435) (lf 5301985295)) (node (lf 119307280507017) (lf 113813212455051) (lf 3260741) (lf 119307280507017)) (node (lf 105563922038928) (lf 9003002018649834406036) (lf 15704342563) (lf 105563922038928)) (node (lf 132504104607919) (lf 1908841) (lf 1597564) (lf 132504104607919)))) (node (node (node (lf 1204363) (lf 7852204085) (lf 138004481532075) (lf 16241279072)) (node (lf 7674638247921714299016) (lf 106115490054320) (lf 16645005524) (lf 7674638247921714299016)) (node (lf 6107389979) (lf 114912858267791) (lf 100065222246416) (lf 6107389979)) (node (lf 10994736874783047434250) (lf 16711885001) (lf 13087719478) (lf 10994736874783047434250))) (node (node (lf 84122371432583) (lf 35737953558569) (lf 925743) (lf 136355548954736)) (node (lf 7748434236364146507923) (lf 1745097) (lf 16846315707) (lf 7748434236364146507923)) (node (lf 2147696662) (lf 132505178595529) (lf 102264782405656) (lf 2147696662)) (node (lf 1548465) (lf 68725987057693) (lf 126456320278586) (lf 1548465))) (node (node (lf 9731940491) (lf 1531963) (lf 132506990739632) (lf 9731940491)) (node (lf 12282159239) (lf 15638012103) (lf 3178789) (lf 12282159239)) (node (lf 53328528777233) (lf 7852466261) (lf 13087506460) (lf 53328528777233)) (node (lf 96768768655502) (lf 860261) (lf 13825065027) (lf 96768768655502))) (node (node (lf 113809185431687) (lf 35738222026781) (lf 134706483585203) (lf 113809185431687)) (node (lf 119309428007061) (lf 1053954476615417994) (lf 3318163) (lf 119309428007061)) (node (lf 811043) (lf 14967054487) (lf 102266258800686) (lf 811043)) (node (lf 16174686353) (lf 108807456308923179341512744) (lf 126457662455886) (lf 16174686353)))) (node (node (node (lf 2617319431) (lf 30790016876566) (lf 1126029664986939562) (lf 16107044965)) (node (lf 1204243) (lf 614467) (lf 66528238960696) (lf 1204243)) (node (lf 102265051635858) (lf 999913480378695822) (lf 113259361976336) (lf 102265051635858)) (node (lf 12550758539) (lf 136903761928345) (lf 126456051843126) (lf 12550758539))) (node (node (lf 1138699) (lf 35737953542169) (lf 843855) (lf 16644014200)) (node (lf 116558434312338) (lf 127007486189767) (lf 68727262249020) (lf 116558434312338)) (node (lf 1318945) (lf 132505178546321) (lf 10201284632) (lf 1318945)) (node (lf 1941693) (lf 1827023) (lf 136351925076026) (lf 1941693))) (node (node (lf 112710479126669) (lf 32438948806682) (lf 1085497268139327664) (lf 112710479126669)) (node (lf 3246879176145877778452) (lf 14027399305) (lf 3326245) (lf 3246879176145877778452)) (node (lf 53330676293657) (lf 16443416787) (lf 126454307012636) (lf 53330676293657)) (node (lf 35737416622097) (lf 128108608643271) (lf 786499) (lf 35737416622097))) (node (node (lf 783705509597364358) (lf 68723839311901) (lf 133605898215603) (lf 783705509597364358)) (node (lf 6789122479188201341064) (lf 14832738507) (lf 3244397) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 122060287918278) (lf 113261375242286) (lf 100617059360903)) (node (lf 63225878470707) (lf 136905372803273) (lf 136353267253326) (lf 63225878470707)))) (node (node (node (lf 13355786375) (lf 101717107859607) (lf 13429734148749317144652) (lf 133056342933606)) (node (lf 10403094675) (lf 1663171) (lf 136905641238713) (lf 10403094675)) (node (lf 121508719763613) (lf 53331750412361) (lf 128652524994576) (lf 121508719763613)) (node (lf 129205167055019) (lf 50583642456090) (lf 136351656640566) (lf 129205167055019))) (node (node (lf 10403045515) (lf 106115288719513) (lf 1974385) (lf 10403045515)) (node (lf 3691175955) (lf 13893165191) (lf 2048222) (lf 3691175955)) (node (lf 6509830173) (lf 1728595) (lf 131951596797976) (lf 6509830173)) (node (lf 3288719375) (lf 53332220182560) (lf 12885639232) (lf 3288719375))) (node (node (lf 5301739535) (lf 138001260044443) (lf 63779392733234) (lf 5301739535)) (node (lf 119307280507029) (lf 8560262142083443769480) (lf 3326259) (lf 119307280507029)) (node (lf 106113677893777) (lf 14564368533) (lf 136349911810076) (lf 106113677893777)) (node (lf 12953460911) (lf 127558852821190) (lf 16107724912) (lf 12953460911))) (node (node (lf 927837190347636870) (lf 12953559197) (lf 1099011914909499570) (lf 927837190347636870)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 3309941) (lf 7969822190145161576584)) (node (lf 100067236438150) (lf 122059885166742) (lf 126455514972206) (lf 100067236438150)) (node (lf 102816619585683) (lf 1925227) (lf 15704342618) (lf 102816619585683))))) (node (node (node (node (lf 1138823) (lf 133053122240658) (lf 138004616011979) (lf 15435874400)) (node (lf 114910844559497) (lf 106115557171361) (lf 136905641320661) (lf 114910844559497)) (node (lf 50031738724379) (lf 5436465227) (lf 83572547584016) (lf 50031738724379)) (node (lf 7046832169) (lf 66526963769369) (lf 11677958190) (lf 7046832169))) (node (node (lf 13355901063) (lf 101167352037526) (lf 925803) (lf 136355146301546)) (node (lf 12013756563) (lf 1679555) (lf 136905573990584) (lf 12013756563)) (node (lf 8117414155484147122316) (lf 101553901283135817486237712) (lf 85772107743256) (lf 8117414155484147122316)) (node (lf 1548459) (lf 68725987057755) (lf 12482986042) (lf 1548459))) (node (node (lf 13624500363) (lf 136352328261814) (lf 132507057660081) (lf 13624500363)) (node (lf 10268893319) (lf 7047028745) (lf 3350935) (lf 10268893319)) (node (lf 6509830161) (lf 16309182611) (lf 100066027552796) (lf 6509830161)) (node (lf 792729753094504590) (lf 133056343859394) (lf 133053792796736) (lf 792729753094504590))) (node (node (lf 96216999387275) (lf 1126002723126591642) (lf 138005152948403) (lf 96216999387275)) (node (lf 119309428007063) (lf 129206375243915) (lf 3293509) (lf 119309428007063)) (node (lf 319523) (lf 14967054547) (lf 16107044899) (lf 319523)) (node (lf 132503030849681) (lf 66528037642343) (lf 13825163342) (lf 132503030849681)))) (node (node (node (lf 1597579) (lf 1499191) (lf 1126029664987136202) (lf 16643981408)) (node (lf 7674638256168252850316) (lf 106115490054304) (lf 2039929) (lf 7674638256168252850316)) (node (lf 102814874558611) (lf 122609573945487) (lf 102264245534736) (lf 102814874558611)) (node (lf 12550791339) (lf 14564270233) (lf 113261912113206) (lf 12550791339))) (node (node (lf 110511187435657) (lf 35737953558553) (lf 876647) (lf 16107143280)) (node (lf 10182981059645553156114) (lf 1745101) (lf 16846250171) (lf 10182981059645553156114)) (node (lf 2147696654) (lf 114912858284177) (lf 105563317338136) (lf 2147696654)) (node (lf 1450125) (lf 14832795852) (lf 128655343566906) (lf 1450125))) (node (node (lf 10537246859) (lf 32989308665898) (lf 1085497268139327664) (lf 10537246859)) (node (lf 819738705199775878) (lf 13490512009) (lf 3195173) (lf 819738705199775878)) (node (lf 53330676293661) (lf 7852433429) (lf 113260167282716) (lf 53330676293661)) (node (lf 96218677297294) (lf 893029) (lf 13826023502) (lf 96218677297294))) (node (node (lf 113811198713999) (lf 68723839311931) (lf 138005018599635) (lf 113811198713999)) (node (lf 101715631349897) (lf 1679437) (lf 3162467) (lf 101715631349897)) (node (lf 1315106070263562274) (lf 14564253847) (lf 105564793733166) (lf 1315106070263562274)) (node (lf 132504104607889) (lf 136905372803303) (lf 128656685744206) (lf 132504104607889)))) (node (node (node (lf 1543626759) (lf 30239925518358) (lf 1126029114627145898) (lf 1015909)) (node (lf 3422724115) (lf 680003) (lf 66528238829624) (lf 3422724115)) (node (lf 102265051635850) (lf 999912930287337614) (lf 9664413712) (lf 102265051635850)) (node (lf 15772115115) (lf 1117012018828214424) (lf 128655075131446) (lf 15772115115))) (node (node (lf 2885804043) (lf 66524816023605) (lf 843823) (lf 2885804043)) (node (lf 116558702747794) (lf 15503794375) (lf 68727262117948) (lf 116558702747794)) (node (lf 2214830105) (lf 1080978823360118984) (lf 10201333784) (lf 2214830105)) (node (lf 1941645) (lf 53332488683600) (lf 12483264570) (lf 1941645))) (node (node (lf 1171471) (lf 103916399648939) (lf 1990771) (lf 1171471)) (node (lf 3246879176145877778440) (lf 15638143177) (lf 3162407) (lf 3246879176145877778440)) (node (lf 53330676293649) (lf 14295916693) (lf 128653330300956) (lf 53330676293649)) (node (lf 62126769446959) (lf 128108608643239) (lf 1597536) (lf 62126769446959))) (node (node (lf 927820697673220230) (lf 12953559227) (lf 1126034063570518226) (lf 927820697673220230)) (node (lf 7969714099905612644488) (lf 15906480331) (lf 3309933) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 122060287918230) (lf 11677679662) (lf 127005875364007)) (node (lf 92484965266054652776169490) (lf 131957033582792) (lf 13825441870) (lf 92484965266054652776169490)))) (node (node (node (lf 10134610055) (lf 100617327796375) (lf 132507057873101) (lf 136354877866086)) (node (lf 12013707411) (lf 1728707) (lf 136905641107641) (lf 12013707411)) (node (lf 6936696433977169445004) (lf 62128917192783) (lf 131951059927056) (lf 6936696433977169445004)) (node (lf 129204361715851) (lf 50583642390554) (lf 12214829110) (lf 129204361715851))) (node (node (lf 11476787339) (lf 136902151184567) (lf 7584194641) (lf 11476787339)) (node (lf 3691175943) (lf 127007486173319) (lf 3162371) (lf 3691175943)) (node (lf 2214797329) (lf 63228026200147) (lf 133051108442136) (lf 2214797329)) (node (lf 97318524510375) (lf 1859683) (lf 12885688384) (lf 97318524510375))) (node (node (lf 3154239499) (lf 846779546229620890) (lf 63779392602162) (lf 3154239499)) (node (lf 101715631349911) (lf 1663051) (lf 3350935) (lf 101715631349911)) (node (lf 106113677861009) (lf 16443482325) (lf 10469998620) (lf 106113677861009)) (node (lf 11879702673) (lf 127558852821158) (lf 16241942642) (lf 11879702673))) (node (node (lf 1187857) (lf 1581121) (lf 1126033512673722546) (lf 1187857)) (node (lf 7969822190145161560200) (lf 14027432077) (lf 3342709) (lf 7969822190145161560200)) (node (lf 126455515504774) (lf 1777753) (lf 128654538260526) (lf 126455515504774)) (node (lf 133603213631667) (lf 7315742795) (lf 16107044954) (lf 133603213631667))))) (node (node (node (node (lf 1204359) (lf 133053390676114) (lf 138004481728715) (lf 15704342624)) (node (lf 6493974569610265067656) (lf 106115288670369) (lf 16645005554) (lf 6493974569610265067656)) (node (lf 6107127827) (lf 114912858300615) (lf 85771570872336) (lf 6107127827)) (node (lf 1400875) (lf 16711885013) (lf 102266795671606) (lf 1400875))) (node (node (lf 13356032135) (lf 100617260679318) (lf 925799) (lf 15704490090)) (node (lf 14161240211) (lf 1745091) (lf 136904768684216) (lf 14161240211)) (node (lf 8117414157133615890572) (lf 132505178595533) (lf 95667712540696) (lf 8117414157133615890572)) (node (lf 1400973) (lf 53332555816989) (lf 12483035194) (lf 1400973))) (node (node (lf 7453250302387237781643) (lf 136351858475160) (lf 132506789224625) (lf 7453250302387237781643)) (node (lf 12282175639) (lf 14027399367) (lf 3178773) (lf 12282175639)) (node (lf 6510092321) (lf 1089987672217763986) (lf 102265050841116) (lf 6510092321)) (node (lf 96768768688294) (lf 133056612294850) (lf 136352327729216) (lf 96768768688294))) (node (node (lf 113809185431691) (lf 1548349) (lf 134706483716307) (lf 113809185431691)) (node (lf 119307817394325) (lf 129206509461643) (lf 3342661) (lf 119307817394325)) (node (lf 352291) (lf 14564352199) (lf 1015843) (lf 352291)) (node (lf 12953460881) (lf 66527500755017) (lf 13825212494) (lf 12953460881)))) (node (node (node (lf 1597587) (lf 30790016974886) (lf 1126029664987136170) (lf 1015904)) (node (lf 7674638256168252850312) (lf 106115489988768) (lf 66528305946681) (lf 7674638256168252850312)) (node (lf 102814874558603) (lf 999913480378728646) (lf 105562780467216) (lf 102814874558603)) (node (lf 11745452171) (lf 16711884953) (lf 12214550582) (lf 11745452171))) (node (node (lf 109960827576454) (lf 66524816023607) (lf 876623) (lf 136355683172466)) (node (lf 86321931657363) (lf 116561924391106) (lf 138004951548090) (lf 86321931657363)) (node (lf 2147663886) (lf 132505178595473) (lf 13087473688) (lf 2147663886)) (node (lf 1941681) (lf 14832795804) (lf 131953878499386) (lf 1941681))) (node (node (lf 112710479093899) (lf 32989308665882) (lf 132506990543024) (lf 112710479093899)) (node (lf 1253401) (lf 14564335817) (lf 3227941) (lf 1253401)) (node (lf 35736342700049) (lf 14564368595) (lf 10469720092) (lf 35736342700049)) (node (lf 1450033) (lf 958565) (lf 737347) (lf 1450033))) (node (node (lf 113811198697611) (lf 68723570860061) (lf 138005018599603) (lf 113811198697611)) (node (lf 119309428072601) (lf 7315529805) (lf 3195235) (lf 119309428072601)) (node (lf 1368103) (lf 14967005383) (lf 11677491246) (lf 1368103)) (node (lf 1466419) (lf 132506789404873) (lf 131955220676686) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 101717107957927) (lf 1941613) (lf 128658296356966)) (node (lf 3422740499) (lf 811075) (lf 66527433523256) (lf 3422740499)) (node (lf 102264984453258) (lf 1712209) (lf 9664462864) (lf 102264984453258)) (node (lf 15771984011) (lf 51133398278171) (lf 131953610063926) (lf 15771984011))) (node (node (lf 9597722763) (lf 35737953443865) (lf 647215) (lf 9597722763)) (node (lf 1237015) (lf 13490512007) (lf 68726725247036) (lf 1237015)) (node (lf 2214830097) (lf 941365585509941392) (lf 126454038577176) (lf 2214830097)) (node (lf 1062952877965000844) (lf 53332488683552) (lf 13087801408) (lf 1062952877965000844))) (node (node (lf 1140973579) (lf 103916399648923) (lf 64329148424243) (lf 1140973579)) (node (lf 84122774184073) (lf 14564270217) (lf 3244331) (lf 84122774184073)) (node (lf 88521223381137) (lf 14832836821) (lf 131951865233436) (lf 88521223381137)) (node (lf 35737416572945) (lf 128108608413863) (lf 15436636262) (lf 35737416572945))) (node (node (lf 927837190414786698) (lf 106115557187741) (lf 1126034063570518194) (lf 927837190414786698)) (node (lf 7969822190145161576596) (lf 13758980237) (lf 3211631) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 118761350283414) (lf 11677728814) (lf 127005338427527)) (node (lf 92487031301390908245950482) (lf 136355080093896) (lf 786522) (lf 92487031301390908245950482)))) (node (node (node (lf 11208351879) (lf 101167352135846) (lf 16175177963) (lf 15436054630)) (node (lf 10403111059) (lf 1859779) (lf 136904835801273) (lf 10403111059)) (node (lf 8117288054694580748428) (lf 53331750412305) (lf 133050571571216) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 1810525) (lf 105565599039546) (lf 129205167022219))) (node (node (lf 13624270987) (lf 136901614297241) (lf 7584194609) (lf 13624270987)) (node (lf 100615582834835) (lf 15503777927) (lf 3187075) (lf 100615582834835)) (node (lf 4362346521) (lf 16309199059) (lf 136349643374616) (lf 4362346521)) (node (lf 97318524510351) (lf 106993846205060452603936802) (lf 126456722931776) (lf 97318524510351))) (node (node (lf 5301723147) (lf 1126003273486450858) (lf 63228495937586) (lf 5301723147)) (node (lf 119307817394327) (lf 58829979639883) (lf 3178821) (lf 119307817394327)) (node (lf 88521156264080) (lf 14832803989) (lf 12482723875) (lf 88521156264080)) (node (lf 16174686383) (lf 127558852591782) (lf 16644595832) (lf 16174686383))) (node (node (lf 114908697059465) (lf 35738154893344) (lf 2007157) (lf 114908697059465)) (node (lf 1269787) (lf 15906611405) (lf 3252619) (lf 1269787)) (node (lf 126456052375686) (lf 66526963769429) (lf 131953073193006) (lf 126456052375686)) (node (lf 133602945163411) (lf 7181262891) (lf 16241279066) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18d621384290bd5 0xc4231bc2cf055d 0x15ea31cc315058e 0x15fa31dc6190856) (w 0x18ee31d8427086a 0x14da0e9c1d30505 0x42c095463d870a 0x18241c2853a8c7f)) (q (w 0xca418846418c56 0x1812322c06d0c87 0xe5231ec61d0c7a 0xf041ed4647859e) (w 0x192e1c682ae8c93 0x19362fc810b0b55 0x882327c22f041d 0x7418946518452))) (q (q (w 0x195617886368ca7 0xcb415746578626 0x66c0e646598652 0x30c0b982248cb7) (w 0x197e18b83ba8cbb 0x882135c26b0aad 0x3141bc4661816e 0x109421686188cc7)) (q (w 0x199e085812c8ccb 0x195c18a4669828e 0x51c0a185168caf 0x19b610080108cd7) (w 0xfda26cc50109b1 0xc3a337c2cb07ae 0x19c625c832705c6 0x19ce22882fb0895)))) (q (q (q (w 0x19d616382cf06f1 0xb1c1608327055d 0x72401f84128cef 0x19ee05c812e8cf3) (w 0x9b413f467d8282 0xf72340c1470cff 0x16fc1f6868382ea 0x171c2e1856d0b12)) (q (w 0x1a1e1c784a68d0b 0x1a26086810f0021 0x42345c5d10021 0x16dc008468d8bc6) (w 0x1a462ea80108d1f 0xa42349c5a10021 0x1a5e14686958356 0x134c15084c509cd))) (q (q (w 0x134e15c830e898b 0x71a325c3890c95 0x2c089469982ea 0x7bc1274113822a) (w 0x1a6e0c781c8822b 0x89a34ec1db051d 0xe3c252469f82ea 0x16f4117860c8d43)) (q (w 0x137c15046a38b22 0x1a9621485b889bf 0xa741bd46a78b86 0x66c20946a98532) (w 0x78c14546ab895a 0x1abe1e0840e8d5b 0x1ac62bd83ed0afd 0x1ca359c1e9051d))))) (q (q (q (q (w 0x1ad6189830f007e 0x73235bc17507bd 0x9cc31346b982ea 0x10dc2dc46bb8aaa) (w 0xa7c1f046bd8ada 0x15c400846bf8532 0x1b0e35480108d83 0x17da362c5cd0021)) (q (w 0x722363c5510206 0x1b2e03786c98332 0x19ca366c67708a1 0x108420846cf83be) (w 0xdd2368c2e10322 0x1b561c486d38682 0x113c22582d107ed 0x10b421386208daf))) (q (q (w 0x1b6e23282068db3 0x1b7605f81fb0441 0x1b7e16782d508a1 0xc5416782f10671) (w 0x10c42bf46e18626 0x10942be46e38c42 0xf1a371c6e30856 0x1b9600680430826)) (q (w 0x1b9e2bb84310c0d 0x154430783a90bed 0xcac1f782da8dd3 0x6940d9841285b7) (w 0xaac15683388dd7 0x1bbe24084948ddb 0x942378c2bd0625 0x93a0c4c26f0312)))) (q (q (q (w 0xe1424a46f383e6 0x1bde13784b48deb 0x12f625f84bd0005 0x12da25fc2310de9) (w 0x11fc25946f58832 0x1be6240845c8967 0x1bee0e4818704a1 0x84a37ec1cf0501)) (q (w 0x8bc29f46ff82de 0xcac1574701845a 0x10402184148e07 0xf401f84148e0b) (w 0x1c2611782828e0f 0x1c2e0b781870399 0x83a386c19b0391 0x2e4108470f83e6))) (q (q (w 0x722389c2310e23 0x117a38ac1a50356 0x99c140445f8676 0x1c6624085f48e2f) (w 0x171a38dc3e3092d 0xac41bc471d8462 0x1c8615c83148e3f 0x1c8e011802706f5)) (q (w 0xc3a392c357055d 0x9c1bc47278562 0xfdc22447298046 0x1cb615d837a8e57) (w 0xaba397c4170961 0x1224250473186a2 0x1cd611482108e67 0x89a39bc3f50941)))))) (q (q (q (q (q (w 0x14bc008473982fa 0x13413d811c8e77 0x1316262816c8e7b 0x12da39fc47f0969) (w 0xab41d847418752 0xc8c1dd43af875e 0x198e32586628763 0xdd23a1c35d08e9)) (q (w 0xf123a2c37b0592 0x9b4127474787b2 0xb4416383de8e93 0x6c16680308e97) (w 0x1d361f684508037 0xe723a7c1590519 0x6bc22447518216 0x63c008475388a2))) (q (q (w 0x1d5e02d812c8eab 0x12ea3acc1010255 0xae41bd475b8956 0xe941ce475d8766) (w 0xc4c00f86b48ebf 0x10c01d83108ec3 0x1d9620f83f88ec7 0x12943b24767890a)) (q (w 0x11d423b834f042e 0x1d9625482af0ece 0x15fa3b4c48b08e9 0x1d941f7876b8852) (w 0x15c41ed83e102f6 0xe9425847658782 0x15dc23f85850edb 0x15d43b2836f08ea)))) (q (q (q (w 0xb9c17284170ae6 0xf042548415081e 0xddc1c4852685cb 0x11e23b2c0b70172) (w 0x4aa3b7c47f03de 0x16c09747718206 0x1dd61d285848ee7 0x1dde1d984330ae5)) (q (w 0x65c17247798af6 0x1dee18d83ba85cb 0xeda172c2e50ef1 0xc7c1dd477d874a) (w 0x1e060a085268eff 0x9923c1c4330af5 0x12a4336847d0806 0xe2406083768807))) (q (q (w 0x15ac07f84028f0b 0x149c0a0863f0256 0x15d42bb87650f0a 0xb9400883b30582) (w 0x1db42ba44038ae2 0x1e160d484148ecb 0x1d942bb47878952 0x11e43b2c47f0b0a)) (q (w 0xf04201856903fe 0x4420b84a90f0e 0x11d2172c57105ca 0x12a417284010eca) (w 0x9dc3a742e5882e 0x139e27382a08807 0x1d9c1ed802707b9 0x1de425483c108ea))))) (q (q (q (q (w 0x12a425d42e585ca 0x4ba172c2e50ecb 0xc5c1dc476780aa 0xdcc01283748ef3) (w 0x1d260858748804b 0x1e1e1888021061d 0xc523c4c3170769 0xb041b9478b803a)) (q (w 0xdf41da478d804a 0x884011817c8f1f 0x10841574791843e 0xe6a172c57105ca) (w 0xb741cc44218216 0x1e5619f82ae8f27 0xc741da4797883a 0x1e6e05182208f33))) (q (q (w 0x15ca270c4e10541 0x1d942bf83b30852 0x1e7e15e83e08f3b 0x12823d0c3f907b5) (w 0x1e5c3ce47a387da 0xe62172c2e50ae2 0x3043c04797874a 0x4aa3cec5710022)) (q (w 0xfd425347a58172 0xdec06383948f4f 0x139415047a986e6 0x1eae1d2857489cb) (w 0xeda1f2c3e50921 0x68c22747ad8282 0xee23d8c4130f5f 0xdf41db47b3874a)))) (q (q (q (w 0x15ec3bb87648f6b 0x103402282e88eef 0x15c417447b7881e 0xdca3dcc2ad008a) (w 0x1ef61d987bb8572 0x11d435783590f72 0x12a417283c1081a 0x9b412647b98eee)) (q (w 0x654145856b0ada 0x7bc0c3849b0346 0x440ff817a849b 0x9341ed83dd004e) (w 0x69423a85850ed2 0x1ee4357847d008a 0xb941e0840d0ae2 0x9fa126c7770952))) (q (q (w 0x8f425247778472 0xf1614f83c48f73 0x1d1a05ac09d0169 0xa741a347478532) (w 0xba614d82e8868f 0xbaa160c2990581 0xa6c32a42eb8536 0x134e1d984d28cab)) (q (w 0x62a357c4a90d5d 0xf2c1f5418b82ce 0x120e1e7848287d7 0x7da0fcc16903f1) (w 0x5a40fa41f782d2 0x7d61e6841a82d3 0xefa0b2c16502e1 0x30436a416b82d6))))))) (q (q (q (q (q (q (w 0xb6e15982da82e3 0x19da1dfc3b30e59 0xa64366441b8532 0x130626080028cef) (w 0x5b2001c4c30005 0x13340b644c38996 0x1336267816c8997 0xa820b6c4d102d9)) (q (w 0x13dc21c42a189c6 0x133e28084ec8873 0x13ba268c50109a9 0x140c26544d58a06) (w 0x133627f84cc8997 0xa82270c4ff09c1 0x13ac26042a189f2 0x138e27584e48983))) (q (q (w 0xa26dc4dd09b5 0xa5c0b5400389ba 0xa7c1e1416b8792 0xf2614f8010852f) (w 0x4226ec5d70021 0x176c00844e58bba 0x13b62a5801089d7 0x42277c5df0021)) (q (w 0x144400844f78bb2 0x13fe02086e489f3 0x14062b887950499 0x140e188803d0d81) (w 0x6bc288c3f708a1 0x86410146cd8e56 0x1b9617f844e8dab 0xfa4262472d850e)))) (q (q (q (w 0x9b414043e987ce 0x1d0e1a88742898b 0x1e5623b835308f9 0xc3c3dfc03f05d5) (w 0x9bc3a047c18626 0x1f0e217857c8e83 0xa3a3e2c4850f45 0x5e411247c784f6)) (q (w 0xb7c26985728f93 0xcec23c47cb85ba 0x1f3e1f687528f9b 0x11423e8c1ef0ca1) (w 0xdea3e9c3ed0dfa 0x1cbc39547d5857e 0x105c22747d78902 0x9cc25a47d9896e))) (q (q (w 0x1f7624083a90fb7 0x13d23efc01f0021 0xfaa27ac1f509c6 0x1b021f5c4cb09e2) (w 0x12041f244cb807e 0x13c61d486f687cb 0x7a437bc275051d 0x1f8e19d83748fc3)) (q (w 0xdea3f2c41f0895 0x1e642bf47e78042 0x1fae19d83988fd3 0xd1a3f6c4810961) (w 0x1fbe1bc83730146 0x1fc60a386b30ad9 0xf6a0fac1f50961 0xee23f9c2b507de))))) (q (q (q (q (w 0x99c3f847f58266 0xe6a3fbc481096a 0x1fdc1dc47f98676 0x138427981f48fef) (w 0x10bc2b785790632 0x1fec3fa87f68ff7 0x10a42bf85850902 0x1fd62c1837f0706)) (q (w 0xa3a3fbc0c702f5 0xcf41cc47fb83da 0xc640fa84f309c2 0x120421783050636) (w 0x15bc2bc8585076a 0x1dd43fa84290b06 0xc6615a83da83eb 0x1e0c279c3c10fe5))) (q (q (w 0x10bc2be858105ca 0x113c168844a8adf 0x1edc17887ae8af3 0x15ec35783c1081a) (w 0x15f4254856f0866 0x16041818571085e 0x11420fac76b03ea 0xf04206456f83da)) (q (w 0x1dd606383788ed7 0x1e063ce80c50f01 0x9fa3cec0cb0fa9 0x7d42ba47d5828e) (w 0x3e605a80f883eb 0x1fd61f082cb07b9 0x9fa3fec31d0775 0xbcc3db47ff8452)))) (q (q (q (w 0xde23dbc3c10ed6 0x8141324801857e 0x201608782629007 0x3043604807833e) (w 0x12b425d4809818a 0x123e24784b49017 0x98a406c1950829 0x1fba407c275032a)) (q (w 0x1172408c2ab056a 0x5ac22c48138676 0x205605b812e88b3 0xee20fac1f50aed) (w 0x7b414848178756 0x142429382411033 0x5340a581490ada 0x1e1420641498266))) (q (q (w 0x5363bc87d28297 0x62e26684d70315 0xa2a266c31d0771 0x7b422744d7847a) (w 0xf6c013817a8fa7 0x81c113481b87ba 0x207e07f812c903b 0xcda32ac34f0ca9)) (q (w 0x2086225844903d6 0xaba411c41d0819 0xe1c157482587e6 0xfc41ed48278716) (w 0xc661f883189053 0xaba1f8c0cb1001 0xa421c8c3930722 0xd7439943938482)))))) (q (q (q (q (q (w 0x20b61f687a31057 0x18de1ab82f90c6d 0x20be15583f30e65 0x812418c241094d) (w 0x20ce12f8263014a 0x20d615582d10e65 0x11fc156872f1041 0x16141f687a30e66)) (q (w 0x20860fd82268e5f 0x15ec2bf882f0e5d 0x7d418184330852 0x15dc2ba8585074a) (w 0x10cc21486b08e5f 0x20de08587568d63 0xe941be83ed0fd1 0x1fa639781f50aea))) (q (q (w 0x15bc2b681530f69 0x15fc284838f0a4e 0xed418b831d063e 0xdf42ba83a50fd2) (w 0x15dc2c281f50e5e 0xd9c126472f8f06 0x97a3f4c6490592 0x9b42b581fd032a)) (q (w 0x8f42b684b504ce 0xda411048398952 0x20f6136814c9077 0x4aa3afc10b0ebd) (w 0x30c3e4483f816e 0x1f260fe82608187 0x1e0a358c6b103e9 0x1ac43e1872f0fd2)))) (q (q (q (w 0x206c23f88388f07 0x15f41e087a3094e 0x10a4217857b0afe 0x1cbc1d286b10866) (w 0x16143c1857703ea 0x14404341f58aea 0x1ac613a828a8aff 0x104218cc3c10631)) (q (w 0x18ec20e844f0346 0x1cbe17084d3078a 0x10b437183ed0af5 0xae41ed47838afa) (w 0x1fa63d685268f87 0xdf440dc577071e 0x210602a86669073 0x210e0fa85730622))) (q (q (w 0x15b42a1827b0fe1 0x210c09981470292 0x7d42b984d30c76 0x5263c184ad0ad6) (w 0x15ac0a482dd0ebd 0x5263c18585095a 0x15ae15d865306f1 0x18ea0a4c1490975)) (q (w 0x1ccc1a987bb0ea6 0x7d42b981490942 0x149c418856c8293 0x1d7e03383148ca7) (w 0x1b023c1c353055d 0xc523f8c06b00ce 0x1bb43c9c7f10f26 0x1fbc1a983410f46))))) (q (q (q (q (w 0x210e3dd82b90676 0x55429383930ad9 0x111c3bc81330282 0x7d42b9832f0a12) (w 0x5040aa8652908b 0xcbc28488450ef2 0x15cc0a488430c76 0x52641c857703ea)) (q (w 0x15d2329c3ed02f9 0x132c18941498292 0x20e615c84d30ad6 0x1fa2421c42d0af9) (w 0x134c17087e98c96 0xdf40fa85730ae2 0xde2423c577108b 0x1eec15c88390146))) (q (q (w 0x7d42b988471073 0x1e3e18b878e908f 0x1fbc37683410f25 0x15d43dd82b90676) (w 0x7d42b988470f1e 0x21123c7c63b0aee 0x11623c9c37d0f12 0x1614240843909aa)) (q (w 0xf443c987bb0676 0x16040fa857307f6 0x1cbc3f444398876 0xdf43c4837d0ae2) (w 0x1fba22cc1f50ae6 0x161226ac2ab0562 0x1cbe2c085830fae 0xcbc28481450ef1)))) (q (q (q (w 0x13540fa85730e5e 0x15cc2c1843908b2 0x5242bb878f03ea 0xde440485268873) (w 0x208a22cc37d070a 0x1fac3d4450985c2 0x7c175817b055a 0xc4c3e582d5007e)) (q (w 0x15f40a4883909a6 0xf1c3e182b907c2 0x7d42b985710872 0xed42bb472f8aea) (w 0x1fda397c72f062e 0x11641bc8527000a 0x1d7222cc37d070a 0x116439745278192))) (q (q (w 0x160c2bb82b907c2 0x15c421c83c70292 0x12d20a4c1f50ae6 0xcec1bd44598902) (w 0xb7401f83990f02 0x15ea1ccc30f0626 0x10e42be8149085a 0xed421e84b08293)) (q (w 0xac412644398902 0x15f60ad828c887b 0x120a397c23d0519 0x1c9227dc4e309f6) (w 0x1f8c1cd478185e6 0x1e4e25486e28f1f 0xdd23e5c2e70621 0xdca3ebc3450192)))))))) (q (q (q (q (q (q (q (w 0x1e4c25d443d887a 0xb8432147938292 0x134c17a84488c87 0x210a3f1c32707da) (w 0xd9c18747f78952 0xc3a126c2e1049a 0xc9c381482385c2 0x1eec23387c28e07)) (q (w 0x1d4a422c3ed0f46 0x211e157832b07e6 0x104c193856b0a05 0x12a42b882e5055e) (w 0xb9621e8345067e 0x210a281c32b0e4d 0x1c9e422857b0eca 0x7d42b987930292))) (q (q (w 0xdf4393481b9036 0x206c0fa85730b06 0x1c9e3c985830292 0x11b4360801f07c1) (w 0x19c4404875d068a 0xab42b882b90cae 0x19c43fb857a8ce3 0x1e4c15482ad072a)) (q (w 0x1c9c24681f50ae6 0x1efc18946718292 0x1fa2360c2b909a6 0xdf42bb85710ce2) (w 0x15d43f5875c8ce3 0x134c16e82e31012 0xd9c1cc85748f7f 0x1efc1e18769076e)))) (q (q (q (w 0xaa4156824d072a 0x15cc0a485770ae2 0xdf4393848d03ea 0x15dc2b887e90ce2) (w 0xdf42bb878906fa 0xe6619f8702849b 0xf0e2b887bb1072 0x14022bac2b10f81)) (q (w 0xc3a172c2e505c2 0xac42b583130996 0x10f41a282e50656 0x15cc1e1857b1086) (w 0x80413242e583ea 0x1f0416587528787 0xcae19582a90952 0x1e4c0a4824d05c9))) (q (q (w 0x93617987308293 0x7d42b983b30291 0x7d61f687c28293 0xf7a172c1790f3d) (w 0x161221ec179057a 0x5260a485770f56 0x1eea265c34f068d 0xae41d983790146)) (q (w 0x29c04f875c8a03 0x15de10d84a48ae7 0x15ee1ed82d50f41 0x982338c2b31051) (w 0xbfc224466d8cda 0xfb41ed4727855e 0x1e261ac84888e63 0xb541fc47938946))))) (q (q (q (q (w 0x8c05180108f3f 0x1eee15d83788f57 0x1efe2ca842f0b19 0x9923f4c2390b35) (w 0xe143be47eb8336 0x20261e084148fef 0x206e18a832905d5 0xaec1bc834f0cad)) (q (w 0xe942c74829877e 0x1bf637e81c89073 0x9fa421c1d50501 0x130a11ac23504e2) (w 0x424260484583a2 0x8cc13f4107820e 0x7440b6423384d2 0x1306170864483a3))) (q (q (w 0x212628581450761 0x5ea41cc8390b39 0xe6a425c01f0382 0x6cc227484d874e) (w 0x142c2c481ed051e 0x1df40998145028e 0x16742c7837d0b22 0x2146219858c909f)) (q (w 0x214e1ac834f08e9 0x10ac2b4806d1091 0x2126214858d0b22 0x78404780f10521) (w 0x5042c4850b0a52 0xedc0998147028a 0x15a42c888491072 0x213c2cb837d0856)))) (q (q (q (w 0x15a603481ca81e3 0x98a424c1e50391 0x20e41da484f8336 0x1644078831706fa) (w 0xed622281c881e3 0x722222c3c110a5 0x1bc18a483983be 0x215e0bf81cc90ab)) (q (w 0x73242cc3b30975 0x68c0e6485b804e 0xbc4175485d8396 0x103c17a82e890bf) (w 0x79c3e34861882a 0x48c04d81268f8f 0x98c052825e8137 0x21960d5844e90c7))) (q (q (w 0x219e08f81b10241 0x4b2434c2df0739 0x1ac189486b8206 0x20ac250486d8576) (w 0x21be1fa87329057 0x21c61b987ab06f1 0x72237fc6ff07c1 0x77c36b48738352)) (q (w 0x21de178833690eb 0x4243cc4cb06f1 0x80c23e487b8142 0x217e42f831290fb) (w 0x1956189865506f1 0xdd443fc2c90581 0x5d4112488186f6 0x221624084be9107)))))) (q (q (q (q (q (w 0xf82443c16f0429 0xd3c1bc417b82f6 0xf7a444c2bb077e 0xae41f0488b85aa) (w 0x223e15c817a911b 0xdea448c17d1039 0xbe419c489390f2 0x1c8432a875c912b)) (q (w 0x7a435846558572 0x226615c83de912f 0x226e16a82cb06f1 0x11e0d481b5008d) (w 0xdec1ba802110fd 0x7c01083e090ff 0xaa433a8574913b 0x22861f683dc913f))) (q (q (w 0x222a451c40705d5 0xbd420a42b38566 0x164289488b881e 0x1df42f248a580c6) (w 0x18c09748a78bea 0x22ae13985509153 0x22b62de81450a1d 0x22b2457c41f081d)) (q (w 0x18c2dc466b8cd6 0x147c0f085c4915b 0x22ce0d281c69163 0x1f7a45ac48109e1) (w 0x1f7e0e481c70076 0x98c12e84ab0409 0x98c43187de916f 0x98a45dc18d1173)))) (q (q (q (w 0x77c3ef48bd831a 0x11dc3ca848a917f 0x1e5618f83b888ef 0x23060c6871504c5) (w 0x230e18f83230bdd 0x23161d283a70ab9 0x1492463c41f0dad 0x14ca464c55b070a)) (q (w 0xfda465c601070a 0xe9c2a3489b9136 0xd1444048cd8b4e 0x23460b98226919f) (w 0xe6a469c4ad10c1 0x127c3e148d5874a 0xeac30148d78a02 0x17c246cc8c50a9e))) (q (q (w 0x23641db47198e32 0x224e255889291b7 0x237612e80a1116d 0x234a46fc3230f65) (w 0x66c20a48d38336 0x1f3623f87cc91c3 0x72a374c8d90dd1 0x239644e88e382ee)) (q (w 0xbec16884430669 0x7401181ca91cf 0x87c475c87b11d3 0x12a41e248ed844a) (w 0x22ba477c4130822 0xb541fa48f18322 0x1e9a479c4a3094a 0x23cc24483590556))))) (q (q (q (q (w 0x23d615683368f4f 0x23de0d481af038d 0x3d2234c4690789 0xfb422548f9805a) (w 0x23f619982ae91f7 0x192224fc49f0f3d 0x1daa47fc2d50592 0x1dae1e084a90f0a)) (q (w 0x1e1620e83ef055d 0x1ac2480c043022d 0x8f410f4903847a 0xb4616883f8920b) (w 0x129a483c1b30dad 0x2a41034909847a 0x1e32486c46b1217 0x71a487c3730596))) (q (q (w 0x2841034911807a 0x2456112821f1227 0x19e248bc1db0521 0x24440e54679833a) (w 0x245412c821e9223 0xaa417586389233 0x247609a87a49237 0x3ec01382cd005d)) (q (w 0x514096491f86f2 0x248e17d84129243 0x93a492c1010311 0xf1a493c26f0202) (w 0xa743d543c7853e 0x1fc603687f08f57 0x1112407c4ad101d 0xecc39044458952)))) (q (q (q (w 0x1e0614d87808e43 0x201a126c29d0499 0x12ac1e14807895a 0x140e1d985028787) (w 0x2222436c3b310d9 0x64441c48898766 0x234606588d09253 0x13522b5c3b30ad5)) (q (w 0x12e419544d58766 0x224e25c88928657 0x1b02331c0090cc5 0xf3c27d46c18766) (w 0x13ee256880c879f 0x1952406c3b3113d 0x12a43db46558766 0x20a600488288f6f))) (q (q (w 0x1e21f4c3cb07d1 0xba203bc077000a 0x1e6206840f008a 0x1dda44fc38b09a9) (w 0xecc414492b82a6 0x1f9e00e87e69053 0x712496c1731039 0xf5c0bf41c5834a)) (q (w 0xc7c291492f804e 0x6a40e349318bea 0x34007868e9267 0x24de20581c8926b) (w 0x5f2174c2f105d1 0x246449cc207000e 0x24ee16083789233 0x89249ec1750dad))))))) (q (q (q (q (q (q (w 0x5d4479493f803a 0x250e053847c9283 0x1d5649a81ff0ea9 0x1f7a49ac9410449) (w 0x10241e349458082 0xf743fa83f8928f 0xfe61f684a287bb 0x218a38dc71b0d6d)) (q (w 0x6440e347f5831a 0x252e13a86ac9293 0x57a16cc2d90061 0xec45b494d865e) (w 0x25460f48902929f 0x11624a9c0c70441 0x1c08849558752 0x25660ba83dc92af))) (q (q (w 0x12224adc1db0d61 0x1204314495d86a6 0x10c088495f8c5a 0x21ba4b0c86304c6) (w 0x66c45c486f86ba 0x76c45c4963895a 0xa7c14d84fa92cb 0x79c13a828889f7)) (q (w 0x259e13a828c8513 0x98a4b4c3b31015 0x43412e496b84f2 0x324110496d84ee) (w 0x25c60d1828e92df 0x103a4b9c36d07c1 0xb243924975895a 0xb261ba837b0d52)))) (q (q (q (w 0x122249fc01f127d 0x77c0e3497783fa 0x25ee0fd896e92f3 0x25e2207c1af081d) (w 0x5d410f497d82ea 0xe6c3e684b492ff 0x1e4e3c989088f9b 0x128c3c4c789094d)) (q (w 0x1f6e24087da9303 0x185a4c1c3b30bc9 0x153a4c2c4350862 0x4b433389878202) (w 0x179c16f85f69313 0x261e08589869317 0x71a16fc2df0ea1 0x8424c6c16f030e))) (q (q (w 0x12e4394498f83e6 0x264608185468e53 0x145a4c9c6670d15 0x21aa4cac13d0282) (w 0x164490499780b2 0xcbc22849218216 0x266e1ac848a9333 0x2676116813f04fd)) (q (w 0x267e06080c50021 0x13f24d0c059025d 0x8240fb848309b6 0xb4c03f802e83ef) (w 0x10dc21885ec80ff 0x120e005820285a7 0x136e12f8217038d 0xa7c14e82a70ed1))))) (q (q (q (q (w 0x1da60f3828e89fb 0x4b24d1c17511ed 0x269e08589a580b2 0x24523bdc3830ef5) (w 0x5c0b249a988aa 0x59616e8750802f 0x722378c06b0de1 0x26b638389ab833a)) (q (w 0x722364c0650d91 0x1c442e49af80de 0x26ce0e784c49363 0x23ea4dac65f089d) (w 0x42c12749b78352 0x26ee117867e9373 0x12f24dec0550395 0x6b408e49bf817a))) (q (q (w 0x270e00f817e9383 0xc42268c4d10985 0xc4231cc639112a 0xbfc157489585c2) (w 0x20224e2c44f0dbe 0x7b44cc48098952 0x271e08086f29333 0x2ec4df49c984de)) (q (w 0x26fe1ab89c48177 0x1f361d2810b0f99 0x72a4e2c3a508b1 0x272e42081751366) (w 0x1f324e6c26d1389 0x104a08ac10b022a 0x20923e6c1a3035e 0x209622784510846)))) (q (q (q (w 0x209447ec33111f9 0x2746028808c939f 0x220c10f891111d5 0x244447648eb82ea) (w 0xfbc199845091db 0x274e136825087df 0x1f324eac0630ccd 0x1b6430b49d7807e)) (q (w 0x17c2332c6650db3 0x18024ecc623085e 0x20124edc633074a 0x277625c88058332) (w 0x277e0d981a904c5 0x72a4f0c42d0c49 0x1c447149e380e2 0x27961d284b491c7))) (q (q (w 0x1882139c2730a99 0x6ac47d49e7899a 0x273a4f5c1b313d3 0xe942dd49cf83d6) (w 0x27be03881cc93db 0x17ba4f8c4250bf9 0x14724f9c42f084a 0x230e4618513063a)) (q (w 0x27d621b84350bd5 0x17924fbc35d12ed 0xedc1dd83a5063e 0x6340ee81c893f3) (w 0x1c043f4852893f7 0x1c0438e852c8fd3 0x1c761f684a68e03 0xfe4253835912ed)))))) (q (q (q (q (q (w 0xc7c28a49fd87da 0x280646183ba93ff 0x1ed2501c8c30771 0x10ac2f747b5873e) (w 0x22940964a05886e 0x28261698148940f 0x282e31683a50bf9 0x283629183a50a29)) (q (w 0x277a507c06310d5 0x21ac2a449df8972 0x144a508c5bb115a 0x442509c5b903a6) (w 0x285604581118076 0x17f250bc0630259 0xdda50cc5570206 0x10dc2f34a1b8582))) (q (q (w 0x7f41e08476943b 0x10dc0a44a1f8972 0x287c3ee85f09443 0x17d416984350bd6) (w 0x288e2f989830a9a 0x1d62512c6670bfd 0x198649381ef0cc2 0x16d2513c54f0c06)) (q (w 0x6ec2624a298efa 0xe942da4a2b8cce 0x28be4ea85f6945b 0x10dc4c18a2b0be9) (w 0x199c2dd4a318766 0xbbc27a4a33915a 0xa641ed4a358962 0x7ac4e84a37853e)))) (q (q (q (w 0x28e60a3812e93a3 0x255a152c2a50759 0x69c08e4957800a 0x28ee25c827904c6) (w 0x15e62bc8877089d 0x21de0028007022d 0x28f631d83c10dc5 0x1f9251fc32f13a1)) (q (w 0x42c2c347e583d6 0x290e029811e9483 0x1a1c11487e51425 0x17ac50282d307da) (w 0xecc0a48437086a 0x744083812c8fcb 0x17d4083c14704e2 0xa0c0dd8a39017a))) (q (q (w 0x51c2c6822f04fe 0x17a42b085cb1306 0x2f621b83b30be6 0x8a436e80c30d89) (w 0xb4c51188070506 0x10dc1d984350bd6 0x7460a387170292 0x41c000816908b5)) (q (w 0x12d442284d90902 0x211424084cf02d6 0x287c1d282350be2 0x8340e881bb0bea) (w 0x17ac3f285f3017a 0x260c2e585610bd2 0x10dc21a843105a6 0x92c1d981470292))))) (q (q (q (q (w 0xa7414c83768003 0x28c42d140bd816e 0xecc0a38149086e 0x9b430140018002) (w 0x5a60248088820f 0x40a483b31439 0x5ae4bb84a48003 0x21820e8c42f0c0d)) (q (w 0x12e441942358972 0x17b420c85ee88b7 0x163411785f2899f 0x1c5e1d384cc8dbb) (w 0x17ea3f2c1b30895 0x52a422c627074a 0x143a430c29f0536 0xc5c18f844f03d6))) (q (q (w 0xecc00086bc9427 0x287e09d85488003 0x1a1a511c13b0a8d 0x269c28946878482) (w 0x18c09d8988934f 0x28c62d285e50a9e 0x28e609d81450a0d 0x28c2522c15d051d)) (q (w 0x20c1804a4790d6 0x199c2da4083810a 0x31c07c89528603 0x29260ae881881f3) (w 0x1a5a525c0630b45 0x10c40a44a4d82b2 0x294643585a4949f 0x4ec3ac4a538a8e)))) (q (q (q (w 0x107c2bc86ea94ab 0x262452945798972 0x291e523854694af 0x1abc2a689c90be1) (w 0x260a4e4c1a504f6 0x5742a688a510d6 0x2724147813302b2 0x17d42f581e9083e)) (q (w 0x10dc21a85a30b1a 0x27260008a090292 0x27264e48a050291 0x296613b8159051d) (w 0x116c4b088090dad 0x12e413a8195083e 0x7a452c86b10482 0x116e4e480011412))) (q (q (w 0xa2c0ca89610f99 0x258625c840304ea 0x116e0a4845b1409 0x15422bcc1ab0af1) (w 0x29242bc49c9826e 0x4504845b0476 0x5740998a028af3 0x179c214860894b3)) (q (w 0x5643748a5914b7 0x8ec2bc81ab0522 0x15322bcc00108b6 0x29662d185f5124e) (w 0x5244a981ef086e 0x116c11d85790e9e 0x8ec50489610002 0x17da000c00108b6))))))))) (q (q (q (q (q (q (q (q (w 0x1da222dc517106e 0xecc000457984ea 0x155c33085ae8003 0x289c2d246618c5a) (w 0x51c0a0852c92c3 0x5040f38504944f 0x79c0af4a5d828a 0x2986145828d14bf)) (q (w 0x298e0a0813b0a49 0x299629883850be5 0x16ca533c15b0ed1 0xe142824a69870a) (w 0xee4532831f0a42 0x299c5064a6b876e 0xc7e1dd83b7063e 0x168a4d3c3b3134d))) (q (q (w 0x299c4d38a6d8766 0xe1431949a7863e 0x299c5354a6f8a82 0x269c1d98a6f074a) (w 0x269e11e81b90002 0x2322523ca4b148d 0x29a429547418e82 0xc5c3e986409497)) (q (w 0x29ac1dc84cd082e 0x292c1d98a650e82 0x453781b90002 0x1ba41db86e90372) (w 0x1f4e11e89a70e83 0x1dfc4d3ca670a29 0x232c46d87d31306 0x8f40dc80010fa6)))) (q (q (q (w 0x4cc52e828e8eff 0x6e4000877f0fa7 0xedc1d289308eff 0x10ac31649318776) (w 0x7a446183b9074a 0x260a534c3b314bb 0x7a42fe49ff93fe 0x56c5348a718856)) (q (w 0x1dfc145828d0266 0x1dfc146828b14be 0x282a3bfc1b90002 0xec61db8a0d0762) (w 0xa2a505c15b14c1 0xe945374a5f94e2 0x282c52e4a6194d6 0xa340dc800114be))) (q (q (w 0xeea505c3b30516 0x1f44d349ff93fe 0x232c1db89ff11b2 0x282c11e81b90002) (w 0x269e530893080fb 0x23141d2831f0be9 0xb6450a431f876e 0x6a40da895710c6)) (q (w 0xc5c2b7844f13be 0x13341dc864103ce 0xc7c5338a65118a 0x425c807d134e) (w 0x282c11e877f0372 0x6e400087d30766 0x1f413d896080fb 0x18404b8002836b))))) (q (q (q (q (w 0x249c52a84e700ba 0x168c2a683810cce 0x17a429885610b96 0x198426683210bea) (w 0xee418b82c3089e 0x23140dc8001076e 0x9ec0d581b3036a 0x232c46d405d80fa)) (q (w 0x9ec3a081b90002 0x25e4a6844e80c3 0x1720dac27b11b5 0x17603e82750766) (w 0x17411e827500c1 0x9ec531405d80fa 0x1f40dc800100ba 0x18626685fc80bb))) (q (q (w 0x1f65328a0f1191 0xee4532831d0c81 0x504282431f876e 0x133c25b4321828a) (w 0xecc51943818bea 0x6e40008a270b3e 0x27b42e445cb80ba 0x284c40f89de8cc3)) (q (w 0x22b41dc84cd0b86 0x289c33083b30b72 0x172c02e81b90002 0x48c1af80b280bb) (w 0x56c40c45cb823a 0x1d0631f85e48cc3 0x56c3fd477f8b46 0x9f402e84ba8fa7)))) (q (q (q (w 0x2066454877e8ff7 0x1743b2481f8282 0x3fc09548ad84fa 0x255e1ac8374918b) (w 0x8941bd80271101 0x277e1cf831e92c3 0x1ee4251838b07e9 0x6b409249ed847a)) (q (w 0xc7a4ffc27b0516 0x56c503431f8dd2 0x281e092812701fe 0x282e525863f1195) (w 0x79c0458051063d 0x180c46589f8941f 0x269e53589a7141a 0x269a4fcc3ad0249))) (q (q (w 0x284e13d828f02b6 0x1ba452384211461 0xc043014a158282 0x9ec14389c08603) (w 0x28c605b88189383 0x9ec2be4a338442 0x50406789a68afb 0x11c441d87b8948f)) (q (w 0xf5423d483b88c6 0x12641ed4a5d8946 0xf5c4844a5f86e6 0x29742308a5f06da) (w 0x118641d8221120a 0xdea4b9c21d12e5 0x128c4b9822507ae 0x118423784650f72)))))) (q (q (q (q (q (w 0x50451944619076 0x20ee0a08a308947 0x25ce0f487e50515 0x281e13d804d140d) (w 0xd6c1ab8973063e 0x1b0c15a83d7072a 0x20ec112837b06ea 0x128c0ff84710f3a)) (q (w 0x1740a080cf08c2 0xf82251c7fb04fa 0x19ca3cec21b06e2 0xe54157837907ae) (w 0x281a339c7f303d2 0x5e4008867313be 0x2854059879d044e 0xcec1a2833f08da))) (q (q (w 0x1740a080cf053a 0x128c11e87fb04fa 0xe541ac847a8ce7 0xdec1ba82b507b2) (w 0x1740678673044e 0x8f440f80b704fa 0x284c46d43d98946 0xf741ba837d03d2)) (q (w 0xf642378471042e 0x128c11e881f016e 0x9f402e8141019e 0x6d414543d98ff6) (w 0x1ee44f681e906fa 0x6e411e879108ca 0x128e1ec87fb0282 0x11c440f80b712c1)))) (q (q (q (w 0x9f402e81b90f22 0x291a339c3d90ff6 0x9ec4e0828f02b6 0xcec19f8a150166) (w 0x1ce400388770e46 0x17406781b9044e 0x207c05b83d904fa 0x1b32339c4a30ce6)) (q (w 0x283a366c1410cbe 0xab43668a47066a 0x6c15b837d072a 0xdec1ba888110fe) (w 0x207c05b867308e2 0x33c3fd83d90946 0xf6613e805d0282 0x128e2da810b0c05))) (q (q (w 0x19ce13d81b3012d 0x27b40f484d70522 0x1fec230879108ca 0x118613e805d0372) (w 0xe1432084250c49 0xec60a080cf0762 0xedc5258a551191 0x1e762be86cd8dd2)) (q (w 0x20ee0f4827b0515 0xc5428a81650a19 0x1ba4097805500b2 0x11b43de41658282) (w 0xb4437687c30c8e 0xae43b081651076 0x33c0dc8791043e 0x1fec1ec827d00ba))))) (q (q (q (q (w 0xcac1fb89729077 0x874237888d0762 0x9f402e87651076 0x33c1ec84610ff6) (w 0xbd4227483b816e 0x7b4360c6c109a6 0x33c3ce487f865e 0x118441d80b70282)) (q (w 0x2832230c3d9019e 0x11c43ae479d80b2 0x11c425d483b8976 0x89441d817d077e) (w 0x1740dc84610442 0x492230c3d904fa 0x134095896181fe 0x5941ad835704f6))) (q (q (w 0x127c159887f072a 0xf7c23683c90f7a 0x33c25d82b9111a 0x118410d823d0282) (w 0x1d9405b80c90196 0xace1ec827d00ba 0x1ea21ccc29d0731 0xe6423d837306b2)) (q (w 0x231402343598d6a 0xc1c00881e90dae 0xd6414c87530616 0x50419583f71332) (w 0x11dc06480cb016e 0x8f410c8765052e 0x240417889f8808f 0xcae17c83ac860f)))) (q (q (q (w 0xc1c18a803b024a 0x11ec14e8011009a 0x1bb424580b304f6 0x33c0dc86b502ca) (w 0x50406786cc82cb 0x9ec0268124860f 0xd7437680110ec6 0xdc423d848b06c2)) (q (w 0x59605b81650532 0x5941acc15b0f8d 0xacc14b8047060e 0x2dc10c80cb0192) (w 0x1d94230823d0372 0x11e1ec827d00ba 0x21fc1cc8761044d 0x1d943ae883b0572))) (q (q (w 0xaec1cc876082cb 0xace1138739077e 0xdd41be865f0ea5 0x226c4cc82b308e2) (w 0x5040dc84bb02ca 0x11c1ec827d00ba 0x1e820b2c461047a 0x1d7415c880d08da)) (q (w 0xe52159c7650976 0x222403587291236 0x89c39c8477000a 0xd6446d4307852e) (w 0x11c41ba837d0733 0xb5c1bc446d8976 0xc1a00dc0310036 0x59415983b108da))))))) (q (q (q (q (q (q (w 0x1740dc8765008e 0xf640a080cf04fa 0x1432018c461047a 0x4ac02c85150216) (w 0x32c1e44047825e 0x1d6c01841658192 0x1e4a018c27d00ba 0x281411e82b387da)) (q (w 0xa7c41343078062 0xfb40fa87e31212 0x1a4c31f868a83eb 0x2cc17c89fe8763) (w 0x1a5c19c86ed02be 0x134c39080670076 0x227c0fa83b105ce 0x504067896f060e))) (q (q (w 0x8f40dc87910062 0x1cc41b6890883eb 0x12bc3fd430787da 0x241401181f507b3) (w 0xc448980b70062 0x11863b3872083eb 0x1e4440f83b105ce 0x2dc06580c90372)) (q (w 0x101c23043b18282 0x5040234461911a 0x1014281446d816e 0x7b44cc86d707ee) (w 0x12ec40f846108da 0xc7a202c0b70282 0x118431d431f86b2 0x86c20284bb1032)))) (q (q (q (w 0x9f402e81b90762 0x7d60fa80b70282 0xa2c148827b012d 0x1f0c35a84470886) (w 0x9f402e81b90572 0x8c01883c7019e 0x101625784ba8763 0x7d601881f507b1)) (q (w 0x244a1ecc3c71119 0x24620fac1f50062 0x135a159c23d0566 0x6e425d82b303d2) (w 0xdea159c23d0442 0x1e4c10383d70152 0x88411282b30f4e 0x8f43c942b3847a))) (q (q (w 0x9f402e82b28887 0x1186054875c8567 0x25cc054866f06f5 0xacc13e805d040e) (w 0x7d411082250062 0x7a420f89b488db 0x89c054837506fa 0x7d413e805d103a)) (q (w 0x1c0a281c1410062 0xae43b08379069e 0xd1a35ac6a90eba 0x5f400387231112) (w 0x1b360dc89a70d6a 0xf54043803f0821 0x107c0db844b050a 0x12e0f6804b032e))))) (q (q (q (q (w 0x19bc157834106f5 0x107c227844b0662 0xfbc00d804b0022 0x231c0f686a902f2) (w 0x17428186cd03da 0xc40fa82b304fa 0x6e23680cf0282 0x1012025c8790e45)) (q (w 0xc413e805d0036 0x65e18f89a68037 0x16cc31989270ab5 0x16bc33385fc836f) (w 0xeec506832300b2 0xdf446d8359076e 0x207411380a906ea 0xc40fa827d00ba))) (q (q (w 0x65a142c01b0282 0xc40fa82b30036 0x134a0cbc0cf0282 0x15ec1a784070c8e) (w 0x65c3ae82b906f2 0xacc13e805d0976 0x6c067803103ea 0x1c013804a832f)) (q (w 0x6e4142819702fa 0xc40fa827d00ba 0x6e0dc801b0dc6 0x1e82025c2e70ebd) (w 0x65e15c857b1022 0x8f44fe83070441 0x5041cc89a683eb 0xc440583c703ea)))) (q (q (q (w 0x33c00d827d00ba 0xf6410d83b0850b 0x9f402e80311016 0x1ad411242b38036) (w 0xacc35a888c860f 0xf1c0dc828510fe 0x9f402e80311016 0x1e7409742858036)) (q (w 0x50405b8399076e 0x226c0f48450863f 0x25441dd8317063e 0x50413e805d050a) (w 0x15f446d42858036 0xcc611e8a01063f 0xf5c0fd88930975 0x8f42218221044a))) (q (q (w 0xbe417e89608733 0xce413b812b0166 0x1a5c3b0815f0dda 0xae444680c9063e) (w 0xe6405b83310ce2 0x6e411e880b078e 0x281218fc27d00ba 0xf1c0cb4331850a)) (q (w 0xc7c19883999016 0x504067827d00ba 0xc7e142801b0062 0x18ea198c23d0f4d) (w 0xa1418f83b18372 0x23241ac89a6850b 0x504532806310d6 0xde2067c0cf1196)))))) (q (q (q (q (q (w 0x33c15c887f0566 0x6c40583c703ea 0x174018828506fa 0x10d430e40cf84fa) (w 0xe1400d80cf12a2 0x7d650280cf850a 0xae43de83530fdd 0x9f402e823d094a)) (q (w 0xc7e15c83788567 0x1740fa82b30731 0xdf400d803104fa 0x33c31d80cf050a) (w 0xa6c32b401b8372 0x33e15c87210063 0x14ca0fac8cd0b49 0x1df429942859242))) (q (q (w 0x236a159c01b0a82 0x6d615981b50e9e 0x6d4159c1330d2d 0xc60188314836b) (w 0x4cc1ccc6950e5d 0x14ec212853887b3 0x101e1f6890887df 0x1414330887f00f9)) (q (w 0x14ac29989210566 0x254c238837480fb 0x1d9403e82b3818e 0x9f402e84bb0036) (w 0x1f60da837d080e 0x141433084f11191 0x14fc29984811242 0x11b629585410a7a)))) (q (q (q (w 0x2454281c0c7123d 0x2962323c37d02b2 0x254c11286b503de 0x29243238437018e) (w 0x17400d81b908da 0x6d41be840704fa 0x10ac29d407d80fa 0xdd2203c01b00fa)) (q (w 0x11b606389531216 0x101c1be827d00ba 0x2d2323c8ad036a 0x254c1ba80f706aa) (w 0xbc07c40b5818e 0xcfc28182b502b2 0xfc41ba822506f2 0xbe1be83ef018e))) (q (q (w 0x101c0ae857d0169 0x6c13e805d005e 0x191c03e81b506fa 0xdf423683ee805f) (w 0x6d403e8647005e 0xbe00d827d00ba 0x89403ec02702f9 0x24e448a40b586f2)) (q (w 0x6e445681b58f22 0x249c2a942b5805e 0xad44c243ef8c3e 0xa14282402f805e) (w 0xbc11d852b06b2 0x116429e42858036 0x4040c485390eca 0xa1429283ab04de))))) (q (q (q (q (w 0x8f429585410a7e 0x9f402e802f0476 0x18fc2a7402f8036 0x10c429c41898eb2) (w 0xbc13e805d1016 0x31c183401b8036 0x202c37182d31492 0xbc13e805d0372)) (q (w 0x2d2142c01b0476 0x1ba41db837d018e 0x100c13e805d0372 0xa14017801b0476) (w 0x2d40998966816b 0x6e017801b0476 0x1162017c6f50bf9 0x11bc44e40b58756))) (q (q (w 0x9ec35942858976 0x6600c807e856b 0x13d203fc3b3019d 0x50c4d040cf879a) (w 0x65e1d98196860f 0xeae1e084a908e9 0x1dc21e6c2cf1069 0x4ec43543f18276)) (q (w 0x101e15588f48807 0x11b63f3802110f1 0x17da082c1051099 0xa7423a44f189e2) (w 0x140e0fd896c89eb 0x422bec80b0dc5 0x10cc2f7464783f6 0x22e230cc6350c32)))) (q (q (q (w 0x13ee256819b09f6 0x18d60ba86bf11d5 0x195e11d86ad0291 0x1986311842d0c35) (w 0x19c6313842d0c3d 0x179a34ac6610dde 0x17d234bc6050866 0x272428b46b58866)) (q (w 0x1d9433246cd9472 0x1a7613d869c8ddf 0x76c0ba88b3051d 0x78c48386ac8deb) (w 0x16b421685aa8e47 0x17e421685fa8e5f 0x23a414282268ebf 0xa160f181750396))) (q (q (w 0x1542391c7230291 0xa9c3d44761826a 0x86c36147638532 0x1dc63658071038e) (w 0x17e23c9c80b0cc9 0x23242a8479d874a 0x1ea646f850c8f43 0x1f1e47781bf0621)) (q (w 0x17e21d4c3a90969 0x17f23f3c553116a 0xea62ab826f0752 0x1f9e30d87e70b55) (w 0x109c4af83a90b5d 0x187a1d4c7930fce 0x1fee31687e7884e 0xea633287650752)))))))) (q (q (q (q (q (q (q (w 0x203613d81db0515 0x17e440fc3a50871 0x186c302863d106b 0x21e60ac883b884e) (w 0xea443c869d0c75 0x224e3be85fc90f3 0x4cc0ac86090c82 0x22b448b81b4915b)) (q (w 0x190424a48ad8f26 0x257c456823b0452 0x1d943fd83a910f2 0x109c30e43a98cca) (w 0xea61d488798c56 0x15442d389250c0d 0x14344cb85a4915b 0x11bc1ee48b38a8e))) (q (q (w 0x1562464c175043e 0x183a466c53d026a 0x52400d8765115a 0x181c2128608915b) (w 0x6c215860891bf 0x76c0e348f58292 0x256425d83c70812 0x102647a83a902ea)) (q (w 0x1bd4143891102c9 0x102423788c9044e 0x23d40ba84bb12b2 0x6c30642878752) (w 0x183a204c5830753 0xfda2c2c5850036 0x25c22884230aea 0x26140a443f7929a)))) (q (q (q (w 0x202c00d86e68aeb 0x120427846f58292 0x169c2c2860b0aa2 0x13c637a81490036) (w 0x1642c2c6670bed 0x23260ad85a70a2e 0x1bd40a4801b09e2 0x13c2204c4090266)) (q (w 0xea41438409056a 0x232445643a98292 0x10260a4801b0266 0x1d6c20482b51159) (w 0x8821d4c2870752 0x31c11d865704b2 0x202c0f183f68813 0x10b421785ea87ef))) (q (q (w 0x17b4219861689e3 0x10241fb84f189e2 0xea425d880b0372 0x43c12e43f7850e) (w 0x5cc10b877100ea 0x56c0e381c90a06 0x1ab436b83f70352 0xa1c1d481e304ea)) (q (w 0x187a1fbc2870fc2 0x231c20244098d6a 0xfdc14383a903c6 0xcfc4ab847a87ef) (w 0x226c2288675055e 0x24cc10d82170d52 0x1c8c14b88750846 0x78c0dc83f70eca))))) (q (q (q (q (w 0x1d21fbc2870752 0x12ec4a3888d113a 0x1d41a285268a07 0x20428182850022) (w 0x6a40d2844f051e 0x71c35f81cb1222 0xea40f183f702ea 0x1cc18a4285850e)) (q (w 0x2414c800d0536 0x16bc21385aa850f 0xfde21386048753 0x261c12745038c12) (w 0xa8c14e87628a4f 0x16ac1f285b08547 0x16b232bc5b50b5e 0x7fc4b746758cf2))) (q (q (w 0x1bd603289aa8d6b 0x1c8e31e84270c81 0xf962e483e50b89 0x170a0a8c1510a1d) (w 0x27921f2c5bf07ca 0x257c2fe876384da 0x8e434047718c5a 0x7ec0648738915b)) (q (w 0x231e08788da8e73 0x1bc0e481af11dd 0x187a464c19d05ce 0x14ea41dc4271076) (w 0xf9441d862d115a 0x1bbc14287230cae 0x31c36147238f26 0x187c41a861a9077)))) (q (q (q (w 0x195c1f28771084e 0x20721f2c2850f26 0xaba32bc2270152 0xac436181710da2) (w 0xf1433286191192 0x31c1be83790546 0x1bbc31d83e50e46 0x18b40a3889287cb)) (q (w 0x191c13046ef8b86 0x1c8e03387ca84c3 0xdd20a8c1510a59 0x31c39d477186fa) (w 0x31c5054793813e 0x20ec39d47cb816e 0x20ee0ab811c906b 0x224e0cd81fb04c9))) (q (q (w 0xa0a464c0550cd1 0x42220c3bb0882 0x51c50f49078546 0x242e0a385b89213) (w 0x1a3a489c1470b7d 0xc941dd4917828e 0x139c274800300ae 0x5424b83e709c2)) (q (w 0xe8c11c86690c7e 0x1352001c3b70742 0x3c32582af0fae 0xf9443c401582e2) (w 0xdf441f878e87cb 0x18042d9810b076e 0xf9c1d2863287cf 0x2ac075824887cf)))))) (q (q (q (q (q (w 0x7fc1a286b50fae 0x266c23d40ab8192 0xd861b081248493 0xd1c155834f1275) (w 0xedc1d2867089ab 0x1b2e0ef86ca89cf 0x24662df842d0b81 0x17b248dc0651091)) (q (w 0x247e21684330d96 0x185c21786cb0bd5 0x202c1f28575123e 0x247e21a85f88d97) (w 0x1ce63658739120d 0x66c20a829b0021 0x13da449c4ad1126 0x19da492c4dd085a))) (q (q (w 0xd0448c8283039e 0x1a541be837506f2 0x226c4bd82290192 0x1ce444989070192) (w 0x1b2c1f28285078a 0x135444046778eb6 0x524515861e89ab 0x52421a85bf0b56)) (q (w 0x1b2e33b82850d2b 0x1ce6037818f1071 0x226e21684330bda 0x185c21787390bd5) (w 0x17ae1f286cb1136 0x1bc18883b50821 0x14f21dac19d05ce 0xe14537852d139a)))) (q (q (q (w 0x135406389311496 0x17ac0ce891b076a 0xf9414283c50d96 0x14e22f5c00b0cee) (w 0x1e3a30bc63d085a 0xe9430b80c70216 0x139c338838506fa 0x17ac3b286770e5e)) (q (w 0x17ae12487d689cf 0x1a3230bc9cd0ce1 0x1a3c34984e5139a 0x1c643b185b88e73) (w 0x185c48c47638bea 0x5438188948c2f 0xc02a854102e2 0x1854049843b0602))) (q (q (w 0x1d8c001c5e10ace 0xe9430f85c90866 0x28a41518617076e 0x1df43184093850a) (w 0x241c1f286770126 0x107c226409389ce 0x106c21685ad03be 0x1b4400a43018b56)) (q (w 0x5220dc52d0b72 0x273453785f50d9e 0x187a20dc3850836 0x106c21985bf139a) (w 0x106e1e282850c2e 0x106c2e2867f0c61 0xc0411483e5050a 0x2a432b896f0cde))))) (q (q (q (q (w 0xdf43b883790682 0x19dc48380c90126 0x24e1f286cb09ce 0x241a180c77d0b91) (w 0x139c04980ab8156 0xed42f24093850a 0x21d220dc75f0866 0x247c0a4444d883e)) (q (w 0x17e420d868a89cf 0x1d7a20dc3e5078a 0x24c1f284e7089a 0x16ac21985a28127) (w 0x19de054879a8c2f 0x236a365c703061d 0x231c04946cf821a 0x1b4436789068da3))) (q (q (w 0x1f7429646cf8126 0x14cc537853d0f42 0xa140878375018e 0x1b3c1c2837d0126) (w 0x1b443c983748da3 0x1b3c1c2837d0126 0x1d8e02088be8da3 0x1b4414e80a7106a)) (q (w 0x15d404986cf070a 0x1f2c26a46cf87ca 0x1016367840489ab 0x1012367c7390d15) (w 0x1a5427346d19016 0x106a273c2850da2 0x139c48d83b51262 0x10141f280410016)))) (q (q (q (w 0x18f220dc093078a 0x52444880c7086a 0x139e368841b0016 0x106c27383b509a9) (w 0xf9420283c50016 0x194413f441b8da2 0x16ec30185a504da 0x187c00185b489ab)) (q (w 0x10141f283010efa 0x27c4408303001e 0x1b4420d86cf014e 0x27c26a8093050a) (w 0x24c14286cf014a 0x241a001c41b0da2 0xe143c98771014e 0xe049841b0006))) (q (q (w 0xa8c0498763120d 0x17aa151c3e50aea 0x24c15180a5014e 0x250a049c2970006) (w 0x1d9404942a3814a 0x54c28240038006 0x10d4489409382aa 0x55614280030292)) (q (w 0xeb2180c32f0e45 0x63c48d44058e86 0x5220dc2850cd6 0x10cc2dc806d0c86) (w 0x289c48b866b1232 0xc0aa89130836 0xc0a3828507ca 0x187421a85828007))))))) (q (q (q (q (q (q (w 0x51c1f340158006 0x9b408a41558c02 0xed61da89e0822b 0x18741da84330be5) (w 0xf141f2801509de 0x5542e343b58006 0xed43ad8003050a 0x2c44989e082ab)) (q (w 0x9fc3e8824e876b 0x16cc085863304da 0x51c30e80c9076a 0x540aa82850b8e) (w 0x2ac0018601078a 0x560aa800b050a 0xefa055c1731361 0x5560038889068e))) (q (q (w 0x88a127c00708d9 0x223423983df093e 0xed601f83128447 0xc3a1efc1db0d35) (w 0xdca1f2c2990536 0x3e21f3c29d0532 0xf2444640f9847e 0x106e15c850110e2)) (q (w 0x263a236c1f30df1 0xb9c20d44738172 0x1cda24fc56b09a6 0x1cfc25044d590de) (w 0x139e101847a8943 0x21f2280c2eb0629 0x141614f829d001e 0x18822c1c7010b11)))) (q (q (q (w 0x18f64f985eb8852 0x21c2017c02f0bf5 0x24cc2274643925e 0x8400e83788ca3) (w 0x1a6e16f86028d2b 0x89a367c6270bea 0xdd41bc84710cde 0xb7c345466f8972)) (q (w 0x1b4606584f70d8a 0x1b0c2388729044d 0x1f5c25486d106ea 0x4e428344718972) (w 0x26cc22745078286 0xd441d682f905fe 0x17cc250883d121e 0x16e4298826d1256))) (q (q (w 0x128625c839f0bce 0x170431288ad0a71 0x101c19546d18c0e 0x9b436e87d48df3) (w 0x1c043e784f08e03 0xacc11f866e8e03 0x16e2159c4b9018e 0x146a337c5e70e02)) (q (w 0x17ea380c2df106e 0x19bc3808729885e 0xe7c3a982b30e03 0x1ce60b181330952) (w 0x163423187b90509 0x1dfc05b80b906ea 0x1cfe25584b90a62 0x1d8e303898b0ea1))))) (q (q (q (q (w 0x2e43b9477f94d6 0x1dfc2c785150a66 0xeb439684a48ee7 0x1f3c487835108c6) (w 0x1dca231c7530972 0x56439f8463050a 0x12e41cf81330e72 0x118e25486f9075e)) (q (w 0x19ac37c839f0e01 0x12a421786d08e03 0x2294097472d8566 0x20940ef80b70292) (w 0x243c160835106f2 0x128439687cf07e6 0x1c0423882b3000a 0x1d4c25c839f0cd6))) (q (q (w 0x14d2238c4a90df2 0x11c2190c321132a 0x118e1d78463056a 0x11c6313842f0be9) (w 0x273a231c4a908c6 0x1c063e7890f06a2 0x246c0f28643038d 0x94451581870292)) (q (w 0x42c16f85c104da 0x8bc34046438972 0x17dc2c786010b76 0x19bc38084a90c86) (w 0x12a425c839f0ea6 0x18fc394464388c6 0xd441ba80b70e82 0x12e432182f9075a)))) (q (q (q (w 0x242c2f346438952 0x181c0a385c08cdf 0x1cb60a385ba8e53 0x1ca416f87398bee) (w 0x12a41cf86430cde 0x16ec45685328c87 0xb7c39fc5f70c02 0x1c0415984a90da2)) (q (w 0xacc25c839f0942 0x1c0623186430ea6 0x289c2de813f0a69 0x1d4c15987010e83) (w 0x19bc25042b38c86 0x1e8c368873f05be 0xd741ba878d018e 0xbe419983ad06a2))) (q (q (w 0x12e41cf86430566 0xd6436784630952 0xebc254839f08c6 0x16e413683808567) (w 0xe063b185f68667 0xccc4f382df00c1 0x1ca2231c4a90702 0x19bc39684a185be)) (q (w 0x12a41cf838108c6 0x118e25484710566 0x179c1dc83591185 0x1841cf82de8c87) (w 0x190c1c089e7073e 0x1861d784a9073e 0x144e0a283590a25 0xd6428a46438bce)))))) (q (q (q (q (q (w 0x146a368c2df028a 0xe04368814506b2 0x12a41cf80610c86 0x1861598463075e) (w 0xace2d6842f0b45 0x12ac03084638952 0x12a41cf838080c3 0x152409a852c8c87)) (q (w 0x149609f85248da3 0xbe2dd826d005d 0xdf41db81eb0cd5 0xeb417c839f137e) (w 0x1c06321806106ae 0xeda199c3330be9 0x189a017c02f0942 0x1c04199802f0d36))) (q (q (w 0x1841be84a9073e 0x7a44df43338c86 0x1841ab83ad05f2 0x144c3da469b8666) (w 0xb7c2fe4513875e 0xdf41cf85eb0f32 0x190c199869b0a26 0x118a030c0610952)) (q (w 0x16ba030c0610956 0x4fc2db43338852 0xa9615382a488c7 0x2e431f406180c2) (w 0x17ae03084ba8a27 0x190e15482ab0759 0x24c29a814f0a2d 0x16e421785c08127)))) (q (q (q (w 0x17ec21785e4829f 0x13140e787d88d37 0x26e2380c26d073e 0xd441ae847903de) (w 0x9b438082f9075a 0x1cb60ba86508e03 0x1f52380c0610e01 0x1a02247c3b7091e)) (q (w 0xc6c1a583cf0416 0x9b41dc83b7096a 0xa5c3a183ad05da 0x17942478601107a) (w 0x9b438085f70b9e 0x82e0308455073e 0x16ec2dc82df0b81 0x1282105c39f0416))) (q (q (w 0x1ce4105866f073e 0xbfc202420b8416 0x1b9218dc7b70782 0x10cc2df434b85f2) (w 0x10cc2fc43cf8b72 0xf3c08a84058bca 0x184105831b0d2e 0x1f3c3e2832a8417)) (q (w 0xeb40f4834a8657 0xad2250c2970e86 0x11340a446e58266 0x1cb412347018036) (w 0x20341ac81590df2 0x5240f1832b056a 0x1cb61d782d309e2 0x1cfe00380a11435))))) (q (q (q (q (w 0x1cfc10187b90e01 0xeb41a8835d08f2 0x1a5c0a481e30696 0x184396831b13ea) (w 0x82e125820b0c86 0x187a367c39f0d9d 0x1b3e367831b0866 0x82e10585f500c2)) (q (w 0x18f64f9863d0bd9 0x10a42fe47018416 0xc6c30c472d8bca 0x82e380820b00c2) (w 0x16e236ac0a10da9 0x8fc4a94115822a 0x1cfe26784b08e03 0x1862292c1390a49))) (q (q (w 0xbc1c0472b8e56 0x179c08a85e4805f 0x1d0e51383b6822b 0xdf41cf87ad0a61) (w 0xbc0ef89be8ec7 0x18dc1be839f022a 0x18432183950002 0xbe10583570bd6)) (q (w 0x1caa08ac1590d39 0x408a802f0636 0x18431b83af072a 0x17ac1d682ff0c86) (w 0x11d2017c20b06ae 0x1f3c22482970932 0x1cae3b185e68893 0xe043cc82df0c41)))) (q (q (q (w 0x14cc3d685f685bf 0x112439582df073e 0x18dc1ab83ad05fe 0xe3c1cf837d06ca) (w 0x18410585eb005e 0x18dc3e689be85bf 0x884234893486cb 0x19fc0ea82290292)) (q (w 0x4fc4ce84c50b22 0x16f429a860904da 0xdf41cf83650e86 0xc6c017838f06d6) (w 0x1843c082df081a 0x17ac1d682ff0c86 0x522017c20b06ae 0x26fc0f181d593ea))) (q (q (w 0xb7c18d802f0c32 0xbe10580610c6e 0x18401786cf0be9 0x82e15b8662805f) (w 0x24242de81390aa1 0x7460e885e6856f 0xb7e05780c101e9 0x16f21b2c065122d)) (q (w 0x170a049c09302a2 0xa94017415184d6 0x9ae29286d0805f 0x16ba139c2730be9) (w 0x12c21b5c5ad084a 0x1f3c1ca43818832 0x22f220cc64306ae 0xacc08dc1190236)))))))))) (q (q (q (q (w 0x11a6402866c8893 0xdda292c02f0565 0x1b1415f80c50ff2 0xe7c07f810f021a) (w 0x188413c88bc8c43 0x18861d78061134e 0x190e21787950a35 0x190c310837d1261)) (q (w 0x1f3c292839f03a2 0x5dc2b446218df2 0x1a2413c84688ad3 0x1884234c1e50ad2) (w 0x188603083af0a4a 0x149431084690cd5 0x282434d8061075e 0xeb417c841888d3))) (q (q (w 0xcae1958357071e 0x10662cf81470b4d 0x13c22e5c1630b95 0x112434e446988d2) (w 0x91a224c02f00c2 0xad435881190f92 0x9dc25d800103d2 0x11a422480610a4a)) (q (w 0xcac2504119875e 0x18f423480610232 0xcae02a812c8233 0xafe15f817707c1) (w 0x22e2224c1990021 0x11a613f81cf04ce 0x128617f82f30d55 0x28ea292c44d0c31)))) (q (q (q (w 0x11e4100811b117e 0xeb41a8835f06ba 0xebc0ea819b0942 0x18418d85eb0c2e) (w 0xc6c30c802f0232 0xa0a017c0610232 0x51c306406188d2 0x46e0a385908233)) (q (w 0x17ca017c2a5005d 0x10bc31241d58e32 0xc141dc42018be6 0x32400842a5873a) (w 0xc6e11388d1060b 0xd761fc83ed0f11 0x5221afc7570a3d 0x40409644698392))) (q (q (w 0xa7e14f84f48943 0x6d227ac41f0f61 0x270c0e441b592a2 0x18fc4c845eb838e) (w 0x40c2ff46218256 0x19c413841a8c87 0x1c8426983b30652 0x93e00e824e8cdb)) (q (w 0x1a261d986950835 0x47a355c95d0f45 0xe942ff46cf8092 0x17fc081891c8da3) (w 0x1b4636883b88df3 0x1c662d884c50c61 0x1b4a395c3c707c1 0x6d38192))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(1,74961887318280646809296993),(10,74961887318280648151580769),(11,10847144907794660253719),(12,14026924169),(13,106115153797167),(18,122060287918215),(23,16309264590),(24,8191331766408306016398),(35,837748698682490902),(37,8670969627573507727499),(46,1004403328727646255),(48,619028659444811953929548398624),(59,113261375783055),(60,9224435015574619799756),(62,126457193283751),(63,1040450825162973326),(65,71334740848004539675189385),(73,105563317993505),(75,72846488427326089379152024),(77,8117414157133615882380),(85,113811735830663),(90,4612231017210728382493),(93,14351864157160289263626),(94,14497112087),(97,1040432681274515591),(103,33853944816845430664527938),(120,14564114486),(124,75263602219314245438480520),(130,436899197137412125),(131,49482385825851),(136,85772310036623),(137,12483526811),(138,106114617417881),(140,136347495440417),(141,100059920646177),(164,1425454),(165,137454725906634),(166,616566985867583820107105140768),(167,128656686448704),(168,8855301932278463569979),(170,133054799724679),(178,124806851911818),(180,62870046285209169762017416),(181,75263602219316446341030067),(182,1819509228529057826),(184,122060086124691),(189,8523413684433464967302),(196,85765866651670),(197,262473513392659556898819031050),(203,9150675063626660593871),(218,616567288468572639522354290862),(219,1116994972639232050),(226,851277098341679246),(232,15705161824),(233,292764765259038737),(234,1117025762320228430),(250,102265051127866),(251,36272091640008663909163026),(252,11289920815357093109778),(256,136355147006072),(261,999911280952418439),(273,40380168722265586201373020524677218454),(281,292766414929133593),(282,8670987650768647307402),(292,9150679559528766914738),(294,121510196502728),(295,133055806300295),(304,619028659481759492425294889094),(309,105563586494497),(313,927827290380312637),(322,136354341593271),(323,999912929817378960),(324,869297544769044625),(331,15705358563),(335,137455330025667),(336,14794739153262386675778),(337,1126033512673271955),(338,3579082731498452025370),(345,128656686399546),(346,132504104468637),(347,12886179873),(351,127008761045127),(352,1035941177416278150),(356,999920627405652118),(360,136355549880529),(361,15705161775),(364,128103306305670),(365,8892371093803075444872),(367,7969714102104837218440),(370,1040455772629557383),(372,114912791191690),(373,128656552321162),(384,8892389111500119351435),(386,873798943158386822),(387,35737282199569),(396,1121529913650503881),(397,7158160957199395111050),(399,1040453574210478230),(400,10201727009),(405,9596829722),(408,9187568551774012317879),(409,131953878229050),(419,133055135768722),(421,132505983885488),(428,12953297041),(430,1121529364297343160),(431,8928872712699228979226),(432,74054823978158554413744268),(434,475421870977296535680889659425),(437,131957100331066),(448,563013732679901276),(456,1121515617918664857),(457,1121502421899804825),(460,1121502422436864160),(468,131956831895610),(469,1099011915513651410),(471,1810588),(472,16108011567),(474,8191291231262612177035),(479,115462613680263),(481,1094477525197996179),(482,16242229475),(483,16242262243),(484,124804368777350),(486,136905439715529),(487,126457663193152),(492,1121502422436864033),(494,1117024664487215270),(495,106114617294987),(498,122059751022787),(499,14899937475),(500,299613227610234533880162320418),(501,277330306866276256178634031138),(503,1035913683047768114),(504,53332421091350),(507,15435964512),(508,1121530463808970936),(513,53332421091342),(514,15436726362),(515,117112015798416),(516,15436726396),(519,1126029114626941098),(524,105565598990369),(525,69823657410004893865951366),(528,50583642456123),(540,37783396492999085485949016),(542,1044962121035997319),(544,4169401058205087760416),(545,1121529363693052087),(546,1094503917571219669),(548,7158178969948368552070),(550,1117025214511497391),(556,563016481593065532),(557,648571128201568288),(559,116006195052594),(560,1040445325389774995),(561,107215268880409),(564,96768432914478),(566,4612231017209721741367),(568,15705161852),(569,517946396499173401),(571,1126036262593773746),(577,102266796662923),(583,37783396411922745173442592),(591,71032915298039396319224002),(592,32437740740622),(593,12483264539),(601,134698563895356),(606,14351864145614343323654),(607,544999333096251417),(608,8670969627573977735313),(609,1747451634491129890),(610,562985691509030944),(613,133055471313042),(614,508960090381475872),(615,8855491110951476633678),(616,1328616869145673762),(617,127007553347786),(618,75264561576132710787383496),(619,1121502422705299632),(620,3186995),(621,619026846056127575136335683754),(622,1035908187906162790),(623,14315123807345938333762),(624,14647165200672710262850),(625,14942313105852063088706),(626,1089951383434608754),(627,73753441132041179489550482),(629,1080944184179867760),(630,702641815480746012),(631,1116972981198831736),(632,15705358542),(633,1094507216374653129),(634,1126032413766058186),(635,1053922586415644778),(636,657604719695413264),(637,1058449279075877039),(638,137455598461123),(639,9224462037722206527627),(640,70730351734181820101673098),(641,16108011616),(642,1126033510593151158),(643,85771571175457),(644,9224457533572756660429),(648,9150670554527931367600),(649,409860005374984217),(658,1117021915640873135),(659,85765933981746),(692,1040428282691068039),(693,118761216139399),(695,1085495067505336465),(697,127007485812883),(698,15705358510),(699,9187577545775973195927),(700,106115422748817),(701,9150666051479267909830),(702,131956295033006),(703,6493974576207536177288),(705,9150449851754151936057),(706,52780517818382),(741,475425800392079190192571941004),(757,1035927981665935530),(779,126457663143994),(780,16108011726),(784,837755298705047574),(794,1040432681274704047),(795,121510599205058),(796,72543740526655808182812814),(797,16108011694),(798,16108044494),(799,50031738748950),(800,1117024659184681049),(801,133048557608987),(802,8191286726563405881489),(803,7158178974346951868550),(804,1094503917638443206),(805,119310703411353),(806,126456320278555),(807,544971292731129894),(808,1085481871218172070),(809,9187564044322335940742),(810,127007485771918),(811,8929174493463661822102),(812,954878033860771985),(813,1058448728514674830),(814,828762948495417479),(815,114905475383328),(816,133056612319346),(817,999911280751091847),(818,16108044518),(819,50031738748942),(820,436899195996561422),(821,12886081569),(822,75264155599128906498711686),(823,113262583201825),(824,15705358460),(825,72845418453126567274225816),(826,619041353129028925741836615738),(827,116010826260627),(828,9224435015571264102539),(829,30238717452302),(830,53330005139470),(831,562985691509096480),(832,563003284097818680),(833,1044962122311065775),(834,559606930624056423382736355374),(835,136904768495769),(836,8523368653385798639754),(837,80273610948698),(838,80273610948732),(839,864771402066083904),(840,80273610948704),(841,837749804301860922),(842,122060287369351),(843,15436726368),(844,1040432131049119914),(845,15705161818),(846,106114617442461),(847,1040432131183337622),(848,136905573728409),(849,1116998272918749241),(850,113262583488576),(851,131955221332032),(852,14899765398),(853,9187568552323835429075),(854,1085473625686343855),(855,1094504467595583658),(856,106115422945456),(857,132504104698016),(858,133603012305043),(859,1044962120432017583),(860,1040432130981970062),(861,1053928081825734717),(862,113262583988288),(863,15503745190),(864,8892384612848361922736),(865,999881590447358086),(866,927821796849270862),(867,10469769243),(868,842269899086766219),(869,72845971941027068830597314),(870,10470162465),(871,66496823744058005491163275),(872,8928787144307517292576),(873,999917878827737235),(874,102266997989527),(875,1117025214578606256),(876,131957100691562),(877,1130538209128112274),(878,9150512902143969075257),(879,132505715417264),(880,72543740508641409404895374),(881,16108044462),(882,132504104443937),(883,15704899680),(884,1278045),(885,137454725710013),(886,131955691233424),(887,1080969471202173016),(888,8523395675534191108231),(889,517946946456313882),(890,1058442681200550027),(891,106115422879904),(892,1089933785677668377),(893,6494042121949904592922),(894,6457126115804684189728),(895,8523413684425008275478),(896,136901480038553),(897,1085484072456282306),(898,1126029114626760843),(899,1126029114626662539),(900,544971292731113504),(901,96216797241383),(902,1058448728581857422),(903,517946396499173414),(904,30790016974873),(905,66524144877593),(906,12685009038),(907,4169401059855294529565),(908,8929061863882639147040),(909,69822771817652971018846264),(910,1121528813870317752),(911,999917878425231510),(912,127007486197902),(913,8670969628123867521163),(914,995414828352340162),(915,72846340916443688849703106),(916,128655746220065),(917,1089999768187879590),(918,16107815002),(919,128658297012282),(920,1121528813870399686),(921,1121529363693240532),(922,101708516966422),(923,9187577558973267247304),(924,12885639201),(925,684627416971264024),(926,7121163874714264961163),(927,72544183180914497052966990),(928,12886147105),(930,122059885191318),(931,133056142303399),(932,562999985562935346),(933,127007620407462),(934,1121528813870252208),(935,869298094524833945),(936,50583642390587),(937,16175136976),(938,601696894284350887331099623488),(939,43432856993809),(940,32437740740630),(941,16309272763),(942,127007687565462),(943,15705358426),(944,85768349687833),(946,16309379294),(947,9596829718),(948,106115489857681),(949,133606435250378),(950,563013732344275035),(951,1126033511599218739),(952,122059884773465),(954,999917877821104281),(955,544971293066526745),(956,114905475416096),(957,544988886527975456),(958,563003285842886688),(960,121510599155912),(961,1103497920874348738),(962,72846525446946367144100034),(963,999913480378728583),(965,8191286724913869807751),(966,69521425955102886645530818),(967,8191327228716099788826),(968,1035929081647349934),(970,436899746691678225),(971,563003285842837578),(974,1035896640617848925),(975,136355549880537),(976,1116978479696125980),(977,1121530463808970968),(978,30238717460505),(979,1121529364230226104),(980,460557220555862567430465732640),(981,116009685147786),(983,132506990543019),(985,563003285842821152),(988,1121530462130938039),(989,999917878424813703),(990,127008090243279),(991,128656686366774),(992,8634076139976448901318),(993,127558852821199),(994,9187573055923462799573),(995,4787230567801684267853193982386351),(998,137454725710001),(999,136905372786896),(1001,1085473625686122641),(1003,1094496769738727571),(1005,4612231017210392879133),(1007,7158129430352400441490),(1008,132504104689824),(1009,1121528813870244045),(1010,132506721951920),(1011,15436054641),(1012,1116992773347090489),(1013,9224430485583491883162),(1014,563016481593196636),(1015,1089993170111594694),(1016,932325396946477102),(1017,132506655146185),(1018,1126003273486426259),(1019,4612231007314720849945),(1021,16108011644),(1022,508960090113040416),(1023,101709188136992),(1024,1040453574210011271),(1025,75566792792319196128297106),(1027,1058449279075721355),(1028,1094503917571096746),(1029,15772401851),(1030,106115221545117),(1031,129205569806490),(1032,1089998118316605641),(1033,116006262300722),(1034,10133700622),(1035,563003285104230429),(1036,927843780974084118),(1037,579423041480217957366827696266),(1038,8929061901822569136274),(1039,37783396492999085485940824),(1040,842273746773524627),(1041,8670969628123868012742),(1042,9187564032779745771696),(1043,136903761952962),(1044,113809520967815),(1045,1121529363693281496),(1046,9187568552323835470040),(1047,1121529364297220297),(1048,1121523865061171353),(1049,9224462011331243327658),(1052,132502896590990),(1053,56825306493165181198278796),(1054,5050916748228279694518374927654944),(1055,10133700634),(1056,78621188775968),(1057,508942496047685664),(1058,128649974784093),(1059,9187564032779678744770),(1060,1085463728873414798),(1061,100067437764751),(1062,436899197137166362),(1063,9224430486133851676826),(1064,113261912318006),(1065,1126033512673779925),(1066,8191286724913870004363),(1067,8486322025257252274310),(1068,2048207),(1069,896312544523829383),(1070,11745411214),(1071,70730351734181270345859210),(1072,16779141315),(1073,1126003273486385299),(1074,132506990543037),(1075,990879889489084564),(1076,481935743771074586),(1077,50029926785038),(1078,114363102011527),(1080,8191327255111224582282),(1081,130303940485262),(1083,12483518599),(1084,136355549855864),(1085,873796744135131270),(1086,75566829861463123251609746),(1087,8892384612848294699153),(1088,8486502188486216564870),(1089,1040432681274695830),(1090,4612231017210728341529),(1091,91812912316438),(1092,117111881121927),(1093,1126029114627170474),(1094,127008761307302),(1095,8523413689381267292294),(1099,132504104689848),(1100,127558852665510),(1102,127008760782983),(1103,136905439699145),(1104,1121528813870399654),(1105,1130528314731618442),(1106,113259361722383),(1107,927794855458488352),(1108,43433863675926),(1109,702630267789516861),(1111,1126032413766205610),(1112,8929021365024385925136),(1113,6862891436130552897568),(1114,4612231017210325721117),(1115,6936818044912077586578),(1117,9224245838549129494703),(1120,1126002722925133966),(1122,10402136086),(1124,644068079135367227),(1125,1116976276981891161),(1126,1089956881932107809),(1127,73450730043775005798588550),(1129,8670987641421523443850),(1130,563003285842837530),(1131,9187519004479986278547),(1132,10469777501),(1134,6936818044912077586583),(1135,16108044384),(1136,9224430507025579335855),(1137,1040445325188653191),(1138,1040455770549117063),(1139,130307765969102),(1140,96768768532615),(1141,8523269561548874842287),(1142,7158165463547868733606),(1143,1062978720112394410),(1144,1126032413766205615),(1145,1121530463741853880),(1146,131954348843182),(1147,15906234534),(1148,65289410570967669760229521),(1149,1121528814205984944),(1150,1085484072456175761),(1151,1094503917571219657),(1152,111612913737874),(1153,1121502422638190768),(1154,1121502422369714342),(1156,105563586043937),(1158,134704335896755),(1160,96768768655499),(1161,1035933474257379361),(1162,1089973376754573478),(1163,7084207325725359611937),(1164,128658297061440),(1168,436899195593809937),(1169,9224430497679931949226),(1170,1053968766440915078),(1171,68723436568605),(1172,132506923163790),(1173,544988885588344857),(1174,73146875099735434166681735),(1175,128106460790951),(1177,130303940485286),(1178,75264635363083714307678358),(1179,9261323982526869790862),(1182,74962293209700666021634215),(1183,101167351849095),(1184,75264635363083714307678375),(1186,7158129430351393734795),(1187,138004951490731),(1188,129204428857510),(1189,1085473625619234991),(1191,56826413423919739052351627),(1192,1121528811319943351),(1193,101167352135833),(1194,4612231017210325729309),(1196,9150666051479267631279),(1197,106115422945455),(1198,16443654355),(1201,8670843516337842946223),(1202,75565021931913017451471018),(1204,15772278971),(1205,1126002722589614234),(1208,106115489947808),(1209,132506721984696),(1210,1062978719843836074),(1211,1103498469489172659),(1212,132502896591014),(1214,1085494516071653546),(1215,1040432681274720431),(1216,136905439903928),(1217,14966014030),(1218,15705358383),(1219,10469466139),(1220,85765866651662),(1222,96768767647783),(1223,517946396499173398),(1225,5387070839943004946446),(1228,1085495067438227601),(1230,35738154885145),(1231,106662896787594),(1232,25840670916625),(1233,130307631538351),(1234,25840670949393),(1236,837770698042949747),(1238,9224430507023834407051),(1239,932341891634380939),(1243,1121528813869990059),(1245,4612230989720387510304),(1246,96768768655375),(1247,8892326058356624605360),(1250,4612231017210728636476),(1251,517946946456313885),(1253,571983612963016482072044199968),(1254,37783396492990288990052411),(1255,1121528812595069073),(1256,8892267480221964443790),(1257,562985691508981786),(1258,409871000759820320),(1259,1126029111338328203),(1260,133056612122738),(1261,136347495702621),(1262,8228094636420488208523),(1264,136355146301543),(1265,932341891634348167),(1266,563013731606028348),(1268,1121528814205984957),(1269,136905372786877),(1271,932341341542989959),(1272,16107003994),(1274,15436726319),(1275,1103503417291497651),(1277,102816082436238),(1281,8855364976075170611232),(1282,16107814959),(1288,7600923335262992719904),(1291,43433863675930),(1292,131951865233435),(1294,13825212463),(1296,1425487),(1297,837755299107913761),(1298,1089933785946128398),(1299,105563317608481),(1301,4612095881731566329888),(1302,837722863246729274),(1303,432388998896672800),(1306,20771540470983943131799324541116284994),(1307,15571148995),(1308,85771571437601),(1310,133606770761902),(1311,8892262976622337073294),(1312,837769592356388891),(1313,66498483964537087903039633),(1314,869298093987930257),(1316,1085473625417654417),(1317,9150422813660022513722),(1318,106115221397657),(1319,1425515),(1320,837701418675838990),(1321,837755296490455054),(1323,102265050628110),(1325,16107815008),(1329,85772108308513),(1330,9150512885652569923662),(1334,122608029384762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577777,get4 s2577777 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577777 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e045805102c1 0x1eea0b0c3a50c61 0x1e0a3a1c3b30196 0x1d8e25384a507e6) (w 0x23a3b9c1b30245 0x1b44318408b8116 0x1e0e20f88fa8eff 0x22218fc3b3063d)) (q (w 0x1e2606b80b111fa 0x3f23c9c4370be1 0x4c207ec11f0c6e 0x18dc04847998216) (w 0xd642ac479b81ea 0x17140a2813b0a3e 0x1ec630587ad828e 0x5a23dac10b0bfd))) (q (q (w 0x2c4a2416980ce 0x47c07480908f6f 0x1944fd47bb80a6 0x27bc03780108f93) (w 0x4f609e852c8f97 0x7323e8c85f0629 0x66410e81c713ae 0x70c3e847d5895a)) (q (w 0x16ec4aa85488fb3 0x97c0d581c68fbb 0x1fae25687ea8ff3 0x1f42402c17507c1) (w 0x1742de4835804e 0x21be0e68148906f 0x160a43ac3ed146d 0x1bcc2c445838fd2)))) (q (q (q (w 0x3400784f89123 0x62431085a49127 0x16444ce85348c43 0x10b430348958b7a) (w 0x9c00285009137 0xbc403c40278ca6 0x77c45d4079881a 0x1b7636e85b88a03)) (q (w 0x113a456c1db0395 0xac04748b9865e 0x2bc08f48bd80d2 0x174438b84ec917f) (w 0x3c2ed85cd0baa 0x63413a89648e2f 0x14064f585009187 0x231e0d981af09f5))) (q (q (w 0x27ba468c0a90409 0x6141f548db82ee 0xfae1188494830b 0xc4a13fc22f04fd) (w 0xff41ce484b9096 0xf0411a439d896e 0x4fe09f812e846b 0x241e2d9822f0b3d)) (q (w 0x156a485c1030aa9 0x16ba09cc5c70272 0xe62487c5fd0216 0x9d426d4399847a) (w 0x12e44ad81db031a 0xb3e167833889b7 0x105219cc0b70ca9 0x23e248dc2e7033a))))) (q (q (q (q (w 0xce430d48f982ae 0x4460528110923b 0x1c9248fc22d0e21 0x3ce07980f705ae) (w 0xb5e47e870300ed 0x26fa392c10d0239 0x1ef419849318c6e 0x225c0f3807712ba)) (q (w 0x7f43dc86b112b6 0x1cac19840778432 0x1cc01d880f06da 0x1ac44ad889703ce) (w 0x86400e821d03fa 0x15440a407780ee 0x5aa198c0650cd6 0x26041fa82ab05aa))) (q (q (w 0x1dc19842d583fa 0x1ac648b85d48663 0x4405b8077025e 0x15c203bc05503f6) (w 0x137449284350cb6 0x7ec008821d0d7e 0xa4203bc0cb00ee 0x4cc190874103ce)) (q (w 0x1cae17889228ae3 0x22ba44bc19912f1 0xf142ba88af895a 0x225c0fe835d0326) (w 0xd7610e80770432 0xd864fb836112ed 0x1dc0cc821d0399 0x524198c0770662)))) (q (q (q (w 0x2c406d816a912f 0x19ac0878049023a 0x4cc1468571056e 0x179a0b5c21900ee) (w 0x12941be88a9076e 0x225c05b839f13ee 0x2ca146c21902d6 0x48c25280e706b6)) (q (w 0x39e0fd8361024a 0x285c50c84cd0d8d 0xd6c39f85f486b7 0xdb4252847f0dd2) (w 0x39a1adc3c707c2 0xb541ad810f009a 0x1dc10e81fd051a 0x5ac44b821906ba))) (q (q (w 0x22c4528128809b 0x43e682d90516 0x12b40dc80b71016 0xec021841311ce) (w 0x12b40cf826301fe 0x140fe8981009a 0x5ac44b821900ee 0x155c1f885fc809b)) (q (w 0x210c50840778c12 0x99c05b82b700ee 0x9d41ae8897009a 0x95c12c896b009a) (w 0x16f2026c04d04aa 0x21c33540779156 0xb9c1e3408b8266 0x15f2073c88d0e42)))))) (q (q (q (q (q (w 0x1341d9835d0662 0x52400d8a1c809b 0x25d2094c4db0766 0xecc2f9416b8336) (w 0x56c290810b0eae 0x16cc300869d0266 0x115c0fb419f8252 0x41425a80990692)) (q (w 0x8340db826f074a 0x18cc300819f0ab6 0x28e204cc1290b66 0x4cc11d829103c2) (w 0x4cc34e810594c6 0x19d20dbc149033f 0x6cc38a8075085e 0xecc148828b02ba))) (q (q (w 0x292c536823b0cba 0xedc09481db0972 0x5240db85b5074a 0x24f433241f78252) (w 0x7240ba81a90322 0x25220fec1db115a 0x21040fe421982ea 0x6de0a481b703ee)) (q (w 0x6941478133076d 0x5d411d81c71196 0x7de2e881db11d6 0x23dc36b84270bf9) (w 0x17fa0fec5f903b6 0x105c14b87ed08ee 0x109c2fe893d089a 0x180c0ed84b9042e)))) (q (q (q (w 0x262210bc1f70bf2 0xa2c082871500aa 0x7dc0fe8217101a 0x4a404c81db0b4a) (w 0x8a4010871a820b 0x860ba86bf11da 0x8403a835911b1 0x5d445681db1222)) (q (w 0x211422789f08043 0x22b44d18021061a 0x8ec46581c70322 0x5d435f81db11da) (w 0x1d7c22685fc8043 0x41401085f9084e 0x860dc8099036e 0x1c5404cc0550941))) (q (q (w 0x41638a805514a2 0x15408289890a8d 0x135c0cf880d0e2a 0x4160ed8129047a) (w 0x22b40e481a91279 0x860828020833f 0x1c542a881330131 0x8f426b880d0522)) (q (w 0x4a401085a703b6 0x71c0ba83f6820b 0x8430481db034a 0x22b402a8584836f) (w 0xa3c09983f702ea 0x169c0ed8609036e 0x67a0dbc1290042 0x8640e8419f83b6))))) (q (q (q (q (w 0x76c227830d0d2e 0x8408281b7033e 0xa3c099866683ef 0x4a42d381f70366) (w 0x6dc2fb819f00aa 0x860ed8021020a 0x1692082c7590aa1 0x67e2d785b50f52)) (q (w 0x18240dbc42b0291 0x7bc49341f78042 0x27ac2a8879103fb 0x7a4145860f04f6) (w 0x8409485a703ee 0x840a4801b047a 0x154409a84a083ef 0x179c03185350b4e))) (q (q (w 0xd641908a2e826b 0x42d385e7026a 0x52400d83b30292 0x52209ac1290042) (w 0x21d42ed421783ba 0x119401084ba8477 0x88449a88830f4e 0x250212ac285047a)) (q (w 0x133c0fe89050966 0x17d42a682670eca 0x203431a828b0f4e 0x168c142823d03b6) (w 0x4cc05b818883fb 0x62406486928313 0x23a4406871500de 0xa1411e828b0522)))) (q (q (q (w 0x62612a81fd03b6 0x7f614c829b0629 0x95618a82f10625 0xa420c4c18911e9) (w 0x19cc26b425783d2 0x1b6c3dc80df03d2 0x95c14284bb0142 0xa1411e8905044a)) (q (w 0xc9c01340df8312 0x6d4227893f0eca 0x25cc4f581b30ca6 0xa140f4823d09ae) (w 0x179a013c18901be 0x9e0a480270036 0x37e2a680550805 0x179c2f2880d0e2a))) (q (q (w 0x78c142823d09ae 0xa120dac189004e 0x100c2764257847a 0xe4400785d50d16) (w 0x174405b863e851b 0x119438182210b42 0xa343dc84af090a 0x25c193830911de)) (q (w 0x1540378071089e 0x20340d287150366 0x18d435682850976 0x78c12b82910266) (w 0x4d40c48027036a 0x8f416a8790804f 0x6264ad88f4812f 0x9c0948285047a))))))) (q (q (q (q (q (q (w 0x95e1eb83f4836b 0x2414146c04d0449 0x254401342d5847a 0x9c0948285036a) (w 0x1c0c1da86ca804f 0xd14064837a8253 0x268428741b58572 0x87e146821e85b3)) (q (w 0x141c2a481370a1d 0xa36256884e826f 0x22ba178c4ad11c1 0x343db4309832a) (w 0xd261f388708663 0x5aa105c2a90415 0x21d4280435b918e 0xd861f3878c86bb))) (q (q (w 0x3e21c8c3b30835 0xf9c24f40f9871e 0x59e0b3818a876b 0x6120c5c29d0ec5) (w 0x55c3dd41858796 0xfd615583348797 0x1e22111c2230eb9 0xf5420843f782ae)) (q (w 0x20e401f88ef0896 0x77c0c881c7083e 0xe24680028807 0xfd21dac3b30769) (w 0xae411143f5855a 0x106e32c886c8447 0x25c2226c0550fa1 0x1fc1a4449f82b2)))) (q (q (q (w 0x223444e82b9000a 0x119c1b944a1911e 0xa1609a828488cf 0x95a211c423089d) (w 0x240c14242578596 0x11ac10e837a8597 0x1e9c0fb879100fa 0x1f6142823d11e6)) (q (w 0x22a4235c1330731 0x9c03e8225016e 0x1f60a48285047a 0x1d94259c4250c0d) (w 0x8f416a81f7122a 0x52400d8609050a 0x7dc12b837a85ab 0x19dc10e81ff0886))) (q (q (w 0xa120fbc285047a 0x2dc031812f08d6 0x5e434881f70442 0x52400d807d05aa) (w 0x18e142823d004e 0x1afc43d893f10b9 0x8f40ba897f1106 0x76c474407d850a)) (q (w 0xa1411e822500c6 0xa140e284d683ef 0x1d40ad84ec838b 0xa440e28133102e) (w 0x1a34275831d03b6 0x89405081f70d22 0x8f40138303120a 0xc12050c063050a))))) (q (q (q (q (w 0x203423282210e2e 0x12ec14881330f4e 0x5cc01383030382 0x1f411e80a111e6) (w 0x8614280630042 0xa140ed871509ad 0x9a010c02100c6 0x24d2031c5a708b6)) (q (w 0xc0c1108881121a 0x14142823d004e 0x52440a807d8042 0x9c02d80630036) (w 0x18fc05b807c8143 0x6c0a480a10a2a 0x4d4031819f00c6 0x18e142823d0312))) (q (q (w 0xb2a03ec0970509 0x1f6031807d03c2 0x18c010806507bd 0x2dc0ad8104812f) (w 0xa1411e82250732 0x52400d817d0b4e 0x14031807d012e 0xa1411e83d90042)) (q (w 0xb540ed86348037 0x8600d8285047a 0x6c01081751441 0x10dc013401b804e) (w 0x101c07c815e8043 0x6cc22780810032 0x9c181880d0e2a 0x5240f182910d5a)))) (q (q (q (w 0x6c142823d0042 0x298c3b085348033 0xa94217890a8037 0x40c15240218d36) (w 0xabc0c8888a804f 0x12e411d83190782 0x103c0e44063890a 0x4403ec19d0e0e)) (q (w 0xeac1e08345057e 0x149204bc4b9053e 0x28621b81490766 0x11da07cc4b911e1) (w 0x6441ad82350906 0xf0407c84b912b2 0x10dc0a483b30142 0x18e03180968143))) (q (q (w 0x77c22782e90825 0x25e20f81910806 0x12e405080630c32 0x10dc0a484290766) (w 0x4ec34e855480c7 0x22ea050c1330e52 0x8408585ad04f2 0x10bc2ec869b054a)) (q (w 0x18f421b814903be 0x10dc0a480a1108a 0x18c010c1d1085e 0x12c2031c3b30972) (w 0xffc1fe82530ede 0x42c21087510676 0x37a050c3a50972 0x63445d81c904f2)))))) (q (q (q (q (q (w 0x168a06fc1df0b9a 0x52423880df0142 0x12e431e82d30bda 0xecc03185e70bca) (w 0x37e26285b88143 0xecc07cc4b9012d 0x64411a41058142 0x2841d981050c32)) (q (w 0x18641e084b900fa 0x1f605083b3020a 0x222c03cc0790f5d 0xcfc32482af0f0a) (w 0x18c2e684b906de 0x2844fa84f30782 0xecc03e8149140a 0x222c20e8078820b))) (q (q (w 0x1214532877c80f3 0x11d403c82af0bea 0x5041e084f3020a 0x52429889f5140a) (w 0x179c050807d0002 0x12e403185cd0bca 0x14409240638766 0x44c01c812680f3)) (q (w 0x8e42d94039822e 0x42c2d1407d8a56 0x6442f540a18bca 0x44e01d8116820b) (w 0x1d209ac85d0291 0xc820bec0070016 0x48c15b41898002 0x4642e341c58266)))) (q (q (q (w 0x7de48385868233 0x165c2e1822f0c55 0x8861638336843b 0x17cc30687fd0c55) (w 0xd6434e8188844b 0x144c29641898266 0x26f409642358b76 0x8f632582de8477)) (q (w 0x72a142c3a50be9 0xe4090429f82fe 0x48614285e48073 0xa16031846f0975) (w 0xb2e2f984330c39 0x73216ac4ab10b1 0x21ec0ce82df8f96 0x220c4bf8175017e))) (q (q (w 0x170c21385be860b 0x9b40f986308633 0x1c9a18ec25104a6 0x1c921abc3570c6e) (w 0x11fc1c0436f815e 0x1a4015857e8703 0x1ad424e847a8733 0x92425c87d703fe)) (q (w 0xd140da829708fa 0x92603187d703fe 0xd5e1f683571059 0x15521d5c4330a61) (w 0x44412f43d9885e 0x42c2a3411184c6 0xf7e4c385a50206 0x163a1ecc3d90a99))))) (q (q (q (q (w 0xfc1c843fd9482 0xffe2b584d30626 0x103e0038063119d 0x1d32209c455105d) (w 0xa8a221c8fb05f6 0xdd2151c3c10952 0x116e031833f0712 0x2152232c0630ec9)) (q (w 0xe4415c846b85ce 0x111447f82ae88df 0x11d649e81ca888b 0x4ba23bc0190e81) (w 0xe942e4413d827a 0x10f61f6843c88fb 0x594400822302a9 0xb940bc80050766))) (q (q (w 0x1c4964165887a 0x88e02c852282f3 0x17e2172c4350c3d 0x2624459443d9456) (w 0x1d6c43b80b3023e 0xbdc23b81490996 0x93402a807102c6 0x1e1c413838f0716)) (q (w 0xefc444882910da 0x1c1d987430196 0x1d0a126c0190012 0x9341938009104e) (w 0x5960b283b1049b 0x1b8401480850625 0xecc3a180cb0576 0x93403881730396)))) (q (q (q (w 0x2140b28148810b 0x78c0d285ea810b 0x11bc2a641658d5a 0x109c21485550aa6) (w 0xdd2126c54b084a 0x31412642f79026 0x15342a9831f0766 0x10ac21484270a86)) (q (w 0x1ba421c837d0f42 0x12da126c55b0aa2 0x119c3f943bf887e 0x18c3a982af058e) (w 0x110c41387c50f46 0x212a21fc3ed10ea 0xae43e1888d088e 0x11be011882888cf))) (q (q (w 0x1e9223bc255055d 0x210418944838282 0x129436a847a893b 0x12c64908148894b) (w 0xcfc24284a506e9 0x209c0318297108e 0x12a417084f4894b 0xae423b44b7864e)) (q (w 0x6944f585ea88ef 0x133e1f68164899b 0xf34398830b066d 0x20e41ae84ab078e) (w 0x8821aec18d0bd6 0x12ac1e383db0616 0xd7412381590222 0x9d441c85eb0102)))))))) (q (q (q (q (q (q (q (w 0xbec0c687e112b6 0x44600c844b08a2 0x7c03a817d129d 0x63413a81c71072) (w 0x3bc18f401f8032 0x6344ad85eb01ba 0x7e00f86f70032 0x37644682b90fb1)) (q (w 0x57c13b82470d59 0x17aa00fc01f0032 0x7c1f68221831a 0x17aa00fc1110032) (w 0x640c6824707da 0x4443f0801f02ba 0x199c529401f9296 0x4cc406871500aa))) (q (q (w 0x44600f86ad0522 0x20a41aec3ed09e1 0x17ac0bf81c311d2 0x49226bc01907da) (w 0x101c19b80b30696 0x1c4f1887702be 0x3c27340b38102 0x12ec25784a5053a)) (q (w 0x6403a8327061a 0x2cc0408297003e 0x25c422784d710ba 0x13340c781a9034e) (w 0xfcc120849b0bd6 0x44400f801907da 0x71c0ba861c8167 0x10a43144111885a)))) (q (q (q (w 0x4bc21a891c824b 0x1cc3c987b100b2 0x2c00385810a3e 0x1f8440786e282bf) (w 0x1cd414441a782ba 0x642cc853d0172 0x166437c853c8513 0x56c186c5590032)) (q (w 0x2940af81a70512 0x57e00c820503de 0x26920d3c15d0af1 0x16040d3851f0f62) (w 0x9dc24f825c834f 0xa2432185588513 0x57e0af81a701fe 0x69e2c0842b0c51))) (q (q (w 0x1f4a144c42b0b01 0x1fdc305433784ee 0x186c1f686310c5e 0x266419b88cd086a) (w 0x19ea19bc5ff0a7a 0x642cc813300b2 0x69c19b851f0a7a 0x1aca02cc58102be)) (q (w 0xc3402c81a704ee 0x1662c0879302be 0x22e20afc4310c45 0x188c31481ed083e) (w 0x16042f884310856 0x69c490851e834f 0x17fc02c85b10b02 0x1662c084370c16))))) (q (q (q (q (w 0x16020d3c4370b01 0xdf41da415f82be 0x10d4311861b076e 0x69c2f8832f0862) (w 0x1604215862902c2 0x1642e2853d02a6 0x1f3c31741a78bfe 0x186c02c85c50472)) (q (w 0xc5c0e98581086a 0x1642e2853d02a6 0xa2431481a70a3e 0x14f40a9877f0b02) (w 0x16630580590b8a 0x17c20a9c80b0b61 0x10d430d843709a6 0x192c1ff41a78b02))) (q (q (w 0x17740d382e10572 0x186c0af80590002 0x160421b85f1086a 0xc5c3d9863080b3) (w 0x1ec430585ff00b2 0x1fac3ea880280b3 0x12b402c81990016 0x215401385f082bf)) (q (w 0x196c2ac8747074e 0x10c01d810f0bfe 0x164256815f0e0a 0x119c314415f8f62) (w 0x16433084250d72 0x26bc0378623078e 0x27640af80590332 0xa042e2415f82be)))) (q (q (q (w 0x24ac060853c8333 0x17141d2814d0c5e 0x99c13a86310bfe 0x139443d809f04ba) (w 0x198421288db0c52 0x188c02c85dd13b2 0x7e0f1801e829b 0xf1c4ec80dd0cc1)) (q (w 0x57c02c87b1029a 0x8c00e865a829b 0x21ec04f87ea834f 0x57c0a681a709ca) (w 0x53630580590bba 0x1620afc4ad1065 0x1564080826f0df6 0x6620e9c5b10c62))) (q (q (w 0x186c213862903c6 0x4cc0e7826f00b2 0xa020ccc6310ab2 0x1d6213bc1cf04de) (w 0x18a421485f10672 0x66413b85c503c6 0x18c4099805903a6 0x4cc04c85b10ab2)) (q (w 0x17120ccc5b10ab2 0x56c1af41d393a6 0x17c4125828f0332 0x56c0f1812482b7) (w 0x274c2e2825104ce 0x4aa092c0590be2 0x666195815b8672 0x22c431483230da1)))))) (q (q (q (q (q (w 0x9f4305805903c6 0x4960cc812484ef 0x1642f581910cc1 0x74c09282770032) (w 0x9e42d841258c62 0x40e081810b0ab2 0x6ac13187b50b61 0x74e07f84b90346)) (q (w 0x42c08188bb0b61 0x1642ee81d30bfe 0x58415241038972 0x17c408187ad0bfe) (w 0x1f42081c60b0766 0x20820b0c315008a 0x24bc18941d382ea 0x49213bc4510396))) (q (q (w 0x5342d881258f6a 0x5360c381030f62 0x19841e3810301b9 0x195206ec05913b2) (w 0x1640a680dd00de 0x1c0a06ec66113b2 0x1b0408185dd02e2 0x1542cc867d0a7a)) (q (w 0x238c4d784e50392 0x198402c81c702ea 0x276431184250c52 0x61c09240dd81ba) (w 0x4963d880590392 0x16c409280551449 0x374081880b0f62 0x12ec256871881bb)))) (q (q (q (w 0x1ec402c81e30b8a 0x49606e81cf0206 0x10a42f887b10331 0x49431484270c36) (w 0x40c3da8152824b 0x7044464125824a 0x2014233414d8caa 0x198421286290572)) (q (w 0x4941e3862313b2 0x182c081805901ba 0x3760ba87f880b3 0x7ec2db82df0d49) (w 0x66c4be85c302ea 0x66c25680dd0032 0x167c3cc85ba81bb 0x1ae402a80b701ba))) (q (q (w 0xc6a081c0190d3e 0x5d42db8103033a 0x23943aa41038032 0x4960ba8019038e) (w 0x4940d181af0d5d 0x1d20a9c1030782 0x1c00580a90eba 0x77448a82070daa)) (q (w 0x54c08181750d72 0x5d44a481a301ba 0x113a06ec0190ada 0x5d41ee88050616) (w 0x15b406e83c7029e 0x109434241038032 0xf441068103091a 0x6406e83c70b82))))) (q (q (q (q (w 0x15b40ba81bf1266 0x15b40ba885d0032 0x22342dc41038032 0x71c0ef85c30852) (w 0x15b40ba83c70206 0x4f2081c01901ba 0x7fc34f80b7017e 0x15b4038806f0d1e)) (q (w 0x244205fc1030032 0x4f600e807503be 0x1a7c0ef82850249 0x40c28780bf027a) (w 0x49600c856d02ea 0x170209ec1df0c69 0x10a42e14153884a 0x2fc2dc81250333))) (q (q (w 0x72a05fc0190a1e 0x2fc092c6b90346 0x2fe00c856d02ea 0x5d405f80550249) (w 0x15b205fc0190ada 0x49605f801903ba 0x15a434781ff0635 0x40c05f81251222)) (q (w 0x642db856d02ea 0x32c064868e817f 0x2fc18c40c98032 0x1242092c43b0856) (w 0x1d9402c41bf8902 0x72e15c83fe8383 0x1164379839708b9 0x137a103c48103e6)))) (q (q (q (w 0x14d2142c3a10746 0xeac29b4289828e 0x142c02d858c85bf 0x148402d85f2861b) (w 0xc8e25580588637 0xdd219bc75b00b1 0x7b445c435f921a 0xeae4938602872f)) (q (w 0x149a1dac46500b1 0x10c42a43dd83e6 0x15cc1d982b909de 0x1c40cd816087e7) (w 0x27ba228c3b30576 0x21dc038845108de 0x73c14085c688a3 0xcac42b81c90032))) (q (q (w 0x1c256886304ce 0x117607f89e107a2 0x11742ad813b0c19 0x15cc30e445d821a) (w 0x236c1f9445d88ba 0x10b4178862487e7 0x1874021875b078a 0xbc422884ee85e3)) (q (w 0x99c37e42f187e6 0xfce3b382750b8e 0x109c31289290c55 0x114635c861d085a) (w 0x13bc22e81fb04b9 0xfcc228806f00e2 0x1d9c44381cc88a3 0x9740f784510b36))))))) (q (q (q (q (q (q (w 0x20d44f743f387e6 0x23141f9445180e2 0x119625689e087e7 0x12b425c82b90fa1) (w 0x5c438186c088df 0x2dc05c853f029a 0x10940a1862b07e6 0x166c237806d0a42)) (q (w 0x9d412c85c712fe 0x189425c800b0bbe 0x11741e184ad078e 0x11820a6c4650c3a) (w 0x18740a6825d10f6 0x2c00385df08ca 0x1d742f5414d88ba 0x2a412281db0787))) (q (q (w 0x1c2ef81fb10f6 0x6ac08843f38016 0xfcc12e8275048a 0x12b4312845d029a) (w 0x2a40d583c28223 0x218c13281fb10f6 0x1c005845d0222 0x1c400841118bbe)) (q (w 0x98c0d58715135e 0xbc20a6c1110bbe 0x5360a681110766 0x18720fdc45109dd) (w 0x111c1684265885a 0x26bc15c83db0626 0x7ec0378265078e 0x12ac25686250222)))) (q (q (q (w 0xb2c088c14d0972 0xba41ea8452829b 0x18ac375867902d6 0x6cc0e384290402) (w 0x4442f982630356 0x44421485f283f7 0xcac42442d18336 0x66c09c82d10c56)) (q (w 0x9d44b1413981fe 0x4e62ef813903c2 0x12b40cd81fb0299 0x171c0a1812c829b) (w 0x1540be87df03b6 0x53407f81110bbe 0x4e20a1c5210336 0x50c03484ef021a))) (q (q (w 0x80409cc14d0076 0x7ee20780588287 0x992168c2d50285 0x4440e18625111a) (w 0x4e416883c70286 0x179451585a28223 0x14b20a1c4370bea 0x62453142658512)) (q (w 0xa260f083928313 0x2522168c26d0de5 0x75424a42f183be 0xf0e23c80588727) (w 0x1621eac47b00b1 0xf0402c43db8952 0xfce22a84888783 0x8121e3c455078d))))) (q (q (q (q (w 0x11541a3420588aa 0xcfe19f8058868f 0x1621a1c34300b1 0x11542574345868a) (w 0x111e22a8486881f 0x162228c48500b1 0x115427f41ff83fe 0xf1622a83c488bb)) (q (w 0x1fba230c4550e65 0x1154416446588aa 0x11e622a881088df 0x1621e6c4550799) (w 0x214c02c447b8fae 0x121e22a889e890b 0x20aa244c4551039 0x11544a3448d88aa))) (q (q (w 0x127e27e80588937 0x162252c87d00b1 0x28f402c44a99012 0x12be3b580588957) (w 0x93a0cbc455032d 0x115432b424f88aa 0x55622a8154899b 0x162017c02f00b1)) (q (w 0x115426a44d78a0a 0x75622a81d489ab 0x20ca26dc4550d55 0x11544ae44df88aa) (w 0x139e22a880289cb 0x39a265c4550995 0x6d402c40e788aa 0xb5616a8058836b)))) (q (q (q (w 0x16218ec4550639 0x92402c406380c6 0xd5e22a83568493 0x162151c2a300b1) (w 0x11540af4445888a 0x5e622a817882bf 0x234222dc45b00b1 0x10fc02c44ef88aa)) (q (w 0x16625b8058887f 0xe4a081c4550205 0x5442d7439388aa 0x31c1c7835e82a3) (w 0x12e411f86a10e02 0xd761ae863c86bf 0xd061ba834108c1 0x6f645081bd136d))) (q (q (w 0x17ea22ac38f0199 0x45c09144b793e2 0x10942cb44f38136 0x4ec2aa44f58b2a) (w 0x13fe1d383b689fb 0x1642074c0e90111 0x4ec2c84501828a 0xd642c445058a8a)) (q (w 0x142a08dc5050236 0x1a7208dc11b0a02 0x141628285018266 0x1c74114867f0b39) (w 0x1a6c1d383d88a0f 0x3400786b087b3 0x63c4d7450b8012 0x84400b820e8a2b)))))) (q (q (q (q (q (w 0x147e4898604802f 0x13b211ec00f0479 0x13e2276c6910276 0x1a4227cc691028a) (w 0x3c2764521818a 0x165a276c009001a 0x21342a645258852 0x14f641b80be8a4f)) (q (w 0x172229fc9db0c19 0x18c25d45438fba 0x2ac00145498646 0x5e606581788a97) (w 0x1a42065c0cb02a9 0x19ac0338553922e 0x1cdc2bb80e68ab3 0x4a61d9812881cf))) (q (q (w 0x1cea2adc3b30629 0x154033868f027e 0x6405180b70ab6 0x4fe06383690e86) (w 0x6405b866b025d 0xecc18a8055027e 0x146621a8518827f 0x10d44c282e709b9)) (q (w 0xb6418385188adb 0x19ac16c45198032 0x146a16cc0b70032 0xb9c16c8307149e) (w 0xa740dc85190722 0x1d0c09f80190cd6 0x181216cc0b706d2 0x62c00a83079136)))) (q (q (q (w 0x73435c821b0cca 0x4417380450086 0xa7412a82d90292 0xecc1b48743027e) (w 0x2dc33587670146 0x10ac2d740158032 0x199407381968317 0xcfc1e3835306d2)) (q (w 0xc4c32c832f065a 0x5403383b3053a 0x1d0c008813f05ce 0x56051829d06d2) (w 0x1b3a073c43d05c9 0xdc400a413f82ae 0x17f421385f8802b 0x12ec0f189368437))) (q (q (w 0x58c433862085b3 0x2dc0d3811705b2 0x33400e80050642 0x2dc02341178146) (w 0x45c0a4880b0642 0x742b583150dda 0xd540518015019a 0xdc41da846506a2)) (q (w 0x47a08bc3b306d2 0x18fc349416382b2 0x25a4023814908d6 0x1d9c18a40478766) (w 0xecc023868b05ce 0xec01b8162808f 0x1b3427c82e7062a 0x45c06280470cd6))))) (q (q (q (q (w 0xd441aa80a3016e 0xda41b883b508ca 0xa744cf40378766 0x27bc446863a808f) (w 0xc5425d88a30816 0x334436832f003a 0x540518037008e 0xdc423282ad0f56)) (q (w 0x12c1da83b306d2 0x761b883b3006e 0x1eac344874b08ed 0xa741b8836907fe) (w 0x5844d740378766 0xecc447846700de 0x58442b4047878e 0xd24023818100de))) (q (q (w 0x223c0c040478766 0x45e01187c90097 0x188415b81e1135d 0x10c09f804b022e) (w 0x1bb40338315008a 0x8c06687c1008e 0x28c00a80b70692 0xd54156801d078e)) (q (w 0xda41b8846506a2 0x5840e640158766 0xecc1b8857500de 0x741e38015111a) (w 0x22343c589248047 0xab417583c7002a 0xecc1b4837108ca 0x560518023003a)))) (q (q (q (w 0x18fc1b5402385aa 0x72c3324043896e 0xa740948042808b 0x7405b8023067e) (w 0x26ba011c371002a 0x1b8c037816103b6 0x741d986590cd6 0xdc400a833f0252)) (q (w 0xecc0228023053a 0xcfc094801d06d2 0x8e14e8371002a 0x10e27c80c50641) (w 0x2dc021844d025d 0x741b883b30146 0xcfc14e841b0046 0x740518925002a))) (q (q (w 0x5419f8023006e 0x1ef40c78856802b 0x1bc00a80050032 0xdb41c48030803b) (w 0x1bc00e80238766 0x7a401d8638803b 0x6b40f3811d024e 0x5643a7828f01b2)) (q (w 0xf6c14b83d4806f 0xecc13d80368087 0xde00c8005019a 0x33400e856d0291) (w 0x1400a87bd006e 0x134c31d40378032 0xb8c006815901fa 0xec0114045809e))))))))) (q (q (q (q (q (q (q (q (w 0x192c1c48129008a 0xdb406d80e501c6 0x334006801d006e 0xba00ec019000a) (w 0x56439e4037868e 0x11600c8005019a 0x33402280d91499 0x722022c019000a)) (q (w 0x104502814903b6 0xad400e80450076 0x6400280cd02b2 0xde1568036803b) (w 0x108a01dc4170ed9 0x21141db404583d2 0x12e4e385a6808f 0x4042fb86e90739))) (q (q (w 0x91c08a8551009f 0x169c13380190c0e 0xa3c14887e10c1e 0x17aa051c8df03c6) (w 0x6cc0d280a311f6 0x6446f81e3051e 0x36621686048147 0x3644db87671071)) (q (w 0x181c12085350172 0x28c09980190b22 0x133c3f240d983c6 0x78c00c80d90d5a) (w 0x169c04c855081b3 0x4cc4ad880d0e2a 0x13a04cc6ad0146 0x91c08a855104de)))) (q (q (q (w 0x181c307801f0b4e 0x237c04c801901b2 0x10e02183c2809f 0x134c22782f50c95) (w 0x5418f40998396 0x28e41380158f7a 0x6ec14140d98fc6 0x38e13c84fa81b7)) (q (w 0x1e5a072c1e30f05 0x1f1a07ec2950526 0x121425041178766 0xecc1ed83c1002a) (w 0x1c415d80308253 0x58e03888288063 0x3f62e780fd0bc1 0x174a0c0c3a5091d))) (q (q (w 0x18dc26940fd81fa 0x201c130418f802a 0x17c084812c834f 0xc8c25683c680bf) (w 0xdec15881fa8377 0xcbc03941cb868a 0xecc39084d3049e 0x786197886c839b)) (q (w 0x7ee1d683510591 0x16ea127c4630a5d 0x1822130c5bd11aa 0xdf432588230cbe) (w 0x14ec000831f0572 0x176c0dc80b70172 0x1b8c06d812f0b2e 0xec413e821d0372))))) (q (q (q (q (w 0x69e25681a681b7 0x1c820aec15d0511 0xae42bd428990be 0x170c0a386088523) (w 0x541c781968527 0x9e40ca815e852b 0xa5e116847282bf 0x1992158c3b50dc5)) (q (w 0xb26188865505c2 0x267216ac3b50c79 0x16ba16cc5af04da 0x103c25d42e3931e) (w 0x182400c86ee85d7 0xbd6031847b06fa 0x13a402f80570649 0xe8414284e10176))) (q (q (w 0xb242f7405f81fa 0xeec18b805f0ef6 0x2dc2fe86130aca 0x192c096805505da) (w 0xd1405b8375001e 0x4ac05c853b00c6 0xbd42cb86090c56 0x17c1db860880bf)) (q (w 0x1d74322863a80bf 0x1d1404d802f0f02 0x192c0a2851d00a6 0x18c1a280c106ea) (w 0x155c0a0853b001e 0x17c09986090276 0x4ec2e1855704f6 0x17e304805f028e)))) (q (q (q (w 0x190404dc0c106e9 0xd14031805f06fa 0x14ec1c7809a80bf 0x18c1a2805f0906) (w 0x17e30482f50b2e 0x138a04dc0fd0541 0x3f425e428581fa 0xb2607e83e88543)) (q (w 0x2ea067c0fd019d 0x3f451a40bb81fa 0xbb60a385c281fb 0x13ac03780db0291) (w 0xbd632a875d068a 0x492188c06f09d5 0x6429e41258032 0x76005801c8627))) (q (q (w 0x6d218fc4ad1181 0x4ec01341b58766 0xc961d98466804f 0x82196c4b90f1d) (w 0x640b240218606 0x54265875c82cb 0xd56448859e86a7 0x17042d689bb0c49)) (q (w 0x18b21b4c6270b2a 0x73c141436d8852 0x15043a485328723 0x2bc01584ea875b) (w 0x3ee0ab80f701f6 0xb8a0abc0b70429 0xa5210ac22d0172 0xce417143c3878e)))))) (q (q (q (q (q (w 0x243c37985ae85c7 0x15c07d851c8673 0x2dc05d838f0066 0x130c2b2812d0256) (w 0x184c114822b043a 0x14ec487820d0aca 0x9f40a88269042a 0xe6a019c5af0672)) (q (w 0x7e408483a308ae 0x132426c82a10136 0x2541a680ad098e 0x35406982c50026) (w 0x125c10982090282 0xe1405c8711097e 0x17cc11885308027 0x1b1421484ea812b))) (q (q (w 0x2b60a2851c8137 0x2b421585010291 0x4540a440ad8dca 0x2b60568a388177) (w 0xf0425240d38cd6 0xcbc378891681ab 0x31401440fb8602 0x11ac48b802b02ee)) (q (w 0x5240a082650572 0x34c07d82ed0856 0x3ec176842b0fe2 0x1a41b2402981a6) (w 0x79437a891681f7 0x524069842905da 0x15a4014866f086e 0x10a40a482ed03ca)))) (q (q (q (w 0x34c014866f086e 0x4260a385c88053 0x23445e8049122d 0x3ec4848a270266) (w 0x12641f340fb8cd6 0x28dc10183d50916 0xa741e484d70972 0x17320a0c011054e)) (q (w 0xf840e1842f0e42 0x4414d82990792 0x1aa20a2c1a109ee 0xec348415182ae) (w 0x54425c840d0d16 0x21d42ef868d0902 0x5bc0e187210136 0x7cc0bd83e1028a))) (q (q (w 0xa6c14c83c9041a 0x18fa01dc0110d26 0x1b0c05b80c7049e 0x52c25c868b0032) (w 0xec2c588050342 0x4414d82990792 0x12bc0d0403b8d26 0xf2401d8141100a)) (q (w 0xee008829b0532 0xec0ca8a4f09ed 0xf240088299100a 0xa640c6817a8137) (w 0x26c01d80110792 0x26e21a81488077 0x17420a0c03b09ba 0x1b406981458cce))))) (q (q (q (q (w 0x1a4c348855b00aa 0xa6c14c89250336 0x50400885cd0076 0xee01d84dd0866) (w 0x1e8a0a0c0970291 0x16e20a8c443104e 0x55e136810b054a 0x26b20bdc33314d9)) (q (w 0x50430c41958972 0x17d20d0c4f113ea 0x12e40d041c386da 0x6843bc874c8343) (w 0x199c0bd41f98766 0x155c071890e8407 0x9e2148027054a 0x1540af886b0a99))) (q (q (w 0x9c10181910392 0x64434c81c900aa 0x28140a4872d0c7a 0xecc03181a103f2) (w 0xdb41d981208343 0x7261d9872d074a 0x48420484330f39 0x80e21b812083f3)) (q (w 0x52404b80210241 0xdb409042098406 0x824109c72d074a 0x6861d984b90342) (w 0x28140a481dd1405 0x6841d981c90413 0x8560d081df0393 0x1f3c131845d05d1)))) (q (q (q (w 0x6ac0d787cd0612 0x52416989f50346 0xecc03184b9042a 0x98a10ac1c90342) (w 0x3fc25c81a30356 0x93e0ef81488457 0xecc0508263886e 0x16e441e85f484cb)) (q (w 0x7240d083b303c6 0x50c0f485b884fb 0xa942d1827d0292 0x6840e483b304ca) (w 0xa9406f4265842a 0x524085840903c6 0x85413289f50c2e 0x7240d081cf0766))) (q (q (w 0xecc13185e481bf 0x93c1d98202842b 0x6840e4821501be 0x10dc0a0860881bf) (w 0x5060e885e70852 0x37e1d984b901be 0x5061d984b90281 0x7cc327870b04a5)) (q (w 0x4b402a831b061a 0x72623e82a48343 0x80e2dc86dd0505 0x14720d0c1a10b71) (w 0x7740d084290eae 0x42c06f806303b6 0x6861d981df0e5a 0x6840d1832b0d71))))))) (q (q (q (q (q (q (w 0x77c30c872d0216 0x92c0a141a18766 0x92e0f98712842b 0x17cc10a83130b1a) (w 0x421b89f50a62 0xecc03181a10292 0x85402e41a181be 0x14c42f9824b0b1a)) (q (w 0x18c0a48001086e 0x299411c839280bb 0x21cc23a42158a62 0x186410c863c84cb) (w 0x86446482648433 0x68402e89830b72 0x641d980df0282 0x17e40fc82a48433))) (q (q (w 0x5d411d42658866 0x68402e821904ca 0x8661d980df0282 0x42c34d80970e59) (w 0x17425c82190477 0x8661d980df0282 0x163c30087130a65 0x8ee25c823a84cb)) (q (w 0x153a083c1070de5 0x41c2dd81150756 0x41e2c781f304ca 0x53c2aa81150a71) (w 0x94a07cc21301f2 0x3e4132c64f131a 0xe9c21781f30496 0x86411d8107054a)))) (q (q (q (w 0x18c06f81a100ba 0x16744ed81410766 0x8ec08382a5074a 0x37c0a0805d0432) (w 0x16e207cc3b300c6 0x16340f985f304ca 0x8a40b7820e820f 0x99c0c3828b038e)) (q (w 0x83e0f986f304a6 0x8ec07c858d020e 0x18c0d0805d0432 0x1760a080df0766) (w 0x16e207cc27f0a85 0x63446186dd00c2 0x29b406f84b90b9a 0x18610683b300ba))) (q (q (w 0x234a083c18d0d31 0x41c27883c5032a 0xecc03180610b1a 0x16e2030c05d14da) (w 0x8a411c82670516 0x17d40ea839313ca 0x184000853114ca 0xecc03189830be6)) (q (w 0x9a030c14101be 0x9e21b8149012e 0x153c2dd87db0c05 0x38c13a86e9004e) (w 0x12e427d870d0272 0x12e401084370292 0x18c030814101be 0xfac29540218766))))) (q (q (q (q (w 0x124a013c5b31496 0xaca071c283030a 0x524010817b012e 0xecc25c8061086e) (w 0x28b43ca402180ba 0x10dc0a481e50a1a 0x1860bd85a50b46 0x84030822b0549)) (q (w 0x41e1d9814100ba 0x85209cc1df0041 0x50403181390002 0x642dc80df0be6) (w 0x8410483b3020e 0x17ca0bdc3b30282 0x616133858d04fe 0x5240c281db0b71))) (q (q (w 0x5240cd84df140a 0x18c25c863d140a 0x50402e802100c2 0xecc083817b01be) (w 0x73c0f1820280c3 0xecc06f81070042 0x4a030c06102f6 0x14c404a80b907e2)) (q (w 0x5ec2c680610002 0x41c2f485610be6 0x1740a080df0766 0x1794131872c80bb) (w 0x861d9802100ba 0x84c21b81390291 0x48401083b30282 0x861d981410042)))) (q (q (q (w 0x167a02ec6b70291 0xc82030c5bb0216 0x19aa00dc01b06b2 0x148204ac1dd03b6) (w 0x12e43fa40df8182 0x7741cc41078002 0x4cc15b866b122e 0x25c426f41218002)) (q (w 0x4cc25c81210032 0x41c0a0802100c6 0xadc2bc86cc820f 0x84099810713ba) (w 0x25414741078002 0x77433541398266 0x5ee01080010272 0x4620c2c42905d9))) (q (q (w 0x14415b419588b2 0x8400081390cd6 0x1a7c23782448337 0xddc21482c105da) (w 0x19bc031864b01e6 0x29405380070766 0x3043cd802d1076 0x13cc33580af02f6)) (q (w 0x3c09981070336 0x409c82b70242 0x612079c0210282 0x66c27980f30696) (w 0xadc1d9866f0266 0x41c0a080010272 0xaba079c17b0042 0x71417c802d0162)))))) (q (q (q (q (q (w 0xcc407d808b023a 0x34005804900ca 0xadc335817b01e6 0x50401081330272) (w 0x1bcc08d408b8002 0x9ec1ee8a2281e7 0x141409982670dee 0x3ee00080950032)) (q (w 0x10bc17680970e51 0x22c07d866f0852 0xecc03184b90002 0x1d02000c1410042) (w 0x40a080210312 0x14e409485368003 0x860a48a4f086a 0x13a031c8b50499))) (q (q (w 0x9342ab408b876a 0x425d40978aba 0x9ec522801a81f7 0x4cc3b4410783ce) (w 0x4e627e86068243 0x50609d842f0a99 0x504025c04b0aa1 0x50600c811b0272)) (q (w 0x100c0e3892f0691 0x6400084370292 0xe24025813b0a9a 0x504227844b11fa) (w 0x99c276801b1172 0x9d40f380190236 0x48408381b3034a 0x155c0ae81b68283)))) (q (q (q (w 0x41c00d813b012e 0x46c13a804b0282 0x48413381070032 0x12c04581b68097) (w 0x109409c408b8c12 0x22c09d8557076a 0x1f82045c04b020e 0xf7c09840978266)) (q (w 0x2dc070808700aa 0x292443288fd08b6 0x7b402584ed0266 0x6c400d808b012e) (w 0x6e08381210366 0x8e32a80230029 0x24006800f09f1 0xa3c13d86cc8097))) (q (q (w 0x6da045c1330036 0x22c0f48609012a 0x21a00dc01b015a 0x48a043c08f05fa) (w 0x1a54044408b8356 0x19ac09980010056 0x23e00d87410036 0x6c04780510cd5)) (q (w 0x2882047c01b056e 0x224035866f00d2 0x192c02981330056 0x6c33582b70012) (w 0x1a600d8741011e 0x1d02035c01b0cd5 0xae00d806b0056 0x23e1a3832309e5))))) (q (q (q (q (w 0x23c212872b0e51 0xbf40128007000a 0xabc04381ab0346 0x23f414986950416) (w 0xac06280f50162 0x1a400482b70e82 0x4cc00d866b0002 0x82c01282af006e)) (q (w 0x2c432c80070002 0xac09980c501ea 0x6c33582b70e82 0x19ba003c0690012) (w 0xa4c32c802b8852 0x1d04003838911fa 0x6c03480090cd6 0xde2138292800f))) (q (q (w 0xa4a034c42f0e51 0x23e47e80878852 0x22a04ac1090c1d 0xdf400a408b8092) (w 0x2b61368206812f 0xbe417e88bf068d 0x4fc2a940c5855a 0xabc0fd86d30162)) (q (w 0x1c0998001018a 0x1d04063866b056e 0x1ae451040e18036 0x29c2a981130082) (w 0x10bc39483b501c2 0x1c16082990cde 0x1061b3801b058e 0x1041ba8389011d)))) (q (q (q (w 0x19ac3a08001018e 0x10614c801b0cde 0x10bc39482070769 0x19bc3a0838f0232) (w 0x11b2070c01b012a 0x41ba83b50676 0x3561ed80d481eb 0x3d40608371015a)) (q (w 0x46c39c84190e82 0xcd2056c01b012a 0xe207ac2fb083e 0x123405883f513d2) (w 0xadc3a0813308c2 0xfb404341078036 0x3041b880d5020e 0x2b408c80f50cde))) (q (q (w 0x46c04a826d01c2 0xb0420c87390082 0x6c3a082c7000e 0x3140538346810f) (w 0xed426d8335055a 0x2b408c808706ea 0xadc3a081330002 0x38416380070582)) (q (w 0x10408d809504da 0x1a400d84190e72 0xdea020c01b0cde 0x23c33540878002) (w 0x6c3a083890cde 0xe413386f2811f 0x23f408d833f06a2 0x182435c83f70216)))))))) (q (q (q (q (q (q (q (w 0x674032837906e6 0x147c39481490052 0x10a4219842f086e 0x10643a081330002) (w 0x23c020866f0e72 0x1c2a980490a16 0x2b600d866b056e 0xde2062c0010ee9)) (q (w 0x10404780ad0182 0x6c28587410002 0x1a615180688083 0x19bc02088fd0331) (w 0x23e00d850b0cd6 0xd52056c01b079d 0x108419d8375018e 0x6c20c87410002))) (q (q (w 0x3541d2809481ab 0x1ce4099803904ce 0x6c15b80610b7a 0x21a4014872881ab) (w 0x1ce400080d5073e 0x35600d80610b7a 0x352014c029029d 0x19bc00080ad02e2)) (q (w 0xadc3a080b10712 0xa41b040ad8036 0xe24056833f02e2 0x1042de808f0556) (w 0x10600d80010e82 0x5428f842705d9 0x1144021408f8036 0x23c21386088087)))) (q (q (q (w 0xcbc32580150a3e 0x1d04335850b0652 0x1a8a020c0410036 0x522047c22912a6) (w 0x79428840ad80da 0x109c21a82930292 0x3861a2837481ab 0x147c02080d500d5)) (q (w 0x8f42a940d58036 0x354154802d02d2 0x1c00d8133056e 0x1ca2035c04100d6) (w 0x1ac3a040d5885a 0x10cc28f406b8036 0x6c03580f58cde 0x2440ee809a80d7))) (q (q (w 0xa4a06bc04901ae 0x28fc04a87370702 0x1c8c0b48729005a 0xadc3a0813300ce) (w 0x382083c39f0cd6 0xbc08385530182 0x1d041c780070002 0x5c44e740e18036)) (q (w 0x41c2a941098002 0x424384d50212 0xe3c285866b000e 0x386070801b0e82) (w 0x147c07084330cdd 0x6c07a40e18036 0xabc0538a4281eb 0x304057817106ea))))) (q (q (q (q (w 0x1c8c06a41078002 0x3d424381070aa6 0x19ac15b80070002 0x1d041c7851f0a16) (w 0x1ac00d813301c2 0x20c15740d58082 0x49c48081af0162 0x23401681ab0116)) (q (w 0x154c2ac804902d2 0x19ac15b87410266 0x72c083402d8a16 0x232041c0010182) (w 0xe409f81ab0226 0x4cc06b40398092 0x224089808a8163 0xde416082cd0122))) (q (q (w 0xb402480390162 0x38406a80830aa6 0x19ac15b80070002 0x1d041c7851f0a16) (w 0x1ac00d81330082 0x10441e98340805b 0x1a7c122842f0e52 0x6ac0d2808d00f6)) (q (w 0x3dc05380a9023a 0x4cc000837506f2 0x2c0168041000e 0x6c33780af0182) (w 0x114c1f184908073 0x10a414981e506fa 0x254240818f0cde 0x1ae510801b0232)))) (q (q (q (w 0x19bc0178039071e 0x14c17f82f3031e 0x3c020801b055e 0xe6000802d02e2) (w 0x19ba03dc38d11f1 0x1a7c079406980d2 0x19bc03484370292 0x2942b982670832)) (q (w 0x14c08f812701fe 0x4cc03d82af0072 0x5c4060800f0036 0x19ac0578001005a) (w 0xe600d82b70036 0x1222029c1950129 0x31411f84a704ae 0xd5c379811b018e))) (q (q (w 0xe7c01c841900a6 0xf9c00a802f08f2 0x42c00d802d0002 0x25420c826d0e72) (w 0xa42de40538036 0x6c000803900a6 0xaa014c02d002a 0xa4c01680150036)) (q (w 0x44c3b9402b8036 0xac0f589d1089e 0x154c02480410266 0x19ac15b80070072) (w 0x522014c0290036 0x6ac046402b83ca 0x49c08980e880a7 0x19ac15b8133038a)))))) (q (q (q (q (q (w 0xbfc035866a80d3 0x63c3378389055e 0xe3c285838d0f02 0x1e040c7802f0036) (w 0xe34016804100d2 0xe42a980490a16 0xa433582b7000e 0x116404a402f8036)) (q (w 0x22c1e54069873e 0x19ac15b813300d2 0x12a4218872880d3 0x194089814900d2) (w 0xb4020803f007a 0x142c1c4838d055e 0xe42a9838f0232 0x6c014866b000e))) (q (q (w 0xbc029802f04ce 0xadc33585530092 0x1c00d81330072 0xa600d87410082) (w 0x69c39487c9149d 0x154c0878193116e 0x4cc028827906de 0xadc3a08029000e)) (q (w 0x1e00d850b0cd6 0x1437882bd1035 0xb4c00a8984800b 0x541ae401b86fa) (w 0x522014c38f1062 0xa44c2866502ca 0x11fc17b40298482 0x16b4080820e805b)))) (q (q (q (w 0x78c08a8555003e 0x2614332802f8292 0x18f201cc0190b2a 0xe400a82d3005e) (w 0x11a017c0190b2a 0xbc1be8039800e 0x17ac0d486d6805f 0xe400d814903c6)) (q (w 0x6e36c80290032 0x18f4014c8410045 0x12c201ec01b000e 0x146c19386c103c6) (w 0x17ec00a887f0c96 0xf6200dc01b0bb2 0xb4c1528149022a 0x42c01e801b0bda))) (q (q (w 0xcdc2d680070bf6 0x17aa00dc001005e 0x2cc21f844b0352 0x78c25d801f081e) (w 0x189400085fb0032 0x14e41c2863d003f 0x1992017c0390036 0xe1400f802f002a)) (q (w 0x6c29c803906fa 0x95402a867a803f 0x1c2ec82b90146 0x6c29c80190b2a) (w 0x7c0a489850002 0x52400388a8805f 0x2e401785ed003e 0x6c29c80190b2a))))) (q (q (q (q (w 0x2e431f8012803f 0x8c400386110ac6 0x7c31280190b2a 0xbe2fd801b0a72) (w 0xe1400384ff0bf5 0x14e4017801f0c4a 0x230c0a4401b8036 0xe60c68148805f)) (q (w 0x1af201ec31f0291 0x19fa01fc1490286 0x77c0824041845a 0x7e00f8606808f) (w 0x412024c8390291 0x180a028c01903b6 0xefc14040539376 0x1a6428859280cb))) (q (q (w 0x1652035c9e10c39 0x77c110407b885a 0xea4023872e8107 0x18b42128626808f) (w 0x5e26880168113 0x4f2045c17510b9 0x180c2d2826d0ffe 0x166c1688632811b)) (q (w 0x5d417840918b8e 0x1dc2052c5ad012b 0x2c605b80af899a 0x2ce306853f0549) (w 0x294085832b0115 0x22e21784370292 0x1254138838301c5 0x16d424083a5096a)))) (q (q (q (w 0x157c2cf85b303ee 0x29621d83d10b4e 0xa0c3878183002d 0x7cc11786f304d2) (w 0xe942b386150b3a 0x5e0858437054a 0x5c30782d10b21 0xe9415240178216)) (q (w 0x5c0e485bc818b 0x22c052810b0166 0x242045c00707a2 0x272c23840918216) (w 0x52405f83b50566 0x1644062859c814b 0x2941da83688167 0x22c21b842f0606))) (q (q (w 0x1ddc299408b800e 0x14c2c740a58c02 0x18042d2809500a7 0x9b413f858e818b) (w 0x1a6c39c80c481ab 0x10dc0a4808b0b76 0x26ec2fa408b8606 0x16e42d185f30b1a)) (q (w 0x272c379858c818b 0x2842fa803f04da 0x169a06bc5b90b46 0x16d400a837d0efa) (w 0x38e04580d701c3 0x3a651589cb0291 0x127419782230259 0x42c04a81491456))))))) (q (w 0x1d72079c0010572 0x143c19d83010192 0x16f42e4892104c2 0x408580f30206) (w 0x22c06b80e305d6 0xc98002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(1,8486502173637977514081),(2,70730683843130786994831495),(3,33),(9,20106601917395090568547027024315908121),(10,15503917263),(11,3691698164114491938767552006021152),(12,1581239),(13,128655813328993),(14,106113409409163),(15,136904902713450),(16,7637771797315648897048),(17,127007485796494),(18,122060287918215),(19,74960263689513350329745463),(20,8523328091295425454112),(21,132503030603822),(22,9039904513992279613490),(23,1126006572424060974),(24,8191331766408305827975),(25,594267438150850188057619390496),(27,131954281078817),(28,12550758446),(29,94018043199622),(30,1058448727105191982),(31,927847088838262816),(32,4611978784842451255321),(33,9187514493733734596722),(34,132505111470273),(35,1035930181091844154),(36,132502560817198),(37,13087408161),(38,1121499123834839191),(39,128655813894240),(40,129208052883631),(41,6715159827867574427680),(44,1085496716705767538),(46,1044962120432017454),(47,1080944732324888602),(48,105565599039515),(49,614065412204744604099581534267),(50,4612194975767178215456),(52,126457663111222),(53,136355147202680),(59,864776898751496253),(60,8117414155484147122321),(61,128655075106870),(62,9150422813657874776121),(63,1040450825162973326),(65,1085493966584332463),(66,136903090692231),(67,14094483606),(68,16108044412),(69,9150670555076613324879),(70,596756921264649087701286920224),(71,9150449849555196051513),(72,74960485185552423896965179),(73,105563317993505),(74,1085496718316200111),(75,15503843417),(76,596756922592927268598225174681),(77,1425511),(80,113262180548635),(81,1121523314701467842),(82,9150269657185683734560),(85,113811735830663),(86,113809185431598),(87,67102246001657340490571865),(88,67102246001657338141548567),(89,6715024713830700941338),(90,4612231017210728382493),(93,106113409425454),(94,14497112087),(95,127005874454574),(97,1040432681274515591),(98,74961001739458772418019360),(100,5030634338627100288670702727028768),(101,113811735502963),(103,4132561623150076985416),(105,9664471073),(106,55010737023469092134674464),(107,571990564913943297469077635104),(108,1121528813870244034),(109,614090802672497257325397401632),(110,1058472918306521134),(111,84122774093920),(112,8523328109437367304224),(113,5030634338627100288633317720801312),(114,9187564045425672986799),(115,8485961676806473244704),(116,69822218154075798098108448),(120,14564114486),(124,58034195270651978623410208),(125,250),(126,2535588436399407120580972234022984),(136,1116995523670302840),(138,106114617417881),(139,584378731421040985658298343599),(146,12281847872),(148,8671010159969080557682),(154,11141234734),(155,105563586428961),(162,107206343393294),(164,1425454),(165,137454725906634),(166,9150643509288452178040),(167,128656686448704),(168,9187577559523089989808),(169,128655746277440),(170,113809520910451),(171,4178651785109840639047353982476320),(173,1040445322905780250),(175,1058448728984363123),(176,8634076139426088837262),(177,113811198754951),(179,32040223802814887316750346),(181,1062978719843836079),(182,1819509228529057826),(184,122060086124691),(188,837770147750010995),(190,113259563843727),(192,37783396411922195417628704),(197,131953878057007),(203,9150666051479267827827),(207,8855274904082622922784),(218,1040445325658185842),(219,1425521),(221,16846184635),(222,9187564043226314039467),(223,563016481593163864),(224,15772401778),(225,16107815036),(230,72846303959899646807064691),(232,15705161824),(233,8523238035801190350995),(240,132505043869831),(250,102265051127866),(251,9150449853955188408377),(252,126457662414941),(254,122059683815566),(255,100617327632498),(256,136355147006072),(258,100067571810419),(263,58337164838512964110049306),(265,131955220553821),(267,11879456814),(269,16108011610),(270,9150666030035837517881),(271,1121499123901980838),(274,9150666037728257966112),(281,292766414929133593),(282,7084234306636160098336),(292,1053956124540297330),(293,544998780790300697),(295,16174686254),(309,105563586494497),(313,927827290380312637),(315,596754201993319784273983955086),(319,544971293066715168),(322,1824012830304206920),(323,999912929817378960),(324,70730683843130790551601290),(326,1058449279075868826),(328,9150666051479267909839),(329,131954281152545),(330,8855477611153214087283),(331,517949695235383321),(335,8486322025807343632518),(338,3579082731498452025370),(344,16107552882),(345,128656686399546),(346,132504104468637),(347,12886179873),(351,127008761045127),(356,36573880323514957748928546),(357,136354878570616),(359,1080983221607956624),(360,4612203968122623287322),(361,15705161775),(362,16107815026),(363,8892285521560992071823),(364,72542411928684700870565913),(365,8892371093803075444872),(367,126457662865432),(369,4868350295743324740861199970140215),(370,15436054575),(373,128657760141427),(376,132506923163814),(378,337599989511193683863314159382515822370848),(386,4766938247725361725835215040094342),(387,15705358432),(392,72543186917134474973069424),(396,131956831944768),(398,4243043903368260304922),(402,8892371099300633428145),(405,9596829722),(406,9261238384991253782554),(409,131953878229050),(412,8855274888140710969399),(415,14295916658),(417,117112149532786),(425,1040445323443585139),(427,75264524642107217510154355),(429,129207784399023),(431,1130540408151400601),(437,131957100331066),(438,16107143247),(456,97311141593120),(459,1085497266461483153),(462,4612167954171158822938),(468,131956831895610),(470,684582881448050712),(471,1810588),(472,16108011567),(474,1925234),(480,129208120270962),(481,8855491124700875268211),(482,15436898419),(483,15705333875),(484,124804368777350),(486,136903225057395),(487,126457663193152),(493,16846250098),(495,12483526683),(498,122059751022787),(499,14899937475),(503,1035913683047768114),(504,53332421091350),(505,16443408499),(508,1121530463808970936),(510,102266795638811),(514,15436726362),(515,117112015798416),(516,15436726396),(519,138004414283891),(521,1121528812863561843),(540,37783396492999085485949016),(542,69517846773262505013010464),(543,1121528813869990002),(544,4169401058205087760416),(545,1121528813870227632),(546,8671010165468115255410),(547,16645005427),(548,7158178969948368552070),(554,9187455929892188864646),(556,563016481593065532),(557,117108257243250),(559,116006195052594),(560,1121523865061326963),(564,96768432914478),(568,15705161852),(571,69823657391990495759581326),(579,136903090839667),(589,138003944398963),(590,67103057766500562993897504),(591,137455598067826),(593,12483264539),(597,131956630470770),(601,15704399968),(603,16108044378),(608,8670969627573977735313),(610,562985691509030944),(617,127007553347786),(626,16443400307),(627,75564763627946491797192819),(629,1080944184179867760),(631,116010692010099),(632,15705358542),(634,131957100298294),(640,106114617417761),(641,16108011616),(643,5050916748231637384730914582872096),(644,9224457533572756660429),(649,409860005374984217),(650,113811266068619),(655,126456722931745),(658,131953609793590),(659,62265435531203597015040026),(676,1532018),(677,69521425914555644511199329),(685,113813011087502),(695,1085495067505336465),(697,127007485812883),(705,1116998272919207993),(706,52780517818382),(741,475425800392079190192571941004),(779,126457663143994),(780,16108011726),(784,102265050628118),(797,16108011694),(798,16108044494),(799,50031738748950),(803,7158178974346951868550),(805,119310703411353),(806,126456320278555),(807,544971292731129894),(808,1085481871218172070),(810,127007485771918),(815,114905475383328),(817,999911280751091847),(818,16108044518),(819,50031738748942),(820,436899195996561422),(821,12886081569),(822,75264155599128906498711686),(824,15705358460),(831,562985691509096480),(832,563003284097818680),(833,1044962122311065775),(835,136904768495769),(837,80273610948698),(841,837749804301860922),(843,15436726368),(845,15705161818),(848,136905573728409),(850,113262583488576),(851,131955221332032),(852,14899765398),(860,1040432130981970062),(861,1053928081825734717),(864,8892384612848361922736),(866,927821796849270862),(868,842269899086766219),(869,72845971941027068830597314),(873,999917878827737235),(879,132505715417264),(880,72543740508641409404895374),(881,16108044462),(883,15704899680),(884,1278045),(889,517946946456313882),(893,6494042121949904592922),(895,8523413684425008275478),(897,1085484072456282306),(898,1126029114626760843),(899,1126029114626662539),(900,544971292731113504),(911,999917878425231510),(912,127007486197902),(918,16107815002),(919,128658297012282),(928,12886147105),(932,562999985562935346),(936,50583642390587),(942,127007687565462),(943,15705358426),(950,563013732344275035),(961,1121528814138876080),(975,136355549880537),(985,563003285842821152),(991,128656686366774),(993,127558852821199),(999,136905372786896),(1007,7158129430352400441490),(1008,132504104689824),(1011,15436054641),(1012,1116992773347090489),(1019,4612231007314720849945),(1021,16108011644),(1022,508960090113040416),(1026,1040455772025577647),(1029,15772401851),(1034,10133700622),(1036,927843780974084118),(1039,37783396492999085485940824),(1041,8670969628123868012742),(1042,9187564032779745771696),(1043,136903761952962),(1054,5050916748228279694518374927654944),(1055,10133700634),(1056,78621188775968),(1060,1085463728873414798),(1067,8486322025257252274310),(1069,896312544523829383),(1072,16779141315),(1079,93469629595694),(1082,136905372786883),(1084,136355549855864),(1085,873796744135131270),(1090,4612231017210728341529),(1091,91812912316438),(1094,127008761307302),(1095,8523413689381267292294),(1097,107212048482320),(1098,864791194214596668),(1100,127558852665510),(1102,127008760782983),(1107,927794855458488352),(1114,4612231017210325721117),(1125,1116976276981891161),(1129,8670987641421523443850),(1131,9187519004479986278547),(1134,6936818044912077586583),(1164,128658297061440),(1165,9224430507025914781835),(1167,35737819299865),(1170,1053968766440915078),(1172,132506923163790),(1176,1085489020795371696),(1196,9150666051479267631279),(1197,106115422945455),(1212,132502896591014),(1218,15705358383),(1223,517946396499173398),(1225,5387070839943004946446),(1231,106662896787594),(1236,837770698042949747),(1245,4612230989720387510304),(1250,4612231017210728636476),(1253,571983612963016482072044199968),(1254,37783396492990288990052411),(1258,409871000759820320),(1261,136347495702621),(1269,136905372786877),(1274,15436726319),(1282,16107814959),(1297,837755299107913761),(1301,4612095881731566329888),(1314,869298093987930257),(1319,1425515),(1323,102265050628110),(1325,16107815008),(1330,9150512885652569923662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577777 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe2432587031045 0x42f1854101e7 0x16dc079852c81eb 0x3c412580f505a2) (w 0x3ce00080150572 0xf8c32781bf0b91 0x7cc44687c302de 0x3cc1be80f1078e)) (q (w 0x38c0858091002a 0x32604580d70192 0x41f2832f050d 0x16e407485f481c7) (w 0x31604585a3018a 0x142424f84450029 0x1ae2079c3c107b6 0x31207bc06f02c2))) (q (q (w 0x3dc1e4410181c2 0x3de00080ab100a 0x40e00082b90939 0x1c0c19f883f0eb9) (w 0x324062810b0206 0x21040fe40c98202 0x406280c90b42 0x404a82ea818b)) (q (w 0xe2416b8822812b 0xae405280230c96 0x9b400085d1002a 0x10c42fd40a58b4a) (w 0x180c04a8149014a 0xae40da80f6812b 0x3cc52785fa814b 0x22c2f28095011a)))) (q (q (q (w 0x180402980c50b76 0x1c06285a50b76 0x22e19985a280a7 0x5240638175015d) (w 0x17dc3fe8a051196 0x23600085e50bfa 0x27540a489cb06d9 0x22c046805301ae)) (q (w 0x10a4315408d80a6 0x5e02983d1002e 0x5c2c682d10be9 0x14c046808b0216) (w 0xc1200bc0530e5a 0x1104114807d0186 0x10ac1b58149012e 0x14c2d785a10b4e))) (q (q (w 0x3a4316407d802e 0x25604b8440811b 0x2be14181d90a2e 0x5d405782291351) (w 0x1ae424d84ba8187 0x5244ac80c300da 0x5c029808d0856 0x110203ec00100fa)) (q (w 0x26a4114812f0162 0x1ae2058c00100aa 0x5d42fe80b10322 0x17dc21584b70292) (w 0x1f6029807d0bfa 0x16bc10e884105c5 0x1f400b80530b2e 0x7dc22085a68163))))) (q (q (q (q (w 0x2c404880c3812e 0x52048c01700fa 0x2bc11780c581e2 0x31e01187e8815f) (w 0x195407880b7131d 0x2bc03680c7002a 0x10ac0a480c30122 0x24603e80170162)) (q (w 0x17dc2c7822f0129 0x14c04886010bfa 0x5e003807d002e 0x92c296832b0045) (w 0x167c03081250b12 0x171c2e180070d4a 0x18f200bc053002e 0x14c16a407d8382))) (q (q (w 0x5c1da4091802e 0x2be1488014812b 0x6da046c08d0b5d 0x14c04683b5014a) (w 0x12da046c091002e 0x14c0468017076a 0xa2400580cc811b 0x1b400286550046)) (q (w 0x14c1b540058002 0x1c417a4023812a 0x1431f86e1016e 0x36c0a480150572) (w 0x24400b80530002 0x2c60118095011a 0x12ca014c0290fd1 0x541be80290882)))) (q (q (q (w 0x25404680910162 0x1c418840238046 0x12dc1e080ae8053 0x5c02980910046) (w 0x8e02986a7002f 0x16ec333805502b5 0x8c00b859f00c2 0x14942c64017800e)) (q (w 0x14e0ba89a88047 0x152a038c07b0b25 0x5e4001407b8002 0x1164165408d8002) (w 0x7e430b840904da 0x1bea048c0170d2e 0x15413684c5039e 0x18cc300810b0cce))) (q (q (w 0x187421a81490b66 0x3f41dc4095802e 0x12541c1837f0876 0x16a404681f7074a) (w 0x16ac21a81490902 0xfec00b85b50b4a 0x61c18e40b1812a 0xb741be832d082a)) (q (w 0xa7a061c751076e 0x75c291806d03c2 0x125c1c1828502da 0x30c1d183a10592) (w 0x9a405b8709039e 0x7cc11786f30422 0x10d40a4808d0b3a 0x187c25186150ace)))))) (q (q (q (q (q (w 0x25400b83c50c06 0xa046c0b10122 0x352061c0010196 0x5c04680c3139a) (w 0x2360588091012a 0x14d404781ef0e91 0x183c2fb860d0472 0x183c33f808d0b4e)) (q (w 0x86a046c08d0b4e 0x1fec00b8879139a 0x140c04680170752 0x19c4046c017011a) (w 0x234035408f802e 0x1ec0a44091802e 0x1c203dc4f1130a 0x24403dc07b1376))) (q (q (w 0x5c046872f011e 0x23600b808d060e 0x1d7a01ac03502cd 0x2342e4408f8216) (w 0x18604680608123 0xedc17782c3019d 0xe6c19e876d0772 0x109c2168481074a)) (q (w 0x24403085bb0b7e 0x16f400b808d0b8e 0x2361da8061811a 0x702048c0ab0291) (w 0x400b872f00c2 0x1841da8670812b 0x10d421e4061802e 0x192c38f82ae8157)))) (q (q (q (w 0x1ec18340b188b6 0x18400b808d00d6 0x23448c4061812a 0x186003801700c2) (w 0x1ee2d287b30b69 0x54441384e506e9 0x104a046c0010886 0x3c428340958716)) (q (w 0x1aa422a83e68187 0x31e0008009001e 0x9041c7802d0d41 0x7cc05b80b90a62) (w 0x11da016c0010b46 0x40fe8015070e 0x32e02786e68193 0xb3a067c45f0eb9))) (q (q (w 0x5439084d300da 0x1e7c443889881ab 0xef40f980cf016e 0x6400a819701e2) (w 0x16bc40f85b4819f 0x33c2d985a5012e 0x1b8402f8028812f 0x6c002810b084a)) (q (w 0x2bc1e084ab096e 0x25c00c80150572 0x7041b540058002 0x160008097000a) (w 0xc94014c65f0d81 0x6400a837d078e 0x1b2c2008396812f 0xd3c005888f00e6))))) (q (q (q (q (w 0x19543ae835302aa 0x415c80150032 0x14cc4428602815f 0x8c407a40d78c02) (w 0x1d4410889db074a 0x7344cf82dd01ae 0x2bc05b8621003a 0x7cc04b82b901c6)) (q (w 0x1400c801501e2 0x1c0c04c8394812f 0x1b7c3ae86a9069e 0x35a04cc001002a) (w 0x188409581150216 0x25c0f18099016e 0x6400a80f1000a 0x9c00e899e812f))) (q (q (w 0x16d405b84810c42 0x14527801b015e 0x168400c801501e2 0x4a06dc0970b66) (w 0x151c08a852b0462 0x78c04c80b707e2 0x157c2d985a501b6 0x5407880970b52)) (q (w 0x6a009c0050032 0x25e00c8a4f0252 0x25c0f181c10051 0x14009801506fa) (w 0x10dc45340058002 0xad2009c0050292 0xcec293802982b2 0x2dc009837d06ea)))) (q (q (q (w 0x28412585311032 0x168c2c685f30bca 0x640a48437140a 0x2ca009c001000a) (w 0x642c6858f07fa 0x17bc21c85f4812f 0x42c1128213054a 0x18a050c0050e5a)) (q (w 0x9406086c5003a 0x29941cd833b06ea 0xa942f985ef0bea 0x42c050837d0426) (w 0x22c00080050e5a 0x42c1074025800a 0xf7c107406381ae 0x25c0f18063022a))) (q (q (w 0x960098025000a 0xa94013811507bd 0x168c2da83a50902 0x25c01285b30b4a) (w 0xb4a009c0050026 0x1fdc2984025876a 0x1534137839c804f 0x10bc1d28027022a)) (q (w 0xacc00d84710216 0x5240e0869b0402 0x40028013004a 0x5242158609000b) (w 0x9e00c80c48027 0x14d42a8801d01bd 0x1834307824b116a 0x1b9c07180af0bee))))))) (q (q (q (q (q (q (w 0x169c0028013004e 0x143734013800a 0x169a009c013076a 0x26200ec005019e) (w 0x17dc085812b016e 0x4c00e81e3000a 0x13a00ec0050b4e 0x14009801d0382)) (q (w 0x22d42a840138002 0x52429a81150c1e 0x17dc30684370496 0x1400c85e70b22) (w 0x417540138026 0x1400985a6803b 0x40e080ca8027 0x14ea002c0050026))) (q (q (w 0x13d421283c30a26 0x6425b801f06d6 0xeec2c24013800a 0xdf44118055062e) (w 0x31c05184870192 0x6400980150572 0x1692009c001000a 0x4aa009c01301c2)) (q (w 0x296c10982a5005a 0x1cb408580190046 0x4c04580050026 0x9e43a80d88027) (w 0x14c2016c0050026 0x163440c80b90d0e 0x103a027c019086e 0x13c0a484bb01ca)))) (q (q (q (w 0x1400983ed005a 0xb615880138002 0x1bc212805f09d5 0xe1c03f801f0062) (w 0x12dc1b5810b002a 0x4c002802d0382 0x4009807d0002 0xb60028027003f)) (q (w 0x40a481c105a5 0xc40f1843e8063 0x14009801f005a 0x6c3034005800e) (w 0xc5442d88568027 0x14332401b8002 0x1431d800500a2 0xb6002808e803f))) (q (q (w 0x1c400f81e3041e 0x1942018c0050032 0x58c22d870302fe 0x6405b80b90a6e) (w 0x4ac00285d703c6 0x14016842d09e2 0x1c4018801f0026 0x9da016c0050032)) (q (w 0xc6000832f00da 0x4e009802d149d 0xb6009800500a1 0x13e0a484350c99) (w 0x10d429b802907dd 0x7c0a480b903e6 0x13c0958005005a 0x82014c005005a))))) (q (q (q (q (w 0x2e44fa80590162 0x5240028019016e 0x8600083db10c2 0x4ac0168005009d) (w 0x4c014802d0042 0x10d42c94013803e 0xb400981490043 0x4e0038019000a)) (q (w 0x2e4295811514ad 0x10d40a480190b0e 0xa600980050b56 0x9dc18b81f50771) (w 0x14ac08a802900aa 0x78c2d385870172 0x16ac21a81490c2e 0x4c00c801f000a))) (q (q (w 0xc5c03d40298002 0xa4097805504ee 0x10d430b814903c6 0x169c00c80050b56) (w 0x7e000801f0026 0x7c51185010135 0x4c2d380050b56 0x4e24380c8800b)) (q (w 0xdd200fc001061d 0x40b840298002 0x13e00086a8805b 0x1302028c0010cc5) (w 0x440540598002 0xe000800280bf 0x7f2031c0010da5 0x6740a440018002)))) (q (q (q (w 0x1ee0c8814880db 0x52203ec1730291 0x6e4039407f82ee 0x23e0e3814880e7) (w 0x52204bc1e30291 0x1bc0a4409b82ea 0x2860dc86e280df 0x52202cc0590291)) (q (w 0x234c0a440af8fbe 0x2ce4ad81488163 0x52205cc8490291 0x45c0a440c18d06) (w 0x32e15f81488193 0x522067c9290291 0x5ac0a440d7851a 0x36e48d814881b3))) (q (q (w 0x52206fc9790291 0xd6c0a440e18d92 0x3ce0e9814881cb 0x52207ac14d0291) (w 0xbc40a440f78222 0x406224814881fb 0x522041c0830291 0x6f40a441038a2a)) (q (w 0xfe0dc803e820b 0x38a023c0470291 0xc40a440e38372 0x14e02981488063) (w 0x52206ac0d50291 0x2940a4401b8036 0x41e0028060814b 0xf3a084c0050631)))))) (q (q (q (q (q (w 0xdc28f410f800a 0xc6433f861e806f 0x1a043164111800a 0x140c1d48111084e) (w 0x192088c0050632 0xc64136821b074a 0x44401987e7000a 0xea400285030632)) (q (w 0xcc00280368067 0xaec0284033876a 0x1bc036801a806f 0x324227401b85ce) (w 0x14620e832705c2 0x16ac21a820d008d 0x1b614b83ac808f 0xb601680370021))) (q (q (w 0x7cc03680050469 0x31c04a82af005a 0x41c0198051008e 0x16fa019c20d0036) (w 0x11c019843501ce 0xc2019c3b5000a 0x1c019402b8056 0x10d405585be8063)) (q (w 0x10143a484088067 0xc430b81f3021e 0x1400b8031876a 0xe3c00a8a5a802f) (w 0x247c29a80170062 0x169c0f980050b7a 0x28c14d80d4806f 0xce2023c031002e)))) (q (q (q (w 0x1a9c109815700ca 0x143968a5b0386 0x1b602380658116 0x1b452d81470d4d) (w 0x197a023c005008e 0x54269803706fa 0xde02382e10062 0x11c00280590cd6)) (q (w 0x11c0038064808f 0x18b451585fc808f 0x140c5842b0b86 0x14215829280b3) (w 0x11e023805980b2 0x1b60188017004e 0xda055c3a51079 0xc400b802700b2))) (q (q (w 0x90a02cc065006f 0x11841f983f9071e 0x1f3c3c181eb080e 0x1401b805907da) (w 0xde0188017041a 0xfcc23080eb07f1 0x24c09b8407024e 0xf340f581ad06ae)) (q (w 0xfb43e7878313d6 0x4cc036804710ea 0xc400b8005006e 0x54c2e14017876a) (w 0xde00b836a8063 0xc2023c38f0029 0x1992018c005002e 0x5c0444059802e))))) (q (q (q (q (w 0x11c020853880cb 0x16403284250c7a 0x5c01b81070062 0x1640238106806f) (w 0x14ea020c0170c7a 0x194018804105b2 0x2092018c007006e 0x15c3344037849e)) (q (w 0x94426281d702ce 0x1d7c3a4810b03e2 0x19c413686110a36 0xac00289190e5e) (w 0x5c4c2820d09e2 0xe941ce40418062 0x104216875f0c9a 0x2464397867104da))) (q (q (w 0x5c1838005002e 0x10406983068083 0x8344c284f10056 0x41a015c031002e) (w 0x1060158031004e 0x74415980ab0d35 0x140208471029e 0x41c0158031002e)) (q (w 0xae0628017800e 0x131403d81cf08d1 0x1fec10d866700aa 0x199400283a90632) (w 0x23a020c02b0063 0x2fc04d807b0722 0xc402080530452 0xed40524053803a)))) (q (q (q (w 0x1c02980310082 0x1a2c33386928063 0x14a4068867e8083 0x18fc1d2802d076e) (w 0x167404a858f055e 0x161c2c5803100c2 0x5c2c880050b12 0xed400d803100a2)) (q (w 0x5c038401b8056 0x30c030401b8036 0x1401885890b0e 0xc200dc01b002e) (w 0x18c157402b819e 0x1a4c016c095104e 0x2142d0802b00de 0x6c018810700a2))) (q (q (w 0x21401689928057 0x6c018806f00aa 0x33c02a8051028a 0x740158031020e) (w 0xc41278102803b 0x412480108057 0x461a180428003 0x7fc0088703006d)) (q (w 0x402a8041001e 0x41c04283b50056 0x600d8031003a 0x17409a830b0f9d) (w 0x404d810707da 0x600380310036 0x407880150041 0xec40004011802e)))))))) (q (q (q (q (q (q (w 0x76033819e8037 0xb8400e866d00e5 0x16842d380a30026 0x41c00880850002) (w 0x20541a9401d8036 0xb8433680730016 0x4c02a81450146 0x41c00880850002)) (q (w 0x28a008c01d0036 0xf04430814b05c2 0x41c00d801107b6 0x2840004011800e) (w 0x10d42d540118022 0xb9400040138002 0x400280130066 0x1c0088107004e))) (q (q (w 0x400b80228003 0x4406e81088023 0x1864074872c8027 0x4400981c30116) (w 0x18f40008a050002 0x3ea008c0070002 0x5c034401386be 0x4e08380130002)) (q (w 0xd200dc001021d 0x19fc12885e9046e 0x199c08582a50466 0x1024136840503f2) (w 0x185c16f869707f6 0x4c000801b09e2 0xaca009c00113ea 0x5c2c3809b01fa)))) (q (q (q (w 0x162200dc0110002 0x7600b8005017e 0x30404d80fd078d 0x5c00d801d0186) (w 0x1401f801107da 0x1600981070002 0x4421f824f0021 0x41c0008005004a)) (q (w 0x12b4000c0070026 0x4612d8000800b 0x2009c10d0001 0x974000401784be) (w 0x7601c80008037 0x2010c2750001 0x9e4000402384b2 0xae2a48000804b))) (q (q (w 0x2018c05f0001 0x2c4000403391ba 0xe60598000806b 0x201fc0d70001) (w 0xbc000404181b2 0x10e10f8000805f 0x2026c04d0001 0x384000405189ce)) (q (w 0x15e072800080a7 0x202cc0f30001 0x3dc000405d81ea 0x186080800080bf) (w 0x2031c0830001 0x191c00040658fc2 0x1a60dd800080cf 0x201ec03d0001))))) (q (q (q (q (w 0xc183400182be 0x15c332400380d6 0x14382803480af 0xac1e2805680d7) (w 0x6cc00b405780c6 0x15c04880db00ce 0xf14020807b000a 0x1ac383803c802f)) (q (w 0x141e28017006a 0x24400140178056 0x5c2788057002e 0x5e01886648007) (w 0xb41568327006d 0x1840378048805b 0x214018802d124a 0x13c402b8003002e))) (q (q (w 0x3ea001c02b0062 0x1f403340118022 0x5e10b8053011e 0xc41e381970005) (w 0xac016c0310c7a 0x151405a8590806b 0x16ea01bc59b0b3a 0xf62e485bd138a)) (q (w 0x6042c8404184fe 0xf4020859d0b1e 0x1aec2178272807b 0x3e401b404181f2) (w 0xbc1338001056e 0x6002805d007e 0x192c05b85830dfd 0x3c401083270132)))) (q (q (q (w 0xae400a83250d82 0xf2002c003078e 0x84002820104ce 0x400e80350036) (w 0x1c0c02282ae800b 0xebc0be836305b6 0x3b405d8a4501de 0x2a404e8447048e)) (q (w 0x81401084690516 0xc01a8065012e 0x21ec04c4021803a 0xc06583250206) (w 0x1d44988078805f 0x2c04e80490052 0x814277824f0066 0x3ec01780cb0046))) (q (q (w 0xf1c0028003003a 0x802005c0350002 0x2c0a787bf0082 0x1401083c7005e) (w 0xac00380350002 0x21a002c0110003 0x11a2005c09f014e 0x400280ff0656)) (q (w 0xf1c001802d064a 0x2042b740118062 0x1040a7402180ca 0x23c00583d70042) (w 0xc057801308d2 0x2bc02f817d0f7e 0xb4002800108d2 0x802000c0110062)))))) (q (q (q (q (q (w 0x25c3df814f0e12 0xc40088001039e 0x60158007005a 0x37a002c06901f5) (w 0x401a809b003a 0xa5406640018006 0x144034800b86a6 0x1d72008c01d0006)) (q (w 0x9400d803309de 0x2252009c01d0006 0xe41db860f00ee 0x11c46b86e906fa) (w 0xf1c0018001002a 0x4600880130062 0x44009c0310c79 0xf1c2b9800a8023))) (q (q (w 0x4c00880030062 0x21bc002889c8017 0x1c005400580fe 0xac001801d000a) (w 0xcc04f80ae800b 0x4144f5824f011a 0xc018802b078e 0x172a002c001000a)) (q (w 0x89c00b8023035a 0x3ec11f801900b2 0x26c021801d011e 0x2e00280030002) (w 0x2c02680250035 0x2e0028001003a 0x64005826b0505 0x73c11f8229017e)))) (q (q (q (w 0x4021801d011e 0x2e00280030136 0x8fc00c87410655 0x10c09a800b01fe) (w 0xc002809b0002 0xe01889848003 0x1601882d30001 0x282005c03105a5)) (q (w 0x1401380010062 0x1242001c0010006 0x5424083e306fa 0x261431286270f86) (w 0xc0028031078e 0x601580010862 0xa6400040038012 0x260068000800b))) (q (q (w 0x2006c00f0001 0x3401d400f8536 0x224a008c0090006 0x205402740158172) (w 0x52003c001000e 0x4c2e6805500b6 0x1c00880030002 0x38c00040078016)) (q (w 0x10ac275400b800e 0xc00680090016 0x142ad80068007 0x1400f4009801e) (w 0x22002c00f000e 0xc056400b80aa 0x12001c009000e 0xdf405e4005862e))))) (w 0x12c2ea83bb025e 0xc002800b0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h31 h55 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577777 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1280,Z2732,(R Z4131 u109 109)⟩,⟨Z388,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2966,Z388⟩,⟨(R u15 Z621 15),Z1955,Z3866,(R u15 Z621 15)⟩,⟨(R Z969 u81 81),Z2236,Z4031,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1390 u95 95) u123 123),(R u86 Z2789 86),Z4158⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3118 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z720,Z2025,Z3916,Z720⟩,⟨(R Z1075 u81 81),Z2330,Z4052,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1439,(R u55 Z2869 55),(R u65 Z237 65)⟩,⟨(R u107 Z542 107),Z1795,Z3325,(R u107 Z542 107)⟩,⟨(R u15 Z784 15),(R u107 Z2094 107),(R Z3939 u126 126),(R u15 Z784 15)⟩,⟨Z1161,Z2525,Z4074,Z1161⟩⟩,⟨⟨(R u15 Z317 15),(R Z1496 u95 95),Z2943,(R u15 Z317 15)⟩,⟨Z599,Z1881,Z3635,Z599⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2163 98),Z3993,(R (R Z826 u79 79) u112 112)⟩,⟨Z1216,(R (R Z2646 u119 119) u123 123),(R Z4101 u126 126),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1297 18),Z2744,(R Z4137 u112 112)⟩,⟨Z401,(R Z1653 u95 95),(R (R (R Z3016 u90 90) u114 114) u126 126),Z401⟩,⟨(R u15 Z633 15),Z1988,Z3900,(R u15 Z633 15)⟩,⟨Z1038,(R u107 Z2253 107),Z4035,Z1038⟩⟩,⟨⟨Z139,Z1394,(R u63 (R u55 Z2814 55) 63),Z4162⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R u127 Z3161 127),(R u65 Z452 65)⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),Z2041,Z3923,(R (R (R u15 Z745 15) u31 31) u143 143)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2339,Z4057,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z275,(R (R Z1446 u84 84) u90 90),(R (R Z2906 u119 119) u128 128),Z275⟩,⟨(R u107 Z554 107),(R u98 Z1827 98),Z3417,(R u107 Z554 107)⟩,⟨Z790,(R u34 Z2125 34),Z3946,Z790⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R Z4078 u126 126),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1501,Z2947,Z332⟩,⟨Z606,(R Z1900 u109 109),Z3691,Z606⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2200 107),Z4017,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u86 Z1223 86),Z2656,Z4106,(R u86 Z1223 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2749 u119 119),Z4143⟩,⟨Z405,(R (R Z1657 u95 95) u128 128),(R (R (R Z3092 u59 59) u64 64) u188 188),Z405⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2008 u119 119),Z3905,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 Z1053 86),Z2265,(R Z4041 u112 112),(R u86 Z1053 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1404,(R u63 (R u55 Z2821 55) 63),(R Z4166 u126 126)⟩,⟨Z498,(R u107 Z1777 107),(R (R (R Z3198 u61 61) u64 64) u190 190),Z498⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2053,Z3928,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z2379 u109 109) u112 112) u126 126),Z4062,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2910 u119 119) u128 128),(R u86 Z287 86)⟩,⟨Z575,(R u98 Z1837 98),Z3495,Z575⟩,⟨Z795,(R u98 Z2148 98),(R Z3952 u112 112),Z795⟩,⟨Z1187,Z2594,(R Z4084 u109 109),Z1187⟩⟩,⟨⟨Z345,Z1513,Z2957,Z345⟩,⟨Z611,(R u98 Z1932 98),Z3794,Z611⟩,⟨Z940,(R u107 Z2211 107),Z4021,Z940⟩,⟨Z1236,Z2681,Z4111,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1370,Z2755,Z4154⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1689 65) 98),Z3111,(R u1 Z426 1)⟩,⟨Z701,Z2013,Z3912,Z701⟩,⟨Z1063,(R (R (R Z2297 u47 47) u61 61) u173 173),Z4047,Z1063⟩⟩,⟨⟨(R u65 Z225 65),Z1413,(R u55 Z2829 55),(R u65 Z225 65)⟩,⟨(R u15 Z518 15),(R u107 Z1789 107),(R u127 Z3255 127),(R u15 Z518 15)⟩,⟨(R u15 Z780 15),(R Z2063 u112 112),Z3935,(R u15 Z780 15)⟩,⟨Z1129,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4067,Z1129⟩⟩,⟨⟨(R u15 Z308 15),Z1480,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u15 Z308 15)⟩,⟨Z594,(R u98 Z1841 98),Z3553,Z594⟩,⟨Z815,(R u98 Z2157 98),Z3958,Z815⟩,⟨Z1202,Z2636,Z4094,Z1202⟩⟩,⟨⟨(R Z351 u79 79),(R u86 Z1534 86),(R Z2961 u123 123),(R Z351 u79 79)⟩,⟨Z615,(R u98 Z1942 98),Z3823,Z615⟩,⟨Z963,(R (R u107 Z2221 107) u123 123),Z4026,Z963⟩,⟨Z1260,(R (R Z2699 u84 84) u114 114),(R Z4127 u109 109),Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1282 u81 81) u90 90),Z2733,(R (R Z4132 u109 109) u126 126)⟩,⟨Z391,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2989,Z391⟩,⟨(R u15 Z622 15),Z1958,Z3868,(R u15 Z622 15)⟩,⟨(R u18 Z971 18),Z2240,Z4032,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1391 u123 123),(R u86 Z2795 86),Z4159⟩,⟨(R u65 Z447 65),(R u98 Z1730 98),(R (R Z3119 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z721,Z2031,(R Z3917 u126 126),Z721⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2331,Z4053,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1441 u84 84) u90 90),Z2897,(R u65 Z238 65)⟩,⟨Z546,(R u34 Z1810 34),Z3327,Z546⟩,⟨(R u15 Z785 15),Z2100,Z3943,(R u15 Z785 15)⟩,⟨Z1167,(R (R Z2537 u81 81) u114 114),Z4075,Z1167⟩⟩,⟨⟨(R u15 Z320 15),(R Z1497 u95 95),Z2944,(R u15 Z320 15)⟩,⟨Z600,Z1882,Z3637,Z600⟩,⟨(R (R Z828 u79 79) u112 112),Z2166,Z4007,(R (R Z828 u79 79) u112 112)⟩,⟨Z1217,Z2647,(R Z4102 u126 126),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2746,(R Z4138 u112 112)⟩,⟨Z402,(R (R Z1654 u95 95) u128 128),(R (R (R Z3017 u90 90) u114 114) u126 126),Z402⟩,⟨(R u15 Z634 15),Z1991,Z3901,(R u15 Z634 15)⟩,⟨(R Z1046 u22 22),(R u107 Z2257 107),Z4037,(R Z1046 u22 22)⟩⟩,⟨⟨Z172,Z1399,(R u63 (R u55 Z2815 55) 63),Z4163⟩,⟨Z455,(R u98 Z1736 98),(R u127 Z3163 127),Z455⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2043,Z3924,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2345,Z4059,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1447,(R (R Z2907 u119 119) u128 128),(R u86 Z276 86)⟩,⟨(R u107 Z558 107),(R u98 Z1828 98),Z3488,(R u107 Z558 107)⟩,⟨Z792,(R u34 Z2131 34),Z3948,Z792⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z4079,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1503,Z2948,Z333⟩,⟨Z607,(R Z1903 u109 109),Z3756,Z607⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2203 107),Z4018,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u86 Z1224 86),Z2670,Z4108,(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2750 u119 119),Z4145⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z406⟩,⟨(R (R Z667 u79 79) u109 109),(R Z2009 u119 119),Z3906,(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 Z1057 86),Z2269,Z4044,(R u86 Z1057 86)⟩⟩,⟨⟨Z194,Z1406,(R u63 (R u55 Z2823 55) 63),(R Z4167 u126 126)⟩,⟨(R (R Z509 u66 66) u90 90),Z1778,(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R Z509 u66 66) u90 90)⟩,⟨Z777,Z2056,(R Z3930 u109 109),Z777⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u127 (R u107 Z2425 107) 127),Z4063,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z288,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2911 u128 128),Z288⟩,⟨(R Z588 u140 140),(R u98 Z1838 98),Z3496,(R Z588 u140 140)⟩,⟨Z796,(R u98 Z2151 98),Z3955,Z796⟩,⟨Z1190,Z2623,(R Z4085 u112 112),Z1190⟩⟩,⟨⟨(R Z347 u79 79),Z1516,Z2958,(R Z347 u79 79)⟩,⟨Z612,(R u98 Z1936 98),Z3813,Z612⟩,⟨Z960,(R (R u107 Z2217 107) u123 123),Z4022,Z960⟩,⟨Z1248,Z2690,Z4112,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1375,(R Z2776 u22 22),Z4155⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1692 65) 98),Z3112,(R u65 Z437 65)⟩,⟨Z713,Z2016,Z3913,Z713⟩,⟨Z1064,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4048,Z1064⟩⟩,⟨⟨(R u65 Z231 65),Z1426,Z2859,(R u65 Z231 65)⟩,⟨(R u15 Z524 15),(R u107 Z1790 107),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u15 Z524 15)⟩,⟨(R u15 Z781 15),Z2064,Z3936,(R u15 Z781 15)⟩,⟨(R u55 Z1139 55),(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4069 u109 109),(R u55 Z1139 55)⟩⟩,⟨⟨(R u15 Z309 15),Z1493,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u15 Z309 15)⟩,⟨Z595,Z1850,Z3561,Z595⟩,⟨Z817,(R u98 Z2158 98),Z3959,Z817⟩,⟨(R u86 Z1210 86),(R (R Z2641 u119 119) u123 123),Z4096,(R u86 Z1210 86)⟩⟩,⟨⟨(R Z352 u79 79),(R u86 Z1540 86),(R Z2962 u123 123),(R Z352 u79 79)⟩,⟨Z616,(R u98 Z1943 98),Z3848,Z616⟩,⟨(R (R Z964 u81 81) u84 84),(R (R u107 Z2222 107) u123 123),Z4028,(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,Z2700,(R Z4128 u109 109),Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1285 u81 81) u90 90),Z2734,(R Z4135 u112 112)⟩,⟨Z398,Z1644,Z2994,Z398⟩,⟨Z628,(R u55 Z1961 55),Z3895,Z628⟩,⟨(R u18 Z983 18),Z2242,(R Z4033 u126 126),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1392 u95 95) u123 123),(R u63 (R u55 Z2808 55) 63),Z4160⟩,⟨(R u65 Z449 65),(R u98 Z1731 98),(R (R Z3120 u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z722,Z2034,Z3918,Z722⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2332,(R Z4055 u109 109),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1442 u84 84) u90 90),Z2901,(R u65 Z239 65)⟩,⟨(R u107 Z547 107),(R u34 Z1815 34),Z3328,(R u107 Z547 107)⟩,⟨(R u15 Z786 15),(R u107 Z2106 107),Z3944,(R u15 Z786 15)⟩,⟨(R Z1176 u95 95),(R (R Z2538 u81 81) u114 114),Z4076,(R Z1176 u95 95)⟩⟩,⟨⟨Z329,(R Z1499 u95 95),Z2945,Z329⟩,⟨Z601,Z1888,Z3639,Z601⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2197 107),Z4009,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1218,Z2652,(R Z4104 u109 109),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1341,(R Z2747 u119 119),(R Z4139 u112 112)⟩,⟨Z403,(R (R Z1655 u95 95) u128 128),Z3071,Z403⟩,⟨Z650,Z1993,Z3902,Z650⟩,⟨(R u86 Z1051 86),(R u107 Z2258 107),Z4038,(R u86 Z1051 86)⟩⟩,⟨⟨Z185,Z1400,(R u63 (R u55 Z2817 55) 63),(R Z4164 u126 126)⟩,⟨(R Z484 u2 2),(R u98 Z1739 98),(R u127 Z3165 127),(R Z484 u2 2)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2044,Z3925,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R (R Z2376 u109 109) u112 112) u126 126),Z4060,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2908 u119 119),(R u86 Z281 86)⟩,⟨(R Z559 u79 79),(R u98 Z1829 98),Z3489,(R Z559 u79 79)⟩,⟨Z793,(R u34 Z2137 34),Z3949,Z793⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z4080,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1504,Z2955,Z336⟩,⟨Z608,Z1905,Z3765,Z608⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u107 Z2205 107),Z4019,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1228,Z2678,Z4109,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2752 u119 119),(R Z4151 u126 126)⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1668 1) 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u1 Z414 1)⟩,⟨(R (R Z668 u79 79) u109 109),(R Z2010 u119 119),(R Z3908 u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 Z1058 86),(R Z2275 u112 112),Z4045,(R u86 Z1058 86)⟩⟩,⟨⟨(R u1 Z206 1),Z1407,(R u63 (R u55 Z2824 55) 63),(R u1 Z206 1)⟩,⟨(R (R Z510 u66 66) u90 90),(R u107 Z1780 107),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z510 u66 66) u90 90)⟩,⟨(R u15 Z778 15),(R Z2058 u112 112),(R Z3931 u112 112),(R u15 Z778 15)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4064 u126 126),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z300,Z1478,Z2912,Z300⟩,⟨(R Z590 u140 140),(R u98 Z1839 98),Z3498,(R Z590 u140 140)⟩,⟨Z797,(R u98 Z2152 98),Z3956,Z797⟩,⟨Z1191,Z2624,(R Z4086 u112 112),Z1191⟩⟩,⟨⟨(R Z348 u79 79),(R u86 Z1528 86),(R Z2959 u123 123),(R Z348 u79 79)⟩,⟨Z613,(R u98 Z1937 98),Z3816,Z613⟩,⟨Z961,(R (R u107 Z2219 107) u123 123),(R Z4024 u109 109),Z961⟩,⟨Z1256,(R (R Z2696 u84 84) u114 114),(R Z4113 u126 126),Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1381,Z2782,Z4156⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1694 65) 98),Z3113,(R u65 Z440 65)⟩,⟨Z718,Z2019,Z3914,Z718⟩,⟨Z1065,(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z4049 u126 126),Z1065⟩⟩,⟨⟨(R u65 Z232 65),Z1427,(R u55 Z2862 55),(R u65 Z232 65)⟩,⟨(R u15 Z529 15),Z1791,Z3317,(R u15 Z529 15)⟩,⟨(R u15 Z782 15),Z2070,Z3937,(R u15 Z782 15)⟩,⟨Z1156,Z2488,(R Z4070 u112 112),Z1156⟩⟩,⟨⟨(R u15 Z314 15),(R Z1494 u95 95),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u15 Z314 15)⟩,⟨Z597,Z1852,Z3613,Z597⟩,⟨Z820,(R u98 Z2160 98),(R Z3960 u126 126),Z820⟩,⟨(R u86 Z1211 86),(R (R Z2642 u119 119) u123 123),Z4098,(R u86 Z1211 86)⟩⟩,⟨⟨Z353,Z1606,(R Z2964 u123 123),Z353⟩,⟨Z617,(R u98 Z1944 98),Z3849,Z617⟩,⟨(R (R Z966 u81 81) u84 84),Z2223,Z4029,(R (R Z966 u81 81) u84 84)⟩,⟨Z1274,(R u55 Z2703 55),(R Z4129 u109 109),Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1286 u81 81) u90 90),Z2743,(R Z4136 u112 112)⟩,⟨Z400,Z1649,(R (R (R Z3013 u90 90) u114 114) u126 126),Z400⟩,⟨(R u15 Z631 15),Z1985,Z3896,(R u15 Z631 15)⟩,⟨Z1023,(R u107 Z2252 107),Z4034,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),(R u63 (R u55 Z2811 55) 63),(R Z4161 u126 126)⟩,⟨(R u65 Z450 65),(R u98 Z1732 98),(R (R Z3122 u123 123) u128 128),(R u65 Z450 65)⟩,⟨Z723,Z2040,Z3922,Z723⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2333,(R Z4056 u112 112),(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z244,(R (R Z1444 u84 84) u90 90),Z2904,Z244⟩,⟨(R u107 Z548 107),(R u98 Z1826 98),Z3412,(R u107 Z548 107)⟩,⟨(R u15 Z787 15),(R Z2115 u109 109),Z3945,(R u15 Z787 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2539 u81 81) u114 114),Z4077,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1500,Z2946,Z330⟩,⟨Z604,Z1894,Z3641,Z604⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2198 107),(R Z4015 u126 126),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u86 Z1222 86),Z2655,(R Z4105 u112 112),(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2748 u119 119),(R (R Z4140 u112 112) u126 126)⟩,⟨Z404,(R (R Z1656 u95 95) u128 128),Z3087,Z404⟩,⟨Z652,(R Z2005 u119 119),Z3903,Z652⟩,⟨(R u86 Z1052 86),(R u107 Z2259 107),(R Z4040 u109 109),(R u86 Z1052 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1401,(R u63 (R u55 Z2820 55) 63),Z4165⟩,⟨Z486,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3175 u109 109) u126 126),Z486⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2047,Z3927,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4061,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z282,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2909 u119 119) u128 128),Z282⟩,⟨Z565,(R u98 Z1836 98),Z3491,Z565⟩,⟨Z794,(R u98 Z2145 98),(R Z3951 u109 109),Z794⟩,⟨Z1182,(R u34 (R u18 Z2561 18) 34),(R Z4083 u109 109),Z1182⟩⟩,⟨⟨Z342,Z1510,Z2956,Z342⟩,⟨Z610,(R u34 Z1917 34),Z3767,Z610⟩,⟨Z917,(R u107 Z2207 107),Z4020,Z917⟩,⟨Z1235,Z2679,Z4110,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1369,Z2753,Z4153⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1669 1) 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u1 Z420 1)⟩,⟨(R (R Z670 u79 79) u109 109),Z2011,(R Z3909 u112 112),(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 Z1059 86),Z2283,Z4046,(R u86 Z1059 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1411,(R u63 (R u55 Z2826 55) 63),(R u65 Z221 65)⟩,⟨Z512,(R u107 Z1781 107),(R (R (R Z3201 u61 61) u64 64) u190 190),Z512⟩,⟨(R u15 Z779 15),(R Z2059 u112 112),Z3934,(R u15 Z779 15)⟩,⟨(R u86 Z1126 86),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4066,(R u86 Z1126 86)⟩⟩,⟨⟨(R u15 Z302 15),Z1479,Z2922,(R u15 Z302 15)⟩,⟨Z593,(R u98 Z1840 98),Z3521,Z593⟩,⟨Z814,(R u98 Z2154 98),Z3957,Z814⟩,⟨Z1199,Z2630,Z4092,Z1199⟩⟩,⟨⟨(R Z350 u79 79),Z1529,(R Z2960 u123 123),(R Z350 u79 79)⟩,⟨Z614,(R u98 Z1938 98),Z3820,Z614⟩,⟨Z962,(R (R u107 Z2220 107) u123 123),(R Z4025 u112 112),Z962⟩,⟨Z1259,(R (R Z2697 u84 84) u114 114),(R (R Z4124 u109 109) u112 112),Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1389 u95 95) u123 123),(R u86 Z2783 86),(R Z4157 u126 126)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),Z3117,(R u65 Z443 65)⟩,⟨Z719,Z2020,Z3915,Z719⟩,⟨Z1069,Z2329,Z4050,Z1069⟩⟩,⟨⟨(R u65 Z233 65),Z1430,(R u55 Z2863 55),(R u65 Z233 65)⟩,⟨Z541,(R u107 Z1792 107),Z3318,Z541⟩,⟨(R u15 Z783 15),(R u107 Z2093 107),Z3938,(R u15 Z783 15)⟩,⟨Z1158,Z2511,Z4073,Z1158⟩⟩,⟨⟨(R u15 Z315 15),(R Z1495 u95 95),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u15 Z315 15)⟩,⟨Z598,Z1866,Z3632,Z598⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2161 98),Z3985,(R (R Z825 u79 79) u112 112)⟩,⟨(R u86 Z1212 86),(R (R Z2645 u119 119) u123 123),Z4100,(R u86 Z1212 86)⟩⟩,⟨⟨Z386,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2965,Z386⟩,⟨Z618,(R u98 Z1948 98),Z3854,Z618⟩,⟨(R (R Z967 u81 81) u84 84),Z2235,Z4030,(R (R Z967 u81 81) u84 84)⟩,⟨Z1277,(R u55 Z2716 55),(R Z4130 u109 109),Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
