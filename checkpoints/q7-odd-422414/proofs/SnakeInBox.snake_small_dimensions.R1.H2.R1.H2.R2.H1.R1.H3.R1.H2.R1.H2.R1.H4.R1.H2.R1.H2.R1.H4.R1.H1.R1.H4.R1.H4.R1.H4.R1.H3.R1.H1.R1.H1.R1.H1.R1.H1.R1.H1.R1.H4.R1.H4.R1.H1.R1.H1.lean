import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133053390143546) (lf 90119) (lf 90119)) (lf 131403519221931) (lf 16711885001) (lf 3293443)) (node (lf 122891) (lf 101167352135830) (lf 1612345848116297798) (lf 3178821)) (node (lf 50029725442067) (lf 1679561) (lf 68727060930637) (lf 3506547)) (node (lf 8486285992611741450374) (lf 183623811153934) (lf 1099011914909499570) (lf 14630469660))) (node (node (node (lf 1543626759) (lf 16643981379) (lf 1543626759) (lf 1543626759)) (lf 132503030849709) (lf 999920078253867162) (lf 3424531)) (node (lf 1812127763) (lf 136901614297257) (lf 66528037642343) (lf 3277139)) (node (lf 51131384569877) (lf 1646665) (lf 1135039063399170220) (lf 3408255)) (node (lf 15637881001) (lf 50033618231379) (lf 2039929) (lf 1335382))) (node (node (node (lf 7305658333200028598407) (lf 133055537627226) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878437907) (lf 139103053766869) (lf 3227941)) (node (lf 10182981059645553156114) (lf 103366643761306) (lf 136905372803241) (lf 3244381)) (node (lf 811043) (lf 7181279307) (lf 13577380161132188991568) (lf 14630469648)) (node (lf 102815948431499) (lf 8929206032956583854226) (lf 136905574121656) (lf 102266258800686))) (node (node (node (lf 11476787339) (lf 136355146301546) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 63229100089443) (lf 3277107)) (node (lf 31337759301641) (lf 1548473) (lf 131407546245323) (lf 3359083)) (node (lf 56628540137479) (lf 7315497035) (lf 1085497268139327664) (lf 14630469656)) (node (lf 12684992683) (lf 48934106587159) (lf 139104664395965) (lf 119858981978166)))) (node (node (node (node (lf 1138823) (lf 1597526) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 50033349713947) (lf 3482023)) (node (lf 9597698182) (lf 31339772813337) (lf 131407277777123) (lf 3293509)) (node (lf 6107127827) (lf 1630279) (lf 132507057873101) (lf 3408249)) (node (lf 3288670247) (lf 7583965261) (lf 68727329415221) (lf 16107044892))) (node (node (node (lf 4765048839) (lf 14630469718) (lf 4765048839) (lf 4765048839)) (lf 16174686381) (lf 68725718605909) (lf 3424537)) (node (lf 5570453523) (lf 33539064487979) (lf 66527500754985) (lf 3359063)) (node (lf 10478164998020038606860) (lf 5973352521) (lf 16040943847) (lf 3539327)) (node (lf 25841543503883) (lf 63228026216531) (lf 70926620893241) (lf 15436374118))) (node (node (node (lf 40133852274697) (lf 15704342629) (lf 40133852274697) (lf 40133852274697)) (lf 102816619585683) (lf 1135028616763703500) (lf 3162407)) (node (lf 3691192343) (lf 68723570860085) (lf 1080992019110232232) (lf 3162467)) (node (lf 1859747) (lf 7181262859) (lf 13577380161131920359472) (lf 16241278992)) (node (lf 129205167055019) (lf 7852433491) (lf 2072701) (lf 119858445107246))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 31339772698647) (lf 133606435250403) (lf 3424567)) (node (lf 48932092846101) (lf 581699) (lf 130307900137643) (lf 3506539)) (node (lf 100617059377319) (lf 7315628109) (lf 1666395641519816786) (lf 16107044888)) (node (lf 12684992653) (lf 1540279456911474710) (lf 139104597278908) (lf 131953610063926)))) (node (node (node (node (lf 1204363) (lf 15435874371) (lf 1204363) (lf 1204363)) (lf 1071952929991475342) (lf 1558295504352788506) (lf 3424519)) (node (lf 44531361882121) (lf 66524279136281) (lf 131407143526567) (lf 3244363)) (node (lf 120409073868947) (lf 47833655336967) (lf 130307900154029) (lf 3187075)) (node (lf 7046832169) (lf 7583965201) (lf 139104933028083) (lf 11677319203))) (node (node (node (lf 11208302727) (lf 16107044950) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 68725718605853) (lf 3359007)) (node (lf 14161207443) (lf 1414163272302936090) (lf 108807751456828358694338600) (lf 3490135)) (node (lf 157231907782670) (lf 14564270279) (lf 1974385) (lf 196624)) (node (lf 32438747488267) (lf 102157552558725185994768402) (lf 13872528070710125068344) (lf 16107462768))) (node (node (node (lf 1138699) (lf 16912449637) (lf 1138699) (lf 1138699)) (lf 837769598262853778) (lf 14967054545) (lf 3309867)) (node (lf 5838659603) (lf 68723570745373) (lf 59930565173291) (lf 3424615)) (node (lf 11544101026) (lf 120410282221707) (lf 132507192074449) (lf 286744)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 70926889361469) (lf 131953073193006))) (node (node (lf 13691363466) (lf 1396146674501730326) (lf 827491) (lf 3391803)) (node (lf 10330573028832560988180) (lf 1630403) (lf 8781713157805590528170) (lf 3285391)) (node (lf 127005875314855) (lf 14832771277) (lf 134706483716307) (lf 286748)) (node (lf 26941189349415) (lf 66526426882133) (lf 1949918) (lf 12482797626)))) (node (node (node (node (lf 1597587) (lf 16107044931) (lf 1597587) (lf 1597587)) (lf 62125695688721) (lf 121510733373595) (lf 3457297)) (node (lf 10035389090457605750792) (lf 11511308765289750364200) (lf 1044962122311188646) (lf 3490127)) (node (lf 33537051025429) (lf 98531217821732469624815622) (lf 139104127393965) (lf 3416479)) (node (lf 15637749927) (lf 16174948557) (lf 138555110105330) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 14630559834) (lf 13355835527) (lf 13355835527)) (lf 63225475784723) (lf 12839492372788570325020) (lf 3490079)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 132506789404841) (lf 3440987)) (node (lf 157231907782670) (lf 15638143177) (lf 70926084186161) (lf 12214255632)) (node (lf 90067113590792198824411146) (lf 120410819158163) (lf 136905641238713) (lf 16644333688))) (node (node (node (lf 5033385995) (lf 136354877866086) (lf 5033385995) (lf 5033385995)) (lf 3825639475) (lf 1810641) (lf 3457327)) (node (lf 10134634630) (lf 16980091067) (lf 1630362445917470762) (lf 3178857)) (node (lf 56628540153895) (lf 1053954476615417994) (lf 1085498367919587536) (lf 12482723864)) (node (lf 7315234859) (lf 16443449557) (lf 14020102025498287898684) (lf 102266795671606))) (node (node (lf 3154255887) (lf 101717107859607) (lf 1892455) (lf 3522875)) (node (lf 1946378259) (lf 11953940565911115726914) (lf 1941613) (lf 3482023)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 134156727894226) (lf 12482723868)) (node (lf 1360113478899417102) (lf 66526426882073) (lf 1729453183732744304) (lf 12483076154))))) (node (node (node (node (node (lf 155655) (lf 136351925076026) (lf 155655) (lf 155655)) (lf 96218744414351) (lf 136354006204616) (lf 3326211)) (node (lf 3154239495) (lf 101167352037526) (lf 1612345848116297766) (lf 3195205)) (node (lf 32437539397643) (lf 1745097) (lf 68727060930605) (lf 3342709)) (node (lf 8486322021408760414342) (lf 183623811121166) (lf 133605831098546) (lf 827420))) (node (node (node (lf 2617368583) (lf 16644595832) (lf 2617368583) (lf 2617368583)) (lf 11879702697) (lf 999920078253801626) (lf 3178773)) (node (lf 3422740499) (lf 16711622825) (lf 62129454243913) (lf 3293523)) (node (lf 10478020865789331144716) (lf 5436416071) (lf 16175194347) (lf 3441023)) (node (lf 8560118009301034123400) (lf 63227757764691) (lf 66528305946681) (lf 14630469667))) (node (node (node (lf 1122313) (lf 136354072559706) (lf 1122313) (lf 1122313)) (lf 92484965266054652776169490) (lf 139103053766861) (lf 3260709)) (node (lf 1237015) (lf 102816283967642) (lf 132506789159081) (lf 3293533)) (node (lf 1368227) (lf 58829040082955) (lf 13577380161132188991536) (lf 15435874320)) (node (lf 129205167038635) (lf 1744981) (lf 136905573990584) (lf 11677491246))) (node (node (node (lf 13624270987) (lf 138554169589866) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 106993846205060452603936802) (lf 3309875)) (node (lf 48929945346057) (lf 1548465) (lf 131407546245291) (lf 3391851)) (node (lf 88858040197222780681601030) (lf 5167996941) (lf 1990771) (lf 827416)) (node (lf 15906218155) (lf 48934106488855) (lf 139104127525053) (lf 12214640694)))) (node (node (node (node (lf 1204359) (lf 14630469699) (lf 1204359) (lf 1204359)) (lf 1071953480082866342) (lf 1558296054712647754) (lf 3514795)) (node (lf 11678113930) (lf 66524279136309) (lf 128108608643239) (lf 3342661)) (node (lf 3959644171) (lf 5839069255) (lf 132507057873069) (lf 3424633)) (node (lf 3825541159) (lf 5436448785) (lf 68727597867093) (lf 16241279004))) (node (node (node (lf 79187223900077411688054791) (lf 827478) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16174686377) (lf 51133398294557) (lf 3522841)) (node (lf 82814444134824463330082835) (lf 33539064487963) (lf 66528037642313) (lf 3408215)) (node (lf 10478164998020038557708) (lf 7047094345) (lf 16040943791) (lf 3277185)) (node (lf 58827026571307) (lf 50033618214931) (lf 66527500640313) (lf 15704342563))) (node (node (node (lf 11275411590) (lf 16107044965) (lf 11275411590) (lf 11275411590)) (lf 133603213631667) (lf 1827035) (lf 3211559)) (node (lf 5838675991) (lf 33539064438813) (lf 1117020816129196200) (lf 3260771)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 132507192107241) (lf 16643981328)) (node (lf 129204361715851) (lf 5704933397) (lf 70926889558077) (lf 11677769774))) (node (node (node (lf 15944059559947) (lf 136355683172466) (lf 15944059559947) (lf 15944059559947)) (lf 30239992635415) (lf 1053968771877191842) (lf 3506487)) (node (lf 48932092846089) (lf 614467) (lf 131407411962027) (lf 3539307)) (node (lf 96218610196615) (lf 14027432139) (lf 1666395641519816754) (lf 16241279000)) (node (lf 15906349229) (lf 1540279456911376406) (lf 139104060407996) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 15436636262) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 122610379350227) (lf 3391755)) (node (lf 44533509398537) (lf 66524279119897) (lf 1071984270166999238) (lf 3293515)) (node (lf 120409073868939) (lf 6912925767) (lf 139104396091597) (lf 3219847)) (node (lf 7046897705) (lf 62127843418129) (lf 136905641320661) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 16241279062) (lf 13355786375) (lf 13355786375)) (lf 63225610018867) (lf 68725718556701) (lf 3408159)) (node (lf 12013756563) (lf 1414162721943142426) (lf 108807751488355205353373736) (lf 3539287)) (node (lf 19193348118) (lf 15638012103) (lf 70926084186217) (lf 229392)) (node (lf 58827831894059) (lf 102158438002440724053245970) (lf 13872496542763149099064) (lf 16241279011))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 1089973376620322978) (lf 1827033) (lf 3359023)) (node (lf 3691175943) (lf 11658900734477227950124) (lf 59930564976683) (lf 3457383)) (node (lf 1368103) (lf 129206375243915) (lf 132507192074417) (lf 1335320)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 14020102025498824900700) (lf 133052584837166))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 860261) (lf 3440955)) (node (lf 10330573028832560988168) (lf 1663171) (lf 1071986469458493610) (lf 3375473)) (node (lf 127004935774343) (lf 15906513101) (lf 134706483716275) (lf 1335324)) (node (lf 26941189316623) (lf 48934106603545) (lf 8658067577) (lf 13087752250)))) (node (node (node (node (lf 873787397950750854) (lf 16107724912) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695672337) (lf 122610245066955) (lf 3490065)) (node (lf 1204243) (lf 11511308765289616048152) (lf 1071984270166769830) (lf 3539279)) (node (lf 51129237069845) (lf 126457260597442) (lf 1135039063399416012) (lf 3441021)) (node (lf 12416589993) (lf 16174948553) (lf 136355885498580) (lf 1597475))) (node (node (node (lf 11208417415) (lf 126458467762266) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 14832853205) (lf 3522847)) (node (lf 15944596496403) (lf 102816351084699) (lf 136904835915977) (lf 3473755)) (node (lf 319523) (lf 8560262142083443769480) (lf 70926084153425) (lf 12482723856)) (node (lf 90068884532266470469812234) (lf 133605361344659) (lf 136905641107641) (lf 16912449571))) (node (node (node (lf 5033517067) (lf 138553901154406) (lf 5033517067) (lf 5033517067)) (lf 4094074931) (lf 1777873) (lf 3506479)) (node (lf 12215050386) (lf 139100906021037) (lf 1630362445917274154) (lf 3211625)) (node (lf 30239724199943) (lf 1053962173196812426) (lf 1085498367919587504) (lf 548888)) (node (lf 4094042157) (lf 16443482325) (lf 14020088509751603462204) (lf 12214362166))) (node (node (lf 139279) (lf 100617327796375) (lf 57731273482279) (lf 3277117)) (node (lf 1946378251) (lf 1646787) (lf 68727060930667) (lf 3539313)) (node (lf 127005875298439) (lf 5436432455) (lf 134156727894194) (lf 548892)) (node (lf 1360113478899384334) (lf 66526426865689) (lf 3162371) (lf 126456320278586))))) (node (node (node (node (node (lf 155659) (lf 138550948364346) (lf 155659) (lf 155659)) (lf 131403384971431) (lf 1794139) (lf 3350935)) (node (lf 122887) (lf 100617260679318) (lf 1612345848116068390) (lf 3227973)) (node (lf 50031738724379) (lf 1745101) (lf 110016824881924623227781164) (lf 3252619)) (node (lf 8486322024707295297670) (lf 183623408467982) (lf 2007157) (lf 15435874332))) (node (node (node (lf 4764852231) (lf 16912449603) (lf 4764852231) (lf 4764852231)) (lf 132503030849705) (lf 999919527894007962) (lf 3277077)) (node (lf 5570224147) (lf 136351858475176) (lf 62129454243881) (lf 3342675)) (node (lf 10478164980977407000588) (lf 5973286983) (lf 16175194343) (lf 3473791)) (node (lf 1400875) (lf 47834460741651) (lf 70926621024345) (lf 14631067738))) (node (node (node (lf 13745036271623) (lf 138553095848026) (lf 13745036271623) (lf 13745036271623)) (lf 92487031301390908245950482) (lf 16980353237) (lf 3309861)) (node (lf 1677910035) (lf 1548349) (lf 136904835670185) (lf 3318163)) (node (lf 1400995) (lf 7181393995) (lf 13577312604388730732592) (lf 15704342544)) (node (lf 129204227498123) (lf 5973385299) (lf 136904768684216) (lf 13087653934))) (node (node (node (lf 11476885643) (lf 133057014022256) (lf 11476885643) (lf 11476885643)) (lf 1499191) (lf 106994141352965631956762658) (lf 3359031)) (node (lf 31337759285257) (lf 1515697) (lf 130307900334283) (lf 3441003)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 64329148424243) (lf 15435874328)) (node (lf 12685025453) (lf 47834326425623) (lf 139104597410012) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 14631329882) (lf 1335431) (lf 1335431)) (lf 1071953480082866318) (lf 1558296054712647706) (lf 3547567)) (node (lf 11678113926) (lf 31339772715033) (lf 131407277777063) (lf 3162439)) (node (lf 6107127819) (lf 6912811079) (lf 139104127639757) (lf 3449251)) (node (lf 7046766631) (lf 7583965257) (lf 68727597867061) (lf 16643981340))) (node (node (node (lf 9597689991) (lf 15435874390) (lf 9597689991) (lf 9597689991)) (lf 1080961229026328744) (lf 68725718605901) (lf 3391773)) (node (lf 10403111059) (lf 1414163272303001642) (lf 66528037642281) (lf 3424599)) (node (lf 1812127759) (lf 7047159881) (lf 16040911023) (lf 3309953)) (node (lf 58827831877675) (lf 63227757748243) (lf 13872528070710125199448) (lf 15704809578))) (node (node (node (lf 13422895238) (lf 16241279077) (lf 13422895238) (lf 13422895238)) (lf 133602945163411) (lf 14967087313) (lf 3309863)) (node (lf 47832447000599) (lf 68723570860061) (lf 1117024664621220008) (lf 3309923)) (node (lf 1384611) (lf 99740291233316286277107722) (lf 132507192107217) (lf 16912449552)) (node (lf 129205167022219) (lf 7852499029) (lf 70926889492573) (lf 126455514972206))) (node (node (node (lf 24740957921293) (lf 138554706460786) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501828646) (lf 1089997568896155810) (lf 3522871)) (node (lf 10330428896601853558792) (lf 680003) (lf 1071986469458690250) (lf 3309933)) (node (lf 127005338443943) (lf 14832738507) (lf 1666395641519685682) (lf 16643981336)) (node (lf 8707709976289488486540) (lf 1540278906820018198) (lf 3129472) (lf 136351656640566)))) (node (node (node (node (lf 1597579) (lf 15704342595) (lf 1597579) (lf 1597579)) (lf 26941189365777) (lf 121510733439179) (lf 3457291)) (node (lf 10035244958226898321416) (lf 66524279021593) (lf 1071984270166999206) (lf 3440975)) (node (lf 102264984453258) (lf 5839052807) (lf 139104396091565) (lf 3375485)) (node (lf 11879653543) (lf 62127843385361) (lf 139104664576213) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 16643981398) (lf 10134610055) (lf 10134610055)) (lf 32439150206995) (lf 68725718491165) (lf 3440927)) (node (lf 14161240211) (lf 103916399648939) (lf 136905372803303) (lf 3359067)) (node (lf 19193348110) (lf 14564335817) (lf 62129722695761) (lf 1335312)) (node (lf 58827026554891) (lf 102158438020455122562727954) (lf 13872528070709319761976) (lf 16241680498))) (node (node (node (lf 5033287691) (lf 131956831289446) (lf 5033287691) (lf 5033287691)) (lf 1089971177395601554) (lf 1827025) (lf 3408175)) (node (lf 5838659591) (lf 11658900734476825231388) (lf 58830516477995) (lf 3506535)) (node (lf 30239724216359) (lf 129207314768011) (lf 132507057856721) (lf 11677319192)) (node (lf 1417261) (lf 16443416787) (lf 14020102025498824900668) (lf 136351119769646))) (node (node (lf 1140973579) (lf 101717107957927) (lf 893029) (lf 3473723)) (node (lf 10330573028832560971784) (lf 1728707) (lf 1062978719843958954) (lf 3441009)) (node (lf 100617059360903) (lf 14027432077) (lf 134706483585203) (lf 11677319196)) (node (lf 25841409253391) (lf 66526426882121) (lf 8658067569) (lf 12482953274)))) (node (node (node (node (lf 1105927) (lf 16241279043) (lf 1105927) (lf 1105927)) (lf 62125695639569) (lf 999920078253867210) (lf 3522833)) (node (lf 3422724115) (lf 12416639145) (lf 1071983720075411622) (lf 3244369)) (node (lf 51131384569883) (lf 109964519030918) (lf 1080994218401956012) (lf 3359103)) (node (lf 15637815465) (lf 131955422757064) (lf 138554908754132) (lf 1597603))) (node (node (node (lf 13355901063) (lf 128657491050586) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 14832853197) (lf 3178789)) (node (lf 29139004497941) (lf 103366643826858) (lf 136904835915945) (lf 3490139)) (node (lf 352291) (lf 1663051) (lf 70926084153393) (lf 1597456)) (node (lf 102816082665643) (lf 981901281160872082) (lf 136904835801273) (lf 16912769148))) (node (node (node (lf 80396297311661228071944203) (lf 131957099724906) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3557187605) (lf 122060556402896) (lf 3522863)) (node (lf 12215050374) (lf 16980091053) (lf 1630361895557480490) (lf 3309929)) (node (lf 56628540203047) (lf 1679437) (lf 1085498367919390896) (lf 1597464)) (node (lf 7315365933) (lf 16443416725) (lf 139104664527069) (lf 13087719478))) (node (node (lf 3154255887) (lf 828762948696850582) (lf 57731273252903) (lf 3350935)) (node (lf 3959660571) (lf 1679555) (lf 62129722712109) (lf 3391859)) (node (lf 6715398561535624495238) (lf 5033746447) (lf 134156727763122) (lf 1597468)) (node (lf 1360112928808026126) (lf 66526426767385) (lf 3187075) (lf 128655343566906))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 704579) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131403384971407) (lf 51133398278171) (lf 3449251)) (node (lf 385039) (lf 1515577) (lf 1612345298024710182) (lf 3260741)) (node (lf 3959644179) (lf 116561924391106) (lf 139104396091627) (lf 3375481)) (node (lf 1384489) (lf 1712209) (lf 68727597867123) (lf 15704342556))) (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (lf 16174686383) (lf 1810525) (lf 3375385)) (node (lf 5570256915) (lf 1531963) (lf 66527500755017) (lf 3375445)) (node (lf 10478164998020038606868) (lf 7047028807) (lf 16175194287) (lf 3506559)) (node (lf 32438747504683) (lf 63228026200147) (lf 70926621024313) (lf 15435874339))) (node (node (node (lf 22541666230281) (lf 15435874405) (lf 22541666230281) (lf 22541666230281)) (lf 92487031319405306755432466) (lf 16980353229) (lf 3326245)) (node (lf 1677910023) (lf 33539064504349) (lf 1117024664621465768) (lf 3514795)) (node (lf 1466531) (lf 6107521035) (lf 13577380161132188794928) (lf 16107044880)) (node (lf 102816082649227) (lf 6241820755) (lf 1121530463204868280) (lf 11677646894))) (node (node (node (lf 13624369291) (lf 136355548954736) (lf 13624369291) (lf 13624369291)) (lf 31339772796967) (lf 106994141370980030466244642) (lf 3408183)) (node (lf 48929945329673) (lf 12617973936) (lf 130307900334251) (lf 3457387)) (node (lf 88859811120682653817520134) (lf 7315529805) (lf 63228563054643) (lf 15704342552)) (node (lf 15906250925) (lf 1540279456911474758) (lf 139104597409980) (lf 128655075131446)))) (node (node (node (node (lf 1597575) (lf 1597541) (lf 1597575) (lf 1597575)) (lf 1071953480082833550) (lf 1558296054712582170) (lf 3383707)) (node (lf 44533509398543) (lf 66524279136297) (lf 128108608413863) (lf 3162443)) (node (lf 6107389979) (lf 56630687899719) (lf 139104127639725) (lf 3539321)) (node (lf 3825606697) (lf 5436416017) (lf 112434676557187076642734132) (lf 16912449564))) (node (node (node (lf 10134560903) (lf 15704342614) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 51133398229021) (lf 3522845)) (node (lf 12013723795) (lf 1414163272303001626) (lf 108807456308923179341512744) (lf 3473751)) (node (lf 157231907782670) (lf 14027399367) (lf 1080995317913796782) (lf 3342721)) (node (lf 58826892337163) (lf 63228026183699) (lf 13872528070710125199416) (lf 16107044899))) (node (node (node (lf 13423149193) (lf 16643981413) (lf 13423149193) (lf 13423149193)) (lf 133603213598867) (lf 1827037) (lf 3244331)) (node (lf 3691175955) (lf 68723570810909) (lf 1925227) (lf 3342691)) (node (lf 1417385) (lf 129207314784459) (lf 132507192107185) (lf 229400)) (node (lf 6862972516324592599178) (lf 102762974726248130400632852) (lf 70926889492541) (lf 128654538260526))) (node (node (node (lf 42333143965709) (lf 138555109113976) (lf 42333143965709) (lf 42333143965709)) (lf 1396146674501828630) (lf 1089999767919411362) (lf 3211577)) (node (lf 10330573011789929414664) (lf 811075) (lf 1071986469458690218) (lf 3342701)) (node (lf 100616656707719) (lf 15906480331) (lf 1666395090623021106) (lf 16912449560)) (node (lf 1433647) (lf 1777753) (lf 1958111) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 15705071722) (lf 1335443) (lf 1335443)) (lf 26941189333009) (lf 121510733439131) (lf 3375377)) (node (lf 10035389090457605750796) (lf 11511025036863824265240) (lf 8781695141208057757862) (lf 3457359)) (node (lf 119857170497674) (lf 6912794631) (lf 132507057627309) (lf 3391869)) (node (lf 12416524455) (lf 12396716465226405969936) (lf 139104933028053) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 16912449622) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 12839492372788973043788) (lf 3473695)) (node (lf 14161436819) (lf 103916399648923) (lf 132506789404873) (lf 3391835)) (node (lf 19193315342) (lf 15638077641) (lf 62129722695729) (lf 11677319184)) (node (lf 58827831861259) (lf 133605361361107) (lf 136905641238745) (lf 16643981347))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 1089973376418857106) (lf 1810649) (lf 3440943)) (node (lf 5838921751) (lf 12685107373) (lf 1630362445917470794) (lf 3539303)) (node (lf 56628003282983) (lf 981896882577490058) (lf 132507057856689) (lf 12214255640)) (node (lf 3288703019) (lf 14832836821) (lf 14020102025498824769596) (lf 138550143057966))) (node (node (lf 1140973575) (lf 101717107957911) (lf 958565) (lf 3506491)) (node (lf 1269787) (lf 1859779) (lf 1071985919098699946) (lf 3457393)) (node (lf 127005875364007) (lf 15906611405) (lf 133605898215603) (lf 12214255644)) (node (lf 1360113478899417126) (lf 48934106505241) (lf 8658034801) (lf 119859250413626)))) (node (node (node (node (lf 4764803079) (lf 16241942642) (lf 4764803079) (lf 4764803079)) (lf 11879702701) (lf 8191345281055680184474) (lf 3391763)) (node (lf 5570207763) (lf 16711622839) (lf 1908841) (lf 3162451)) (node (lf 51129237020685) (lf 126457193447558) (lf 1135037413930401964) (lf 3383707)) (node (lf 12416524425) (lf 1728595) (lf 138555110105300) (lf 704547))) (node (node (node (lf 13356032135) (lf 131956025983066) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 16980353243) (lf 3195173)) (node (lf 46731190542357) (lf 103366643826842) (lf 136905372803273) (lf 3539291)) (node (lf 417827) (lf 6107537483) (lf 70926083956785) (lf 704528)) (node (lf 129204361732267) (lf 1089987672217763986) (lf 136905574121688) (lf 100067235512366))) (node (node (node (lf 10403045515) (lf 133056611369066) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 1859683) (lf 3162419)) (node (lf 31337759301653) (lf 138551150198956) (lf 131407546245347) (lf 3342697)) (node (lf 56628003266567) (lf 5436448843) (lf 1085498367650955440) (lf 704536)) (node (lf 11879686315) (lf 48934106587207) (lf 139104664527037) (lf 12214517814))) (node (node (lf 3154239499) (lf 101167352135846) (lf 56631493189671) (lf 3547567)) (node (lf 6107144219) (lf 1745091) (lf 68726792478765) (lf 3424627)) (node (lf 8486322024707362447522) (lf 183623811153990) (lf 1099011914909499570) (lf 704540)) (node (lf 97318524510375) (lf 16711885013) (lf 3260675) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c617482ef0901 0x21ce09d81410905 0x18c243ac07903f1 0x1c3432b48778e3e) (w 0x21ee087813290f3 0x18d243ec0ad057d 0x1c2a43fc6d10e1a 0x1c3437a48818e1a)) (q (w 0x11a424946f58e16 0x194e38f86528e17 0x17b2441c4a10b59 0x221e30588858e4e) (w 0x222e09b88898c72 0x2236307871d0bd9 0x1c7c383488f8e0e 0x1a2436286449123))) (q (q (w 0x16c2449c2f90296 0x18243694895911e 0xa0244cc487112f 0x223c441489b832e) (w 0x22464488664913b 0x13b244fc88f0b5d 0x1332450c2f305ee 0x1c7c37948a38332)) (q (w 0x229e306863a914b 0x1ca408788a9826a 0x1b1c30d48ab8bda 0x22b60e482108c37) (w 0xaf2457c6530de5 0x1be431b48b18496 0x43c09a48b38cb2 0x21540b887e8916b)))) (q (q (q (w 0x22e60d981f8916f 0x22ee0a3824f0035 0x91431e87110cbd 0x18c279465f8296) (w 0x22cc09a48bd841a 0x23060648136917f 0x230e0f081e30bcd 0x7ea462c5070ab1)) (q (w 0x18dc463c6090cb2 0x17c2465c1371193 0x1e8400d48cd8a46 0x1be434b48cf9012) (w 0x17b41c1872511a3 0x1a66363869891a7 0x181c33448d58cb6 0x1ad246bc2710c0f))) (q (q (w 0x1c6433846b58e3e 0x6a46dc63311b3 0x6a3d2c80d0f4a 0x6a46ec7bd104e) (w 0x17b23ccc7f30f32 0x111418348df8e46 0x5dc10548e1888e 0x2396304865891c7)) (q (w 0x239e00a80190229 0x23a617982f50839 0x135a332c71f0cc9 0x19aa475c47108ea) (w 0x18e413888ed8c16 0x23c638686ac91df 0x23d61f588f38c6a 0x1c1c47bc71f0d51))))) (q (q (q (q (w 0x229431848f987d6 0x229630386348c63 0x23ee2a4860d0df5 0x8f431c88ed04e5) (w 0x23fe444812e91fb 0x1e5e3ee87970035 0x17b432c86f90e49 0x1972481c1fb1203)) (q (w 0x1acc0fd89058c1a 0x24264788694920f 0x1c5a485c443060d 0x182c31c490d8e32) (w 0x243e0cc81508c17 0x52c33787130c7d 0x1f5c10f81509223 0x23d409849138f7a))) (q (q (w 0x244c11187d6922b 0x1e863d081509227 0x54248bc68105f1 0x181432347bd8f7a) (w 0x112c2f846058296 0x246602f82108c8f 0xaf248dc5910b85 0x247616b82e703be)) (q (w 0x243e0a1890f0b89 0xaf248fc2d9057d 0x82a490c2bf00ca 0x72427949238392) (w 0x249e11382e6924b 0x9cc15788d90ccd 0x24ae2c8857a9253 0x1ada496c46909dd)))) (q (q (q (w 0x24c6355892f8e32 0x17c2499c8a5025d 0x229c09749358a5a 0x16442df49378d66) (w 0x24ee46886369273 0x12d4416493d8706 0x225c357493f9062 0x2326464812e9283)) (q (w 0x1da2334c8790cd1 0x4da43cc76f0bea 0x18dc09b4943927a 0x4da32cc6590c12) (w 0x251e3e3894591ea 0x252642b83a91075 0x252e17882f70939 0x253630486970705))) (q (q (w 0x17bc0e389190581 0x1e4c3e2801a9233 0x254628b8558929f 0x157a0c0c1430301) (w 0xcdc26549538332 0x83a4aac55d0ab6 0x1e124abc1690446 0x1c9a4acc7fb01fa)) (q (w 0x257631c895b8d8e 0x257e19a83390abd 0x13ca304c6090ded 0x1b824b0c1e103d6) (w 0x6cc15849638e3e 0xa924b3c2cd12cb 0x1c3437f4969829e 0x199a4b6c67312d7)))))) (q (q (q (q (q (w 0xaf24b7c6fd0e32 0x25ce0d28971845e 0x7f24bac90d0e11 0x7840e849778cd2) (w 0x17ea4bcc2bf0586 0x1c31e897b8e22 0x6ac0da897d8296 0x260624f85ae92ff)) (q (w 0x9ba4c1c7190df9 0xb142ea496f92de 0x17f42fd8006930b 0x183c37084d88bf7) (w 0x183e14888d68bfb 0x1b8613888910b69 0x1952448c1df03a5 0x261e33888d78e32))) (q (q (w 0xb9a0bfc14302fd 0x53c115898985be 0x200c0d987d49317 0x263e11e82b2931b) (w 0x175a306c60d0cf1 0x52423649918b0e 0x19403384f688db 0x18403184f69327)) (q (w 0x265e28384ee932b 0x26662c282c50bd1 0x242a4cdc5070bc9 0xf642cd44418882) (w 0x324499826e9217 0x235c37e49338522 0x235e20b82c08dfb 0x1b9a4cec1110841)))) (q (q (q (w 0x79410646e78df2 0x8f4157499f83c2 0x268e0d984da9343 0xefa371c7190dc5) (w 0xa7417349a587aa 0x1bfc38686e4934f 0x1562372c56909ae 0x22bc0fc46ff896e)) (q (w 0x125e0a98496915f 0x10924d4c3db0bd5 0x1a7a4d5c2f305ea 0x26b6340869f8e22) (w 0x25e2347c7110d1d 0x26be1618979828a 0x17624d8c2d90bd1 0x13ec2a345d989f6))) (q (q (w 0x26d638686d09367 0x108a44dc89b0301 0x10f418349b7887a 0x26ee21e841c9373) (w 0x132a4dec36d0841 0x26fe2ac855d033a 0x270618383d70841 0x19a6138866903ed)) (q (w 0x10824e1c401060d 0x16fa4e2c2c3016e 0x10ec4dc49c78b3a 0x272e1fc85b09393) (w 0x16fc2e181a10991 0x273e37384da939b 0xa1232ec8fb0cb9 0x1d4c00d48fb9136))))) (q (q (q (q (w 0x25ec34047538eba 0x114340c2f9000e 0x3cc05f80bb0092 0x14ac235497b81e2) (w 0x8ec4be49d18a5a 0x17842cf49d38462 0x5360a6801a93ab 0x15ea4ebc39b060d)) (q (w 0x92c14249d988be 0x263e4c3898e93b7 0xb024eec24b0585 0xf642f249df85ae) (w 0x278e0ce822c93c3 0x279641481050efd 0xc724f3c4c50b7d 0xf6c2bc49e98662))) (q (q (w 0x27b621f85e893d7 0x27be2df81a10b85 0x27c63df80790e71 0x1092496c5291259) (w 0xadc08a49bd937a 0x32c09949f38166 0x27de125858293eb 0x4d24fcc7190c65)) (q (w 0x27f615789fb91b6 0x1c824ffc5871129 0x17b42058a01925e 0x11c14a80f29407) (w 0xcfc1a38680940b 0x282646d82b0940f 0xd62505c0fd13ea 0x2836210841d00ce)))) (q (q (q (w 0x283e13788a5026d 0x27bc2f281eb02a1 0x284e2ba859a9423 0x156a50ac3770a3d) (w 0x13ec26b4a178456 0x286e25a855e9433 0x21ec4fcc9f90d6d 0x1a0250ec10f081e)) (q (w 0x58a50fc3ab0742 0x12962438481094a 0x1be4510c7250bd9 0x1294512c6d31447) (w 0x1c30086c50c9a 0x3441a3831301aa 0x8c2518a1f07da 0x1a5c24384810706))) (q (q (w 0x1c3437c86ad0da2 0xd1c18987230e4a 0xffc4e144a3867e 0x270e1cc89d6894b) (w 0x275e1a280ff081d 0x2852513c2e50b89 0x28a62af855903ce 0x4d2515c0fd0265)) (q (w 0x21c4aec5ed12ba 0x28be28684ec945b 0x1482518c24b0af5 0x654160855f0bbe) (w 0x17bc0be8251029e 0x28d6287859e9467 0x5c413a81510b8a 0x12542bc85831466))))))) (q (q (q (q (q (q (w 0xc0c199832f077a 0x17bc277831d13d2 0x142c2664a3388d2 0x28e62c98151146f) (w 0x9d40a885c3146d 0x28e42bc857b07a2 0xef251bc199060e 0x28d40a84a3b8f8a)) (q (w 0xc0c25d8a3b0af2 0x12740cc817d146e 0x17bc3e287930926 0xd4c0338a3308d2) (w 0x1e4c27b84ef06aa 0x4423485ef0f8a 0x160c0e6825086a7 0x443c9846906a6))) (q (q (w 0x28d6117857c9467 0x28d2476c8ed0d61 0x19ac2d8826f0b0a 0x1ac438f86c70e0e) (w 0xc4c1fc83eb0d52 0x28cc3e680c90f8e 0x1aa63df87550522 0x4da51ac8890265)) (q (w 0x222a51bc3811276 0x22941374a3b80f6 0x1f5a51ec133114b 0x142c0a84a3f8a0e) (w 0x9ba520c9ef139a 0x120424f85c1050e 0x1ac4363866b0daa 0x290e11787bf07d6)))) (q (q (q (w 0xc4c52180cd0ea9 0x117c52083ef0f8e 0x1e4c2c985790afa 0x1f42521c7cd0f7e) (w 0x28fe2fb85f3147e 0x28cc52187d50d52 0xfa447981368d53 0x23d647a81329467)) (q (w 0x7344ee4a4381ae 0x291e25c8494948b 0x16540a8852102e2 0x11a41a98579038a) (w 0x7162f783050f26 0x29262c984a51481 0x292e3e283050f26 0x58a526c6a9038a))) (q (q (w 0x119c24084870952 0x180436286cd0c9a 0x4cc06a80d1000e 0x19fc386863b0da2) (w 0x17b408787290e46 0x1e443e1844b0f92 0x14426785630f96 0x1f543e383130f82)) (q (w 0x29460ca8180949f 0x281c1bf8365081d 0x29345274365943e 0x7143e68265148a) (w 0x3641404a458d52 0x25840a8829d149b 0x293e2f7824b057a 0x58c30086c50c99))))) (q (q (q (q (w 0x121c2408007031a 0x21ec36880d501a2 0x1b1c39186390e1a 0x293c3e088850bda) (w 0x1e443e1844b0f92 0x99402880110f26 0x17bc03284f708be 0x7143e687c70626)) (q (w 0x1f520b1c6a9148a 0x58c326ca3f1492 0x1f143c986a9038a 0x1c842f64163860a) (w 0x1c5c354c719038b 0x28d2522c5d50e2f 0x10c43ba4a49821e 0x1c54529c5d3149f))) (q (q (w 0x28fc2f6871d0e3e 0x164c2ca87d50fae 0x13943e485790b0a 0x58e27c816306aa) (w 0x13962f6895b0d61 0x2956189895b87d6 0x1f341f78755019a 0x15e43e384691482)) (q (w 0xb0a52bc7930b26 0x296645d858309ce 0x20404283f506c9 0x1a5c09c83eb07da) (w 0x1be431d86b70d5a 0x1c9433f87190e1a 0x43c39487210e46 0x112c3e485ed01ae)))) (q (q (q (w 0x1f0c52c87c10626 0x26c1e187cb0f22 0x1f543c987c50036 0x287a1b2c7c70f9a) (w 0x2141fa85d3085a 0xfac1f687150102 0x18e4358871f0272 0x22142f686c70e3a)) (q (w 0xc4c22587c901ae 0x15f42c285950fae 0x1f1c1b280f70166 0x1f2c3c887c30f9a) (w 0x1f140b1801b09f2 0xd9652b87d50f26 0x13dc45d81e3039d 0x193231cc5ef0b06))) (q (q (w 0x193618287c50f26 0x1b1c1fc86b107d5 0x2e406188850eaa 0x1e4c3e2801b049a) (w 0x2e405688fa8173 0xf743ea87c70626 0x1efc126857d0b26 0x11a43e6864d06ca)) (q (w 0x1f140b1801b0c72 0x112c1ab40b98f26 0x58c18280b90f8a 0x58e34582f88173) (w 0xd961f580cb0ea9 0x17b4391870d0d5a 0x18e61fc875487bb 0x1f543e3831307ba)))))) (q (q (q (q (q (w 0x291a345c7cd1496 0x5ce0a8852102e6 0x124c523c03f0929 0x16540b9814f1472) (w 0x28e618284690af2 0x2e451c864d0d15 0x1af205cc7930bde 0x1202326c411110e)) (q (w 0x1f44345c4a1144a 0x28e61c3845c910f 0x16fa525c8870f99 0x137c2f84a578aaa) (w 0x1b1c3584a598af2 0x297606b895a94b7 0x117252fc1cd1175 0xc142918a61873a))) (q (q (w 0x2e42f883db07b2 0x73a05cc0b914b2 0x1ca252cc2510022 0x298e2f682b30c1a) (w 0x1ca4336c67f0cd9 0xa44532c5ed04de 0xb341574a67819a 0xfac37c86ae94d3)) (q (w 0x29b647085e894d7 0x1f02537c2bb039d 0x29c616282cd057a 0x2732539c22b05cd) (w 0x1bda53ac7c5094a 0x29de2a086f79446 0x1f1c1f7831307b9 0x1f443eb85f508ba)))) (q (q (q (w 0x14241bb83730f9a 0x2e43e283070a1a 0xa0401d818094f3 0x101c1f64a7b84fe) (w 0x18ec35685d30266 0x1c7c33f870d0e2a 0x17b438e87290e46 0x43c531440781ae)) (q (w 0x101c3df824b0f82 0x15e427b8585034a 0xfbc1ee4a7d845e 0x1a2c3ea43dd939a) (w 0x29f422f857307ba 0xf763e687d10bea 0x121c1f78a6b0da5 0xa040a9890f0186))) (q (q (w 0x167c0a882a104fe 0x161422f84070f7e 0xc4c1ee857d0b06 0x1e4c53c85ef0f8e) (w 0x17d4288836f09f2 0x1f3428687d70fa2 0x1f1405c83070a12 0x1a2e0328a6e87bb)) (q (w 0xf743e4844b0839 0x2e4183837706de 0x297c52c43dd8f8a 0x124c24a803f02e2) (w 0x13dc0a8859f097a 0x11a429485790b06 0xdbc286851107ba 0x1f143c980b9060e))))) (q (q (q (q (w 0xf761ea89cc8173 0x1172369c0d70265 0x17b252cc37706e6 0x1ac436387270bea) (w 0x1f5c22e83ef07ce 0xe7c286837706e6 0x12941ee46b18f8e 0xc4c35843dd860e)) (q (w 0x13941f346b18f8e 0x1f4435883dc8e4f 0x1ac63e687c50172 0xf541e98a5708b9) (w 0x1ac42848307094a 0x16d2358c0b90f8a 0xe4439b4a5f911e 0x1c7c379854114d7))) (q (q (w 0x1f5425085ed0e3a 0x1f443ea8a3f09f2 0x1ac646687cd0d62 0x117c537c4a10901) (w 0xfbc4e6857b0faa 0x1b4452983e70b0a 0x1c7c38687150d5a 0x2dc2f6871d0e46)) (q (w 0xc1428683bd0fae 0x2e41cf84f90f8a 0xc4c22587c90fa2 0x1ac63e686b10f8e) (w 0x1f54272863907cd 0xe7c3e286b107ba 0x1f343e383130172 0x1f5c28683dc8d63)))) (q (q (q (w 0x1ac451f85f50faa 0x1ac605c87c50fa2 0x9fa529c8f107d1 0x4b42084a79853a) (w 0x3540688a07070a 0x1adc356869707da 0x1c9438c870d0df2 0x17b453ec7210e46)) (q (w 0x29043ea872707ea 0x1e4c3c887c30626 0xf441e1839f0f96 0x1f1c1db87c907aa) (w 0x1f143588509060e 0x1f5253fc7cd0172 0xf5453f8a3f1482 0x1ac4284830707a2))) (q (q (w 0x1ac605c87c50f26 0x1712520c0b10501 0x29fe25e8495032e 0xf54183851102a1) (w 0xf4c50885e89503 0x14342c8830707a2 0x13dc34584229423 0xc1c1b783770a22)) (q (w 0x1a2e2948469076e 0x1ac4541c5290be1 0x1a1634282f8950b 0x2a02543c0d704dd) (w 0xc742bd8493097a 0x14a4234800b016e 0xd5c00483529503 0xc1429081e309ee)))))))) (q (q (q (q (q (q (q (w 0x11a42028a81077a 0x2e450886b10a52 0xd4e54287930f8a 0xd4c508c44b0f91) (w 0xfc18e4353950a 0x1272540c493092a 0x19c2451c4931146 0xad412846718d52)) (q (w 0x5cc2bd84f70bd2 0xc141ea83d306ae 0xf40a78283077a 0x6640d080090016) (w 0x1014540831d099a 0x228c05c87c50f26 0x1ac4234852906a6 0x14342cf857a82e7))) (q (q (w 0xedc22583070d16 0x1e4c1a981730f92 0x1ac423480b90f8a 0x5ce25a85be8173) (w 0x11a454084b902a1 0x1e4c05c850b0a52 0x16fa05cc6b10f8a 0xa7c141435387aa)) (q (w 0x1aa62c885e48d17 0x1ac60d2833d09e5 0x1aa2542c10f0565 0x1f142fa87d711c2) (w 0x29ae53587d09513 0x35c1f684090265 0x19fc31d831306fe 0x1c8c38686ad0e52)))) (q (q (q (w 0x17b439286f90d2e 0x1efc3e38a6b0f9a 0x102605c87d11512 0x1f244ddc34f1375) (w 0x1f1418384091517 0x1f5c22386a88813 0x2a3e0cc84c8951b 0x6945424a918b8a)) (q (w 0x27dc27a822f0f82 0xcf4251845f0b06 0x1e443e18a6b06fe 0x19e418982650f96) (w 0x1be434b87290cfe 0x2a243e685ed0e4a 0x1cda33cc0b90fa2 0x19e42044a6b80f6))) (q (q (w 0x1f141838a8b0f8e 0xcb422f84808813 0x21419e8a0709da 0x101a33cc38306fe) (w 0x1b3423384810a6a 0xe3417c86890d8a 0xfb41d583a10cf2 0x161435686d10d2e)) (q (w 0x1c944e6870d0df2 0x29742f683ef0e46 0x101e18984cf01ae 0x103a1b2c3ef06c9) (w 0x27dc19e87c1021e 0xdfa33cc5ef09da 0x117c24085350946 0x1e443e185d30cf2))))) (q (q (q (q (w 0x1c543df83130f96 0x1c6435b871d0e3e 0x1c8c38686d10e42 0x293c39286f90d2e) (w 0x1ab41b289cd0b0a 0x101c2f687230e1a 0x1f2c3c887c30626 0x1f14183835d0ac6)) (q (w 0x2e43e88a890f8e 0x284420485ef0f9a 0xc1c05c8a8d0812 0x1a2417c43658f8a) (w 0x161422f8578880f 0x1c1c36888830902 0x1c74391871f0e1a 0x15e2204c4a10bee))) (q (q (w 0x10242f644a38b3e 0x1f5431c87d50bee 0x1f343e383130f8e 0x12ca1b2c7d106ca) (w 0x6362408487031a 0x170a204c399137d 0x8a40a8453588a6 0x15642ae84c10c73)) (q (w 0xc1c05c87930732 0x19e61b285230f8a 0x26fa344c0ff0ee9 0x1f1405c86791386) (w 0x4d21b2c3650a46 0x19e634b86f90c6e 0x191a38ec07b0706 0x26b417c471f8a46)))) (q (q (q (w 0x1af2392c3b50e43 0x23344e646bd8d8e 0x164c18287c5094a 0x44c21246c786ca) (w 0x1a5e5118696935b 0x18e4508c4550ab9 0x1f143c984a513de 0x29d42f78593060a)) (q (w 0x2e43638593060a 0x23e42d6463986ca 0xc4c25083f90196 0x1b1e29187d10eaa) (w 0x17c247cc3050739 0x18e43ea87c70d8e 0x221a363c5850f9a 0x1f543e687c70626))) (q (q (w 0x18e4291857908be 0x19c415746c78d8e 0x1b1e36385f08ce3 0x13bc276806906ad) (w 0x1f3453787d0910f 0x293e22285e49447 0x17cc3eb8a758b2a 0x1f341898a4a9517)) (q (w 0x234e03d88d29497 0x292c4df83870e6e 0x112c443831308be 0x17bc3e687d50f8a) (w 0x1f5454586c70f8e 0x18e405c8365060a 0x18e616282e686cb 0x1b1e2f68a010819)))))) (q (q (q (q (q (w 0xdfa500c8e10bc9 0x7840e7437f8626 0x191c1ab4a4b856a 0x2a3618280690f8a) (w 0x16e40a881df05cd 0x17ac2518a81097a 0x1f14546830706da 0x13b40348a4b0af2)) (q (w 0x24b423485830a52 0xd963c980b906ca 0x4d23c9c4b50ab1 0x1adc38c863314d6) (w 0x1ade3ba80ff081a 0x3fc525c07b0269 0x1ca433f863b0eea 0x18ee3e485ed0e6e))) (q (q (w 0xe1c3e6831311a5 0x234e21e845d0e6e 0xc4c46983ef0e4d 0x18ec1db87c7060e) (w 0x1f341b2839f0f8a 0x17dc3ea47278bde 0x1f4439388d39512 0x170a393c0b90a46)) (q (w 0x15dc4434a89853e 0xd943e287270172 0xf9c1968480951b 0x1c8c38686ad0da2) (w 0x117c18985ed14fa 0xf0c1ea8a8d0af6 0x1f2c3c887c3060e 0x1f1c1b2839f0f8a)))) (q (q (q (w 0x11b2356c7c90f9a 0x524235446d85ee 0x95e0a3825688d7 0x6120bec14302f9) (w 0xbd41de41858286 0x11be0a4846e877b 0xc6a18fc2f1063d 0xbc418e431b85e2)) (q (w 0x9560a38254863b 0x73a1e0c2f50781 0x5140e941cf828a 0x7460a281d083a7) (w 0xefa1abc2f306ad 0x50c0c143bf85ea 0x94e0a382528307 0xd62128c14704a1))) (q (q (w 0xbcc1ad435985e6 0x1b4617a89a486b7 0x2742391c1451121 0xbc44f448918292) (w 0x27461ed89d4934b 0x12ba441c5f71105 0xba418c44af88e6 0xd36175834c8633)) (q (w 0x12c20ddc13d0375 0x11cc25944b188e6 0x163e23b858e8967 0x912123c13f048d) (w 0x4fc1214245827e 0x141623a85048487 0xec21dac2ed0769 0xbb41d943b185da))))) (q (q (q (q (w 0x6e609e81b88767 0x5920b3c13b02cd 0x50423241658276 0x118e0a0846288cb) (w 0x197a233c14108cd 0x4f44bf465f827e 0x27561758a0692ff 0x1a4f4c2ed143d)) (q (w 0x180c00346018c02 0x1e2ff80068c07 0x172015c6110055 0x184c02e45ff8c2a) (w 0x184630f80aa80bb 0x52a055c6210155 0x18fc0a546138c7a 0x187e320814a8c2b))) (q (q (w 0x52a310c6430295 0x1a0c17c414b8c8a 0xbe634382f88c7b 0x17b21e7c6a7079d) (w 0x1cac2fc45ed8e52 0x190639685f88c7f 0x18b22fcc72f0bf1 0x1c6402e462d8e32)) (q (w 0x184638c861080bb 0xaa314c70d0c51 0x1c34055402b8e1a 0x186637c86188157) (w 0x18722ffc6f90bfd 0x19fc315461d8cfe 0x18be33f862e8c57 0x1a32321c7110d91)))) (q (q (q (w 0x1c4432446458e22 0x185638986148c93 0x187a31ec7130c79 0x1c14342461f8e0a) (w 0x1a0e37886ca8cff 0x1882003c6f1000d 0x1bc417c46218de2 0x1a16362869285f3)) (q (w 0x1b0a343c6c50d45 0x1b14300468d8d8a 0x101e36284068c03 0x6a301c67d0c05) (w 0x52400d41438286 0x5160a2801a8293 0x6a0a3c1470035 0x1ed400d467d8f52))) (q (q (w 0x1a8e3d8801a8d27 0x6a353c7730035 0x1eb400d46c38f72 0x6e39a801a8d8b) (w 0x542006c00d02a1 0x5c0a840138026 0x5463ce8150802f 0x118a232c2ef08c9)) (q (w 0xbbc233446385de 0x1196238846488cf 0x119a231c47108c5 0xbdc235446788e2) (w 0x1b2e1ea8a128d93 0x19f20a4c2f70291 0x207c349467d9026 0x1a8e40d86a28d27))))))) (q (q (q (q (q (q (w 0x1b0a353c77d0d4d 0x205c36246c39046 0x6e39e801a8d8b 0x3341f689410901) (w 0x1d543df831308be 0x170c24f829f110e 0x1ab42f987d50b7e 0xedc1e8839f0e4e)) (q (w 0x28043eb87cd0f8e 0x2e41b2830707aa 0x102451146ad8f8a 0xfbc24f85bf0faa) (w 0x23c44da83e70902 0x2e42bd845f11be 0xd943568727073e 0x4b41c244098f9a))) (q (q (w 0x2344378c41107da 0x237c510892f11e2 0x13b419e86f9838a 0xe7c05c84090ae2) (w 0xef405b87c90e4e 0xc4c1b286ad060a 0x5a204c7cd0f8e 0x120422f84ef03be)) (q (w 0x35c1f686af112e 0x6740c082850f7e 0xe642ae8559093e 0xc4c20488d30fa2) (w 0xef400580b1016e 0xd941cf80b90f8e 0x1c9c35683050f9a 0xef2204c7270c8e)))) (q (q (q (w 0x2a0c2044571816e 0x17ac0f080168d5b 0x5f414085b90b3e 0xc742bd849d0332) (w 0xef400580b1016e 0x2a041ab830506da 0x13b403486ad0896 0x1024234892d0a52)) (q (w 0x2e63e280b906ca 0x23441b2c34506fd 0x1f243e3837f9442 0x17cc3e683870f9e) (w 0xf6c22e87d70faa 0x15e41ec85950b26 0x102605c87c508d6 0x1f1c05c837f0f9d))) (q (q (w 0x15343e846ad8f9a 0x16fa382ca8b0bee 0x1c143ea83dd0aa2 0xf5422e83870d5a) (w 0xc1c20483d307a2 0xaba1eec7c90f8a 0x414534440991b2 0x1f1423585788d5b)) (q (w 0xf742f847058172 0xedc21d8a0c87bb 0x2e43e2830707ba 0x4c006814687bb) (w 0x1c461a284108e1b 0x4143ba4713821e 0x280a38cc427081a 0x2dc2bd4727868a))))) (q (q (q (q (w 0x11ac3828729877a 0x2e41ee83050f8a 0x1cae1cc852e8e0b 0x23ea396c06503a1) (w 0xafa397c00b0162 0x7840e84735822e 0x4405a89ae8e7b 0x117439585f08ee7)) (q (w 0x1e7637b85468e57 0x1f04087807b13f9 0x1cdc11782c505b2 0x111c28985830bd6) (w 0x17cc2fb87d70fa2 0xf743e2846b0faa 0x27e44fa47a98172 0x109c3aa80ff13ae))) (q (q (w 0x1ec4a347ad8eea 0x1cdc1f787550192 0x1f1c18987ad08ba 0x1f343e789f70f7e) (w 0xe6405c87c508d6 0x134c2ed47ad87ba 0x24bc48682b1081e 0xb3431987b191b2)) (q (w 0x1dd408789f50862 0x1eb43e087c70eaa 0x16443eb85f50fa2 0x161405c87cf0f52) (w 0x1eb64fc81348f53 0x43c1a2807b0822 0x17ac39b82d90f82 0x1f5c3e884470a26)))) (q (q (q (w 0x1ed63ea85f30bee 0x1ee618287730779 0x31c12286010cc5 0x287404e825d0192) (w 0x1e443e181270eaa 0x176c0db84d3020a 0x183438a86ad0562 0x1ad408282cd0c5e)) (q (w 0x109c38c87750d7e 0xe7c2c287cf0f92 0x1aac1f4409d8fae 0x32c21882cd0f62) (w 0xfbc3aa8775021e 0x1f0404e845d0f8e 0x17d43e883990f72 0x15d43da85910fae))) (q (q (w 0x161431d87a9073e 0x2e43e785630e0a 0x27d204ec7c907ba 0x1d54122c8850c16) (w 0x18be4de80f70f8e 0xf9a355c0fd055d 0x10f439546b58626 0x1c6606583e88e0b)) (q (w 0x1c141f7875509ca 0x2e4317839f0f8e 0x1172272c3dd013a 0x17dc3e883990806) (w 0x27421e83050faa 0x1f42317c4e507ba 0x1c161b9839911a6 0x1584114822b0019)))))) (q (q (q (q (q (w 0xdbc0a388d30fa2 0x107405985b706a2 0x1f144de85790b06 0x1ea603d81368e57) (w 0x229c39b87b18196 0x1cac1cf87190d66 0x11741f787c70eaa 0x11ac272862f0e0a)) (q (w 0x27421e80b90f8a 0xd4439e409d87ba 0xf7621182c3057e 0x1b4a235c9090709) (w 0x144c4df44e581fe 0x1cae1e989ea8c5f 0x1cf62bd83d50b05 0x164c3eb85f30fa9))) (q (q (w 0x19e41c247b58b2a 0x1dd403d80ff0f73 0x1f241a287c38e6e 0xc4c05c87cf0896) (w 0x2763e6809d0f8e 0x1f4447dc5250be1 0x157c0f3851e9283 0x27e420849bf8ab2)) (q (w 0x17a40f5851c93d7 0x180a501ca4f13fb 0x281e09b80d501a2 0xe02509c59302e5) (w 0x275a50fc38714d6 0x2c41de4a238862 0x29a60658a3a949f 0x29ae23286030d9d)))) (q (q (q (w 0x29f600b83bd0af1 0x2922545c4530be1 0x180c3524a8d8192 0x5c006894e9527) (w 0xe7c2be494f8026 0x122425e8a7c952b 0x164417085f10b82 0x19e633c838094fb)) (q (w 0x1cdc3448a9780f6 0x2a6e14888949533 0x19e254cc3451531 0x27d254ec07b0722) (w 0x1d543ba8a9f81fe 0x135c11789d89543 0x18cc46c86e3055e 0xb1416c87c113ea))) (q (q (w 0x2a8e17085c293b3 0x294a514c4b51451 0x17aa529c63507f2 0xa1c31c4aa585b2) (w 0x1e7627d879c8c73 0x1d52553c19504fd 0x1082554c73714d2 0x2aae1f480f7073e)) (q (w 0x25e6125897913b9 0x170408a84bd0025 0x9124eec2d905c2 0x2aa43e34aad81ee) (w 0x1f4450987d49553 0x11143eb85f50be6 0xffc5094aaf87ae 0x17cc3e887d51427))))) (q (q (q (q (w 0x27643aa4ab18bea 0x1f1c1a286898d12 0x2e450084f90f9e 0x1f5c3da8aaf0bd2) (w 0x2aa43e283071562 0x191c3e449d9813a 0x1f5c501852513b2 0xc1c3da8aaf1562)) (q (w 0x2aa404e80b90f8a 0x149451487d48f6b 0x234c3eb87d10be6 0x2e43e2837711c2) (w 0x2aa43da8705013a 0x28a62fb894093b3 0x107421183bb13b9 0x14642c885e914fa))) (q (q (w 0x17d446987d706de 0x27451487d5060a 0x250455487b513b2 0x12e44a74941813a) (w 0x144c2f5855905ba 0x17cc2fb87d70fa2 0x2aa43da8705013a 0x27764a085ef13b2)) (q (w 0x13e42c886890bd1 0x2aa42fa88d30fae 0x1f241a287c713b2 0x2e43e789410896) (w 0x2a82344c9dd0faa 0x117c26b86eb114e 0x12d42ac8a8109f2 0x27743ea86890fa2)))) (q (q (q (w 0x112c3e387c9068a 0x1f3c3e289410bde 0x1ed4382809d0172 0xc5c1c140b99552) (w 0xebc4ea468980ee 0x1ed6206840f0e0b 0x912469c0c91469 0x10ec31d494181fe)) (q (w 0x1b524ecc7c5060e 0xc4c240840b0d7a 0xa8c4a749dd868a 0x27541fa83e69453) (w 0x4d406880d506fa 0x221452d860b146a 0x3fc0e2892f0822 0xf0c3c887cb0eea))) (q (q (w 0xea43ea87c5060e 0x28f2068c0b90fa6 0x3443e340d5847a 0x13dc0f1852081a3) (w 0x29f614382e6947b 0xea455080cb14a5 0x13e42a04a538eaa 0x2a8601b81428a83)) (q (w 0x117c557c5850ad1 0x2ace20386dc9563 0x2ad61fc80cb1465 0x257255bc0ff12b9) (w 0x23ec3e64ab980f6 0xc4c03d89149577 0x2af607b8ab8922b 0x2afe3aa807b1569))))))))) (q (q (q (q (q (q (q (q (w 0xcf44428699143d 0x117439b8abd0846 0x3443e4844b13b2 0x112c5568420943f) (w 0x287c1e887c70eaa 0x1f1418380d10f92 0x3f452540d193b2 0x140c2808892943f)) (q (w 0x17c4291839c8a03 0x15441a9450388ba 0x1174281839d141a 0x140e22585f107fe) (w 0x222a306c60d0d59 0x27f42f24aad8196 0x3444ec850293fb 0x34631d87c5060e))) (q (q (w 0x2a02281c5970bc9 0x142c2ad463b896a 0x3fc218840c93b3 0x1cbe05b872e957b) (w 0x1ade3ba84310d6d 0x1792560c96b0d71 0x1c841d94ac38b36 0x2b1623084d68e43)) (q (w 0x2782563c6050ddd 0x174a4f0cac307ae 0xd143e745d389f6 0x157419b855a9593) (w 0x1c2e294870a9597 0xe12251c4690945 0x8618a83eb0042 0x14a4566c46909d9)))) (q (q (q (w 0x2b463668462959f 0x2b4e284834f09d9 0x1b7a462c5231189 0x161c2e94ad58c0a) (w 0x44c1aa84228ba7 0x2b5e19e838086ab 0x2b6624e83330929 0x221a56dc2d90581)) (q (w 0x2b762348acd06da 0x231256fc2550585 0xefa570c3350672 0x26ec571c423016a) (w 0x112c182843d069e 0x2b4059828095cb 0x2ba629b85ae95cf 0xf9a35bc3a90d6d))) (q (q (w 0x2dc3b94aeb873e 0x1cb2576c3bf0ee7 0x1482577c2bf03be 0x2bc627b84ed0386) (w 0x2bce16b81c30581 0xc0429284b7137d 0x18cc4978abc95eb 0x2be6061888a95ef)) (q (w 0x108a57dc5131585 0x4405a8afd86b2 0x11b257fca0d077e 0x148c4628887096e) (w 0x92c13f4b018a0e 0x2c161cf8abe9607 0x1702583c93b0701 0xa7c1734b098b0a))))) (q (q (q (q (w 0x124c01f817c9617 0x95c1424b0d892a 0x2c4625f8306961f 0x2c4e24983311501) (w 0x5cc58ac3db138d 0x12fc4e34b17896a 0x14242ac4b198606 0x2c762ce85c29637)) (q (w 0x17aa571cae30839 0x4da4b0c50f12c2 0x632071c09901c6 0x28ba58fc4070dba) (w 0xb6c2f54a2f869e 0x2cc12a4b218a1e 0x11b2591c2bd0582 0xdac5714b258a52))) (q (q (w 0x15a2594c305164f 0x1712595c8df12d6 0x2cbe25e8b2d8542 0x13042ad819b0b89) (w 0x253a598c5070a46 0x13bc1b5855d03be 0x148c59884ed110e 0x2312443c7c50a0e)) (q (w 0xc4c3e34b319386 0x1c161d387049667 0x1ad24d2c03d1349 0x270c58d46b58752) (w 0x2cd60e182bc9637 0xeec2c14b378496 0x2cee0f585e89673 0x107259ec0c90265)))) (q (q (q (w 0xc1a59fc37706de 0x92c15f4b4186e2 0x2bae57585789687 0x15e25a2c5150bcd) (w 0xb5c17347298e52 0x2d261258a7a968f 0x2d2e23386430c25 0x4d25a6c19d0991)) (q (w 0x78c0e74b4f81ee 0x2d4e230848096a3 0x179a5aac597060d 0xcdc2df4b578a1e) (w 0x1104281830696b3 0x4d407d8a068a07 0x2abe55785c6940f 0x120a5adc2dd129d))) (q (q (w 0xaf2254c4a902b2 0x35c09b4b5d85b2 0x2d86115894e96bf 0x285a5b1c0d710f5) (w 0x93c1614b658972 0x2da64fc813896cf 0x16fa5b5c6610485 0x296c3804b6d8976)) (q (w 0x2bee1828afa96df 0x13725b8c515129d 0xc1428e4b7388ca 0x2dde1d483e896eb) (w 0x28ce06583a91465 0x4da498c93107d9 0x10f45714b798196 0x144c5aa4b7b894a)))))) (q (q (q (q (q (w 0x13045ad85eb0bd2 0x2d6a5aac7c5097e 0xb9a5bec5eb142e 0x8a45b04b7f8bbe) (w 0x28a45bf85c096c3 0x28ca5bfcb610a2a 0x24bc3da4b8180f6 0x1c743198317061a)) (q (w 0x1dd421880ff1496 0x2a72186c7910f96 0x1dd439b879181fe 0x1f2e20088e08f6b) (w 0x283a5c1cb330f99 0x15542f24b858192 0x1f144e18597088a 0x1f144e185970b7e))) (q (q (w 0x2e263d68a22970f 0x1dd403d8b8b81fe 0x1f4429187cf0e6e 0x1cda5c6caa90bea) (w 0x1f1c3aa87d31702 0x2e061f784010172 0x15825c7cb330f85 0x2e3a5c8c5dd16c2)) (q (w 0x148c3e687cf068a 0x1f542fb87d10a4a 0x1f2455485f11702 0x1f34599871c9703) (w 0x1cdc294839101fe 0x1dd43da83450f9e 0x16fa599c7c90be2 0x2ccc3e884bf1722)))) (q (q (q (w 0x2e0422e87c511c2 0x1f242f88b8d0fae 0x3fc3d689d69667 0x1cdc3e7807b0f5b) (w 0x17dc3e88523171b 0x109c3ba8b330faa 0x2aa43e48b8108ba 0xc343e94b338be2)) (q (w 0x1f341e187370172 0x1f4429289c30736 0xe1c55487c50bea 0x2e42c88b58861b) (w 0x1f3c2948b828787 0xd1439b80ff0e3a 0x1f441c387b50eea 0xc343eb845b170e))) (q (q (w 0xc362f88b330f92 0x1f442918a990f9d 0xe1c18687d50bee 0x1f2455485f11666) (w 0x15642db85e4861b 0x2dfc2b04a998a26 0x2832599cb5516c2 0x144c283830707a2)) (q (w 0x149425a849296ab 0x251c18483130f9a 0x11bc39b807b0196 0x2e43e38ae50eaa) (w 0x1f443ea8401094a 0xfbc3e285f50be6 0x1f0407e8a9c928f 0xb643ba87370fa2))))) (q (q (q (q (w 0xcf41b785eb1666 0x12941ff80b915c6 0x1f5c21f87c50802 0x1f06554830d128e) (w 0x1f1405c8b5513c1 0x2c143e34ae5887e 0x2b941808ae1141a 0x1f542fb87d10e6e)) (q (w 0x1f5c21f87c50f82 0x1f061868aa9128e 0x2b8625283ff164d 0x1f5457285f70fa1) (w 0x1f0419a80b915c2 0x1f144a387d7087e 0x176a19ac30d1552 0x8bc5388633121a))) (q (q (w 0x283c27c81e3026e 0xb943df85610192 0x1614143829f1452 0x1d5403d85bf0b8a) (w 0x1f443ea84bf0e6e 0xc1c3ba85f50be6 0x10fc21d843d0fae 0x2aa43e2845d084e)) (q (w 0x250a3e0c335061a 0x29c606589478626 0x1d5403d87c71576 0x1f5c2fa87d10e6e) (w 0x2aee3e083871552 0xe72570c2a30b89 0xf0c21f83371652 0xdcc2878afe873b)))) (q (q (q (w 0x165c51482e10bd6 0xf0c1ce85bf0b8a 0x2aec21f87c10f8a 0x140a1cec335061a) (w 0xe641cd859714ae 0x1f1455d839d1386 0xcd63e08335061a 0x18dc20e88d115ad)) (q (w 0xe1c55f8b79073e 0x1f5c21f807b0eaa 0x1f0439b830d0be6 0x1f1c55483350faa) (w 0x253a19ac453061b 0x29c44b087cd097a 0xd141c8807b0f9e 0x1ed43aa8737067a))) (q (q (w 0x1f1c2fa87d70bde 0xc34554844b0f92 0x1ed42878ac8873b 0xa8c5148b5b0bd6) (w 0x1f5c19a839d0b8a 0x2aa422587c90bea 0x79c2f3439d861a 0xc34227839c8787)) (q (w 0x27435b87d2873b 0xe743e884b5097e 0xc3422587c90f8e 0x1ade22a855e8a07) (w 0x17bc2e28a290452 0xcd418687d70a06 0x1bc2281c39d0fa2 0x1b5434c8a5b0d7a))))))) (q (q (q (q (q (q (w 0x1f3c1a284610902 0xc4c3e988870752 0x12fc3e6809d08da 0x1f243e3849f096a) (w 0xe743e885030896 0x2dc204ec30d066a 0x270c2af85590336 0x2742df85c50b2e)) (q (w 0x1f141ce87d10a06 0x27619a830d0bde 0x2e448a84b70f99 0x1f4c06583f901fe) (w 0x294c3aa87370eea 0x1f243e385f70fa2 0x2aa404e87d50896 0xc424d439d861a))) (q (q (w 0x2e419d87cd0096 0x1f4c18483130456 0x115452987c30abe 0x2df451f87cf068a) (w 0x17cc3eb83350bde 0x1f243e385f70fa2 0x2aa404e87d50896 0x1dd2018c39d061a)) (q (w 0x109c22688c5171a 0x112c3e4839d0062 0x17cc2fb87d70fa2 0x2aa4186809d0faa) (w 0x2761ec859c8063 0x119c240430d8b82 0xe76082840c866b 0x228a281c57309e9)))) (q (q (q (w 0x2c40a146d588d2 0x71c16046f18076 0x1dd60e482c28eab 0x14023dac46909ed) (w 0x1802255c4ab095a 0x1412256c109021a 0x4c3cb436786ce 0x89c10547c1802e)) (q (w 0x1f0600687c08f87 0x1f261ec83d10af1 0xf5c4dc47cd88d2 0x83c391821087af) (w 0x108c05a841c8e47 0x221e06589448f9f 0x228e1ff8b1b0949 0x293a4dcc16d0929))) (q (q (w 0x11ac35a4a2987a2 0xdbc1ab46b58626 0xafa51fc4f709de 0x79c2f54a4f849e) (w 0x6640c14a5383ca 0x2b342348a3c94e3 0x1e5c45d8b38947b 0x5b41054aa98fba)) (q (w 0x2afe16b87c09577 0x2b2616080b30579 0x126a566c1e50ab9 0x3fc09a4ad7896a) (w 0x2c160a981fa95cb 0x273258acb150b7d 0x24145824b278b3a 0x53c1108954960b))))) (q (q (q (q (w 0x197632e81fa9653 0x22be4d981b3115d 0x51a4e0c9bd1381 0xf4c5a04b33815e) (w 0x160a5a0c4250846 0x71c56f4b5584a2 0x2d6e29385f096b3 0x8425b0c1770505)) (q (w 0x5f25b8c1450286 0x5f6249849d0332 0xab25bcc9870561 0x263c0fc4987930e) (w 0x13dc5a884ec931f 0x65c12b828096a3 0x25f2587cb0f0302 0x1cea5bec15f02ae))) (q (q (w 0x8f42b64b7f8432 0x2e0e4c1856c9703 0xbbe177847112f9 0x16725c3c229168d) (w 0xddc27a4b8d8bc2 0x7f25c7c34f0846 0xe424e4987930e 0x16442bc4b91806e)) (q (w 0x2e56143891a9727 0x12524bac9750ba9 0xb241564b97896a 0x14642f542c98462) (w 0x2e6e167897e9733 0x25f25cec4fb0ba9 0x49a5cfc06b00da 0x1562080c1010176)))) (q (q (q (w 0xad427a4ba1897e 0x2e8e2f285e7082a 0x108a46bc5e311ad 0x17c25d2c4f70bde) (w 0x2e925d3c4e10836 0x235e46b85e9056e 0xad42f884130bd1 0x2e8c5d388d709c6)) (q (w 0x15e405b872904a2 0x104e3e485910af6 0x179a46bc2d90bcd 0x944386850f05b6) (w 0xbd405b841313de 0x104e2c8857b0af2 0x2e8e277836f09ed 0x1cec5d2c3910e39))) (q (q (w 0x1f241a787289753 0x196632c81fc9757 0x17c45d6c44b0e51 0x222a5d8c7c9175f) (w 0xc4c1c14bb38192 0xc1c4db8728976b 0x15e417a87c90672 0x2ee61c88548976f)) (q (w 0x2eda480c90103f9 0xaec5d58bb10bde 0x94417a87c9060e 0x15ec2bc80b70672) (w 0x2ec6043888a9757 0x5744814bb78192 0x17bc5c787289777 0x1f2419c83071746)))))) (q (q (q (q (q (w 0x221a5c7c57905ea 0x35c1f44bbd8626 0x1f945de8756977f 0x2e3c15b82e6977b) (w 0x6742bd80b704a2 0xce45d585bd0992 0xd3c4db4b8f8af2 0xa8c00649b78896)) (q (w 0x51c27a85111757 0xd3c4db83550576 0x100422584a507ae 0x2e3c2e0825105ea) (w 0x1ca42bc857b016e 0x3f43c4434f8f92 0x2eb454143558ffe 0x17021a7c34f0f92))) (q (q (w 0xc1c262895f0336 0x94427b81c30e1a 0x148c3948ad30836 0xbd43e4834f119a) (w 0xd3e2bd8579016e 0xf5e291850b09dd 0x13dc160806706ad 0xc1c1db84ef03d6)) (q (w 0x27bc38681c31746 0xbd42bd80b704a2 0x283a20dc579069e 0x2e9c39447c981ae) (w 0x13bc20d83030af2 0x1c3412881c309ee 0xbd405b834f13de 0xe1220dc57b0af2)))) (q (q (q (w 0x11724afc8550626 0x105c22e4415882a 0x105427a81eb0582 0x273418183370e52) (w 0xf5c20d85ef0a52 0x16fc128870d0386 0x2dc17a834f13de 0x194219bc57b0af2)) (q (w 0x1a4a0dcc1b90c02 0x321a7c013001a 0x1c3220ac223043e 0x1e6220dc223043e) (w 0x82a349c013001a 0x4c00681450286 0x17c55049b782a2 0x1a4a4e6c20d0416))) (q (q (w 0x2b244e64693802e 0x26de00b89b69543 0x6f4550caa10581 0x105c1e983c095a7) (w 0x179c1ed859a8783 0x2ca25d3c5eb171f 0x1cf42cf4b298a4e 0x149c1054bad8af6)) (q (w 0x157c1b9851e9783 0x78415f4bc38ab6 0x2b6418e4bc58586 0x2f26234849c978f) (w 0x15f25e5c4690929 0x65c1054bcd816a 0x2e3c5904bcf8336 0x12725c7c2db0a1e))))) (q (q (q (q (w 0xb6c5914bd18612 0x26a64d4859a97a7 0x2ca259dcb3b0bc9 0x143c2774b298a2a) (w 0x2f5e29581bf17ab 0x2f660de899f0581 0x16625edc52b0be1 0x22442bd45999352)) (q (w 0x157a5eec5f11353 0x141c2ad4bdf9386 0x2f8e367846497c3 0xd625f2c3450701) (w 0x28fa5f3c425137a 0x14a424d4be98a56 0x2fb612a82be97d7 0x1d225f7c58710bd))) (q (q (w 0x1b225f8c74d0b0e 0x179a5f9c5230a4a 0x11843f24bf58b22 0xd1c19f89e897ef) (w 0x2fee1bb851c97f3 0x2fa25fec197041d 0x14ac4564be98392 0x2ffe0e484f6915b)) (q (w 0x112254ac5851529 0x293a600c3010606 0x2fec2f44a4f979a 0x7245e14bcd8bce) (w 0x83a5fdcbc10a4e 0x17bc601c0350076 0x3016141827f1666 0x2a3a603c1bf07ad)))) (q (q (q (w 0x2a3e2e085c30672 0x16741ec83031521 0x79c1054a91951e 0x74a604c5ef03c6) (w 0x2f3c605c20f00c2 0x30360cd8197029e 0x11b2607c4a10a85 0xb641734c118ae6)) (q (w 0xbec4e18af49827 0x149437f4af58606 0x305647085ea8dff 0x305e25a85250ab5) (w 0x132a60cc0670229 0x306e2ae85610a4a 0x117260ec2a31825 0x17bc5ef4c1f9386))) (q (q (w 0xc3c4494c21983e 0x308e15185c0861f 0x238a612c345081d 0x13ec53b48e3834a) (w 0x6cc26c4a778bea 0xce4198870a984f 0x12540ce820e8663 0xc7400583bc9853)) (q (w 0x30b614182509857 0x30be02480471125 0x2882618c29f168d 0x1d6244cc4611132) (w 0x1d5a619c80307f2 0x1b0a61ac7ed07f2 0x171261bc75307f2 0x18245dc4c39853e)))))))) (q (q (q (q (q (q (q (w 0x23e618188f89877 0xb9a61ec34510c5 0x82a61fc21f05ba 0x2bc12b406180c2) (w 0x22f2620c28304fe 0x18410741cb8396 0x6740cc820e80c3 0x310e2608bc2917b)) (q (w 0x26da622c47d03f5 0x2cca623c6c902da 0x312615f82c1038e 0x312e11582290f81) (w 0x11ba626c0fd0eed 0xbdc448446f85ee 0x1bc617a86f09123 0xf025c6c3db1719))) (q (q (w 0x14ac49243c1816a 0x1e4e2928792924b 0x26ca5b2c52516c9 0x5c38649b38bea) (w 0x26462f989908e1b 0x2aea2ecc5f50bb1 0x148c5f04abb8a5a 0xbbe0a082ee97c3)) (q (w 0x28320e5c52b0395 0xbb43904a0d91d2 0x228e29188a28e43 0x6e25a0c9ab1681) (w 0x53c62141b9827a 0x22762fb889c9887 0x2c6a4ffc5f313fd 0x11d42804b1b8a46)))) (q (q (q (w 0x2c0617d8b008a03 0x2df2255c4730955 0x23a457f4b7d8276 0x2dee1ff8b7a95ff) (w 0x2324e0c9ab1381 0x372045c08b0012 0xd5a046c0db0016 0x36e27684ef00d2)) (q (w 0x1c3206ec44b1375 0x93c527470d82a2 0x174e2fb85d2849f 0x2d624ddc5291479) (w 0x14a456e4a3d8022 0x2b761808b00949f 0x2dea36ac5290da9 0x17d44574b018896))) (q (q (w 0x2d660f1851c915f 0x4525bdc969168d 0x101a627c0090016 0x291c18e4c51874a) (w 0x120a523c70b08d2 0x25a41734c5388c2 0xfc2478a7098ab 0x1840f181d2891f)) (q (w 0x12945444c578416 0x316e180851e98b3 0x1ad262ec3130909 0x2c0c046b5868a) (w 0xc4c42d418184ae 0x318601a828298bf 0x132a631c4550be1 0x1944e644cb98b6))))) (q (q (q (q (w 0x125456c84cc98b7 0x216c250886e899b 0xc141e98a6098cb 0x1a40e74a618606) (w 0x73a633c4ef09da 0x24b4567806903be 0x31a603b809880d3 0x2642258cad50961)) (q (w 0x2e8c2904ad5859a 0x1284435452189de 0x5c5b84c6b90ae 0x54420a801316e3) (w 0x19f2636c21f0446 0x87c20a8013002e 0x5c3614c6f8446 0x1272638c00d0026))) (q (q (w 0x161c41b4bc7978e 0xd1426e4c739066 0x31de631855c98eb 0x9fa63cc44b1269) (w 0xd145834c7b82d2 0x112c2114b078262 0x31fe13a82bc98fb 0x30c2640c2d7136d)) (q (w 0x1cb415f4c838452 0x321621f8aa48e5b 0x269a643c5071549 0x148c63149a78456) (w 0x322e1258bac9913 0x17aa646c45b0ac1 0xea42b44c8f8a2a 0x14542cc8b449923)))) (q (q (q (w 0x324e0f182bc968b 0x1402318c6310261 0x6545814c95872a 0x161c1a74c979692) (w 0x4c00b86c311ba 0x31fc10446c3801a 0x52264dc05f1933 0x5260068013002e)) (q (w 0x4c64ec0170285 0x87c5a34c9f82a2 0x328e1ea859c9943 0x2192652c3910e91) (w 0x210a653c8690b0e 0xb9a654c78d0862 0x8fc1774cab83fe 0x32be2c387ec995b))) (q (q (w 0xa8c658c22305cd 0xb0403381169967 0x32c5bb40679592 0x32de61a87de996b) (w 0x1f9a65cc4a10b5d 0x249627c84fb124a 0x32ee0e4852b1541 0xbdc17982fd15e1)) (q (w 0x32fe05a8582997b 0x49c05d80bd173d 0x3e43014cc18252 0x1ac0944cc381f6) (w 0xfcc0b14cc580b2 0x332630489b2998f 0x2c962798b2509e9 0xa02665c0ad0585)))))) (q (q (q (q (q (w 0x33361258b030076 0xec0b7870d0501 0x1b2c1e085e8999f 0x70c4588b8e8783) (w 0xfe45bb4b8f85ae 0x334e20b83bc99a3 0x2f345d38b750b35 0x106620c806696eb)) (q (w 0x1672630c03718c1 0x92415e4cd58496 0x336629584f699af 0x336e456852b1329) (w 0x33765ba81e7174d 0x337e29081e709dd 0x2f0a4eec3a913b9 0x5c438644cb8996))) (q (q (w 0xb9a670c2810506 0x1c5c4c84ce3856a 0x2a542eb47178be6 0xc3461c4a95881a) (w 0x2aea673c4c119cb 0x26540444ce98446 0x33b608889cc99d7 0x33be2e0809d0b89)) (q (w 0x33a2678c2a3097a 0x115c2e34ce98392 0x3343704cf3971a 0x9ba370c29107f2) (w 0x308c0a44cf5847a 0x221434c83849847 0x4c00b875299ef 0x260c0e24753801a)))) (q (q (q (w 0x343624cf98ada 0x2b22362c0170026 0x340a24cfb837a 0x5245d64cfd802e) (w 0x82a67fc29f053a 0x5ae115852702d6 0x34062f385570b81 0x22d4681c0fd0f01)) (q (w 0x11844ee4d05826a 0x340668082e693bb 0x2c32683c27f1895 0x1bf40fb4d09896a) (w 0x19f4230815d0ad6 0x341c132823d1a12 0x5440a181490426 0x1e64114894f0366))) (q (q (w 0x5144cb86c5057a 0x5c009800d069e 0x16440a4870d02a2 0x29cc4938d010b0a) (w 0x17120fbc2e70452 0x154c2a785eb08ae 0x13720fbc2e703ee 0x1b9c0fe848706fa)) (q (w 0xab433a88e5112e 0x1b14230815d0366 0x1494291894f0cfa 0x2c222a7c23d0a4e) (w 0x25ac241856b093e 0x19cc230815d112e 0x3424156867d0cea 0x8f413281ef0366))))) (q (q (q (q (w 0x19cc3e1894e8ce7 0xb142a789970d8a 0xd3c0a282d90d26 0x50c0a4870d1256) (w 0x54400b8013001a 0x1f022a7c1f705ba 0x340a1854f04fe 0x544009870d002e)) (q (w 0x18d22a7c1f705ba 0x3f43c3467392d6 0xab415781b30dfb 0x1e66682863311b2) (w 0x1fd23e1c5910b81 0x20043fd87f70d6a 0x2acc25946b58ffa 0x2ace0878d0294e7))) (q (q (w 0x17042e285df1919 0x7dc2a7822b0982 0x179a2a7c2e103ef 0x11642b04b098b72) (w 0x153c58485eb05ca 0xb94610454f83ee 0x12942df85970bba 0x153c28a81510a26)) (q (w 0x29b2584c1f70546 0x2c242dc84bf05c2 0xa8c2a7851502a2 0xd1450e41f783ee) (w 0x29b629189968a9f 0x82a584c527136d 0xc2610c153034a 0x2e143ef4c8d8a4e)))) (q (q (q (w 0x3243af4d018ebe 0x6cc3f34d0381ae 0x74c1064d078fb2 0x1de2684c009006e) (w 0x32c3fa4d0b81fe 0x32c3ef4d0d8eb2 0x1d92687cd030eae 0x344e0ae8d118192)) (q (w 0x34560fc88b31169 0x19f268bc0130035 0x34660098017001a 0x232a1a7c017069d) (w 0x347603c8d1b82ba 0x1d6439d87fb0192 0x7e446a83809a3f 0x348603c874491ab))) (q (q (w 0x348e03c83f91465 0x3452692c22f14f5 0x57442c4d1580f2 0x1e445a4d278fda) (w 0x34560d98d149a53 0xe12695c5f51441 0x34be1898d2d810e 0x2cf2698c0d704e1)) (q (w 0x70c5ea4d3381fa 0x34d64778b3c97ab 0x2b8269bc29f04fd 0x21c4654d39897a) (w 0x4da69ec2131a77 0x1fc3004d3f810e 0x2e061d48b8080ff 0xe04189834510a5))))))) (q (q (q (q (q (q (w 0x441284d418706 0xb5c0e088b09a87 0x351e125857c9a8b 0x352644884eb03a1) (w 0x1e762fa83910f39 0x3563ef8d0f01a9 0x4d2604c1771811 0x345439f4d4b80f2)) (q (w 0x353610982270f8e 0x9fa6a7cad9060d 0x16342ea4d518e1a 0x17f62fe87069aa7) (w 0x15e26aac6e709b1 0x2e445e34d57816e 0x42e08585fa9ab3 0x34aa6adc0fd0efd))) (q (q (w 0x1e82695c4fb1aaa 0x2e72112c2250442 0x1cf41de4d558b0a 0x54c1394d5d8b06) (w 0xe7c1a2864c9abf 0x20c42c1882f0bea 0x17c429388910a56 0x284c4e1464d821e)) (q (w 0x24344978a949ac3 0x2a54218877e952b 0x343c43d4a958c66 0x358c0878a949ac7) (w 0x35966878270952b 0x20c4113820b02a6 0xac40d28a950bea 0x18cc31a88d90c0e)))) (q (q (q (w 0x17bc08787df1ac6 0xb343bf4d638c9a 0x358e4148d631acf 0x26a44188d55105d) (w 0x17c440485270a56 0x20c26aac1c5121a 0x35566aa85f516b6 0x2aea6b4cd0f1115)) (q (w 0x35b60b68d6b9816 0x35526b7cd0f0265 0x1fd46b18d558896 0xac461082709ac7) (w 0x18cc31a88d90c0e 0x35c66b387f49843 0x7ac3d04d639ac6 0x11542e2855d0982))) (q (q (w 0x20c4113892708a6 0x2a542f985f5106a 0x20a46b3864d0bde 0x19346b88d548c9b) (w 0x19366b182870fea 0xabc33b860b1add 0x35560a98208952b 0x8f454acd5b1529)) (q (w 0x359c3fa88330fbe 0x4e2326c64d0fea 0x35be1588d6391b6 0x28ea6b9c0d30bf5) (w 0xb3454a4d759a1e 0x193411787f50efe 0x26062c289808c9b 0x275a54ac44f0be1))))) (q (q (q (q (w 0x270c2ae4d7793f2 0x29c26bcc5950bbe 0x112c22e4a71806e 0xd8c05f87209af7) (w 0x4a40938101073a 0x163a080c62d125e 0x14543d043638792 0x163e22584208793)) (q (w 0x2f726bec4bf17bd 0x16442f44bdd8b22 0x360606a88329aff 0x1e826c1c2910ebd) (w 0x30326c2c21f0446 0x361e0d0852717c2 0x266c0e943c98792 0x149c5e080611af2))) (q (q (w 0x17941c385409337 0x16bc1f7858508ba 0x20c42fb84a10b6a 0x20b413881531336) (w 0x24d444086070c12 0x2cf441986350c6e 0x1fd407e880901aa 0x1d7c148877f1a1e)) (q (w 0x3614326883705ba 0x32e22a0c7df106a 0x20b441885850bee 0x24d46c388810bd2) (w 0x20dc59e82a50c6a 0x20d46c182e70c9a 0x1dfc07e875f0fbe 0x15063fa8d850a82)))) (q (q (q (w 0x18cc50e80d50201 0x1f7c4158b3d1a1e 0xeca080c75f084e 0x52c0928687017e) (w 0x8ec0b08159173e 0xe741378271105a 0x18b44978607126a 0xb1c16586330c6a)) (q (w 0x1cfc59e8d0f01aa 0x27946c181010ebe 0x10fc3bf83211052 0x201c2a0842711c2) (w 0x1fd4404879f1056 0x20d432688370fbe 0xece07e8ab88203 0x343c1488c211a65))) (q (q (w 0x1f7c162877f0ebe 0x20c42fb8ab88a83 0xb9c2f5873f0792 0x1fd46c28d5b0a82) (w 0x17bc41a864d106e 0x406080844f0202 0x17c412888911aad 0x2684419859117ba)) (q (w 0x4043ef87f51012 0xf263268837058a 0xf2433b860b1a65 0x1d7c3bf80fd0fbe) (w 0x23644d043c98fea 0x34cc48d86331066 0xa8c3af83c908a6 0x1f7c16282dd0f42)))))) (q (q (q (q (q (w 0x20dc080877f01fa 0x36021e4c7f50c9a 0xf241738d7f050e 0x4046c2877f01fa) (w 0xf263fa864d106e 0x1e822a0c2dd0f41 0x100416e85e113ce 0x17c2343c80911c2)) (q (w 0x20cc2c885791122 0x30fc14380d5089e 0x24bc1ce839f0f42 0x32cc3af8d330c66) (w 0x1dfc41489e50d0e 0x20dc3ef87f5087e 0xf2421381010c9a 0x406069813681ab))) (q (q (w 0x24fc509852517bd 0xf2641688091062 0x120c24383270965 0x41e083810a890f) (w 0x1712085c4fb0a85 0x1e439f464d9146 0x1a1c2f9895c8d0f 0x33c6b9495d9ab6)) (q (w 0x279610c873e9337 0x20dc3e3895d1069 0xf224aec7f501aa 0x7e40fe821302ba) (w 0x2de250ec1f90432 0x1e43bf8a1d059a 0x28766ad87df0e7e 0x2de63058d0f0271)))) (q (q (q (w 0x119c2434bdd910a 0xf2430286cf0dbe 0x20ac0fd8213042e 0xf262d085630f3e) (w 0x6c40ad815513a5 0x266c09c4c21834e 0x85c36b8613114e 0x1e7c41588070792)) (q (w 0x17d4610873f03f6 0x20ac403823117ba 0x6c46ad87df0f3e 0x19da09cc1b3034e) (w 0xf266ad82af16f2 0xf2409c8b790cb5 0x257450e8d671ab6 0x3543e387f5106e))) (q (q (w 0x4e606a87c70d0e 0x18cc46c8d67055d 0x8f441b8d5b026a 0x1f1c3ef86871066) (w 0x4e606a87f50272 0xd8e2b583630add 0x1814321870308c6 0x11a420943c98c26)) (q (w 0x15ec4c0849492bb 0x20c24c0c52908d2 0x265c27c849f0a86 0x14a4234892d092a) (w 0x287625e8c22932f 0x1fa5bcc4410bd1 0x2dc128407f8106 0x309c02a8a6a8107))))) (q (q (q (q (w 0x76c0ee88b909b6 0x22e42c28ae897bb 0xd8402a85e70a0a 0x119461384dd09f2) (w 0x184c30286430dde 0x26044178bdd13a6 0x8c411d82a904ce 0x1e7c4158807045e)) (q (w 0x54c41682c50b92 0x1562b1815502b6 0xc1c574c5950bd1 0x43c4148a2f0882) (w 0x2024294846915b2 0x16bc29b85048883 0x179c30185850dde 0x137427c836100b2))) (q (q (w 0x1dfa1b0c5c9184e 0x2f8c1b041038206 0x28445c8bdd0c06 0x1e7c403826f025a) (w 0x20bc6c182c50206 0x20b41628a630882 0x19b448281c50dc6 0x158c46f88810bda)) (q (w 0x7c44cb882e8143 0x15405081a50366 0x24140e286e3105a 0x1bcc46f88810bda) (w 0x1560ad8153111a 0x28628385230ab9 0x14a423485951a9d 0x23646ad82b08207)))) (q (q (q (w 0x4b413843618caa 0x17b446c866d0562 0x29d44e14441838a 0x260229bc5070142) (w 0x54c0ae882d111e 0x19b46b246ef9066 0x1f7c37785ed111f 0x8a411587a09303)) (q (w 0x14de4048537132f 0x8f41178981105d 0x11040fe49818fbe 0x4ba220c1b306c2) (w 0x182c517c73f00f2 0x356c158867714c7 0x6cc2208bdd84d6 0x7f2220c7df1302))) (q (q (w 0x6cc1b089818d0e 0x14dc41781b317ba 0x20cc22085f71062 0x19a21b0c7df047a) (w 0x1bbc4f287df1a1e 0x1f7c29b88310bee 0x223c3ef44419066 0x57402a45378bda)) (q (w 0x8f41b088330a6e 0x343c69a40558fbe 0x157a29bc7df0ebe 0xc1c3d084b70456) (w 0x145428985951386 0x149440485eb0bd2 0x20a46a6855e8cd3 0x238421f839b096e)))))))))) (q (w 0x57441685250cd2 0x1542fb88310a6e 0xaac1548441105e 0x20d44048361058a) (w 0x1f7c11e8833045e 0x1f1c3ef87f51b06 0x15641a813901aa 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,11544100999),(9,11544101003),(11,11544101011),(13,80273610948624),(16,12619077197077225750535),(21,127242025229758921382625287),(24,1425454),(42,1116994974383783987),(46,126033247002113479417102347),(48,1071953480082833547),(51,981896331814985898),(52,73450951463264431780536494),(63,14942159963120948363279),(65,116010960470195),(69,1425551),(70,1491095),(78,138554908754137),(80,1139543212648169648),(85,127242468005662085500534803),(92,133604085973038),(104,918844286824349742),(106,102266796630102),(109,8781713157805590659276),(110,129207314825421),(113,708183912710852071506625830926),(128,157233853874183),(129,626471715551029907878466568358),(131,14351864159359312551942),(133,111225898334040836727963696),(156,138550948839510),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,15235121320),(165,14905419600110310195234),(166,873791246241448070),(168,13087637672),(177,15052993570294320398402),(178,10847144907794660253702),(179,10847144912192706764806),(181,1085463728873611399),(185,1121530463808970968),(190,71939609680754869359984774),(191,1035927981531660455),(192,73148498426726920123383975),(193,1035927981128999046),(194,1035927981531652230),(198,7302553858654636807934968194465862),(220,163425616307353245215308726278),(221,10994736881380184383498),(226,3408000),(229,1062978716488294539),(231,837765199746654346),(232,1053937981860438154),(233,1053944578930204810),(251,16980582641),(274,132503030849622),(289,11289668611578937106450),(290,70374582861849),(291,11289920815357093109778),(295,1099011912359174291),(296,102266796662930),(297,133053390700723),(298,133053122240658),(299,133053390676114),(356,11585118260682304167978),(375,29922832695026112912244742),(380,14794739153262386675778),(390,9298280542513307263160),(391,140212952286151590811827214222322659819554),(396,12027736550504451858438),(397,15436677319),(398,13423403142),(399,15436669062),(408,1094503917571219657),(410,108211921663782136115421254),(411,9187577560622870315190),(422,12175328519691929477130),(423,133052451061874),(425,1121523865061335251),(426,131953878499355),(427,119860459298954),(428,128656552321162),(429,128657491845258),(433,921139219441970303187357696050),(434,12322906983029065572432),(435,13429788193594314203180),(447,4722848424660730306640),(462,12765561280206010277917),(472,12470404365078758055954),(473,70372703838225),(474,12470512453668838203410),(478,119860996235410),(479,133055135768722),(480,76473708765672976156090523),(481,1139544858761240749),(484,4125806661722910743014263376384913609589063714),(487,124523639479311455545344020),(491,1085496717980573866),(494,4746633559130934264095341299482778),(515,14942313105852063088706),(516,1878034033922162714),(521,9335174031210683580598),(522,11879702663),(524,8154375214670621786267),(525,873796745880264850),(561,194620672491619),(562,194621209362531),(563,194621209395299),(565,188571210792974),(566,16242229475),(567,16242262243),(579,891425031574052344718489354278),(583,128106460790951),(587,8781695141208057757735),(593,76171477315286115515269330),(594,136903761952962),(596,13208413748962376736809),(597,2535600816102142132265419658395682),(598,14942272563556993163270),(599,13282160193960348811304),(600,2434149150677748454006948261855266),(601,13282196226605859799080),(613,41875712501565594377366083961204605096),(614,74962256325246109491724454),(626,1288079527045947421),(640,2535581007851665260734022372622370),(641,74055672631994578025996458),(642,13429788193594314162220),(656,76171182144862937689718954),(666,136905574047928),(672,139100905865302),(679,481935743770910742),(696,119860996235443),(711,120960977617050),(716,1117027414004564156),(745,114852565094406983399596124),(748,14020088508102268911676),(758,3539072),(764,1837539574789636208),(765,14351864145614343323654),(766,1697916440328028202),(767,128451098641342737766514699),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,3449143),(772,3481969),(773,3514655),(774,15975443367817631907869),(775,15532703475857474396182),(776,126033542186047456325828627),(777,14315123789751604543522),(778,14499591230488700059682),(780,3481873),(781,3514641),(782,3547409),(783,14647165183078376472610),(784,14794739135668052885538),(788,3449113),(789,3547417),(790,3416349),(791,626472622171621152804904214728),(792,202861640335374),(796,11811659833),(797,75264524673637914204766402),(798,14499591248083033849922),(799,1801510777770672240),(800,1819525176280154224),(801,3187043),(802,3187015),(803,1949915),(804,3186983),(806,9187564045425740103864),(809,3383599),(812,211692274780913678),(814,316946806048744545341571121166),(815,282280554095039643588122443794),(818,3383607),(822,3547447),(824,576493741612089370),(825,3039519),(828,43985431379982),(830,1035908187906162790),(831,14647165200672710262850),(832,2028448957264014187361744988487686),(833,3285347),(834,3318091),(835,5771747343),(836,1504258905759424519),(837,136901479940246),(838,3318109),(839,3187019),(841,102266125484090),(843,2744448),(844,3514703),(847,3187027),(849,1080944184179867760),(851,80273610948636),(852,1139547611231781084),(853,1414163272303001629),(854,11585118278274758623261),(856,1071986469457453099),(858,599233709661055669743544385550),(859,1085498367651078320),(862,3514715),(865,9298276038909652959349),(866,128654404550762),(867,576511335945879578),(868,15705358563),(869,136355885244595),(872,134706416476306),(873,157236001693722),(874,74962367014719950362837190),(880,38690090808156164995727385),(881,3416427),(882,35063092006408789468790858),(883,3481963),(888,116009685147786),(890,3088753),(891,3022976),(892,4722776358269995270214),(894,128649974472731),(895,1085497268072218825),(898,284756435538809090376894529542),(901,1094503917638443206),(902,12013895848),(904,1558304301049856026),(905,1558304301049856059),(907,563016481593065532),(908,1540279456911474713),(910,43985162944529),(911,16175161563),(912,282280555275775397087943393298),(913,71939720181062681064751242),(914,2312442310028077872559061452996626),(915,576519582350270546),(916,1099011914909565140),(917,133605831188693),(918,70729097265498520043225259),(919,1035943925054292115),(922,8043627195683593928842),(926,133605831123122),(937,11544100888),(938,846779546028163211),(953,1053958323832209555),(954,1058448728716075162),(968,508956790638223377),(969,1121528814205984976),(971,819735405792378934),(972,70730203498120360675893262),(974,563012083009323025),(976,11544100950),(978,981864992377716826),(980,19193315345),(982,481935743770664974),(984,157236001447953),(986,8966189605742276329642),(988,40686628061198),(990,138550009200764),(992,100067102228534),(993,1139547611231748280),(996,391843957598208014),(997,1139547609755230402),(998,1094503917571219669),(999,999920078253801619),(1080,196819561537603),(1081,196819561537571),(1082,1360113478899417105),(1083,3383583),(1084,138554572283928),(1085,157236270161942),(1086,846779546229465235),(1087,2941215),(1088,3449209),(1089,13872496542763753201752),(1090,3506304),(1091,396364600662237198),(1092,2351232),(1093,8590114830),(1094,3383424),(1096,16040878255),(1097,2028448957264014187371642338213922),(1098,576527280542253112),(1099,3481959),(1100,4722884455657577693222),(1101,69519986937908557633470598),(1102,544999334170386520),(1103,576527280542384184),(1104,130857723322563),(1105,9187564045425740292290),(1106,1292563883072307222),(1107,3547423),(1108,29058351118),(1109,70374851567630),(1110,1058448728514674830),(1111,309519165923712734181814820878),(1112,1094478076094898346),(1113,2482463),(1114,157236270161934),(1115,8855198355534348337206),(1116,11142315338119512449038),(1117,8965991420966902775942),(1118,1071984816164249742),(1119,20334198798),(1120,157233853964302),(1121,139104596893867),(1122,1139543212648366288),(1123,1914056233065955342),(1124,1771099121151069306894),(1125,216198623187353614),(1126,16175161566),(1127,80273610948694),(1128,3481935),(1129,70372435378201),(1130,2951812344557387202574),(1131,139104597409979),(1132,3416379),(1133,2580767),(1134,1134987379708313724),(1135,3440768),(1136,139103053611202),(1137,8781690611216795689003),(1138,3481903),(1139,13087752347),(1140,122060556427459),(1141,199018786103370),(1142,2810167),(1143,1292563883072208918),(1144,3449175),(1145,2810143),(1146,396364600662245398),(1147,3383639),(1148,16107872465),(1149,16175128798),(1150,10588949044705714552854),(1151,70370489188366),(1152,576486593645559822),(1153,576487143736918030),(1154,3547439),(1155,1544761063621574670),(1156,2810191),(1157,136355885498585),(1158,3416445),(1159,1121515066820493479),(1160,11548112178695171801122),(1161,138550344384558),(1162,3800425643781877055505),(1163,14315123807345938333762),(1164,8228094636420488282251),(1165,1139547611231617208),(1166,102816686686381),(1167,139100771729562),(1168,103366643826827),(1169,8781708627814328426662),(1170,500184299868763656465291255862),(1171,132503769120943),(1172,18136064257745605194104854),(1173,1139547611231699122),(1174,1094504467595583658),(1175,3416411),(1176,1562796904956870678),(1177,4464359791306752598030),(1178,15503966383),(1179,188567989174286),(1180,1139547611231748312),(1181,2744607),(1182,157785287868430),(1183,1121524407836917846),(1184,576510785921196057),(1185,43985162911758),(1186,396364600662212622),(1187,463918595743858702),(1188,8929260079443331440723),(1189,130857387450534),(1190,233651590184974),(1191,95669055717422),(1192,8892402627796627202221),(1193,8892402614600339890343),(1194,74962293218737005958398120),(1195,1071957328373555342),(1196,126456320278555),(1197,576509136654090262),(1198,9335174031210683621558),(1199,100954161410866409458188302),(1200,9335124487215729164461),(1201,3383659),(1202,11585037196439035699226),(1203,94905289007684416478355482),(1204,136351858475181),(1205,3449203),(1206,3039547),(1207,1670866251771428886),(1208,103366643761203),(1209,103366642786347),(1210,13909421561056567590972),(1211,1400645325454360590),(1212,73450877460088965743984778),(1213,3122240455364105195389349438561857214248787978),(1214,2028404384168011861222355525255174),(1215,2170465435547780508135207559380998),(1216,1360134369620344870),(1217,3416435),(1218,14020376746725965987948),(1219,18136064235225958058344462),(1220,1135009373028221100),(1221,1135039609732268201),(1222,9150422825756194070571),(1223,284744042720834825738631987214),(1224,14020088512500852293692),(1225,1071985919098314891),(1226,1071985919098216587),(1227,16174686294),(1228,139102985822269),(1229,14351864157160289263626),(1230,8191345281055680061587),(1231,1071960626908471438),(1232,11585073225236054728730),(1233,13355929156954310008879),(1234,14564253847),(1235,132503769112745),(1236,9003105614084372316335),(1237,122060489121946),(1238,8191340772507713495179),(1239,8633918497494601515146),(1240,139104597278907),(1241,13577366650333239574576),(1242,3449191),(1243,1071953480082882728),(1244,8781695141208057569449),(1245,76171292834334579537576138),(1246,999919527894032538),(1247,76171219038350535755956428),(1248,8191340776356541169818),(1249,132505379938498),(1250,67103500542395485540008083),(1251,9298280542513307254996),(1252,121510733349058),(1253,113643749955257344492765209),(1254,71938244396500788295458962),(1255,1914089222441615402),(1256,136355885326525),(1257,16616688732438838669006218255830958086),(1258,247615514018863101733507317766),(1259,1558304301117038621),(1260,8892402629447505019053),(1261,1094477526070509718),(1262,34760565385583354886971479),(1263,102815948423322),(1264,9335169527061367455961),(1265,1080992015553249452),(1267,1121530462131003561),(1268,2028466291749516060052333485178886),(1269,1292583126337929242),(1270,139104597270716),(1271,136905573990569),(1272,100067235512335),(1273,103915862581386),(1274,157236001456153),(1275,1094498968359362743),(1276,2842911),(1277,21139505166),(1278,9335151511563212128460),(1279,563016481593032760),(1280,1139544861982654658),(1281,76473561182725833756418252),(1282,84629271881429188815798289),(1283,123623216985055448724119566),(1284,1292566082363932698),(1285,3210003717241516040217),(1286,8634076146574324023500),(1287,252231819058135054),(1288,1085498367919513776),(1289,1121529914053157077),(1290,1135037413930541228),(1291,1085498367919587497),(1292,13356005721448725102666),(1293,9187564047074940551344),(1294,9187577554025263235241),(1295,157234122432529),(1296,3473536),(1297,1558314197728321565),(1298,2941056),(1299,136904768684209),(1300,119861331779735),(1301,157234122432534),(1302,8590319642),(1303,1288076775582285846),(1304,1099011914909311159),(1305,4243161012903637884942),(1306,8590147606),(1307,43985431347214),(1308,122060556402769),(1309,8590114833),(1310,8929066404873044705419),(1311,8781708649257623699594),(1312,950360688727310483),(1313,396364600662482970),(1314,576529479565672508),(1315,8966189605742343676104),(1316,70374851567638),(1317,19193348113),(1318,828762948696686726),(1319,73450951463264434129682626),(1320,1035925232752582790),(1321,139102986313901),(1322,576517383058546710),(1323,9187577559523492823249),(1324,130307027828941),(1325,3514711),(1326,576509136654090295),(1327,576527279736946744),(1328,1080985970856861907),(1329,1932091522296266774),(1330,576491542320398358),(1331,4722911466257004249113),(1332,70374582853649),(1333,282281160218219458583758716934),(1334,1139543212648317098),(1335,13208413754460270772294),(1336,1049465169229701263),(1337,2434166482744992868098160277864488),(1338,139104530301141),(1339,563012083009781840),(1340,100617260703910),(1341,8486331036855090659496),(1342,12617908281),(1343,9187550532427432263849),(1344,8781695141208057774274),(1345,15772475614),(1346,1414180314733232170),(1347,1396163716999209010),(1348,136905573990583),(1349,1949913),(1350,576510784042360857),(1351,9187577558973266985127),(1352,76171514204273412018733223),(1353,12507189738243388162054),(1354,1949917),(1355,43985431379985),(1356,626472924403076050965243756749),(1357,4722911482202137485337),(1358,62127373238289),(1359,1288079527045734425),(1360,71938244450550581296488618),(1361,136905573990589),(1362,139104060407995),(1363,828762948696940713),(1364,601707171482019217629267410998),(1365,846818090371742449085144326166),(1366,70374582853646),(1367,916150893263714542975009439826),(1368,1666466567536140370),(1369,14630215707),(1370,544983389170769934),(1371,70374851321870),(1372,8590147601),(1373,1040428282691272873),(1374,1558314196654506013),(1375,851283146125410358),(1376,3039579),(1377,9335169527061367455956),(1378,13355960682703672369226),(1379,13466573562360965169186),(1380,103366643761299),(1381,1085498367919333552),(1382,8892402629995650326701),(1383,1094504467595583690),(1384,222108463186019),(1385,71938244450550581296488621),(1386,114852565094406981989916701),(1387,9187564047074940469414),(1388,1071983720075436198),(1389,139100771664026),(1390,76473487400253688167137481),(1391,8929066404872709161106),(1392,136904768684201),(1393,8929224051753676865738),(1394,157236269916174),(1395,101167351947411),(1396,1139544311153205436),(1397,103372160682657724869828678),(1398,8929278090550621724846),(1399,70729097265498520244568235),(1400,623994324130717185556325417147),(1401,129205167038618),(1402,1135039612953878729),(1403,1292601818639646749),(1404,10134487054),(1405,9335169527061703000269),(1406,70730351792736861997449354),(1407,73148646162831639393763532),(1408,9187568540228267884738),(1409,1094477526137757862),(1410,1950150451093954574),(1411,3948013103322144882702),(1412,1085464278964994216),(1413,136901815623856),(1414,71939646596776408078729384),(1415,599232499111764944048062873734),(1416,9187564044324886380738),(1417,8781695141208057913538),(1418,9298280542513307295960),(1419,76171514204273961841959128),(1420,9298280542513911234761),(1421,8892389116998013526210),(1422,9298280542512233480376),(1423,487304290122605574901487301315249060757570),(1424,1139539913106481325),(1425,1089974476467519658),(1426,1090000867967975594),(1427,623997044361407791259610415304),(1428,9335169526511208620205),(1429,576524531696156754),(1430,1121523865061089449),(1431,1121523315305275561),(1432,9335137998015416664258),(1433,873796744135131270),(1434,1058449279075893421),(1435,8966176069101918019757),(1436,1094498968963268755),(1437,139104597278893),(1438,157233853972505),(1439,1067475172176052429),(1440,8191340771957957787802),(1441,1094478076094898330),(1442,9335169527061702738093),(1443,102816686669997),(1444,73450729886136926427529384),(1445,282282369181081190045405478946),(1446,1080992019110232241),(1447,19194404878),(1448,71939757254709658328088714),(1449,13208386729564038815814),(1450,8966135548799832473746),(1451,1139544861915447469),(1452,1080994218401956011),(1453,16175055023),(1454,139100771729578),(1455,157236001693710),(1456,1040432681274695830),(1457,1288079527045980215),(1458,132506990731433),(1459,1094477525197996179),(1460,190767012429838),(1461,14757656497436332810258),(1462,1121530463137759433),(1463,3039575),(1464,589318098059227457669714493574),(1465,109420847483397314911485994),(1466,76473708765688922161774764),(1467,12618090910408166268950),(1468,9335151500016058122428),(1469,1116995524140335277),(1470,2089335797133173826439968242941962),(1471,837731656990597167),(1472,111829918476942290041921591),(1473,1878064824006098994),(1474,252231819058159630),(1475,132503702012077),(1476,4612167953617241980942),(1477,563008783400542222),(1478,134706416558269),(1479,9335169523209788121261),(1480,1071983720074961031),(1481,1139547611231699154),(1482,1139547611231617081),(1483,9187564047074940698790),(1484,1139531665762648237),(1485,170158963913317241869693041469126936248326),(1486,114852675792886373922201660),(1487,16616688715103144019930474951534026758),(1488,9187564047075276095689),(1489,1071985919098724522),(1490,62127104802833),(1491,1139547061408858300),(1492,837731657795977242),(1493,136901614207111),(1494,1135043461848514738),(1495,1099011915714937044),(1496,8590319638),(1497,70372435369998),(1498,1504258906229702670),(1499,70372435550233),(1500,13577380161131920097297),(1501,4722830383871055749134),(1502,8486321977422925709326),(1503,1540279456911474743),(1504,1085464278964977830),(1505,76171219038350535755694252),(1506,102816283992218),(1507,1071983720075149446),(1508,8966189605742276296870),(1509,8966189605742343676070),(1510,9335151511563211866284),(1511,1071958427885191337),(1512,1071983720075149383),(1513,9335142475223409205418),(1514,9335124487216131694765),(1515,1139539913509036205),(1516,8781492448434943377550),(1517,15772401839),(1519,8892402627796895547568),(1520,1139543212648366256),(1522,1504261105521393678),(1523,8634076146023963771018),(1524,8670987648018593210506),(1525,1058473471284658342),(1526,8929070911221920907410),(1527,8929278042715825545322),(1528,1135040155125456912),(1529,16175194339),(1530,1139547611231781052),(1531,8486321992267675230262),(1532,247615514129579596624601300998),(1533,623994626140594960057253593254),(1534,8781483441785578791054),(1535,8781708649256550097071),(1536,138553297944777),(1537,1071953480082710663),(1538,552179897212756986745675104394),(1539,1085496717980590253),(1540,8744797145060078903469),(1541,589330187723269991831885406374),(1542,8781704123665549222057),(1543,111225898316026438285582384),(1544,134705611301043),(1545,139100771778736),(1546,1139540461520175292),(1547,1121528814205984944),(1548,111612913737874),(1549,74962293209714411527602344),(1550,1139547607473193129),(1551,8892330563606056435906),(1552,2028404386284037923464322595741730),(1553,1121530463204958380),(1554,1558304301117038618),(1555,13355929156955920621615),(1556,71939609680742224103784590),(1557,981901281160921287),(1558,6863017556168821358738),(1559,16617053857904990317674203731435069449),(1560,1121499123834814637),(1561,1116994968142667834),(1562,1116992769119412278),(1563,9150242661980829327447),(1564,136904768684215),(1565,15680308985534808981521),(1566,1135035757280059467),(1567,139100570378413),(1568,1089973376754573478),(1569,76171514199768713148104873),(1570,91277773661069779199713294),(1571,71939720365710816146981031),(1572,58639839069350577686372486),(1573,132503366410294),(1574,100059517992987),(1575,12483518599),(1576,1002761658176755697778466242579),(1577,13208386729564038815782),(1578,1116996073896149165),(1579,71939831077705953421156518),(1580,1121530461325639863),(1581,71938244396500787288752267),(1582,1612345848116207654),(1583,1135033558256771143),(1584,101167351849095),(1585,1949905),(1586,9298276032309361516649),(1587,71939794188743396533059756),(1588,10035389090457605701639),(1589,9150675058121249792105),(1590,130853763408014),(1591,126455716896870),(1592,136350985945208),(1593,1135040155125456982),(1594,1630361895557619754),(1595,132507124990128),(1596,15503941807),(1597,828762948696924329),(1598,120960977551514),(1599,6936818046562217574567),(1600,8781501462231469383848),(1601,1121528810917257389),(1602,139104060399803),(1603,1139543212648267963),(1604,16175161553),(1605,9298276039463032807607),(1606,16175194158),(1607,1139543211641372845),(1608,13651113095330339184727),(1609,1067456478330634413),(1610,20771479616320842147974504603294384145),(1611,73450729886136926427553966),(1612,465521978879489530049099808910),(1613,3813556050980778230162225634697355),(1614,7158111412105398796422),(1615,94569275646086),(1616,102816686661805),(1617,138554908754131),(1618,133048558297169),(1619,9298249016208954138736),(1620,1117012562744901725),(1621,846777896760860839),(1622,2332722233172369314840953806209030),(1623,9150404784419448447030),(1624,103366442475689),(1625,136901815558313),(1626,12618090910408166268953),(1627,136351656386614),(1628,113643749955257346237980728),(1629,8670843516337842946223),(1630,9298240007917838819515),(1631,1094498966211616915),(1632,3166841946425577600608726120151796729356886022),(1633,15089733908563463725062),(1634,85837127731351193309552651),(1635,1010189298486272970121208676377),(1636,15680295474736128458800),(1637,842270998262898835),(1638,1094477526137757831),(1639,828762948294205575),(1640,103367622207080622914215958),(1641,995412080042664082),(1642,9298262511619103187123),(1643,846779546565165203),(1644,1058470170803429546),(1645,8670987630975357599883),(1646,76473708765688922161774769),(1647,76171182144862937689759914),(1648,1040432681274671254),(1649,842274297401966763),(1650,9298280542513306992823),(1651,76171514204273958687531177),(1652,1058472918575866025),(1653,1071985919098216582),(1654,589325654546643882297691291803),(1655,1135044011537268920),(1656,1135044011537260713),(1657,9187568547375361794232),(1658,11437499272096421175318),(1659,70373710807054),(1660,576524531696025650),(1661,846779546028318867),(1662,873792897186857098),(1663,9298253489576172994732),(1664,819702414939930638),(1665,450583),(1666,157244792987662),(1667,8633913996085943459883),(1668,589330187723269991831885373575),(1669,102260688764955),(1670,12482723863),(1671,1490967),(1672,126450682748951),(1673,1035858154019414039),(1674,3948013091778749390865),(1675,774711504683450384),(1676,126455381295206),(1677,3800277003555106373646),(1678,3800277003555106373649),(1679,8486339975326613241903),(1680,128649974374415),(1681,36574249204354883732578321),(1682,8486331036854822174771),(1683,9150620988537844391975),(1684,1288079525166833681),(1685,563012083009732650),(1686,183623408468015),(1687,1504258906229653551),(1688,1396163716999208998),(1689,1288061932712206361),(1691,136901480038566),(1692,136904701575337),(1693,26391433494550),(1694,97309933486102),(1695,19193520150),(1696,100953940049925980071526414),(1697,102266796662923),(1698,1094477526070567051),(1699,1099011913835569335),(1700,1076485117055426698),(1701,157233317101585),(1704,828762948294213798),(1705,114852675792889122365341749),(1706,792729753094307879),(1708,1071983720075149455),(1709,5771845659),(1710,1094498968896159890),(1711,1396207697397170198),(1712,9187573055923462742210),(1713,173174826385422),(1716,12214861838),(1717,4827792911429812183138106617438374),(1718,589330189383521995011975905449),(1719,2213875024314650247182),(1720,102262970695741),(1722,12214861841),(1723,1292591923102179357),(1725,120960977666256),(1726,75264524673627467166531760),(1727,1139547611231649980),(1729,66526225309751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c39f80791265 0x1f1c41a87df1ab6 0xaae2fb88308553 0x3543fa80550551) (w 0xaa66878a6480ab 0x1ca42528b6d0d91 0x143c28c88e1088a 0x1e845fa8d7f13da)) (q (w 0x164440482a30a82 0x15e41dd825086c3 0x12f4364892b0e52 0x28046bf850d0a82) (w 0x129420083ff088e 0x16441b0891b0f86 0xd8602a81391012 0x343c67a8a630cd5))) (q (q (w 0x28ba220cd5b0fbe 0x268433b860b1a1e 0xf2225bcd5b0fbe 0x6cc0d3827302ba) (w 0x18d44c789830c0e 0x1e410c812f0c66 0x343c146873f047a 0x110425b82610ebe)) (q (w 0x16842e4879f1056 0x356c3ef81f71062 0x2fac2378498825f 0xd8409788328883) (w 0x3543e387f500aa 0x22cc0fc40558272 0x4be2348bc681ab 0x15742af85171621)))) (q (q (q (w 0xd860d982ac8273 0x9fc0308c031665 0x34aa25bc17716c2 0x184602453788c2) (w 0x19a6230856e80c3 0x246c3e183391699 0x40e28681028ddf 0x1fd2447cac70a09)) (q (w 0x78449648b39ab6 0x71437184dc931f 0x28be36f848693cb 0x26245ac0871169) (w 0x130c1834a638092 0x2c461268b38958f 0x31024d1c3451345 0x54c6204b3982d2))) (q (q (w 0x13845714b4d83f6 0x2db64f685eb0b2e 0xa7c25a822714f5 0x1e2c2c3878e97bb) (w 0x300e03d8b5e97c7 0x2d7a602c3090935 0x78c1604d2b810e 0x232a6a6c1eb1a6b)) (q (w 0x13043f44d4f80f2 0xbb41f64d578f82 0x83c0184d5b85d2 0x35c45286d29acb) (w 0x35ce1d486c69acf 0xc26bcc4691745 0x15dc19b4d8197b2 0x79460b4d858aea))))) (q (q (q (q (w 0x1e44454d8783d6 0x320c260870c9b13 0x2d1c0ef89de9b17 0x36361d48abc968f) (w 0x2b941d48b830c65 0x363e25e849a9707 0x170a6c8c0870061 0x21c3e44d93971a)) (q (w 0x365e3e487569b2b 0x34fa1ebc1c307ad 0x4c67e4d998196 0x330c0b14cfd82a2) (w 0x24ac4f781489b37 0x4c08b4d9d8b22 0x1e43a34d9f802e 0x368e03c874a9b43))) (q (q (w 0x3696433850710c1 0xaf2649c2db1925 0x33f4277472d8e5a 0x34d26d3c5ef0292) (w 0xfbc4f74d3585b6 0x323e16d8c8e9b53 0x36ae11780f71acd 0x34009814304fd)) (q (w 0x92c69a8ba69b5b 0x34d616d82bf0e1a 0x34d26d7c0c31761 0x21c1c14d35829e) (w 0x1e2407f883e9b63 0x36d64538b4e9b67 0xb0a6dbc8bf03f1 0xa0a6cfccfd1b3e)))) (q (q (q (w 0x36bc1414b05960a 0x229c5724daf8332 0x36ee07e8a349b73 0x25b64d0896d1701) (w 0x222c2f680c31609 0x19c61178670960b 0x3102582c0871609 0x11cc2d64dbd82e2)) (q (w 0x1c346ce4dbf88ee 0x37061c383809b3b 0x1f826e1c4b50b89 0x1a026e2c82901ae) (w 0xbc42494dc78212 0x1c3453d4dc985ee 0x2400581169b97 0x367e3868d9e9b9b))) (q (q (w 0x345e00680171a2d 0x36b26e7c5970b85 0x26344304dad8e1a 0xba417587b8931b) (w 0x25de4bb82729ba3 0xe5e33f869d072d 0x125234eccd50b85 0x374e2f781a1032e)) (q (w 0x35626eac153178d 0x17bc51f4d598bde 0x103c382840c947f 0x31760ae8c5c9baf) (w 0x19f600a80190cf9 0x4c00680170d4d 0x376e18987849bb3 0x1a8a6eec3130ff5)))))) (q (q (q (q (q (w 0x377e009800d002e 0x378611e83a90add 0x20e43d1880b1125 0x212c40c88929bc7) (w 0x7ac5e148938f5e 0x7846334de58ab6 0x15ea6f3c5ef09de 0xc1a6f4c5790106)) (q (w 0x17bc5ea4deb9746 0xa6e488829a9bdb 0x244615e822f04e5 0x1a025e8c15317a1) (w 0x15cc2e04def8746 0x2a160d98a849be3 0x37ce086834b0821 0x314a6fac1df19f9))) (q (q (w 0x8ac3864df782ba 0x2d126fcc2d916ea 0x3f409a4dfb85ba 0x37fe6dc86be9bfb) (w 0x2182700c08715c9 0x380e431885d03ee 0x35723c8c3450f21 0x1d12702c70d002e)) (q (w 0x3412694c7fd1a52 0xb740a44e07810e 0x382e16e8c709c13 0x259a706c70d1ab9) (w 0x6cc42e4e0f81fa 0x5c6d64e118ffe 0x6cc4c34dad82a2 0x2dfe5bf87fe930f)))) (q (q (q (w 0x384e0a48cfd147d 0x385639d80fd0e65 0x20f270bc3550432 0x1e455b4d299a52) (w 0x38663bf88290e7e 0x45a4b2c2c512c9 0x2d72490c2bf1242 0x8a41734e1b845e)) (q (w 0x387e6c4873e9c3b 0x383600b81491c19 0x5c009800d0f49 0x388618988548f4b) (w 0x38a582c2131609 0x2d72071c8a70c3a 0x2b3a30ec70d19fa 0x1dba567c7b503c6))) (q (q (w 0x32c5154e239b32 0x389e03c81369c4b 0x1e43984e298196 0x1cfa715c13513ea) (w 0x2c0c6724e2d9a96 0x38be14e8195033a 0x1e3a711ce23106d 0x27fc1a74e319c02)) (q (w 0x20d463985d69c67 0x27e461245d7906e 0x5ec06c4e35826a 0x38de53d827f0502) (w 0x237c51a88f11555 0x38e6386892a9557 0x92c48e80171c6d 0x13ac4bc4e37853e))))) (q (q (q (q (w 0x1cbc0568b6713ee 0xa040b880d90022 0x92c5818ccd0be2 0x38ee03c8a3292f3) (w 0x319a71ec8450e9a 0x2cda71fc5230a0e 0x12246f84b3785ae 0x390624886c89be3)) (q (w 0xa044ed829f1916 0x38cc6384c8b8496 0xa7c6724e338f7a 0x240e04389029c87) (w 0x1e12722c08703f5 0x218a5f1cbe31106 0x372a723c8050366 0x33926e5c29f1906))) (q (q (w 0x392614f85f1091a 0x132418183391639 0x339a58ec29f19ca 0xb7470e4ce7853a) (w 0x392e20b8dcc9c3b 0x4c0a8800d1939 0x39361e18bcc993b 0x164448d8a290af1)) (q (w 0x2d5e16e8b569453 0x297a727c591151d 0x6541734e518942 0x2832729c27f14f6) (w 0x17ac2cd851907aa 0x16645ab4e558bd2 0x5122ccc2dd0a1e 0xbd4397829d199a)))) (q (q (q (w 0x2cdc27589f719fa 0x92c15f80650a5e 0x512275c2d91162 0x1c32725caa51c96) (w 0x304c1408283032a 0x39661438c129caf 0x8ac72dc4b91785 0x43c1574e5d829e)) (q (w 0x39866738dca9cbf 0xafc0f180b51c95 0x92c6a288b113ee 0x79c1164d4585b2) (w 0x398e4598e2c9c97 0x39963bc80ff0fed 0x2c92733c4b51871 0x1bdc5dc4e6989f2))) (q (q (w 0xb7c58546f78432 0x3102735c14f033a 0x2fba0c0ca7b0302 0x161c5ce4bef89f6) (w 0x215442d885710a6 0x28ac43d87809cdb 0x1e044d187869cdf 0x39ce03e87489ce3)) (q (w 0x2b3a3dac5290f69 0x7dc6fd4acf8a52 0x291e2948a469bf7 0x12da43ec0af10f9) (w 0x13045ee44b78a5a 0x303e2fb8c0e97bb 0x339a030c5ef00c1 0x11145014e7583ee))))))) (q (q (q (q (q (q (w 0x12c623984b09407 0x311a530c3d114c1 0xc0c6be4c479122 0x308609f8c209afb) (w 0x274a447c475111d 0x106416049d3827e 0x2c6e17e8b1a8833 0x35f2501c5951405)) (q (w 0x1c3415e42fb85f6 0x33c47248d509afb 0xf4c1828afc9aa3 0x272a57ecbe7077e) (w 0x1da44338831194e 0x329e0f18cfc9397 0x74226fc4df0d91 0x12ac2ea4e7783be))) (q (q (w 0x220448684330b5a 0x237c0e287170526 0x12ae2c382cd13fe 0x16342c582951929) (w 0x16b42da85430a92 0x16d614e8c128b17 0x30c331807f026d 0x8bc12c82810486)) (q (w 0x994595856b075a 0x237c4b585ed114e 0xb3c121407f850e 0x1e4556876e8487) (w 0x1d1a64acbf10b0e 0x2ab273cc7691c52 0x1ccc3a78e7b80f2 0x174c08e85d49cfb)))) (q (q (q (w 0x39ec3b3411d89f6 0x47471145d38e8a 0x39e47158e7d0ba6 0x17b438a88a7192a) (w 0x39ec3b2411d911a 0x22745418e7f8e86 0x17b464a88a71cf2 0x3a0e04388869d03)) (q (w 0x1daa08ece810239 0x474740c7491cf6 0xa545cf8094823b 0x38406380c50526) (w 0x223470f89ff0c2e 0x1cfc41880790432 0x20ac403877f1066 0x4743af88370f3e))) (q (q (w 0x1db473d8834823b 0x47608e8e7b8e96 0x3f411782c31865 0x38ac2b681a501ee) (w 0x229c4b583e103f2 0x17b446f888b11ca 0x161c03c82191442 0x1dac3b787690e62)) (q (w 0x38b2742c3f90e9e 0x229c06383931b36 0x8642f68e1f01c6 0x20c41fd83fd00f2) (w 0x20ac403877f0e7e 0x474742875f0f3e 0x4fc03f40e39cf6 0x25ac595856b05da))))) (q (q (q (q (w 0x23ec73f407f91be 0x1fc46685d308c2 0x225473e8e2b01fa 0x38c2f68c95114e) (w 0xb1438b407f9d02 0x58c6198435057e 0x281c11780f701fa 0x182c4b5856d1c56)) (q (w 0x222c44288df07c2 0x1d8c3ad83f507e2 0x1cc403c85870ea2 0x1d3c3b5876f07f2) (w 0x25f203fc07f07f2 0x254716821501f6 0x38430d860b173e 0xa4c14a80c7018a))) (q (q (w 0x1e7c4ff888b110a 0x1cfc03c88071056 0x15b412185d681c7 0x58c33183b1086a) (w 0x3f466186010d4a 0xff47168ae501f6 0x182c38a896b07f6 0x237c07180c7018a)) (q (w 0x1e44458885111a 0x31cc3bf88330e7e 0x20dc3cf882b100e 0x39ec132807f0ebe) (w 0x92c4e882be80ff 0x1d0439d8d471556 0x4dc1f48079073e 0x38e4428a5b0c16)))) (q (q (q (w 0x92c15f82e10501 0x90e0618d0d023b 0x1e43a583f90e61 0x3f4121813701c6) (w 0x182c71580f701fe 0x38e03f88851cfa 0x2cdc67f89791691 0x90e2f885290496)) (q (w 0x322a1f0c3f90edd 0x30c73185f10486 0x7bc442888b0c16 0x1fc071873f00f2) (w 0x78c6fc85b480ff 0x2e9c56d82bf194e 0x3dc51640e385b2 0x1cea121c07f01c6))) (q (q (w 0xfc607e8d0d1b12 0x182c7318e2b1cfa 0x90e12183f5910a 0x84c0fc8c0f1b45) (w 0x694653829d1826 0x39e471580f715b6 0x39fc30589050de6 0x13e444285ed111a)) (q (w 0x166c47c845c886b 0x166e21f89ed1216 0x386416c8435174d 0xb6454188cd0b36) (w 0x38aa121c07f0486 0x221473e860b07e2 0x90e12183f487e3 0x2b46a28e410509)))))) (q (q (q (q (q (w 0x2a9421f81170032 0xafc03281d103c6 0xfd416c824b1162 0x30ea21ac5f103de) (w 0x20b431b84a10432 0x20d439f8e631062 0x233454184eb07e2 0x7bc12185f1086a)) (q (w 0x109c51c407f80fe 0x33946d78b1c8487 0x1fc14f81ef1cc2 0x30c46a8443587e2) (w 0x127c085829f0426 0x23ec14f8ce51cf2 0x182430585d31c46 0x1fc5418a21110a))) (q (q (w 0x2a42085c3f1086a 0xa047218d8b1c92 0x182c0618e630506 0x1cfc03c88851116) (w 0x42e03f829f0216 0xa7c0858b051825 0x38da085c3f500fe 0x42c1fa829f12f2)) (q (w 0x15e203fc1ef00fe 0x8643a2410b85ea 0x2c921f8c1b31c22 0x30cc3fa43f586ae) (w 0x297c4ff8c64886b 0x16d603c8ae489d7 0x174e3a688450f1e 0x1d2442085b50f15)))) (q (q (q (w 0x1d4c1fc87a08c37 0xb5c63846639c66 0x25e616b834e8d4b 0x198e143866318e1) (w 0x4c00b81431a6d 0x25f60a8870d001a 0x390a4e8c1e51c5e 0xc4c41d4a07833a)) (q (w 0x2c161f58b771557 0x2c76442860b1a09 0x2ed259bc4fb181d 0x21646d18b498722) (w 0xe444574c3b8e96 0x31966ad8806915f 0x2f1a64ac1eb0a41 0x3400980170286))) (q (q (w 0x1d9a672c14902a2 0xc267fc82f07f2 0x318406c4d458446 0xa0c15a80af0412) (w 0xb7c018816904fe 0x1fc6a282e7029e 0x1bd44414d47853a 0x25d444146f5981e)) (q (w 0x24de07f893692eb 0x248e0b4852b1245 0x1bd627d85870de9 0x35460bb852d0999) (w 0x2a826adc1c91af9 0x32f629581c9197a 0x4c41f5837d09b5 0x1bcc45388f712c6))))) (q (q (q (q (w 0x1d324b1cc0f0df6 0x258e4b184fb122a 0x1ec1c886310a8d 0x258c42d874309f6) (w 0x11842fe46318186 0x20cc416888309f6 0x17f63188c73106e 0x1d1a003c00716d5)) (q (w 0x17f442a8831122a 0x245442945fd8186 0x30c2fe882f0e8a 0x20c41fc87688bfb) (w 0x3dc2fe827c8c63 0xaf415f81a503fe 0x31ba13ec2130e1a 0x18c41098913166e))) (q (q (w 0x87c172827d19fe 0x9f644686f300fe 0x13ae52f84eb18d5 0x17f641683f90ec9) (w 0xfe43b585870edd 0x17f425085af18e6 0xa1c489c9cb09d6 0x2234383827d05ce)) (q (w 0x9f603f80311a8e 0x1bac453807b0261 0xafc0d280f709b2 0x13ec650870d057a) (w 0x258e41a876d0196 0x222c0de80731931 0x32c4b182e50cc6 0x21643b6874b08c2)))) (q (q (q (w 0x20d4437886710c2 0x1fc018827d10d6 0xfe437a427d9a8e 0x201440087ff0ff6) (w 0x198e3fe87590fea 0x13ec6398e250edd 0x39b237acc0f113a 0x218a4b1c85b059a)) (q (w 0x303c44e86f517de 0x20da37acbe312c6 0x17f460784fb07c2 0x27d21f0c6f519fe) (w 0x1bd6418876906aa 0x1c1c38a860b07c2 0x198c44688850de6 0x2234383891287c3))) (q (q (w 0xf8410982e7050e 0x1e340658dba8cc7 0x20d43b688031227 0x9f613e866312c7) (w 0x1c1c47b831307d5 0xfe42c386639106 0x20043ff87fb1a1a 0x200c3ac87f5100a)) (q (w 0x2fc43798bb891ef 0x272e250889d111a 0x297e4ac8ab90e85 0x32c48a49cb9396) (w 0x20c43a3876906aa 0x1dba4e5c9cb10aa 0x2b563a7876b15aa 0x20dc3bf82cd0bad)))))))) (q (q (q (q (q (q (q (w 0x11742138ad507f2 0x1bcc38a8549070e 0x18c41f784a1111a 0x152647b89cb0bfa) (w 0x175e03f8bdb0061 0x18c641a89130ed9 0xc213ec5d704f9 0x9f4541846f1aa2)) (q (w 0x201213ecd4700fe 0x14822ebc76f1c4a 0x244e29582d70392 0x1c6c44088831a31) (w 0x1d4c27d83f90baa 0x1e8436187bd1bbe 0x1b0e16282d70d8a 0x13ec619858712e9))) (q (q (w 0x201440087ff0ff6 0xa5a38dc7fd0fea 0x86c30a866f1c4a 0x63c6398bf104c6) (w 0x13ac44e8dbf17c6 0x2214305888d0e0e 0x237c4da84a110e6 0x11841f18a6e8437)) (q (w 0xfe43a7876b1456 0x31cc5ce883684c7 0x1c5410d8cff04c6 0x182c46f89b5111a) (w 0x38943c44297910a 0x39b414b88310ed2 0x223444287150c16 0xb1436183e10e36)))) (q (q (q (w 0x1a946dd8802852f 0x20d43c6876d0196 0x244c4a74297852e 0x12ac3b243e185ae) (w 0x1e9c408885b10ae 0x22343838be30436 0x1cc41d9874e8437 0xff428043e387f2)) (q (w 0x16bc10e829307f6 0x20dc39f875f0baa 0xf8c439887118e6 0x26d410d85fd0942) (w 0x223446f87070e2a 0xd54122421b91ee 0x86c10ec8310ed2 0xf8447b86310a92))) (q (q (w 0x86e162846d052e 0x5dc296894b096d 0xb8c10d8031052f 0x9946a3827d05c2) (w 0x132c4aa421b80fe 0xf865ad803084fb 0x30cc1fc82cd0e9d 0x1fc1f043fd9ae2)) (q (w 0x221a10dc21b07c3 0x1d343b78c5f00f6 0x132e1fc84ab906e 0x2eb2275c52b09dd) (w 0x17c412580311122 0x29dc12185d88a03 0x1e12121c3ef07fa 0x20b43fd87651c4a))))) (q (q (q (q (w 0x200c712878c87fb 0x101a2a4c8350eda 0x23c53b4395872a 0x162c04781368c63) (w 0x1ff439d8d0d14ee 0x18c42c546c38eb2 0x389444587330f0e 0x223438386f30196)) (q (w 0x4d2318c8850c16 0x22cc53b858b011e 0x1bcc318882f0e7e 0x2214305888d0e0e) (w 0x4d40478c0e8b17 0x1d9c07e84fb14ee 0x1b0c2c587310e9e 0x182c44687070de6))) (q (q (w 0x12844398871110a 0x1e3a047c8df136a 0x33fa2c5c8370bae 0x1524250808f0486) (w 0x182c1fe86f50b16 0x2f6c44688850e2a 0x86c03f85010062 0xf8403f8031126a)) (q (w 0x86e10c879c811f 0x90e42a82190e85 0xe52280c0ff160d 0x1ec3a643938726) (w 0x162e5258746872b 0x36f22ebc219115d 0xb343554631853a 0x1b0e03c8db68d57)))) (q (q (q (w 0x217a2ebc0790bad 0x1c6e3c588011c1e 0x1cea438c29d1315 0x16d63fb87790b6a) (w 0x21ce442860b1c0e 0x197c325800302cd 0x309a0b3c13f0c2a 0x6240b3847108ea)) (q (w 0xac40fe81db04b6 0x59e0d988b9150a 0x18dc46c86e311ca 0x2ce20c4c10f0c66) (w 0x1fc0184475853a 0x23c16c8cdc80ff 0x45c21f8e548c97 0x329c67d8c9900be))) (q (q (w 0xa745d3861d01c6 0x23c16c864b1826 0x88c49140e380fe 0x38c16c85991ab6) (w 0x26da071c08f00fe 0x269c11385271652 0x6f453c861c8c97 0x17c412588b1040a)) (q (w 0xb6403f864b01c6 0x2a9c53d40e3811e 0x524386857a8c97 0x302c105465f96ae) (w 0x16141718e4c915f 0x1a4c712875291ef 0x220a2a0c5411bb2 0xb9c46f888111ee)))))) (q (q (q (q (q (w 0x1bd461f8b390a82 0x220e442860b07fa 0x33fc1318bb90e7d 0xb9c1098883086a) (w 0x15241fe84a10a82 0x23c61f8b390dea 0x26d4442860b00fe 0x38c510860911be)) (q (w 0x152472883fc811f 0x22cc55c45418dea 0x98c47bc73f1107 0xff42a0843519fe) (w 0x23c14386f50a92 0x221446f860b136a 0x23e03f8bdb01c6 0x26da131c93719a1))) (q (q (w 0x16145754541853a 0x258c1fe889d0626 0x23dc442860b14b6 0x23c5ed86c9043a) (w 0x258a047c0e300fe 0x23c47b843507c6 0x1ec3a5408f81c6 0x23e1f0808e81c7)) (q (w 0x62604381891169 0x1fa10ec43f0839 0x330a03fc08f126a 0x2b462443e1818e) (w 0xaf21f1c0d90032 0x33f22a4c27f03fe 0x9d4105889d837a 0x1526386854891ef)))) (q (q (q (w 0x92420d49138446 0x5dc13f84b71247 0x92c44d89da926f 0xafc12481449137) (w 0xea4334494b8582 0xfac18988568cd3 0x18bc183494f96ee 0x93439785828c5f)) (q (w 0x29b40f08b4492c7 0x1d544a549759c7e 0x252e05b8a408eab 0x32fa397c72f161d) (w 0x118463a49cb8166 0x29de1d68dee9483 0xcea553c35d12f5 0x14345004ad588ae))) (q (q (w 0xfbc51c4a018602 0x2bae025833a9473 0x2c1e182836f15c5 0x2cde1a881130845) (w 0x33f2463c219118d 0x19c27b4b398452 0xc141db8a0c96d7 0x3cc05e8c2e973b)) (q (w 0x259c3ec4be381e2 0x2c4a5f7c7e70eee 0x2a8c6bf4bf1896a 0xf6c2bf4c0b8b22) (w 0x206c18343db87a6 0xbd400c8b54985f 0x141c06d4c4985ee 0x17dc2f9886898d7))))) (q (q (q (q (w 0x218c612884498df 0x32fe62b855c9933 0x219a66ec7910e99 0x10326a3c5f30bea) (w 0x21ec6adc9f9021e 0x362603d88c09ae3 0x21c4b388db1a09 0x57448049679566)) (q (w 0x22d66ad88b49203 0x1dda6adc22f1709 0x31bc4374d8b8192 0x366e1a28a1898df) (w 0x2b2a6d1c8ef0265 0x18ba565c5070a46 0x236c159462f8a46 0x21842fb885c9b5f))) (q (q (w 0x210c2fb883e9b77 0x36fe06486589b7b 0x21526f7c2290ac1 0x381e42c8df98bee) (w 0x16962d385a512f5 0x169e2fb83910e95 0x1b22707c5151bdd 0x3246b74e19943a)) (q (w 0x362e6c5874e9c3f 0x1e3c4318d771c61 0x37fe6ff8abc9aef 0x2cf2637cd4718dd) (w 0x1db43c687ed01fe 0x1de457b85b49c47 0x1e1a2dac7f7100a 0x38ae2058345157a)))) (q (q (q (w 0x2e1a717cd8b026d 0x1e4439d4e31850e 0x38ce3fe87790ffe 0x2e2642e8db31711) (w 0x33744344e3780f6 0x1ce266ec78f10c6 0x1c32720c74302ba 0x53c72d4e49837a)) (q (w 0x392415f4e518a4a 0x5b46c74e498582 0x32469f4d8f8a5a 0x396e3f487691cab) (w 0x1fa20a2c1c70289 0x34fa730c85502ba 0x38043c24e6391de 0x39b60648e629c03))) (q (q (w 0x39ee429876702ba 0xb645e68e4d16f5 0x1fa45d287389cfb 0x2ce61158b389cff) (w 0x2d7455082230e19 0x1bba740c2d90392 0x52471c4e858336 0x3a1e43b8d3e9c73)) (q (w 0xe2c03a807713d1 0xc4c1a28365070a 0x1de54c84a480eb 0x79c2e2819b069d) (w 0x100417d8ba1097e 0x165c4f7834e9533 0x207c2898515060e 0x13040f2834e9d13))))))) (q (q (q (q (q (q (w 0x3a242ac855d0bd6 0x23d2744c81f11c2 0x1dc7444e8b8196 0x1de40f8a9911c2) (w 0x157c23782e50c99 0xc2442b84b50926 0x1ec40f8887122a 0x19363b580cb0e92)) (q (w 0x2af458b8d7b1081 0x21b418983df10ae 0xc745f54a9987de 0x215c0a984b51632) (w 0x74022818d0056 0x288c5fc885f08ce 0x1ecc42685a10a62 0xfb44da807b10da))) (q (q (w 0x26fa58bc8f10196 0x10f41a684bf099e 0x112c20e80051392 0x1a3c58b8841076a) (w 0x245c36d86a10c86 0xe7c1c5863d05f2 0xe141f68383067a 0xfbc1fb83f31532)) (q (w 0x1ec40e884d103e 0x1dc3b580cb0e92 0x191c420407791e2 0x234403b864d01fe) (w 0x18cc31a8637125e 0x1ec3b580cb026e 0x1de3c588330e92 0x23842cb8a570bc9)))) (q (q (q (w 0x207c4e183ff0736 0x1304570464d80ee 0x11b4277885e8d1f 0x78421880ff1c6a) (w 0xd3c4208d8703d6 0xffc2f8868f0896 0x1dc3c5881f1386 0x1ac2326c64d10da)) (q (w 0xc4c41946a18a16 0x54c1848ad710ae 0x181c46882710706 0x32409b86350c6e) (w 0xb9c58582870fd6 0x1dac347834f0452 0xe1c40f89c307fe 0x1d2403d80770c9a))) (q (q (w 0x19dc3058a4a80ef 0x1e2c400871b01fa 0xb9c1438e628c9b 0x1fac4bc815d0192) (w 0x1ac63e988571b96 0x1304151830d0d1d 0x34f4358497983ee 0x3243e9885702ba)) (q (w 0x1dac4bc8dcb0fd6 0x1ac603b85270a4a 0x148c358864d0e91 0x21b403b85270fa6) (w 0xbdc085407783ee 0x164428983070217 0x12d4611464d8d52 0x1ac628b85090d92))))) (q (q (q (q (w 0x130452bc2290e19 0x2fcc358855d0ab2 0x15f42bc89c3094a 0x36643b246b18216) (w 0x13cc19e83850626 0x229c46881f9034a 0xfa435986af120a 0x346c49f46af810e)) (q (w 0x21c68786af0fbe 0x14c41138bdd0172 0x1574109840107de 0x2fcc36488a30a12) (w 0x308a357c4a51386 0x1abc3c984b50a2e 0x42c2bb89c3094a 0x2fc22bbc6b1073e))) (q (q (w 0x15dc5d746af8a4a 0x2eac28b85609533 0x229c09b4ad785ca 0x2cdc56b814695c3) (w 0x16f412889c3094a 0xb5c1284ad78896 0x154c58bc2e70e1a 0x2b5e56b85c10982)) (q (w 0xff2235c46b07cd 0x214a1fec8a70626 0x54c4c38baf8626 0xfa40618d0d0506) (w 0xff623583fd0d66 0x20bc45989fb06c1 0xde419e83fd0fea 0x2c2c04382c503d2)))) (q (q (q (w 0x13042a585530e1a 0xa7c2e089c3094a 0x149c05c8ad71462 0x2dc3578a990a46) (w 0x15dc2bd8729045e 0xfbc08586b1073e 0x347c3ec41e98802 0xde617b89c286c3)) (q (w 0x522235c15d12ed 0x19345e18b130456 0x14940f485b70802 0x37244e184a512a2) (w 0x152e0f485b70a4a 0x3340ae890707d5 0x2e469b807d0f2e 0x89c00d81430626))) (q (q (w 0x1d4c00b80130e1a 0x8ac3d0800d1a32 0x2f7c2ac85170426 0x10041f789c3094a) (w 0x26fc22885f08287 0x3a0a0a1c14305fa 0x1d7433e84518626 0x15de1f7800f1012)) (q (w 0x61444d896301b1 0x1582026c04d0346 0x2e1c59f800d0456 0x1aac51187fb1076) (w 0x61618988530f0a 0x61228bc5171bdd 0x4dc31988d9125e 0x1d845c58766830b)))))) (q (q (q (q (q (w 0x343c0c28e830e9e 0x15840268ccd167e 0x15d4386822b1316 0x12ac04386c9045e) (w 0x322c68741858a2e 0x18d447883e90186 0x357421180f7026a 0xb9c1b782df0ee6)) (q (w 0x145c29385ef0ac2 0x114468c46af873e 0x160c357822b0ea6 0x149c2f786c9030a) (w 0x3ba0c2c517010e 0x10cc05d84070092 0x8542ed814b12fe 0x196448686290512))) (q (q (w 0x18cc31a8e631a76 0x343c3ef813702ba 0x7466684f9058a 0x262c026856105ce) (w 0x1cfc3bf81870456 0x20bc416875f0f42 0x6143cf88071056 0x161404384ab0a2e)) (q (w 0xd7429380b90d92 0x2e42bb89c3094a 0xfbc2a581430a4e 0x16ec2db84010c9a) (w 0x116c2af404d83d2 0xbdc17984f71672 0x16dc02685231146 0x142c386404d83d2)))) (q (q (q (w 0xbd417e80db0b06 0x289a05cc52305ee 0x369a0a1c2fb097e 0xc1c284855d0452) (w 0x117422580b90286 0x2e634785231912 0x112c70682290271 0xb9a0a1c9c3183e)) (q (w 0x26fc2ae85b903d6 0x544631822903ee 0x50c17e868f0216 0x50e02680b90d1e) (w 0x1a9c0c2c0cb0a01 0xe1c04388090eba 0x5400c8817101a 0x23a422e8031001e))) (q (q (w 0x50c2f78527183e 0x3832026c04d0172 0x12fc0f385c50336 0x34ba05cc2fb1742) (w 0x7a669f81439276 0x114635485151b39 0x1fbc3f3892f1445 0x359c31987770fc2)) (q (w 0xc40438d010266 0x8bc1608aa101ee 0x142c364857b1bd2 0x343c2ae8ca71c1a) (w 0x114454482e505c2 0x284c22e85ef0896 0x164c2e1828713de 0x114602682ff07fe))))) (q (q (q (q (w 0x11442df855118c5 0x1dc02683ff0b26 0x114647983ec809b 0x2baa22dc31307d9) (w 0xb419d454b863e 0x129405c402d8072 0x1ca45f9837911c2 0x42c2228447087e)) (q (w 0x85c69d40398b22 0xb3c203814b02ae 0x176c69783f306be 0x23441898e8b0e3a) (w 0x1fbc3f18795121a 0x18dc3ef87390eee 0x4dc6e88a0f0c66 0x1f243f240b9810e))) (q (q (w 0x365c3af4379905a 0x3dc1bc80b90aef 0x343c2c18425045e 0xb343fd40b9810e) (w 0x317c2ed83130f0a 0x18d448688f107da 0xaf402a81370c66 0xd6405c839f0aea)) (q (w 0x329c28f800903aa 0x1584043854b09f2 0x148c5f985251a1e 0x17c417082e50062) (w 0x1a3c213844b16b6 0x30e41cd83210602 0x171414385bf0b0a 0x1dc0268039097e)))) (q (q (q (w 0x1dc02680391802 0x16fe54a804c8173 0x372c55482871b29 0x239c00a800f170e) (w 0x20240a88583045e 0x1a3c4e489ab05ea 0x1ff43d687788bb7 0x6cc41e464d8fee)) (q (w 0x23641cf82b1116a 0x341411786330b06 0x21c32687991566 0x16e417382c5170e) (w 0x8a422483710a2e 0xc42ed87291c0a 0x2fcc29285270e56 0x2e42df85ef0a46))) (q (q (w 0x13401c84270d1e 0xe6026845700ee 0x136240887f1b31 0x1d7433e831308c2) (w 0x127c0078809102e 0x115c58a8b191392 0x158c0fb85250a46 0x1de29380310072)) (q (w 0xc142a883531419 0x23a42918c1f08ba 0xb9418640b98896 0xff2186c1f70ac2) (w 0xf946e58a7b045e 0x37721a9c0311a1e 0x34621b8cbef1342 0x29ec1b8891d0626))))))))) (q (q (q (q (q (q (q (q (w 0xe7c4de80f713e6 0x18d446c88f107d2 0x25e41a981370c66 0xd4e16280310ac6) (w 0x25121b8cdcb0301 0x25e41b88d0f06a6 0x2bb44ce43538ac6 0x1041a988cf00aa)) (q (w 0xb9c1b8817f011a 0x21c18685bd0aa6 0xe6402784ab0116 0x2bfc19e836f06a2) (w 0xffc2008ae30636 0xc403b80b907de 0x148c292852712f2 0x112c0fb80390ac6))) (q (q (w 0xdc0c1404f8c8e 0x22e4e4845c80ef 0x60205cc3131289 0x1e120bfc29f1cce) (w 0x2a02186c7fb1416 0x37244db850b08de 0x7dc25a8cf1182e 0x78c63b42fb85f6)) (q (w 0x2eac640892686a7 0xdc10683531a12 0x7dc62182fb0306 0x82c1a989b686e3) (w 0xd4e0fb8c4306e2 0xdc61cc855501b5 0x171a186c30d0ec9 0xb7c49343fd9146)))) (q (q (q (w 0x158c1a981c903ee 0xa8c4db44498072 0x262c4ca8be88957 0x2f0410680370306) (w 0x11b40fb84ab0892 0x158c027835305f6 0x29c410641838072 0x6fc2ad84499782)) (q (w 0xbec1a981830a16 0x20ba0c1c0390ac6 0x1f8217dc3451a82 0xd4e41d882918ba) (w 0xea43bf8a23105d 0x117228bcd771c56 0x114409b45519b26 0x1e8418983a90aa7))) (q (q (w 0x2e1c6878d190f4a 0x15562b189791b96 0x16fe06584311ae1 0x37643a986930752) (w 0x5fa2edc7a50f7a 0xfb41f38d0f07de 0x193445486b28c9b 0x7dc1d485b5021e)) (q (w 0x16d60f7856312f2 0x282c3dc86a11079 0x1fdc166896701fa 0x16d43c088450ec2) (w 0x25242df45b583ee 0x1d9441d87fb0f0a 0x158c2da8c5f0626 0x7dc2ed808703ee))))) (q (q (q (q (w 0x1522dac56312f2 0x21c2aa85b50302 0x15562b1897903de 0x22400882571499) (w 0x32840c1899f18c2 0xc411389b7124e 0x158c4bc804f0aaa 0x1ab446d8ae48aab)) (q (w 0x20dc414877f0fea 0x5fc29385548b6b 0xa7c01c85631cce 0x2c120bfc1f710e2) (w 0x5fc1f7845311f6 0x236447889a10fc2 0xb3406586330c6a 0x1e0442287611c4a))) (q (q (w 0x13c01c8ab303ee 0x5fc22988fa8b7f 0x4cc43d8d0a82ff 0x5cc55884928bb7) (w 0x2ddc1f683ef0612 0x18cc31a898311e2 0x12d40bf8d0f0bb6 0x193601c83a90a4a)) (q (w 0x317c1898abd0f09 0x23c41f6867d8752 0x176c3198635125e 0xe40fb83a90c9a) (w 0x13c2df87f68c9b 0x8bc30686be8b7f 0x1d3c3b78281157a 0x343c68680cb053e)))) (q (q (q (w 0x16fc1d4864d0186 0x34922dfc1f70072 0x16d414f887102fe 0x7dc0f7808700aa) (w 0x15520bfc5bf009e 0xe42b18c4102ee 0x89c2938183053e 0x1f9a0bfc17f0062)) (q (w 0x155651b83451cf6 0x34dc667801701b1 0x320c73a870d0502 0x145c1a945bf853e) (w 0x18cc31a892f136a 0x25e400b4353826e 0x5fc5c380390ac6 0x145c00987348a2f))) (q (q (w 0x158c4bc8b87009e 0x20b228bc17f0072 0x145a306c7df1a36 0x25e40bf8b870e1a) (w 0x2bda28bc0390ac6 0x3764326c4e50752 0x2afc3d087a50f7a 0x13c0fb89790a2e)) (q (w 0x2e1c01c85630b7e 0x19f441d451782fe 0x24bc468894d176a 0x19f609b86330c6e) (w 0x343c33e85551051 0x117421383528aab 0x15842f7849f0b7a 0x21c2aa83870aba)))))) (q (q (q (q (q (w 0x33f465381c3182e 0x2c8c1438d0f0072 0x145c15182e505c2 0x16fc02781f70062) (w 0x13e01c856302fe 0x13c11385270305 0xe42b1817f0b7e 0x377c2fa87bc809f)) (q (w 0xb9a0c1c2a302ff 0xea46ff43539902 0x17d441f87891062 0xfbc4c18aae8a2f) (w 0x2b9451984610c66 0x20dc42d88630752 0x1484422878f0ede 0xd4c0cc8cf108da))) (q (q (w 0x1cc28b820b0306 0xb645914521841a 0x33b44e28ade8aab 0x112c0cc8cf311d2) (w 0x60c29082e706a6 0xd4e2aa820b009e 0xd4e1a982d71645 0x1e243f4864d1061)) (q (w 0xc3a290c5f5107e 0x10bc1e684fd04be 0x13642b4856f07da 0x260c4788461081a) (w 0x18d442d892f0dc6 0x2a7c0c38cf10c66 0x218c3de83a901fe 0x1e3c3b7883710d2)))) (q (q (q (w 0x1eec4128851108a 0xc3e2558c1284bf 0x191c687852104bd 0x6940e481bd061e) (w 0xc3a12fc04f06a6 0x17d44368555037a 0x97e027825f10ca 0x215c652807b128d)) (q (w 0xc3e3a4883310ca 0xd4e60e889d0aa9 0x30742aa81bd0f41 0x1ec5a443cd906e) (w 0x283452c8aa489fb 0x13f43a0874d087e 0xfb41f7839f0752 0x17d42f7831307d6))) (q (q (w 0x18dc468863511e2 0x16f61a9885a8a43 0x16f429087a90e99 0xc3c29585f5079a) (w 0xd4c0278d0f0a5a 0x26d458f43cd84be 0x18d41c5838f07e6 0xc4c09b8943110e)) (q (w 0x20c442a807b08c2 0x212c42e87690e8e 0x14ac18783cd1032 0x13c2d0825f0a5a) (w 0x29f43e4425f9a1e 0x26b421280a913e6 0xcf41da8583107e 0x257c34f839f00ea))))) (q (q (q (q (w 0x23c4468891707da 0x18dc1c5838f07e6 0x4dc4a188870c6a 0x20c442a807b0626) (w 0x1fa442e87690e8e 0x343c3d788191096 0x13f43a640758ac6 0xfb41cf85790b22)) (q (w 0x18d431b88f111a2 0xef21e6c3130bea 0x15e412789ed14c2 0x22442f7859105b2) (w 0x1ea41e6885a849f 0x17d4127874d106e 0x2244296852b00ea 0x97c687804f0bde))) (q (q (w 0x317c0e487b480eb 0x2a7438e8863067a 0x21141c880ff0f22 0x21a43c7874d106e) (w 0xb5c487820a849f 0xf3665e81c905c2 0x1e243a38e37107d 0xf3412785218bea)) (q (w 0x112c22784531816 0x13c12f80750be2 0x93e2258d9e80eb 0x93c2f882011af9) (w 0x93e111821f05c6 0x5c5ae85f511b9 0x1c3467e8ddf0026 0x13c111821f082a)))) (q (q (q (w 0x19c66c407580ea 0x11c076425f8392 0x229c3d443cd851a 0x86425b80308b7b) (w 0x30c3d444b78426 0x2d8401e831c8c9b 0x2cbc1508d8f0802 0x1a3e16c89d08cfb)) (q (w 0x54c453864d0505 0x21c5dc865d0df6 0x35606a81368c9b 0x4406c465d80f2) (w 0x29c34046a18012 0x149450d4681878e 0x1ab628a8acc8d4f 0x1a9e3c981e70d4d))) (q (q (w 0x4ca258c1930961 0x308413846af8c16 0x1bee61081fa8d63 0x21d2395c01118b5) (w 0x106459247938432 0x1e6649d8b488f2f 0x288a3d6c2491995 0x21c603d80ff16d2)) (q (w 0x296243ac52d0939 0x112c12f487b8806 0x21fe228813084bf 0x23c41398bd107d9) (w 0x305244ec5ef0c0e 0x17aa451c5071596 0x3f46b348a9889e 0x18ba467c23d116b))))))) (q (q (q (q (q (q (w 0xc141cc8b1b0972 0x2b1c598462f8602 0x239e1848db091bb 0x1712479c3a90821) (w 0x12f4540490788a6 0xd14372846110aa 0x147442e846f0602 0xea440d814f09f2)) (q (w 0xfb2372c83110ca 0x117c184856916de 0x65c2f78a7f0936 0x6dc4f4449b8b8a) (w 0x236449782b10822 0x18cc18a830b085e 0x1ec52587b91c6a 0x218249dc34501fe))) (q (q (w 0x383456e494588c2 0x111c22688dd0d5a 0x112c2f7844511c2 0x15740ce8c70889b) (w 0x21aa356c6ad0ab2 0x36c2ca845f1922 0x20d422685e50b0a 0x270c1cc844b1086)) (q (w 0xe6641185ef0d5a 0x377a226c07b0e8d 0x15e443246ad93de 0x135c5bb839f08be) (w 0x24bc37188f10822 0x21743198635068a 0x1da428680cb153e 0x7ac35683ef094a)))) (q (q (q (w 0x206c225883f0bd2 0x377a356c4f91062 0x1b9628685190dca 0x18d442a88f108b5) (w 0x1fa406b86d30936 0x162a22dc4c5165a 0xd1420886bf114e 0x116c6ef850f10ba)) (q (w 0xea43728c2f094a 0x16142cb859110ca 0x20fc2f7844f0d5a 0x116e418881b0896) (w 0x217224dca9f0ed1 0xcf41a2845f09da 0x24bc4c184110ad2 0x162c319849a8b17))) (q (q (w 0x16142c888650752 0x162e0fd80308937 0x1ab6009800d16e1 0x1b9603d893d0f51) (w 0x21844358ac510b1 0x3fc4f584e4927b 0x12d42928dc8928f 0x254621f8afe929b)) (q (w 0x1b224b1c44715f5 0x2fe41c044898912 0xc2c47888d107d2 0x1b9431a8637062a) (w 0x2e024b3c07b026e 0x32c37249ab9582 0x11742a685f0935b 0x144c2838a0c937f))))) (q (q (q (q (w 0x205c29188a0938b 0x15b4560840c93a3 0xaf4160822f01ee 0x238422c8adc93d7) (w 0x6400d49f3887e 0xc4c4d6401b802a 0x284e687813693f7 0x109c4688dc108b9)) (q (w 0xd1409a8e350c6e 0x28de1d483ec9437 0x293673785db0fed 0x228628388a11829) (w 0x2986276836b01b5 0x886293822115a5 0x124a538c5b914f5 0x1c6253eca81065e))) (q (q (w 0x5b4009471987f2 0x97c0318cdb133e 0x17bc23487b5147e 0x30a2031c1c90896) (w 0x267e2f784cd1ab2 0x2a062f78c6d041d 0xfb254cc5ef1af1 0xb6c5cc4aa994b6)) (q (w 0x3dc213840c955f 0xb6c64982bf0bd6 0x2ac461e84109563 0x1b1a558cbc501ee) (w 0x17ac5fa84271b76 0x1aec3738c7510c6 0xaf40d281e31562 0x92c5e280f705ae)))) (q (q (q (w 0x324c45446c788be 0xf941c24ab185b6 0x21c45386990262 0x31d43eb86eb0dd2) (w 0xb5c15e81a5037a 0x218c1a28bc501ee 0x1b1c558845f106e 0x2ac442243e58496)) (q (w 0x1ba6125844b0d8f 0x1ba41f289cb1ab9 0xf96225824b178a 0x112c3638ab119b9) (w 0x1d046de8ab88d8f 0x3dc45481e71862 0x2c2a374c44b05b6 0x1ba469a82c103be))) (q (q (w 0xd1449e46e985b6 0x1b8c44285f71b76 0x9d426686330c16 0xb9c61880f7026a) (w 0x17ac27c81e71a9a 0x21c16d846f0bde 0x1f542fb80d08faf 0x131c2a585190fae)) (q (w 0x30c4266845508a6 0xb9c13a85ef08de 0x17ac6a68dcd03ce 0x34616d844b089e) (w 0x1e2443280871705 0x8bc06887d11062 0x23dc22789b10b0a 0x113c2f581e705ce)))))) (q (q (q (q (q (w 0xb6c36383e50bde 0xbec1c040d18dd2 0x53c2e480d085f7 0x10446f98dc687cb) (w 0xc2c497842d0852 0x1be40e28727062a 0xa746584429868a 0x97c17b8e80885b)) (q (w 0x97e16c85ef1642 0x3284216854905cd 0x11dc2388b2a885b 0x4f40a084dc898f) (w 0x131c1748428899b 0x1b8c26683a90df2 0x1d3a214c345038a 0x1712263c7330f62))) (q (q (w 0x1e82266c283134a 0x82c55d848b13b2 0x28822a4c1c9044a 0x14942af454b939e) (w 0x87c55046c78972 0x1e82374c1bd05ae 0x2c4c53f46f985ae 0x1c9e2f784bd1012)) (q (w 0x1c9c3d081eb131d 0x29123d8c4691506 0x161427dc4fb0bea 0xa8c16c85c1106e) (w 0xb5c3d084bd058a 0x1ec602a87b1105e 0x1c9e23487271505 0x20bc3eac79d0e7d)))) (q (q (q (w 0xb9c39388370426 0x1ec425e82a30f86 0x23040f982708e4f 0xb9c143875f1a1e) (w 0x229c33687d50426 0x1f1c3ef85f50bda 0x343c4528b3c83e7 0x3dc117875f0fbe)) (q (w 0xb9c16082bd050e 0x20dc2c88e4d1186 0x14c402a882f03e6 0x7ce39387a10f62) (w 0x2b2466f85b9162d 0x70c19b8b0d057a 0x7cc234852912ba 0x1e843d8853100aa))) (q (q (w 0x1e7441b41f38e4e 0x1cfc4968bf5105e 0x6f44e6821303ce 0x7cc2968e4919f6) (w 0x20243d887270f42 0x35d439f41f380aa 0x7cc41a85f70e4f 0x1cb40ef8b7a83e7)) (q (w 0xa445c2822f16ba 0xb6441a87df0ebe 0x32f23d8c08700aa 0x1f560f58ded03ce) (w 0x1de10680770415 0x1f1a3ebca250905 0x343c30648a9810e 0x1f1c39f821908f2))))) (q (q (q (q (w 0x17d46b4460d9152 0x352460c7c70d0e 0xb6459181a51a1e 0x1a1c10c88c1106e) (w 0x1540f987c70e7e 0x3520f9c60d105a 0x2dc12a460d810e 0x17dc03a88349183)) (q (w 0x11b247bc05503e6 0x13e446b493d99d2 0x3dc47b8ab891af 0x17dc15448f78e7e) (w 0x32cc1738835050e 0x8bc3ef8e490446 0x1540f988f7057e 0x20dc2fa872683e7))) (q (q (w 0x7ce02a81f305b2 0x2712154c1c914d9 0x4444f6843f0da2 0x54c414820f1ab2) (w 0xafc26d8271068a 0x18d411786e30c0e 0x1ec3d48b850c66 0xa1c3af82a9105e)) (q (w 0x149c55081a505ce 0xb64113873f1012 0x16f4375472789f2 0x1c9c416846109b2) (w 0x69439f8d0f09f2 0x89c16c8aa1174e 0x149c41987df1012 0x7cc41882a9105e)))) (q (q (q (w 0x20d2154c5a100aa 0x7cc41882a903ee 0x202458981728553 0x5ce41a84b50a4e) (w 0x20242dd8b190c75 0x370a2dec8350a4e 0xaa40b985bd013a 0x2760f98831106a)) (q (w 0x20c429382270abd 0x1be4550417383e6 0x149c40480550aae 0x5ca2dec1f31062) (w 0x20c4293880914fa 0x89c418417383e6 0x16f40b9463b83e6 0x724277863b1576))) (q (q (w 0x7cc418852700aa 0x2a8455d86f882e7 0x149c02a88090c76 0x227a2dec1f31062) (w 0x127c37c8927050e 0x6f431d8e511786 0x17cc63981730b7a 0x20c42938055013a)) (q (w 0x276154883703e6 0x6f45e1849f113d 0x20dc2f985270392 0x33ac5e14173844e) (w 0x1124106814f02d6 0x16f6113852700ee 0x1f7c2de8d8302e5 0xaa40f9883100aa)))))))) (q (q (q (q (q (q (w 0x1be41734173813a 0x7240de8c430956 0x33aa2dec2270a4e 0x1dc1068c4302d6) (w 0x5cc41a82270b7a 0x7cc418852700aa 0xff20b5c09d0552 0x1dc2248c430546)) (q (w 0x15440482270b7a 0x20d40f988310a4e 0x2740b585850b0e 0x27641982a9106e) (w 0x20c4293854908d9 0x15404e846f03e6 0x116437f88e0813b 0x202402a8507154a))) (q (q (w 0x11b40f9883108de 0x5ce07b8e2c82d7 0x70c2738b650f41 0x11b40f988311646) (w 0x2912154c05508de 0x13e441a8c730be6 0xb1437c8b6519e2 0x7cc41880550552)) (q (w 0x5ae0b5883708da 0x20b2154c17318f9 0x69448081fd092e 0xd1441784f706e2) (w 0x1f422c82a91052 0xe0c184833d0e7e 0x1a6439f807d0702 0x17b44428905114e)))) (q (q (q (w 0x1f1c0f988310fbe 0x5ae1c3816b013a 0xaa6109868703f1 0x20d41738c731309) (w 0x20dc3d084c10342 0xff63438bba86e3 0xdc627c855706e1 0x125e0f989971061)) (q (w 0xdc40f581e31645 0x20c424b855f0aba 0x223438a816b03e6 0x684152437180aa) (w 0x15260fb855f1826 0xaa40d2817315b5 0x20c402a83710a92 0x229c482816b03e6))) (q (q (w 0x5ae04e87c70bda 0x20cc4178a251bed 0x147c50a8b068553 0xdc40f58b2286e3) (w 0x135c0d283451052 0x17bc02a84f909b2 0x1494416882f08c2 0x148c51086e71066)) (q (w 0xdc60b581f31062 0x127c1b884970ac1 0x1f1c292882d0552 0x7cc41885230fbe) (w 0xff21b8c16b013a 0xff6292882d0426 0x20a421f8b4f0845 0x135c19e837d068a))))) (q (q (q (q (w 0xdc41fe856109f2 0x20bc44c84610bde 0xaa424f883302ba 0x1f7c3e38525105a) (w 0x288437385ed114e 0x2740f988310a46 0xe6c5a042a982d6 0xcf41a2882902e6)) (q (w 0xe1c39f807d0702 0x221445386990552 0x17bc291882f0bda 0x1f1c0f9883102d6) (w 0x13c41a416b813a 0x1945f642a98be6 0x2c8c28381d10022 0x7dc6fd82d9174e))) (q (q (w 0x2740b582a9106e 0x1960f9883100aa 0x2f843e381f70f61 0x15416c82e70342) (w 0x2760f988310456 0x157c5ef845915d1 0xb9c0d088090a4e 0x1e8404e82d90456)) (q (w 0x7cc418805500ca 0x7dc4b48e1c813b 0x27604e81f31062 0x334a0b5c3450a95) (w 0xdc615f85831396 0xf4c20b80b50779 0x119c341866087a7 0x9c424180a3048e)))) (q (q (q (w 0x20d21fec15d04da 0x7cc41884c11b06 0x16341fe44178fbe 0x220430389b50b5e) (w 0xa9c3ef841711be 0x20dc15480650ac6 0x130441a849f013a 0x20c425c882d00aa)) (q (w 0x354c30943fd83e6 0x4dc4cd821509a2 0x1a1c07d81fb03fa 0x225c2418e2d0e7e) (w 0x288438a8905114e 0x5741fe888d0bda 0x12e43bf8835105a 0x20ac37c81870982))) (q (q (w 0xaa43ef88070f3e 0x7cc418809d106e 0xff6162849f00aa 0x15441684b90df1) (w 0x2eb220bc1f31062 0xad43d086c90982 0x89422481bd0392 0x1941fe80310a4e)) (q (w 0x1540f98831013a 0xb9a112c41708f2 0x105e11283fd854a 0x89420b81a105cd) (w 0x4e41ba81ec882f 0x1e8418381c30a16 0x4e629188090b26 0x4e419b845f0fad)))))) (q (q (q (q (q (w 0x27441b82a900ca 0x1304112849f00aa 0x1f7c0ae8831097e 0x4e60f98417127e) (w 0x15ec1178e3104d9 0x19402a87a10fbe 0xdd60f988310982 0x19b41ba85b9170d)) (q (w 0x4e436485ed0f42 0x20dc15487df02ba 0x12d42608055013a 0x7cc20b893f1062) (w 0xc411087a08273 0x202420b84c10272 0x89402a81f31062 0x20c411487a08273))) (q (q (w 0x4e609c819d03e6 0x9ca110c2270061 0xaa42f6866d1a1e 0x7cc418809d106e) (w 0x89611787df02ba 0x5cc16181a51301 0xaa42f68905114e 0x20c404e8225106e)) (q (w 0x1f7c0ae805503e6 0x229c0b982c0844b 0xaa40f181eb0bda 0x156c02a809d106e) (w 0x20c4112882d0a4a 0x15624b813903e6 0x1545e1846914f9 0x20b4292855f1012)))) (q (q (q (w 0x27409c8497044a 0x1560f9883100ca 0x196106872b0111 0x20c409c85270d6d) (w 0x1543e3849703e6 0x1f1c0f9883116b6 0xea4388405580aa 0x2763f587e10fce)) (q (w 0x2efc67a85a31701 0x23c435f866d01ae 0x4e61d486b912d6 0x1dda0b9c0fd1b6d) (w 0x2dfa0f9c739143e 0x8960fd81fd07e2 0x2382154cb770fc1 0x27221bac45915aa))) (q (q (w 0x6d463a439b8736 0x105e32185fb08ca 0x180419586cd0669 0xeac1a2834717f2) (w 0x27242008c6e8657 0x103a19ac81b087e 0x109c21f883f1b66 0x12d62348a3e892f)) (q (w 0x217426b81af0a09 0x1ac2ff81a5096a 0x17ec376846500a2 0xc541bd88550c86) (w 0x1b8c4328917080e 0xe841d58887122a 0xfe4319863704c6 0x292c1c580cb156a))))) (q (q (q (q (w 0x20fc6d98831071e 0x212c3d788190896 0x275441f40518f12 0xca41fd845d087e) (w 0xe1c42587af07de 0x219c6a3805118de 0x6be22687470ed2 0xfee1bd8e8b1061)) (q (w 0x84c0498e5901e5 0x6bc1fd44c181aa 0x1ac09a863300ba 0x1e24002800101f6) (w 0x622687470ed2 0x3dc6d9843f0845 0x108e065883087f7 0xb2c6b744d18ed2))) (q (q (w 0x152648987d08a3f 0x1ffc16c84c11826 0x1fa40a581d50a3e 0x281414382910526) (w 0x206430084d112f6 0x219c3c4884b0f5e 0x189c1af87470ed2 0xcf41fd813510ee)) (q (w 0xb9c1118dde8983 0x48c3e882c5187e 0x24c04882871b6e 0x2ec06280ef01e2) (w 0x21dc31386330c5a 0xe3c44944d1826a 0x18dc30c809500da 0xb146b7454b826a)))) (q (q (w 0x163660982e70ffe 0xa4c05f854b0426 0x25ec50280ef050e 0x134426080c7008a) (w 0x1e2442587af1032 0xd7c3a3876910ce 0xfec09a88770c4e 0x57c24243fb867a)) (w 0x168e1fc88308983 0x351c0288c6f07f6 0x11343a3876910ce 0x3fb8002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962255834288319434670091),(3,1338782651207984607975840436797446),(6,11544100999),(9,11544101003),(11,11544101011),(13,13087326224),(16,12619077197077225750535),(21,127242025229758921382625287),(22,8560262142083443318919),(24,1425454),(28,16712081522),(38,31435871780660139646115865),(39,2040049),(40,4868330463615087205916977609711630),(42,1491030),(46,126033247002113479417102347),(48,67404772608979124358602918),(49,8966176092743833968815),(50,71938244396500788295458950),(51,981896331814985898),(52,73450951463264431780536494),(58,1121499123767697537),(59,71939572589096243238879400),(63,136354341511296),(65,116010960470195),(69,8191340775806651138242),(70,1491095),(71,1117019166324744320),(78,856727655831627946571497652250),(80,1139543212648169648),(85,127242468005662085500534803),(92,463919145969434638),(104,5132043911673118137377034578755708),(106,216198623455789070),(109,8781713157805590659276),(110,129207314825421),(113,16643981327),(128,157233853874183),(129,626471715551038917278556504230),(131,14351864159359312551942),(133,16376553667),(142,1094477526070411414),(151,8966189605742276034694),(156,104878779481598909382877239),(161,1292589723743240239),(162,7158178969948368552070),(163,873796743799586950),(164,15235121320),(165,14905419600110310195234),(166,873791246241448070),(168,13087637672),(177,15052993570294320398402),(178,10847144907794660253702),(179,4036862325767564787853464871448049601174781966),(181,576520133112717354),(185,2176931999321182937102),(190,71939609680754869359984774),(191,1135039059036799105),(192,73148498426729669506482344),(193,9298280541410641150081),(194,32342123373969895554490382),(196,34458333921665899053891631),(198,7302553858654636807934968194465862),(215,5030631831916461401780073812606982),(220,163425616307353245215308726278),(221,10994736881380184383498),(226,3408000),(229,1062978716488294539),(231,837765199746654346),(232,1053937981860438154),(233,1053944578930204810),(244,463918595341410326),(249,157242377068598),(251,16980582641),(269,563012083009314833),(270,1139532766213980362),(272,16174686254),(274,91282754872004453815599118),(289,1080990361251618863),(290,70374582861849),(291,11289920815357093109778),(295,12550807727),(296,102266796662930),(297,133053390700723),(298,133053122240658),(299,133053390676114),(303,9335110969819777163439),(305,299616249482075197641676996622),(318,5111781311226268831380319266767016),(331,1040432681274704047),(333,297135834677144667480610062360),(340,846816880043501910492797386774),(341,131950053367894),(356,11585118260682304167978),(375,29922832695026112912244742),(380,14794739153262386675778),(381,12323479010000729931790),(390,8486339999518016634922),(391,1090003066654965782),(396,12027736550504451858438),(397,15436677319),(398,13423403142),(399,15436669062),(405,32702370417968221407615174650627141470537365340166),(408,1094503917571219657),(410,8855432571309320577136),(411,9187577560622870315190),(422,12175328519691929477130),(423,133052451061874),(425,76473745659147929032982703),(426,131953878499355),(427,119860459298954),(428,128656552321162),(429,128657491845258),(432,8486340043496535490607),(433,921139219441970303187357696050),(434,12322906983029065572432),(435,13429788193594314203180),(440,73450582465322117580153010),(442,9335097457919907086472),(444,8486321985117426696206),(447,4722848424660730306640),(457,122407908650548009959440401),(458,16912449551),(459,277328795044833385046067396624),(460,7505118025973289669008838410870904),(461,1085489020929712322),(462,12765561280206010277917),(472,12470404365078758055954),(473,70372703838225),(474,12470512453668838203410),(478,119860996235410),(479,133055135768722),(480,76473708765672976156090523),(481,1139544858761240749),(484,4125806661722910743014263376384913609589063714),(486,84626836699533480374206481),(487,124523639479311455545344020),(489,14832787611),(491,1085496717980688557),(493,1094498969097773234),(494,4746633559130934264095341299482778),(496,123615100178951894835863575),(497,846779546028138630),(498,76473413581745596786991277),(504,72544183090806216125177899),(506,73148720008353628869181578),(509,74962255834288319434940458),(510,1116996073896149160),(515,14942313105852063088706),(516,1878034033922162714),(521,9335174031210683580598),(522,11879702663),(523,529539512808249161407923290999999386763270),(524,995407130697097386),(525,873796745880264850),(529,131948911730711),(532,4722929496052166516823),(534,846779546632380591),(538,136351924822074),(544,1089998668676251814),(548,596759038619039029267589882026),(550,16107044879),(552,1292580927314640918),(557,626472924366178060860416827418),(561,194620672491619),(562,194621209362531),(563,194621209395299),(565,31131869222130632009891854),(566,16242229475),(567,16242262243),(570,1089973376687399081),(579,891425031574052344718489354278),(580,131407344902371),(583,128106460790951),(587,12766286441668961763402),(589,344407132515143166584789104841147487068186),(593,76171477315286115515269330),(594,136903761952962),(596,13208413748962376736809),(597,9187550507135309045932),(598,14942272563556993163270),(599,13282160193960348811304),(600,297137347494716231541116469282),(601,13282196226605859799080),(602,73450914551757489952866442),(603,69822624248208378479124497),(608,13208337187766832324615),(611,19193847836),(613,9298194909241751035929),(614,9187523493234663153830),(616,2821370957297344921922117924129580180656234510),(623,131407546204387),(626,1288079527045947421),(629,1062978719843737770),(637,563013732679901244),(638,1504264404861640721),(640,3948013103322346209294),(641,74055672631994578025996458),(642,13429788193594314162220),(651,8855419011026241085454),(655,17833316235449543199735822),(656,1080992568060158077),(666,136905574047928),(667,4612203994514123972650),(672,8781483445633936646316),(676,4868243826855243497789791543361582),(677,21923773516042996748435734638072870035354233716744),(679,481935743770910742),(680,75264561495060220040683704),(681,391858252255772686),(682,1139543759182545066),(696,119860996235443),(699,819685921862647822),(709,1360182748199043086),(710,5132043896559811060403743708332046),(711,120960977617050),(716,1139547061408850093),(717,76473708765688921356722364),(721,1080930438539321369),(722,25577717216070220029365154163137664180975942377482),(723,136348099813457),(730,9298140900128733937678),(735,1121529364296982711),(745,1288168046523809839),(747,4612194984013112664081),(748,14020088508102268911676),(749,157242645766166),(758,3539072),(764,1837539574789636208),(765,14351864145614343323654),(766,126451958202457),(767,128451098641342737766514699),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,3449143),(772,3481969),(773,3514655),(774,26391433527318),(775,15532703475857474396182),(776,126033542186047456325828627),(777,14315123789751604543522),(778,14499591230488700059682),(780,3481873),(781,1288162548965589039),(782,139100771680424),(783,14647165183078376472610),(784,14794739135668052885538),(788,3449113),(789,3547417),(790,3416349),(791,76473708761182571809226921),(792,1089998115900416169),(796,11811659833),(798,14499591248083033849922),(799,1801510777770672240),(800,1819525176280154224),(801,3187043),(802,3187015),(803,1949915),(804,3186983),(805,8486331036855090684078),(806,3732416491816081467434044198608913),(809,3383599),(812,211692274780913678),(814,216198623455789073),(815,1139544862452703400),(817,36574286196931021798826006),(818,3383607),(820,111829881547431942942285874),(822,3547447),(824,806214706070511642),(825,3039519),(828,43985431379982),(830,1121523313090617513),(831,14647165200672710262850),(832,16617236416925606785221221818539524102),(834,3318091),(836,1504258905759424519),(837,136901479940246),(838,3318109),(839,1121500223614935217),(841,102266125484090),(843,2744448),(844,3514703),(846,623997043402050974995499638963),(847,3187027),(848,1237131),(849,1080944184179867760),(850,1116996623987441784),(851,1121528813870252205),(852,1139547611231781084),(853,1414199006430904349),(854,8781523973632267976846),(855,28789915670),(856,51509613241051774149857492653679403030),(858,599233709661055669743544385550),(862,3514715),(865,216198623455821841),(866,128654404550762),(867,1085494517749383337),(868,15705358563),(869,136355885244595),(872,134706416476306),(873,157236001693722),(874,74962367014719950362837190),(880,38690090808156164995727385),(881,3416427),(882,43985162911761),(883,3481963),(884,1071963376492863661),(887,76473745663680668939780273),(888,116009685147786),(890,157246270423152),(891,576522881690099729),(893,50180385245266858240042181398203031566),(894,128649974472731),(898,284756435538809090376894529542),(901,1094503917638443206),(902,12013895848),(905,1558304301049856059),(907,563016481593065532),(908,1540297598853333017),(909,94909606117824641413038127),(910,43985162944529),(911,16175161563),(912,282280555275775397087943393298),(913,71939720181062681064751242),(914,2312442310028077872559061452996626),(916,1099011914909565140),(918,8633923006042299809964),(919,599232500034115663481835536518),(922,8043627195683593928842),(926,133605831123122),(937,11544100888),(938,58639839069354977142194310),(953,1053958323832209555),(954,1058448728716075162),(968,508965587872096273),(969,1360149213027319825),(971,73148720008355277063020714),(972,10588940061697862934542),(974,563012083009323025),(976,11544100950),(978,119858311528538),(980,19193315345),(982,842273747041968275),(986,1094503917571096746),(988,40686628061198),(990,138550009200764),(992,100067102228534),(993,1139547611231748280),(996,391843957598208014),(997,1139547609755230402),(998,1094503917571219669),(999,999920078253801619),(1002,594282856382782349497553248429),(1080,4612167953617241948177),(1081,119859250724911),(1082,1040455772025512102),(1083,3383583),(1084,138554572283928),(1085,9150652535731643850952),(1086,103366643605651),(1087,3210102802479558344718),(1088,3449209),(1089,102263172022289),(1090,3506304),(1091,396364600662237198),(1092,2351232),(1093,8590114830),(1094,3383424),(1095,307042983687456028022492430370),(1096,16040878255),(1097,594245071879327059109264850984),(1098,576527280542253112),(1099,3481959),(1100,4722884455657577693222),(1101,73450729886136376067539078),(1102,8539466439748039542110470267093014),(1104,9335137999664885334204),(1105,9335137998012866330800),(1106,1292563883072307222),(1107,3547423),(1108,11677646863),(1109,70374851567630),(1110,1058448728514674830),(1111,71939720181063231424790694),(1112,1094478076094898346),(1113,12482953243),(1114,3209999211993493815325),(1115,8855198355534348337206),(1116,11142315338119512449038),(1117,8965991420966902775942),(1118,1071984816164249742),(1119,20334198798),(1120,133055068422323),(1121,139104596893867),(1122,1139543212648366288),(1123,15680241395252085268494),(1124,1771099121151069306894),(1125,216198623187353614),(1126,16175161566),(1127,4243142982560129671197),(1128,3481935),(1129,70372435378201),(1130,2951812344557387202574),(1131,139104597008493),(1132,3416379),(1133,2580767),(1134,76473450479731297660453033),(1135,3440768),(1136,139103053611202),(1137,8781690611216795689003),(1138,3481903),(1139,183631797157935),(1140,122060556427459),(1141,199018786103370),(1142,2810167),(1143,1292563883072208918),(1144,3449175),(1145,12765664862997775466522),(1146,396364600662245398),(1148,16107872465),(1149,16175128798),(1150,10588949044705714552854),(1151,70370489188366),(1152,4722830383870988599310),(1153,70371965788198),(1154,3547439),(1155,136904768741560),(1156,2810191),(1157,136355885498585),(1158,3416445),(1159,1121515066820493479),(1160,93698687838172068329078806),(1162,3800425643781877055505),(1163,14315123807345938333762),(1164,8228094636420488282251),(1165,1139547611231617208),(1166,102816686686381),(1167,139100771729562),(1168,981888085410594962),(1169,7158178974346952188079),(1170,500184299868763656465291255862),(1171,132503769120943),(1172,18136064257745605194104854),(1173,1139547611231699122),(1174,1094504467595583658),(1175,3416411),(1176,1562796904956870678),(1177,4464359791306752598030),(1178,15503966383),(1179,8523269563198209450159),(1180,1139547611231748312),(1181,2170465443104858211367390416183313),(1182,8929282602394975592617),(1184,576510785921196057),(1185,43985162911758),(1186,9150638968851158327395),(1187,3357699279667662872605),(1188,8929260079443331440723),(1189,116010826260627),(1190,136905372786883),(1191,103372086837060417840930838),(1192,76473487368721344017105100),(1193,8892402614600339890343),(1194,74962293218737005958398120),(1195,1071957328373555342),(1196,126456320278555),(1197,576509136654090262),(1198,9335174031210683621558),(1199,100954161410866409458188302),(1200,9335124487215729164461),(1201,1139547061408899277),(1202,11585406517447003332634),(1203,247615514166491101916758720529),(1204,136351858475181),(1205,3449203),(1206,287236849089221411937397956634),(1207,1670866251771428886),(1208,103366643761203),(1209,103366642786347),(1210,626472622208528154501192302766),(1211,16624574905800796888285198),(1212,136905439977641),(1213,3122240455364105195389349438561857214248787978),(1214,136901479989416),(1215,2170465435547780508135207559380998),(1217,3416435),(1219,32340979549720044529565710),(1220,1135009373028221100),(1221,1135039609732268201),(1222,9150639005139001606187),(1224,14020088512500852293692),(1225,1071985919098314891),(1226,1071985919098216587),(1228,139102985822269),(1230,8191345281055680061587),(1231,74962256293718163119792294),(1232,11585073225236054728730),(1233,13355929156955450859567),(1235,132503769112745),(1236,9003105614084372316335),(1237,104878595014158172287361079),(1238,391857152744169489),(1239,8633918497494601515146),(1240,139104597278907),(1241,13577366650333239574576),(1242,3449191),(1243,1071953480082882728),(1244,8781695141208057569449),(1245,76171292834334579537576138),(1246,999919527894032538),(1247,1085497817224151256),(1248,8191340776356541169818),(1249,132505379938498),(1250,76473450488743995547279570),(1251,9298280542513307254996),(1252,121510733349058),(1253,133605830647955),(1256,132506990436458),(1257,2028404386284037923462673126735878),(1258,247615514018863101733507317766),(1259,1558304301117038621),(1261,1094477526070509718),(1262,34760565385583354886971479),(1263,102815948423322),(1264,9335169527061367455961),(1265,1080992015553249452),(1266,576519582752784426),(1267,1121530462131003561),(1268,2028466291749516060052333485178886),(1269,465521978325785433122104107090),(1270,139104597270716),(1271,136905573990569),(1272,100067235512335),(1273,9335142504913780318402),(1274,157236001456153),(1275,1094498968359362743),(1276,2842911),(1277,463918595743883281),(1278,9335151511563212128460),(1279,563016481593032760),(1280,1139544861915586754),(1281,9335147007963584700620),(1282,84629271881429188815798289),(1283,9298280542510018601129),(1284,1292566082363932698),(1285,3210003717241516040217),(1286,8634076146574324023500),(1287,252231819058135054),(1288,1085498367919513776),(1289,19194626062),(1290,1135037413930541228),(1291,1085498367919587497),(1292,13356005721448725102666),(1293,8191327205076532150286),(1294,9187577554025263235241),(1296,3473536),(1297,1558314197728321565),(1299,136904768684209),(1300,76473745663672971553079447),(1301,157234122432534),(1302,8590319642),(1303,1010267275345448851108805279782),(1304,1099011914909311159),(1305,4243161012903637884942),(1306,8590147606),(1307,12618090910408099020822),(1308,122060555362385),(1309,8590114833),(1310,8929066404873044705419),(1311,8670987650769452613770),(1312,13355960682153648021546),(1313,396364600662482970),(1315,1094503917638443208),(1316,70374851567638),(1317,19193348113),(1318,157244794028054),(1319,73450951463264434129682626),(1320,1035925232752582790),(1321,139102986313901),(1322,576517383058546710),(1323,132503165083816),(1324,130307027828941),(1325,3514711),(1326,576509136654090295),(1327,126456320491622),(1328,8781713157805590659281),(1329,82209907541635740163252238),(1330,576491542320398358),(1331,4722911466257004249113),(1332,70374582853649),(1333,282281160218219458583758716934),(1335,13208413754460270772294),(1336,616568194867789439816921628840),(1337,2434166482744992868098160277864488),(1338,139104530301141),(1339,19109680895795185690677187267669344262),(1340,100617260703910),(1341,8486331036855090659496),(1343,9187550532427432263849),(1344,122607291908238),(1345,15772475614),(1346,11585037213481465954351),(1347,1396163716999209010),(1348,136905573990583),(1349,1949913),(1350,576510784042360857),(1351,9187577558973266985127),(1352,76171514204273412018733223),(1353,12507189738243388162054),(1354,1949917),(1355,43985431379985),(1356,8966176092743834116266),(1357,4722911482202137485337),(1358,62127373238289),(1359,1288079527045734425),(1361,136905573990589),(1362,139104060407995),(1363,3122383375952297372136621685297776514333548554),(1364,1932092074401251350),(1365,1035947767103152199),(1366,70374582853646),(1367,1139531665762640045),(1369,14630215707),(1370,544983389170769934),(1371,70374851321870),(1372,8590147601),(1373,1040428282691272873),(1374,1558314196654506013),(1376,3039579),(1377,9335169527061367455956),(1379,8892380098803105546409),(1380,103366643761299),(1381,1139543212648112304),(1383,1094503917571096749),(1384,222108463186019),(1388,1071983720075436198),(1389,139100771664026),(1391,8929066404872709161106),(1392,29058318350),(1393,8929224051753676865738),(1394,157236269916174),(1395,101167351947411),(1399,70729097265498520244568235),(1400,623994324130717185556325417147),(1401,129205167038618),(1402,1135039612953878729),(1404,10134487054),(1405,9335169527061703000269),(1406,73148646162831085275332746),(1407,73148646162831639393763532),(1408,9187568540228267884738),(1409,1094477526137757862),(1411,8929291606847666217165),(1412,1085464278964994216),(1413,136901815623856),(1414,71939646596776408078729384),(1415,599232499111764944048062873734),(1416,1094498968963309715),(1422,119855357845518),(1424,1139539913106481325),(1425,1089974476467519658),(1426,1090000867967975594),(1427,623997044361407791259610415304),(1428,9335169526511208620205),(1429,576524531696156754),(1430,1121523865061089449),(1433,873796744135131270),(1434,1058449279075893421),(1435,8191345281055344517259),(1436,16174686379),(1437,139104597278893),(1438,157233853972505),(1441,1094478076094898330),(1442,9335169527061702738093),(1443,102816686645402),(1444,12322934004626560786446),(1445,282282369181081190045405478946),(1446,747788930603473929464065679374),(1447,19194404878),(1448,71939757254709658328088714),(1449,13208386729564038815814),(1450,8966135548799832473746),(1451,139104597401773),(1452,1080994218401956011),(1453,16175055023),(1454,139100771729578),(1455,157236001693710),(1456,1040432681274695830),(1457,1288079527045980215),(1458,132506990731433),(1459,1094477525197996179),(1461,71939757254718454555435178),(1462,5132066197012267425455825563115708),(1465,109420847483397314911485994),(1466,76473708765688922161774764),(1467,12618090910408166268950),(1468,9335151500016058122428),(1470,2089335797133173826439968242941962),(1471,1080966169043017775),(1472,111829918476942290041921591),(1473,35063091929836597465554958),(1474,252231819058159630),(1475,132503702012077),(1476,594281949060773415427844055054),(1478,134706416558269),(1479,9335169523209788121261),(1480,1071983720074961031),(1481,1139547611231699154),(1482,1139547611231617081),(1483,9187564047074940698790),(1485,170158963913317241869693041469126936248326),(1486,8966171584196203208917),(1487,16616688715103144019930474951534026758),(1489,1071985919098724522),(1490,62127104802833),(1491,1139547061408858300),(1492,837731657795977242),(1494,1135043461848514738),(1495,1053968763756142663),(1496,8590319638),(1497,70372435369998),(1498,1504258906229702670),(1499,70372435550233),(1500,13577380161131920097297),(1501,4722830383871055749134),(1502,8486321977422925709326),(1503,1540279456911474743),(1505,76171219038350535755694252),(1507,1071983720075149446),(1508,8966189605742276296870),(1509,8966189605742343676070),(1510,9335151511563211866284),(1511,1071958427885191337),(1513,9335142475223409205418),(1514,9335124487216131694765),(1515,1139539913509036205),(1516,8781492448434943377550),(1517,15772401839),(1519,8892402627796895547568),(1521,25577393810344079191474197003519500690074068238353),(1522,1504261105521393678),(1523,8634076146023963771018),(1524,8670987648018593210506),(1525,1058473471284658342),(1526,8929070911221920907410),(1529,16175194339),(1530,1139547611231781052),(1531,8486321992267675230262),(1532,247615514129579596624601300998),(1533,623994626140594960057253593254),(1534,8781483441785578791054),(1535,8781708649256550097071),(1536,138553297944777),(1537,157236001693713),(1538,1071984270166507591),(1539,1085496717980590253),(1540,8744797145060078903469),(1541,1139547611231650008),(1542,8781704123665549222057),(1543,13577348635934797389872),(1544,134705611301043),(1545,139100771778736),(1548,111612913737874),(1549,74962293209714411527602344),(1550,1139547607473193129),(1551,8892330563606056435906),(1552,247607957310063223079140941863),(1554,1558304301117038618),(1555,13355929156955920621615),(1557,981901281160921287),(1558,6863017556168821358738),(1560,1121499123834814637),(1561,1116994968142667834),(1562,1116992769119412278),(1563,9150242661980829327447),(1564,136904768684215),(1565,100954456558775988602462255),(1566,1135035757280059467),(1567,139100570378413),(1568,1089973376754573478),(1569,76171514199768713148104873),(1570,91277773661069779199713294),(1571,8634098640380251963559),(1572,133603750527158),(1573,132503366410294),(1574,100059517992987),(1575,12483518599),(1576,1002761658176755697778466242579),(1577,13208386729564038815782),(1578,1116996073896149165),(1579,71939831077705953421156518),(1580,1121530461325639863),(1582,13208337187767973240879),(1583,1135033558256771143),(1584,101167351849095),(1586,22951780374),(1587,71939794188743396533059756),(1588,10035389090457605701639),(1589,76473450493254742402875596),(1591,138555110064257),(1592,136350985945208),(1594,1630361895557619754),(1596,15503941807),(1597,828762948696924329),(1598,120960977551514),(1599,6936818046562217574567),(1600,8781501462231469383848),(1602,139104060399803),(1603,1139543212648267963),(1606,16175194158),(1607,1139543211641364653),(1610,623994324130726197704858771626),(1611,73450729886136926427553966),(1612,104581381609640741120475162),(1613,3813556050980778230162225634697355),(1614,11544101031),(1615,94569275646086),(1616,102816686661805),(1617,138554908754131),(1618,133048558297169),(1619,15906201768),(1620,1117012562744901725),(1621,846777896760860839),(1622,2332722233172369314840953806209030),(1623,9150404784419448447030),(1625,136901815558313),(1626,12618090910408166268953),(1627,136351656386614),(1628,113643749955257346237980728),(1629,8670843516337842946223),(1630,76171182131326297667141807),(1631,596759038655833440422230089894),(1632,3166841946425577600608726120151796729356886022),(1633,15089733908563463725062),(1634,85837127731351193309552651),(1635,1010189298486272970121208676377),(1636,15680295474736128458800),(1638,1094477526137757831),(1639,828762948294205575),(1640,103367622207080622914215958),(1642,9298262511619103187123),(1643,846779546565165203),(1647,76171182144862937689759914),(1648,1040432681274671254),(1649,842274297401966763),(1650,130857387262120),(1651,9298280542513910964393),(1655,1135044011537268920),(1656,1135044011537260713),(1658,11437499272096421175318),(1659,70373710807054),(1660,576524531696025650),(1662,11544125608),(1663,128650981490777),(1665,450583),(1666,157244792987662),(1667,8633913996085943459883),(1670,12482723863),(1671,1490967),(1672,126450682748951),(1673,1035858154019414039),(1674,3948013091778749390865),(1675,11544100880),(1677,3800277003555106373646),(1678,3800277003555106373649),(1680,128649974374415),(1681,36574249204354883732578321),(1683,9150620988537844391975),(1684,10552591572333918765103),(1685,157236001693743),(1686,183623408468015),(1687,1504258906229653551),(1688,1396163716999208998),(1689,1288061932712206361),(1691,136901480038566),(1692,136904701575337),(1693,26391433494550),(1695,19193520150),(1696,100953940049925980071526414),(1697,102266796662923),(1698,11879653422),(1699,136355549028477),(1700,1076485117055426698),(1701,157233317101585),(1703,216198623187353617),(1704,74962256293718160435437736),(1706,792729753094307879),(1707,9187527987487635800118),(1708,1040455773703159951),(1709,806175123316088846),(1710,1094498968896159890),(1711,1396207697397170198),(1712,9187573055923462742210),(1713,173174826385422),(1714,1071953479478657070),(1715,391843957598208026),(1717,4827792911429812183138106617438374),(1718,589330189383521995011975905449),(1719,2213875024314650247182),(1720,414381199000559638),(1721,4722884447410435317786),(1727,1139547611231649980),(1728,8781492447334156582958),(1730,9187573052623585460403),(1732,157233853964305),(1733,12214042647),(1734,12765709912188457246749),(1735,1121523314097250473),(1736,1425423),(1739,6715006686787539238926),(1740,157236001628185),(1741,13356005721448725102683),(1743,119859318194344),(1744,131948911910927),(1745,252231818252861462),(1746,9335169524304802873450),(1747,1062978719642386600),(1748,136905573605465),(1749,806229551289401399),(1750,101167352086696),(1751,1292565532004139034),(1752,183623811121199),(1753,131956025983003),(1754,29059407886),(1755,216198623455821838),(1756,238050374557710),(1757,1117024664687747178),(1758,1117024663614005338),(1759,2029353540382831616014),(1762,119858981978135),(1766,14631002247),(1767,1139547609419653304),(1768,4496506894),(1769,1040455773703315625),(1770,1071983720074887207),(1771,7017998479299053705291418459914246),(1772,11544100892),(1773,126449676247068),(1775,131952939434096),(1776,111829881506892948957519927),(1777,539769061058762446553242501160),(1778,76171219038350535755800752),(1779,71335294344913888814252206),(1780,1099011914909302966),(1781,71939757254715156825915562),(1784,75264598465117808737321139),(1786,11879669928),(1787,108203104088588605979025455),(1788,1080990363064148070),(1789,139104463233197),(1790,157234122432526),(1792,1288155944111005743),(1793,1053910490579599466),(1795,1117024664419311718),(1796,139103456174248),(1797,1139547057851531384),(1798,133605293916328),(1799,1139543212446843053),(1800,8855491099955487432747),(1801,8670974137218704408714),(1802,12482469904),(1803,1080966168439021595),(1804,9187577555674530676905),(1805,139100771663923),(1807,18136064257741206342279182),(1808,1080990361923018823),(1809,1288165845084602459),(1810,1288077326143430681),(1811,157233317068817),(1812,1288077325338091537),(1815,157242376814606),(1817,1080992565912363066),(1818,481935743770640398),(1820,1139547611231256744),(1821,34759975017706603029930001),(1822,623987670832311148460646981657),(1823,76473450479738993033724076),(1824,1035927973007777808),(1825,1135044011537268919),(1826,166029477404710),(1827,9298212957725321977899),(1828,846779546028277914),(1829,1080994214576505000),(1830,9335151511563211866289),(1831,76473745663680668939780263),(1833,8486349051803691532462),(1834,157233854144537),(1835,9334894775594703487126),(1837,1288161447038025775),(1838,9298244511517399376041),(1839,1414180314800414770),(1840,8855473083357954695207),(1842,119859250151451),(1844,1090000315997306989),(1845,9298280537562417651881),(1846,252231818856939545),(1848,109416420733194532735541276),(1849,133048557756431),(1851,1053939631262097546),(1852,1288161442340200495),(1854,76473708774696121416507574),(1855,1080963970825109530),(1858,76473745663680668939722921),(1859,27716345878),(1861,396364600662245401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c04a806f0a95 0xa1c14980bf0b1a 0x11450280f301de 0x186431a8629018e) (w 0x1ffa063c1350c6e 0x75428f8db70a92 0x1fa40a5821305c6 0xa1c14882930b1a)) (q (w 0x28144bd884b0f5e 0x18a442587af1032 0x25228fc1350c6a 0x52c5cf812303b6) (w 0xa5414980df01c2 0x2fc1c7891681bf 0x212c40c809301ea 0x2fc036812281c3))) (q (q (w 0x136c48b850503ba 0x2064295885d071e 0x3846db40f59096 0x147c06f80f50fa2) (w 0x18042fd86ed0716 0x11741f784d1018e 0x1b8c3148619092e 0x18d431b862d125e)) (q (w 0x1ebc40c81350c66 0x31bc3c483871096 0x219c6a380510be2 0x31e22687470ed2) (w 0x26c421086cb057d 0xd5406fc43f05b2 0x31a070c0f71b66 0x144070800107f6)))) (q (q (q (w 0x1d1c3b488671a8e 0x1fa2000cc6f089a 0x8bc48589331162 0x1082063c86716ba) (w 0x20c207ac41d1832 0xfee29481dd92be 0x38443e8852d03b9 0x23442f480c707f6)) (q (w 0x31e0d281350c6e 0xc5c4e98c7b0fd1 0x215442e87b9035a 0x212c40c852d0a56) (w 0x38420d6c22f030e 0xabc0d687d107f6 0xb6416e87ff1bbe 0x117406382c505c2))) (q (q (w 0x24bc46c8387092e 0x4d431b88d10c66 0x12120d6c76901c2 0x9fc06181530b4a) (w 0x5746d141dd8502 0x7743f482910192 0x3844294885506f6 0xd7c42587af1032)) (q (w 0x1fa406485a4862f 0xdec26a81dd0902 0x14b4295885510ba 0xabc11783170fa2) (w 0xb1417082d90ffe 0xd7c42587af1032 0x158c1638b4a83bb 0x1ffc12b82af034e))))) (q (q (q (q (w 0x95e117884b0f5e 0x325c2cd8dcd01b1 0x1f440ab825715b6 0xa0c6dd80af0a56) (w 0x1214240815309aa 0x21540d28c6f0f12 0xa0c06185a506f6 0x212c3d7881904fe)) (q (w 0x219c3b487890e8e 0xb9c1af8c6f01c2 0x2d7411d87fe82af 0x25ec1178161035e) (w 0xa4406489331b46 0x1e2442587af1032 0x38409a86350c52 0x40d6835f034a))) (q (q (w 0x219c6a380510be2 0x113463787470ed2 0xa1c2d1897a835f 0x212c3d7881902ae) (w 0x26d40d681dd06be 0x18cc46c86350c52 0x1442f880e1026a 0x1da4433844d1a8e)) (q (w 0x6bc3f487470f12 0x55e637800110aa 0x55c0a9837b0909 0x212c3d788190b4a) (w 0x18d44da86290f12 0x6b41af80e1026a 0x351c02885f10002 0x31bc3a3876910ce)))) (q (q (q (w 0x1da42118855089a 0x143c2818b5682af 0x27b212bc599035f 0x20fc21f841d0d96) (w 0x1f44708834516ba 0x55c294852d10ba 0x1e240d6833d03ba 0x26d4314863311b2)) (q (w 0x17c407081350c6a 0x1da44338d4700a2 0x6942268c6f0e8e 0x14ac6dd41578002) (w 0x1ffc0d881b70fa2 0x125c22e80c705b2 0x24bc000815700b6 0x17c407081350c66))) (q (q (w 0x219c6378d4700a2 0x1da43a3844d070e 0x2fc1e381248003 0xd74191840700a3) (w 0x129406583e9110e 0x190422e883107de 0x212c40c85c9092e 0x16843b483871036)) (q (w 0x18b43a3806b0002 0x18d44788633125e 0x11343c480fb026a 0x11c0c78094818f) (w 0xb4405f889317c6 0x20640948125059e 0x1f42070c84b0f5e 0x21744af81b50a5a)))))) (q (q (q (q (q (w 0x384218883f01ba 0x221c1ae839f0646 0xfbc25280cb07d2 0xe1c40d845d1062) (w 0x1ac319805d0c5a 0x186431a88f10c52 0x3ec09a863711a2 0x2c2c3f440dd8bde)) (q (w 0x3a404a87c90426 0xe2c070409581ce 0x8bc41880cb012a 0x27243ff8321057a) (w 0x49441f82c5059a 0x374213840f0252 0x206c2f780c710d2 0x24bc31680010ed2))) (q (q (w 0x18dc30c86350c52 0x4d4319805d034a 0x3ec226874700d6 0x191c41f40dd8f12) (w 0x382073c40f01c3 0x1e2407d80e70862 0x20fc24d85e481c3 0x31c225845b1062)) (q (w 0x3740708869092e 0x3ec09a8633125e 0x31e0008789089a 0x3761948323110d) (w 0x3bc1f4809100a1 0xe2c20380bf07e6 0x190441880cb01ba 0x1e243a3884b1032)))) (q (q (q (w 0x18b400085a10ed2 0x18d447886290c66 0x3ba070c44d026a 0x117441883ef0196) (w 0x32c1f980ee81cf 0x494048883101d3 0x1d1c094c433017e 0x18cc31687690f12)) (q (w 0x113409a86350c52 0x112c4e480e682af 0x2af42e2883f0976 0x3b41f783df050e) (w 0x39e065881b01de 0x24409285d10245 0x257c2fd80bb01ce 0x245c3dc8831062a))) (q (q (w 0xe1c42587af1032 0x31c3b487890e8e 0x18a4319892f0c5a 0x4d431b88d10c6a) (w 0x40708157089a 0x38606e8830818f 0x1134070838b018d 0x1d1a063c7690e8e)) (q (w 0x2e6c09540e18716 0x11c049809101aa 0x1f4421980bf01d2 0x14b42fc816310ba) (w 0xc544af8cc31506 0x18b431488d1070a 0x4dc31986350c6e 0x1ebc40c80cb01ba))))) (q (q (q (q (w 0x16843b487471096 0x17c4070878901f2 0x36cc225844d0002 0xb443094093818e) (w 0x24c41840c7859e 0x20c406585528127 0x112c212839f06f6 0x1da422680f71b66)) (q (w 0x1c9206ec093067a 0x32c745887f07e6 0x10141bd883101c3 0xd7c3b4884b1032) (w 0x1b22073c5630642 0x15e44f384bb0cbe 0x10342c88939073e 0x1004213883f1802))) (q (q (w 0x93c64b87e881d3 0x171417383cd0976 0x20c41f982871126 0xb3c07780ed0ffe) (w 0x24403682c5059a 0x2ec0628125024e 0x3a421f80e710d2 0xd7c3b487890e8e)) (q (w 0x18a4319892f0c5a 0xc8422681350c6a 0x10041c3845d084e 0x12ec5a9885481cf) (w 0xd344e3837b093e 0xc0c1af8405087e 0x18fa074c8650802 0x10342e483a705f2)))) (q (q (q (w 0x2194074883f1802 0x1684425881901ce 0x18cc497809306be 0x37409a8635136a) (w 0x11742138321089a 0x39e0008401070e 0x119c4dd818d10a9 0x18fc36d86cd0b92)) (q (w 0xbe431e840710ca 0x21fc42e83f30752 0xdec1a280cb1d16 0x39c225883f1062) (w 0x212c40c83010642 0xcf400085a10ed2 0x18d44da809306be 0x39e22680dd026a))) (q (q (w 0x1484045c44b0115 0x1b340c68467099e 0x18f4203863f0db6 0x3a2c1f783f305f2) (w 0x20c440d884b1032 0x3a642a85a10ac6 0xd3436d84610319 0x21fc1f983a90c7a)) (q (w 0x219441880cb1d16 0x20641c7837b01d2 0x1da43a383871096 0x24c1af80010b42) (w 0x37409a8635136a 0x3a642a80e7089a 0x1441e2809101dd 0x11a46ea4091817e))))))) (q (q (q (q (q (q (w 0x11401588650a52 0x27a41d48b89003a 0x1e2442587af080a 0x20fa015c8310196) (w 0xbe431f802b0116 0x3a2c43f83ef07e6 0x212c40c88310196 0xdec09a86351036)) (q (w 0xe1c07380e9071e 0x42d087690e8e 0x113406e809306be 0xe3c094867e8057) (w 0x1e243a3884b1032 0x18b4049835f0ed2 0x4d431a86290c66 0x1904348844d01ba))) (q (q (w 0x22e00085a10d0a 0x63416285670129 0x109c36d8cc5024a 0xfbc1f9845d0c7a) (w 0x32c0708e8b10fe 0x18b42d0884b1032 0x186431a89b50c66 0x1ac00281350c6e)) (q (w 0xdec418883f0896 0xe1c42a838f068e 0x3741af80010ed2 0x22c0158093089a) (w 0x2a0a002c7470f12 0xd2441f885d0896 0x22c0158005068e 0x5a46ef40058126)))) (q (q (q (w 0x31ba045c2d70057 0x6f463f4093853e 0x5a46ef808b085a 0x2566558cd68117) (w 0x377a05fc08b0505 0x3761058bcf03ca 0x3742f7829f00fd 0x37416c809281bb)) (q (w 0x2fc0e3808b01bb 0x20c435e88f281c3 0x44c41f8885068a 0x14ac3aa885d01ee) (w 0x244ed88651036 0x1d52073c0e10116 0x206c073821100be 0x22c0e380e10012))) (q (q (w 0x106c64d8ada81cf 0x38414280e70126 0x71c008808b1036 0x1ba42a04093817e) (w 0x87205fc5ef00c2 0x277c1ac8dcd0782 0x2f6c6ef851903c6 0x304c16c829d174e)) (q (w 0x1a8c4ed807f18de 0x92420d80bf0126 0x22c345881b0116 0x377a045c08b050a) (w 0x37415e4093853a 0x9e413b8093037a 0x2fe13f80938116 0x2fc0b4891d1bbd))))) (q (q (q (q (w 0xb6463740bf8126 0x23e2f7852d011e 0x9ec047841b0415 0x22c3d6881b017e) (w 0x17c20d8208811f 0x17e16082bd1036 0x2ccc01a84150411 0x23c15e827b00be)) (q (w 0x17e045881b0f5a 0x5dc37886c913ed 0x23e0e381c91606 0x6f440d89570d59) (w 0x80c13f40bf80be 0x17c04982b5017e 0x22c01a83e2817f 0x83c491827e81bb))) (q (q (w 0x2fc06e80931036 0x5d404a86a281bb 0x24c0e380bf01ba 0x10a441f409580be) (w 0x2bf44348c6f1062 0x92415a82bb16ea 0x2542f7820504fe 0x71c42e808f10ca)) (q (w 0x22c02f81c9037a 0xac13f405f8126 0x3284045881b1666 0xad4104402b8126) (w 0x9fc386841b1966 0xac005803b006a 0x24c045881b1942 0x1a84045402b80be)))) (q (q (q (w 0x290c3f5402b8056 0x7ac2f18a14806b 0x53c28a895480bf 0x1cc4148874a8117) (w 0x24e46d86aa811f 0x3341f588ed19e9 0x3f46b1409587f2 0x11b44ba40bf8d56)) (q (w 0x38601c886a81bb 0x39e2fa85f310ca 0x2f9a074c8cd10c9 0x3b600881110ee6) (w 0x39dc0e88c3104a9 0x2312077c2c1057e 0x22b2094c0a1033a 0x724295820d032a))) (q (q (w 0x35c2288b5e8257 0x58e338828082af 0x132418183390d39 0x27420c6c24b19de) (w 0x14ac5ff41ad8a0e 0x80e12480d883bb 0x80c630827b1501 0x2f54068421184ee)) (q (w 0x12ec2e4800d08da 0x171466a84c5097e 0xc0418184a50b86 0x17bc101800f0496) (w 0x323c1f240d184ee 0x674483424f9642 0x93c38682799826 0x93e13b800f11c2)))))) (q (q (q (q (q (w 0xd5c25e846d15e1 0x33545a383050e1a 0x9242df8535022e 0x93c677844b0bde) (w 0x9dc125820301a2 0x1d0c121879c859f 0xb46429885b10aa 0x17d43b789fb106d)) (q (w 0x1cca17cc3910dee 0xc5e3a0873f1706 0x1e24191cb89107d 0xb4418b82f910d2) (w 0xc4043830f0b0a 0x127422585bf0a6a 0x33bc24f82cf08de 0x30c125822f049e))) (q (q (w 0x17bc101803d04f6 0x346068821104ee 0x328c1df83d10b85 0x106c67182088423) (w 0x17ac0ce8374849f 0x2b6c07784e31bea 0x138428e40ef8be2 0x17ac20e836f03ce)) (q (w 0x186c5bb8740859f 0x229c47880791152 0xc42f688df1116 0x17d4226851685a3) (w 0x38f43b742f981ce 0xb4417c886d106e 0x1542168c3ef0062 0xb461688b2711f2)))) (q (q (q (w 0x131416889c90841 0x390c10882b7097a 0x30c460982e70e1a 0x318412785bf0186) (w 0x3441248277001e 0xade125827b0406 0xb464348a9d0e99 0x29da17cc5f50bd9)) (q (w 0x23d41f481b50616 0x212c418881910ba 0x18d4478813d10ca 0x229c16882f90266) (w 0x11741f7813301aa 0x283419e836b06ba 0x3dc04389c9083a 0x6345a38a830976))) (q (q (w 0x390c1088a07001a 0xc42df801d0186 0x9240078c61049e 0x84c125827b0406) (w 0x84606882b704ee 0x27b421f86d1059d 0x34412485f10422 0xadc347824b0b7e)) (q (w 0x281c5a3800c8423 0x1a3c108811701de 0x924125824f056e 0xbc630800f04f6) (w 0x9dc0688203007a 0x3461898a36805f 0x2e5a077c447155d 0x2406c42038a4a))))) (q (q (q (q (w 0x1e5a017c249005e 0xffc6e741cd839a 0xa0c6708a908423 0x92c38682a119ce) (w 0x724275424f805e 0x5a414e806084ef 0x30c52640618446 0xade1a2867884f7)) (q (w 0x17bc6d682e5136d 0x6547428c40859f 0x58e061816285f3 0x21a43c480870645) (w 0xa840b88b02862f 0xc8e6b086a68543 0x1c32194c19719f9 0xa0c1408ca102d2))) (q (q (w 0x26dc0b488ae869b 0xe9e2c88e4c86bf 0x1d32049c0931455 0x353a1e0ce470cba) (w 0x1dfa1e6c73b1a1a 0xf7e399874f1c52 0x31c21e6cb7f0799 0x26221f2cddf0bee)) (q (w 0xfee14e814f032a 0xffe018898d0f25 0x23641b182c71cbd 0xea46b843639306) (w 0x8bc0618092883b 0x108e14f8d370506 0x31c4216c5f30f79 0xf7e6fe83de8863)))) (q (q (q (w 0x11460fd865b0c16 0x3432073c0e710d9 0x1b0a22dc13707be 0x229c682449781fa) (w 0x58e0b18a348937 0x394c64b8a070319 0x327a0c6c29f1616 0xbc13f816902ea)) (q (w 0x5d614f8ca1069a 0xbe69b802f0505 0x1234721434d853e 0x1a92268c29f1522) (w 0x348c41b442d885a 0x21bc3a6876f108a 0x14541b885ea89c7 0x13ae125873d05b6))) (q (q (w 0x140e3d681e110f9 0x2c42818d4913ed 0x226a281c0110f5a 0x4744e588910922) (w 0x92c0058503050a 0x140e2628a708923 0x2bec50683d515fd 0x14165638bde87ab)) (q (w 0x1472221c44315f5 0x2de228acb5917a6 0x2f2a28bc3030b2e 0xc14501451f8a52) (w 0x15062928e5c8a43 0x26e2191c94d0645 0xddc58345498a5a 0xfc615383f08a97)))))))) (q (q (q (q (q (q (q (w 0x9da06fc44b01bd 0xb6421642778faa 0x11262938448885b 0x2520a8c1510d59) (w 0x12ec28140958522 0x145628a851a8a07 0x32fa131c0cb04c5 0xbb4340451b8a4e)) (q (w 0x154e1768a768aa3 0x166a1b8c3db06e1 0xdec19543db8896 0x13c624584f08657) (w 0x16360e4852b0419 0x145a0c1c18318dd 0xbf450042ff85fe 0x9de1eb82768a2f))) (q (q (w 0x18ba2cbc52318d5 0x112c4a842fd85fa 0x59e08781668b37 0x55a2d1c30907d9) (w 0x1b222d2c31300f6 0x128437045bd897a 0x26c41e9857c8b7f 0x37322e8c2d9057e)) (q (w 0x112c60f462f887e 0xf444df85e48c77 0x10fc506859b07aa 0x13aa1e8c5a10886) (w 0xb645a28b8f0d92 0x37f407e8a0887ab 0x20da31ec08709d7 0x36d437544cb8996)))) (q (q (q (w 0x13e40f184d90582 0x17cc265876e8c8f 0x10fc225807f0997 0x8ac26185608cbf) (w 0xc1c57a865e8ce3 0x10f421d85f3104e 0x112c03f843f18de 0x1a9402f86708cbf)) (q (w 0x20d4189804c80bf 0x208c1cd8561093e 0x1fc637876d0452 0x154a026c43f0896) (w 0x27ec065887f0716 0x51c00e88350626 0xaf40da80f70226 0x1340f186470582))) (q (q (w 0x10c43b680870e96 0x21ac230805f134e 0xc4076859f1462 0xe6c430884f0f6e) (w 0x2bd436488590642 0x208c21e843b060e 0x1fc21f8c6f0cbe 0xb3431e401d8896)) (q (w 0x1e3400e8803131a 0x10fc018865f10de 0x1fc21f8c6f16b6 0x10fc63788cd0896) (w 0x221a00ec44b00fe 0x1ec18989fb1472 0x23ec026c859106a 0x1fc3b68c6f003a))))) (q (q (q (q (w 0x31ba02fc74b0896 0x132c225807f11f6 0x17e225807f00be 0x23ec1ea89a70c39) (w 0x3b602f82d90896 0x3bc5ae86cb1419 0x1fc1f28ca7171e 0x7455289b10896)) (q (w 0xf6a190c0ed00be 0xc8414e814d199a 0x37c089811101da 0x112c02f88e905b2) (w 0x385c20440ed803a 0x116c1e684510c66 0x17a401882c5010e 0x8bc365815302d2))) (q (q (w 0x3d414e82810506 0x17c00e80ed0896 0xdbc27089fc8223 0x9fc63e86cb0bca) (w 0x44406c803b189e 0x7422580f50be2 0x44614e80ed00be 0x44e088829d1295)) (q (w 0x44c13fcae70841 0x74225829d0222 0x44e2d380008223 0x252c225801d04fd) (w 0x143c28c835884ff 0x9fc17080170bd6 0x7422580110f9e 0x200a13fc11100be)))) (q (q (q (w 0xd542fb878d01fa 0x1d2c2fb87468643 0xc4c155883486df 0x89401889351c0e) (w 0x1b2c350828502a6 0x17c03f82e113da 0xf92112c44b01da 0x1fc2fb83ff187e)) (q (w 0x20c2142c05f0896 0xe7c3b488670e32 0x44411282850557 0x23c403d871d01ea) (w 0x292c31b88e50c6a 0x2a5c19e8c7d022a 0x1fc190811306de 0x9fc076801d0896))) (q (q (w 0x20d42fb82aa8223 0x4445418e070626 0x1c74525863511e2 0x9fc07a832106de) (w 0x74225807f0226 0x2c4457d407f81da 0x1d2a088c0f5141a 0xf44026c76d009a)) (q (w 0x17c03f871f11f6 0x1d92112c44b003a 0x9fe38c83e70626 0x1e843fa8965134d) (w 0x13413f882f1166 0x18cc31a88d911e2 0xce4707808708b6 0x270c01883ef0806)))))) (q (q (q (q (q (w 0x8945ce8b5b0c76 0x1c7c3648111073e 0x23a4076807f11f6 0x7600e844b00be) (w 0x89c2938b2906bd 0x17e263877e809b 0x1d843a089fb1075 0x2504399407f9052)) (q (w 0x17a076c7310e7e 0x17b455c88a701fe 0x1d8453487408223 0x2b9402f42259052) (w 0x89408880ec80bf 0x5dc28d40ed803a 0x210c06588708223 0x1e343a58861106a))) (q (q (w 0x132c13fc86f0eda 0x157400e8c090a16 0x31bc2f78455044e 0x184218428581da) (w 0xa1407684cb1046 0xaae363843080c3 0x31bc113828500c2 0x31ba030c45501da)) (q (w 0xa1607684550556 0x31bc172822b1b59 0x130419542ab81da 0x21fc3dc89b50752) (w 0x3fc4fd83130c6a 0x20d442180cb1b32 0x1db43c6874b10b2 0x132c41087b7109e)))) (q (q (q (w 0xaac2af8285093e 0x11542f78c6f003a 0x3b40308031010e 0x210c5118860850b) (w 0x2012155c86f0f1a 0x218c07389a31162 0xaac2f9884509c6 0x277a155c92f0dc6)) (q (w 0x18cc09a845b01ee 0x78c28581eb0556 0xa14114855d09f2 0x11540308031010e) (w 0x3b4637801d0bde 0x1e3c131883680c3 0x2112142c86f0ede 0x101a155c8430be6))) (q (q (w 0x1d2a195c42f0856 0x9fa19cc74d0be6 0x18463785f3119a 0x132a13fc0ed003a) (w 0x18413f886f11f6 0x1fea030c0ed18de 0x1b8c46c885302ce 0x59e31b88e50c66)) (q (w 0xd143b38cff1d15 0x20ba13fcd2f0626 0x59c13f87f5150a 0x160c4fb8031045e) (w 0x17c45f985270a4a 0x18cc46c80ff04ca 0x59e572863711a2 0xfe406588fb129d))))) (q (q (q (q (w 0xe7c0b388330ed6 0x59e572863511e2 0xd144178ab50ecd 0x18cc49781670822) (w 0x376a0b3c0ff15ca 0xfe42f888870a4a 0x2aaa13fc77f0e9e 0xfe42f888870a4a)) (q (w 0x9fc0b388290ec2 0x135c0ec836682cf 0x1b34376846509ba 0x2a5c1c58091080e) (w 0x10dc04f81248123 0x378c36085fb00da 0x202c3d1867f122e 0xe945cf409f9072))) (q (q (w 0x25ec149809f00a2 0x17dc04883490682 0x281441c880b0f46 0x2d0a028c3f90196) (w 0x3dc55987f705b2 0x18b4371862900a2 0xc4c18a86330c6a 0x2ad444381370616)) (q (w 0x20f442083f90196 0x20a43b087810e82 0x14603085c9003a 0x10bc4758091072d) (w 0x18b41a289d70a02 0x18a431986e3125e 0x24607f8dd10c6a 0x44204fc2d91161)))) (q (q (q (w 0x1ff40d880310442 0x1ac2ff81a5013e 0x2fe44b3838b13d2 0x21243a2885f10a6) (w 0xc4c18a80910f56 0x1c6444383a10616 0x17dc2e483f90196 0x3fc31a88f10c6e)) (q (w 0xc411088e28123 0x1d9403584170bfe 0xc541d589e9122e 0x10bc215838f0626) (w 0x275c54b87b90822 0x1d9c3b18731068a 0x24bc31b80910ea2 0x3fc6e886330dc6))) (q (q (w 0x13454280308123 0x11e436489f70fea 0x191400180a90632 0xe3c1cf89170e42) (w 0x1ee4208842f0856 0x20bc1a289d7152e 0x24439f882b1066 0x11542f780ff1ba2)) (q (w 0x17c319892f11b2 0x74030816700a2 0x1b0421c8e348007 0xe2c4f4867f021a) (w 0x221c4b380210616 0xfe406583450742 0x1ccc3a78787156a 0x1dec3b887830efe))))))) (q (q (q (q (q (q (w 0x18dc47888d10006 0x1842e4805f0c6a 0x61442e400380a2 0x1da43c488310002) (w 0xe2fb80510006 0x1ebc1fc80cb12cd 0x17dc1b787691096 0x25840948da6809b)) (q (w 0x141c466844f08aa 0xe0419e804d0a46 0x2a542f5405180c2 0x284291850705c6) (w 0x24603083870226 0x1a6c4538ae5098d 0x369a028c09100a2 0x11542f5812905ba))) (q (q (w 0x20c428388cd089e 0x24b459c80a0813f 0x141c2f8807f08aa 0x14441f88410a46) (w 0x740018091013e 0x2172001c5f700c2 0x66d98001056e 0x746de80511061)) (q (w 0x2d946d340518bee 0x258c2cb846d119a 0x742cc80510a0e 0x146001856300c2) (w 0x1e946ec82630ea5 0x254c620407f8f42 0xa744d3822b05b2 0x17bc22a8dfb00fe)))) (q (q (q (w 0xc2b18061003a 0xe0c55588288123 0x98c41e409f85f6 0xac40d9882f0ece) (w 0x1ad427c8ab31ce2 0x158c22e83ef13c2 0x15840cc8c408223 0x27c1c381110bc6)) (q (w 0x18dc46c86e311a2 0x23ec00e845b0c66 0xb14115829d0122 0x269c16c84750062) (w 0x144001856300c2 0x18400e8dfb00fe 0x36f2001c0030ac6 0x17dc02880030002))) (q (q (w 0x8644654001803a 0x54c0b480c30062 0x397c1178a790502 0xb641708e0b1006) (w 0x23643a58061058a 0x210c3c68ae50c66 0xe0008867003a 0x381c23e84f90a89)) (q (w 0xdd438581fb0bd6 0xc24111819d0062 0x2b3c32540518426 0x1841168df504ae) (w 0x2f6c10f82ce80ff 0x264021805100fe 0x182441182e70426 0x2b9431b88e50c32))))) (q (q (q (q (w 0x2a7419e8ba50226 0x219c3c88dbb01fe 0x1e343a5801d1086 0x14600180610002) (w 0x2b3c70389fb1069 0x1db4028829d18e2 0x3fc54e833d0226 0x210c43387911b76)) (q (w 0x43c6874b003a 0x1fe14e8c7080a3 0x52c06282390c21 0x10ac08f832b13aa) (w 0x11c03687051bae 0x26404b801f0092 0x166403f82e70426 0x36ec001805110d6))) (q (q (w 0x44c3c88a9d174a 0x1edc410806110ce 0x3fc3a5876d109e 0x18dc30c8633125e) (w 0x4421878d15ca 0xe3c1954003803a 0x3fc1a28e35152e 0x113c1cc85ea803f)) (q (w 0x369443085230be2 0xc2988641003e 0x210c57286331306 0x2084427878d0e96) (w 0x1842e4801d0002 0x4444805e8003 0x6000801d044a 0x28409482291c19)))) (q (q (q (w 0x17c06587608007 0x5dc045401d826e 0x89c4ab89b7041e 0x1cdc076836f0a4e) (w 0x4039808700f6 0x1ec68b400180c2 0x200c2f98804803f 0x17e0098e1280a3)) (q (w 0x1d0441f8b491075 0x17dc3c440619052 0x11f4703407f8f1a 0x7ec27c85470a8a) (w 0x182447284f30f6a 0x36dc31b833d034a 0xe4409a8a9d0e3a 0x17dc401408b8432))) (q (q (w 0x54c01740918ffe 0x84c37781fb0302 0xb7461f82e70062 0x2860a78001053e) (w 0xa0c6208a290e99 0x121422f8153069a 0x2ed45a4853b0902 0x10146dc869b0dae)) (q (w 0x414f83130bea 0x1d341c889fa81db 0x182088c5f50ede 0x1bbc34c8181190a) (w 0x2841738e4b0cb6 0x3b408882dd187e 0x11e4000829f029e 0x66460e8c408143)))))) (q (q (q (q (q (w 0x171448d8d17033a 0xe44398888707de 0x8b2076c001053e 0x395c667819507c6) (w 0xa7c0178c1305b2 0x27ec68b411f8002 0xa7c17c41258ea6 0xfbc1f541298002)) (q (w 0xa0c62080c31236 0x7ea0b3c001053e 0x5a424280310a7a 0x47c092816702a6) (w 0x1a5448288f1136a 0xc4c0768bb50d36 0x286050811101db 0x101c14c83f301e1))) (q (q (w 0x18540a580bb0cde 0x1b6036806f173e 0xa8428f83c10061 0x33c433e84bd02e2) (w 0x1d3406584b70f7a 0xa7c413885b0ede 0x44605085f50002 0x12f44b38c7d1075)) (q (w 0x1f0c08a83ef08ae 0x1c3412686a11236 0xa7c69b82831882 0x5a401841258002) (w 0x54c64e81fb02cf 0x31f46a0883a830b 0x1d0c1c88381067a 0x316422b84bd0a2e)))) (q (q (q (w 0x246c3e18115001e 0x93435080d90b22 0x34dc1418c410e1a 0x18dc47288d1030a) (w 0x414f8137023e 0x12f43e18630830b 0x59a112c001053e 0xcf40c281250432)) (q (w 0x1d941c88a9d0196 0x1d0c42389590f4e 0x2092c11f044a 0x496092818592fa) (w 0x442094c2250251 0x7ea088c0a1024a 0x2b6c0a980f7117e 0x8e6000829f005e))) (q (q (w 0x7ec32d860b08b5 0x2fd411c8c4102a6 0xc4725821303be 0x53c16e8c3f05ce) (w 0x446000829f0222 0x9643018cc701e1 0x3f416382af046a 0x162a05ec0bd0196)) (q (w 0x2014017893702a6 0x1bc035806d017a 0x239404c8097008e 0xc2c46c86290c32) (w 0x18cc31a8637062a 0xe4425b8137135a 0x216c3b7874d0196 0x20943dd8851104e))))) (q (q (q (q (w 0x168413280a10222 0x11e2fa8001053e 0x171425d8dcd14a1 0x12941838adb087e) (w 0x8440f381df0bd6 0xb7461f8c1301de 0xbc4048837023e 0x1ae2fa8001053e)) (q (w 0x79c0188bf51699 0x84c000829f187e 0x1b409487a080db 0x1fd46fe863711ca) (w 0x286023806b05c6 0x145c0e982090a5d 0x31640048c610be2 0x164408580d90a6a))) (q (q (w 0x34dc1418c41015e 0xb740c28225053e 0x1142057c0011616 0xc439f87f50432) (w 0x614057815302d2 0x1ac0508b0b05ba 0x17d441b8001008e 0x30fc6c84047808e)) (q (w 0x59a035c001053e 0x7c09480af010e 0x17d41ca806b003f 0x1ac0ca861c8143) (w 0x28401783951826 0x414f85f5008e 0xb9c0368184808f 0x612035c001053e)))) (q (q (q (w 0x20c2035c06b05ba 0x28642a806d976a 0x2394468806b044a 0x113437a80050c6e) (w 0xf8409a406b808e 0x16842fc8769026e 0x182c2e487af1032 0xac01881fb0cb6)) (q (w 0x11c226802f02a6 0xa7c0358c130426 0x13442f8406b8002 0x3dc6d9811d0896) (w 0x4dc09a802f0186 0x1ec000829f0dea 0xcd448740bd8e8e 0x36cc0178c7d168e))) (q (q (w 0x414f80f706aa 0x18dc4688381067a 0x143a3807b017a 0x22da088c04700d6) (w 0x84c6188ddf00da 0xac0a9803103f6 0x414f8265005e 0x259c20f883e80db)) (q (w 0x36441880ad1296 0xa7c1f7845708a6 0x1d1c3d7884b0002 0xfec0c240ad8186) (w 0x239403687ff0846 0x2f431b88d110d2 0x1ac002874700f6 0x162a08fc001008e))))))))) (q (q (q (q (q (q (q (q (w 0x2820b3c213043e 0x13c2050c00502ee 0xc453d8e11091a 0x59c58581eb0142) (w 0xec05685c5023e 0xfec11781a50502 0x108c35582b102a6 0x44403687ff059a)) (q (w 0x23944688381067a 0x2f4319863711b2 0x21a4002874700f6 0x11c000829f00d6) (w 0x1e3c2fa87888077 0x1e14076877e808f 0x1ccc03d818502e2 0x1ae2fa803b0f1e))) (q (q (w 0x84c69d80cb0efd 0xb7461f82e70062 0xa7c3a7878f00d6 0x17d40a9803b0002) (w 0x2fd2035c03b0f12 0x30fc62082e71c96 0xd3414f814f05ba 0xc4c092406d8002)) (q (w 0x7c1c886e50efe 0xec03687890e66 0x1ac14180c3069a 0xec0238001053e) (w 0x1e14049885a803f 0x1ae51d873e8077 0x7c0358a5514bd 0x1ec2da406b87de)))) (q (q (q (w 0x2ae439840938e7e 0x3d40498ab30196 0x2a44547824d0aea 0x30c1408283045e) (w 0xa7c22b845300d6 0x2035c001003e 0x32c01d40939cd6 0x3f4263403b8eca)) (q (w 0xa7c44281630c16 0xea050c2c50002 0xcf404383df0286 0x140c1178c1109ea) (w 0x79c10f80310a5e 0x17c405082e703be 0x7c04984c9030a 0x414f85c51512))) (q (q (w 0x9ec141403b80d6 0x182c44b848502a6 0xa7c18988851442 0xec52f844b0002) (w 0x1ac2e2849f003e 0x58a01dc001053e 0x1d3407e806b859a 0xa7c44187330127)) (q (w 0xee000801f0076 0x34343fa87990f51 0xec39d87fb00f6 0x21a41aa806a8077) (w 0xec035c7890ffe 0xee00f8001053e 0x400f829f00d5 0x18dc463803080d7))))) (q (q (q (q (w 0x108c6fe815302ee 0xa5a050c07b0002 0x182401889b30426 0x131c3c386370bae) (w 0x414f80a10efe 0xecc3c740a18722 0x2be45b040a18142 0x3b6000829f015b)) (q (w 0x54c28f84cd0881 0x8643268451093e 0x1ec05080ed0062 0xec000801f053e) (w 0x1ff2050c06b0722 0x116c54186371992 0x193424f8c3908a6 0x20141c8801f0062))) (q (q (w 0xa7c03587f3096e 0x2b403d803b0002 0x414f80a100f6 0x1cea01dc03b003e) (w 0xa7c01d87330126 0x1cfa01dc001003e 0x21c398801f155a 0xec01781770e6e)) (q (w 0x612035c001053e 0x30e41ec8cd5123a 0xa7c01781710b82 0x2ee405e40938002) (w 0x196c329860b0de6 0x1ac0a9801f03f6 0xc40438093093e 0xa7c01d802f02ee)))) (q (q (q (w 0x30c40c2406b8002 0x84c03540938002 0xec01781710126 0x632035c001053e) (w 0x1ac01d800102ea 0x36424885f08143 0x664596828108a6 0x24c667824f1522)) (q (w 0x1ac05082e305ae 0x414f803b005e 0x21c00f8af88077 0xb740c281690062) (w 0xec60980af1616 0x2c72035c001053e 0x2c3c39780b31382 0x21c1e6806b0502))) (q (q (w 0x5bc018840108a6 0x393c0cc8169165a 0xb74057818502a6 0x7c14f8b0b1826) (w 0x602035c0010076 0x1bbc0948185187e 0x17aa049c001053e 0x79c56d8a510c5e)) (q (w 0x6540c28df5187e 0x1ac049802f05b2 0x1ae000803b053e 0x115c2f8848d0b89) (w 0x5dc72585eb089e 0xa7c01782d9032a 0x24e035803b0002 0xc4109801f1205)))))) (q (q (q (q (q (w 0x1b411640a182a6 0xec04981290142 0x1b461f818480db 0x414f80930252) (w 0x8940c2406d8076 0x1b45858c1305ba 0x414f803b00d6 0x1ae34b8b488077)) (q (w 0x1b604380fd1191 0x601d804f0001 0x4aa01dc5ef1421 0x1522049cbe9132a) (w 0x286603805f0972 0x2f5c25a8d431759 0x17c6a881bf04ee 0xb02050c4690142))) (q (q (w 0x2b62f78a3f1326 0x2be5598a091a09 0x4d205ec1bf0969 0x22206ccd051cca) (w 0x1dda076c00b0022 0x30f4422411181fe 0x1da446987e8823f 0x15740ce8558824b)) (q (w 0x6243ec41298bde 0x1cb20a1c7e10fce 0x58e4d882d90ae6 0x4aa0b3c1a10abd) (w 0x5a609b803100e6 0x17bc3648c471ad5 0x13da0b7c223029e 0xfb20bac4ed194e)))) (q (q (q (w 0x1f920bbc27311da 0x402a418581ae 0x6361cf83e88313 0x612112c4a50b89) (w 0x6161f483e70626 0x1fa43f28c0f0fd9 0x8e610382c0846b 0xe0a126c5b70afd)) (q (w 0x2a7a127c087188a 0x1e443f3425793f2 0x98e3f487770e72 0x1afc3f980870935) (w 0x1f141a2840b13d6 0x109c2c285f10a5a 0x113c40b843f101a 0x9940f283c284cb))) (q (q (w 0x20340ef88090752 0x7945fa881f087e 0x111422381e7060e 0x204a132c4bb14a6) (w 0x207c40b880913ba 0xc213bc49f101a 0x1afc453821f1c02 0x127c1a289dd0816)) (q (w 0xea4529842704ca 0x41416087fc84f7 0x2f4c694427f81ee 0x1afc10f8031114e) (w 0x9fc6b9840d003e 0x77c1d4827b0f0e 0x99413b88e1097e 0x10fc0f281e717ea))))) (q (q (q (q (w 0xc213dca53084e 0x1f846e287411a3a 0x9fe109801f043e 0xa063c08e250ec1) (w 0x179c59185b9005d 0x120c0a982810fee 0x17b451088a7112e 0x2fd424f81df04fe)) (q (w 0x238425f81e503ce 0x7940f38bf504ee 0x99441d8461084e 0x294c21f827b107a) (w 0x4145e98800805f 0x1aec510840f003e 0x23446528364803f 0x109c0ef8345003e))) (q (q (w 0x1e2c21f884110ca 0x2fd442b885f14a6 0x12fc01781e503ce 0x2fd4132827711c2) (w 0x109c21f81e503ce 0x7ca00fc18914a6 0x41420686bf114e 0x1ddc3f087d90752)) (q (w 0x1b5c4828e44805f 0x102a082c15d18ba 0x20ec4a487fb1356 0x1faa017c02f020a) (w 0xc40178857020a 0xfd40e681810312 0x238425d846d17ae 0xcf417985850b72)))) (q (q (q (w 0x127c00f8b250bce 0x109c0ef814f0426 0x7940f38bf5088e 0x2e0200fca53087e) (w 0x1ddc066823d12de 0x1f82017c74f0f02 0xbe017841d119e 0x29ba00fc01f144d)) (q (w 0x1de2082c31308c2 0x39920c0c0ff021e 0x12ec47041cd9566 0x9962c889ee83cb) (w 0x6220b4cd9902d1 0x182c5264245848a 0x182c525873884ef 0x9ee51a888501ae))) (q (q (w 0x141c53a89c30005 0x270c09440038896 0x88c60682e684ff 0x79c62a42818bde) (w 0x79e22785eb0002 0x36f404889a31b75 0xa0451a80310507 0x21cc0898db08503)) (q (w 0xc7c016820f0062 0x40c183833b0612 0x1b8c46882810a1a 0x29342af86330c6e) (w 0x114c0cf81970342 0x17bc1738d0f08aa 0x42ca8c49039a 0x79c70685eb09f2))))))) (q (q (q (q (q (q (w 0xb6227844b0b22 0x8d4439815d1c0d 0x182469d82810206 0x18cc31b8d0f0dc6) (w 0x6540188087003a 0xb410982230456 0x17ac27c81e71c1a 0x312422581cd0312)) (q (w 0xb60008591089e 0x2d245da81130249 0x381c442410380f6 0x1cec5468740824b) (w 0x40c73f836f0e62 0x267a081c1250626 0x17bc2348c6702da 0x182c4688102824b))) (q (q (w 0x7340008a4d0c6e 0x6cc55d8030846b 0x2446dd82b1034a 0x182c09288d9110a) (w 0x343c52682350c66 0x177c706827f05c6 0x165401682c505ba 0x112c0e681890b22)) (q (w 0x1b1a016c0011892 0xa0a092c22b08aa 0x18cc3718125143a 0x50c06c80d711fe) (w 0x11a40b78031010e 0x112c0e6818908f2 0x50e0008de90ac6 0x39fa0b7c4a504c9)))) (q (q (q (w 0x343c11a427f8626 0x1b24001850d02de 0x37a462481890286 0x38342f284f90002) (w 0x113c225802d1676 0x33d431c89a08007 0x18d4303863311b2 0x1f8466887ec805b)) (q (w 0x18d44788001005a 0x12e40a984408287 0xd44a78d310612 0x1fac43583f90522) (w 0x181c47881431082 0xd60008a2b0c6a 0x254208837d0261 0x1ddc1d481430272))) (q (q (w 0xd43c0878b0f1a 0xb452640358002 0xd43ab876b0273 0x112c00181cd0312) (w 0xd60fb80011a1e 0x28cc521837d128d 0x1de461987d90752 0xd43ac87f71002)) (q (w 0x734000818903ee 0x1fea01ac44b0006 0xfb41f783131a72 0x914478809116ee) (w 0x1de454f83a90c6a 0x7343ac87f71002 0x343c0c480030896 0x1f920b7c0350002))))) (q (q (q (q (w 0x293469c802d04fe 0x112c0e6818908a6 0x299a11ac0011a1e 0x1fc3c68777047a) (w 0x62411a81431c4a 0x4687844b039a 0x114c69c830e8287 0x219451a85f710d6)) (q (w 0x1d5a11ac0011a1e 0x5bc11a81430272 0x7340008d0f006a 0x2faa01ac0030896) (w 0x40c6dd811311ce 0x62422581b3120e 0x4c431b88d10c16 0x40e04380011a1e))) (q (q (w 0x1ffc1b08c051751 0x343c5d880d50206 0x112c0e680010bde 0x66c0ce8031010e) (w 0x84c111822b032a 0x2b043894035806a 0x1e92081c3a90cd2 0xb442183ef003e)) (q (w 0x1d84515809511ea 0x73418981030f02 0x343c01a81890896 0x1c4a04ac23d0002) (w 0x252441d8b3d13f2 0x2144f441038eca 0x251c21783f70102 0xd142a788f50f72)))) (q (q (q (w 0x210442687b30f16 0x73418980950ed6 0x343c0c480030896 0xd1442040958002) (w 0x23441598d2d047a 0x4c4319863711b2 0x1c8c01880870366 0x2f1c24e80090612)) (q (w 0x17bc04a81031ab2 0x343c22581cd0312 0x256001846f0002 0x23c444e8baf07d9) (w 0x2cf411e83a90c6a 0x2543b3885f107a 0x343c0c4844b039a 0x256001846f0002))) (q (q (w 0x1f843bb82570139 0x40c480950eae 0x256001844b039a 0x104419e896100bd) (w 0x2a7c1d48633125e 0x1d5c3f587e10eee 0x26645c041038bde 0x4e64c188d91342)) (q (w 0x50e2f5850f00bd 0x4e40a182dd069d 0xb140a1416f8c66 0x40c0b788411342) (w 0x7340c4844f012a 0x18cc46c80350006 0x112c0008d0f149a 0x1a4c4b087fc812b)))))) (q (q (q (q (q (w 0xea44a3833d068a 0x1fdc40087790fb2 0x62422785ef012a 0x401a844b0006) (w 0x1ff44b08c9c812b 0xea44a3833d068a 0x1fdc40087790fb2 0xc225844f0bde)) (q (w 0x25400080350312 0x4e433382728287 0x1e443a4419b847a 0x217c43581f710ca) (w 0x28ac6d1816f0522 0x113c0cd876b0f16 0x624001844b039a 0x54c0008d0f006a))) (q (q (w 0x28aa0b7c143012a 0x5bc3c0884111fa 0x468780030896 0x2560a1809502a6) (w 0x40c51589f90139 0x343c0a180950eee 0x40e68003006a 0xe0c4844f0896)) (q (w 0xd62838a7511b9 0x38e204ac8bd0061 0x1cc04a409d84ca 0x182c2f7888b1a7e) (w 0xa8c13c4095910a 0x40e001844b1b3e 0x24e2f7893d0125 0x50e00180010aa9)))) (q (q (q (w 0x354026821910cd 0x17b41b78dbd0226 0xc4687808715c2 0x50c0d2800100aa) (w 0x112c0018d9f0126 0xb645ba404d8206 0x1360818003009a 0x89c0768bfd0549)) (q (w 0x17bc3968921124e 0x59a049c0010896 0x1c3411582e708aa 0x13400180930bde) (w 0x24e00182d90206 0x141c6d384550251 0xa026c04d0126 0x65c173409385b2))) (q (q (w 0x21c01882231502 0x3b439a412980e6 0x283c5408919045e 0x88c1738287032e) (w 0x112c00180931b3e 0x50e000805501ae 0x349c0ae8df91109 0x125400e8d3b0c16)) (q (w 0x84c0ce822b032a 0x15406b844b0bde 0xa1c50741678002 0xc4117816705ce) (w 0x4a40a181630e5a 0x1340498d9f0206 0x35c225844f0006 0x1412094c00100aa))))) (q (q (q (q (w 0x1f7413185130456 0x17ac2f781290fc2 0x17a46cf80010b2a 0x113c001804d0126) (w 0x3fc04541298896 0x1f8439c87770fd2 0x2d742b98b6a8117 0xb9c6e982428287)) (q (w 0x35432c821302ba 0x42f7808b01ae 0x21c0a181a509ce 0x4a4643825f0062) (w 0x40c2f7800100aa 0x24c2f48d9f0bd6 0x112c2278003009a 0xaf42b980ac809b))) (q (q (w 0x14546bf81e68117 0x17ac5908c8f01de 0xc026844f05b6 0x8540fc404d8002) (w 0x17ec31081650352 0x30431186250c92 0x281413883cb04ba 0xc4c18a80a901e2)) (q (w 0x2ad4314860711ca 0x18d431b8887170a 0x1e0c3bd84c700f6 0xfe406487330ee2) (w 0x24e00087770522 0x1dda056c04f008d 0x11843fd40c18002 0x2fdc3f340ef8ffa)))) (q (q (q (w 0x4a636f84b28207 0x6ea0a1c5291791 0x3a1460e41638ca2 0x5962c885d10e1a) (w 0x59e3e68331060d 0x20b442b8e3b0ec9 0x1db20b7c7431076 0x20d44358843196a)) (q (w 0x6a652d83e88337 0x357405a80b10239 0x1cca058c24b13ee 0x17dc442860b1b12) (w 0x2d6060878d0e9e 0x1d3a060cc9509dd 0x2b646f540938126 0x80a0f3c153034a))) (q (q (w 0x124a101cc9d0292 0xc4c02a4235849a 0x92e1718c80848b 0x1eaa022c04518d1) (w 0x50609e814118ea 0x9365f183cb01e1 0x14ac0608cdf1979 0x186404b40c18392)) (q (w 0xa2431b815b173e 0x2e1469f88cb051a 0x1ecc3c5876b0192 0x43f5884d103a) (w 0x1f4c10c8ca500f2 0x95e3a4809b045e 0x1dac5c2829101c1 0x1e411780010fd6)))))))) (q (q (q (q (w 0x1f4c12b88650e92 0x1fac7398b8481c3 0x38412a42578002 0x2a0c42b40e18002) (w 0x18d4303827302ba 0x43f580c9167a 0x2cf414888a484bb 0x2ecc3f5425f8192)) (q (w 0x1972132c76b0002 0x1d2406482798432 0x17d44368b5d034a 0x38400087eb04ca) (w 0x21c3e988650ed6 0x2edc3f542658fa6 0x9fe3e9876b0002 0x37ec39689f3190d))) (q (q (w 0x99413f80e705b2 0x172070c81f01c2 0x228c4e9885f0696 0x2bc1098215058a) (w 0x55461081f9173e 0x8c46d188e502b6 0x32431986370476 0x43c3c5825700f2)) (q (w 0x1dac14887490c36 0x207c426881d0f66 0x210440080010fd6 0x1f4c01c886b01ce) (w 0x3246a7425781c2 0x864064806c84cb 0x1b600087eb0e92 0x2a0c42b815d1002)))) (q (q (q (w 0x1fac3e980e10006 0xe3b5878b0002 0x217c3a482191a29 0x39c12b88650006) (w 0x210407088010fa6 0x1d2403c88aa8007 0x210407088010fa6 0x97442f40038006)) (q (w 0x8643c988b91842 0x1fac426881d00da 0x239407e87490002 0x1e2c2258dfd0c6e) (w 0x1bec24b406d9ce6 0x95e6fe863711ca 0x21ac1cf87191065 0xe421f8443141a))) (q (w 0x2194074871b10da 0x18d446c88f100da 0x39cc3c58dfd0c66 0x20043e9844b0ed6) (w 0x1c00301c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,16241770610),(2,131950053294161),(3,1338782651207984607975840436797446),(6,11544100999),(9,11544101003),(11,11544101011),(13,13087326224),(14,157244793217038),(15,1139547609419358381),(16,12619077197077225750535),(21,1080966727188471920),(22,86746921329209985479163926),(23,4422015938833455965180761758695446),(24,1425454),(26,76473524293741834646601897),(28,16712081522),(29,132506990665904),(34,10035389090458142646279),(35,138554572283932),(38,2072799),(39,2040049),(40,1135043458022514746),(42,1491030),(46,126033247002113479417102347),(47,1058468522609705128),(48,12323506031607017062414),(49,8966176092743833968815),(50,71938244396500788295458950),(51,981896331814985898),(52,73450951463264431780536494),(53,4722875446258225520654),(58,1121499123767697537),(59,71939572589096243238879400),(63,136355549028380),(65,116010960470195),(69,606664070164352060642712576170),(70,1491095),(71,136343267500048),(72,1117024661466521658),(73,8120885276),(74,1049461320066269206),(78,1139547611231617196),(79,12323479010009252757518),(80,614091710400100373839918522536),(85,127242468005662085500534803),(86,138555176263708),(87,981817708075368462),(88,1094498968896233655),(90,16643923996),(92,463919145969434638),(94,601709892007997357694217724042),(95,4611951758295139794958),(96,9298240006267967332527),(99,117270416639030957860732957),(104,12618090917005437362198),(106,216198623455789070),(108,157244794028046),(109,8781713157805590659276),(110,626472622208528154501460738222),(111,1139547059864952986),(113,16643981327),(115,138554706501746),(118,1204367),(119,8634112156672665083962),(122,8191345281055680053394),(128,157233853874183),(129,8634112154473641828406),(130,108203325485551235583762519),(131,14351864159359312551942),(133,16376553667),(136,100061665476635),(137,136355549028433),(142,1094477526070411414),(143,1135035763588563019),(146,132506655121577),(148,15053083657681976754216),(149,1058448728514699406),(151,8966189605742276034694),(156,8458391268877788209022059355234330),(160,199027308847139),(161,1094503917571063974),(162,7158178969948368552070),(163,873796743799586950),(164,15235121320),(165,14905419600110310195234),(166,873791246241448070),(168,1071952930125709454),(171,391858252256043022),(177,14905446625006609326090),(178,76473745663680668939804844),(179,8966176092743431454914),(180,86446866914426674370256918),(181,576520133112717354),(183,8929260079443331448879),(185,2176931999321182937102),(186,1071985919098699944),(187,26297162157928486757777430),(190,71939609680754869359984774),(191,1135039059036799105),(192,12482994203),(193,1135039059909247105),(194,12618608874393092939858),(196,86),(198,1540347076943732758),(205,12618689972180458864728),(212,1932092624492707862),(214,1139543212648063082),(215,76473524266702093262626986),(220,163425616307353245215308726278),(221,10994736881380184383498),(226,3408000),(229,1062978716488294539),(230,14631256091),(231,837765199746654346),(232,1053937981860438154),(233,1053944578930204810),(238,1058470170803527855),(242,9335174025712856965314),(243,589330491615157062446847713319),(244,463918595341410326),(249,157242377068598),(251,16980582641),(257,1121528813869957288),(264,139104932765880),(269,563012083009314833),(270,1139532766213980362),(272,16174686254),(274,1121523864255873208),(282,5050921702107968311141783144284338),(284,8818390446779193835663),(289,1080990361251618863),(290,12214657095),(291,11289920815357093109778),(293,1071960627713794216),(294,25577393810343913037974723889035387714191533195281),(295,100956448244176647748976687),(296,102266796662930),(297,133053390700723),(298,133053122240658),(299,16616688732438838669024236502295650318),(303,544965794837250073),(305,1080992565643927606),(306,2029358046731238055953),(315,235859875414038),(316,508932599234871313),(317,100064148774938),(318,5111781311226268831380319266767016),(322,9298275974034641084430),(333,297135834677144667480610062360),(340,846816880043501910492797386774),(341,1135043460169998426),(356,11585118260682304167978),(360,1135039055814803482),(375,29922832695026112912244742),(382,9335169526511544410281),(383,1139547609620979900),(390,8486339999518016634922),(391,1090003066654965782),(395,9298240005717674033199),(397,15436677319),(398,13423403142),(400,1117024661466521627),(401,1121529914053157037),(404,101716369694887),(411,9187577560622870315190),(412,138555109154832),(425,76473745659147929032982703),(427,119860459298954),(428,128656552321162),(429,128657491845258),(432,8486340043496535490607),(433,69293554643706700057063938193233428509),(439,136355549028368),(440,8966135554847280685234),(442,9335097457919907086472),(444,8486321985117426696206),(447,4722848424660730306640),(457,122407908650548009959440401),(458,16912449551),(462,12765561280206010277917),(467,76473745663680669208248497),(472,12470404365078758055954),(474,12470512453668838203410),(478,119860996235410),(479,133055135768722),(484,4125806661722910743014263376384913609589063714),(487,124523639479311455545344020),(489,14832787611),(491,1085496717980688557),(494,4746633559130934264095341299482778),(498,1117024660527317121),(504,8855491030132271210539),(510,1116996073896149160),(515,14942313105852063088706),(521,9335174031210683580598),(522,11879702663),(524,995407130697097386),(525,873796745880264850),(532,4722929496052166516823),(534,9150436343705391923329),(536,1135043457083310209),(538,136351924822074),(544,1089998668676251814),(548,72846377850447738093035690),(550,16107044879),(557,157242645405710),(561,194620672491619),(562,194621209362531),(563,194621209395299),(565,31131869222130632009891854),(566,16242229475),(579,891425031574052344718489354278),(580,131407344902371),(583,128106460790951),(587,2176931999321182937105),(593,76171477315286115515269330),(594,136903761952962),(596,13208413748962376736809),(597,9187550507135309045932),(598,14942272563556993163270),(599,13282160193960348811304),(600,297137347494716231541116469282),(613,138553901195385),(623,131407546204387),(626,1288079527045947421),(629,270248416054059022),(637,563013732679901244),(638,1504264404861640721),(651,139104597401805),(656,1139544312495554773),(666,136905574047928),(667,4612203994514123972650),(672,1135039612953878697),(677,1090001416851513549),(680,2028471242300489109506482273075206),(696,119860996235443),(699,819685921862647822),(710,1058448728581857422),(711,120960977617050),(717,9335142501064415805644),(721,1540340479806816278),(722,463918595878346769),(734,1121524965713928361),(735,316949224232528772159135596569),(744,1139544862452310194),(745,1288168046523809839),(748,14020088508102268911676),(749,157242645766166),(758,3539072),(765,14351864145614343323654),(766,126451958202457),(767,128451098641342737766514699),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,3449143),(772,3481969),(773,3514655),(774,26391433527318),(775,15532703475857474396182),(776,126033542186047456325828627),(777,14315123789751604543522),(780,3481873),(782,139100771680424),(783,14647165183078376472610),(784,14794739135668052885538),(788,3449113),(789,3547417),(790,3416349),(799,1801510777770672240),(801,3187043),(812,211692274780913678),(814,216198623455789073),(817,36574286196931021798826006),(818,3383607),(822,3547447),(825,3039519),(836,1504258905759424519),(838,3318109),(841,102266125484090),(844,3514703),(847,3187027),(849,1080944184179867760),(851,1121528813870252205),(852,1139547611231781084),(855,28789915670),(856,51509613241051774149857492653679403030),(862,3514715),(866,128654404550762),(867,1085494517749383337),(868,15705358563),(869,136355885244595),(873,157236001693722),(874,74962367014719950362837190),(881,3416427),(882,43985162911761),(883,3481963),(887,76473745663680668939780273),(890,157246270423152),(894,128649974472731),(901,1094503917638443206),(902,12013895848),(907,563016481593065532),(908,1540297598853333017),(916,1099011914909565140),(918,8633923006042299809964),(953,1053958323832209555),(954,1058448728716075162),(969,1360149213027319825),(978,119858311528538),(980,19193315345),(986,1094503917571096746),(990,138550009200764),(992,100067102228534),(993,1139547611231748280),(996,391843957598208014),(997,1139547609755230402),(1082,1040455772025512102),(1083,3383583),(1084,138554572283928),(1085,9150652535731643850952),(1088,3449209),(1090,3506304),(1091,396364600662237198),(1092,2351232),(1093,8590114830),(1094,3383424),(1095,307042983687456028022492430370),(1096,16040878255),(1097,594245071879327059109264850984),(1098,576527280542253112),(1099,3481959),(1100,4722884455657577693222),(1104,9335137999664885334204),(1107,3547423),(1111,71939720181063231424790694),(1114,3209999211993493815325),(1117,8965991420966902775942),(1118,1071984816164249742),(1120,133055068422323),(1121,139104596893867),(1125,216198623187353614),(1126,16175161566),(1127,4243142982560129671197),(1128,3481935),(1130,2951812344557387202574),(1131,139104597008493),(1132,3416379),(1133,2580767),(1135,3440768),(1138,3481903),(1143,1292563883072208918),(1144,3449175),(1145,12765664862997775466522),(1149,16175128798),(1152,4722830383870988599310),(1156,2810191),(1158,3416445),(1159,1121515066820493479),(1160,93698687838172068329078806),(1162,3800425643781877055505),(1166,102816686686381),(1167,139100771729562),(1170,500184299868763656465291255862),(1171,132503769120943),(1172,18136064257745605194104854),(1173,1139547611231699122),(1174,1094504467595583658),(1175,3416411),(1176,1562796904956870678),(1178,15503966383),(1180,1139547611231748312),(1181,2170465443104858211367390416183313),(1185,43985162911758),(1186,9150638968851158327395),(1194,74962293218737005958398120),(1196,126456320278555),(1197,576509136654090262),(1198,9335174031210683621558),(1204,136351858475181),(1205,3449203),(1206,287236849089221411937397956634),(1208,103366643761203),(1209,103366642786347),(1211,16624574905800796888285198),(1212,136905439977641),(1213,3122240455364105195389349438561857214248787978),(1215,2170465435547780508135207559380998),(1217,3416435),(1219,32340979549720044529565710),(1221,1135039609732268201),(1222,9150639005139001606187),(1224,14020088512500852293692),(1225,1071985919098314891),(1230,8191345281055680061587),(1232,11585073225236054728730),(1236,9003105614084372316335),(1239,8633918497494601515146),(1242,3449191),(1245,76171292834334579537576138),(1246,999919527894032538),(1248,8191340776356541169818),(1250,76473450488743995547279570),(1252,121510733349058),(1253,133605830647955),(1257,2028404386284037923462673126735878),(1259,1558304301117038621),(1263,102815948423322),(1265,1080992015553249452),(1266,576519582752784426),(1268,2028466291749516060052333485178886),(1270,139104597270716),(1271,136905573990569),(1272,100067235512335),(1274,157236001456153),(1277,463918595743883281),(1278,9335151511563212128460),(1279,563016481593032760),(1285,3210003717241516040217),(1287,252231819058135054),(1289,19194626062),(1290,1135037413930541228),(1291,1085498367919587497),(1292,13356005721448725102666),(1293,8191327205076532150286),(1296,3473536),(1297,1558314197728321565),(1301,157234122432534),(1302,8590319642),(1303,1010267275345448851108805279782),(1306,8590147606),(1310,8929066404873044705419),(1312,13355960682153648021546),(1313,396364600662482970),(1315,1094503917638443208),(1316,70374851567638),(1317,19193348113),(1318,157244794028054),(1319,73450951463264434129682626),(1322,576517383058546710),(1323,132503165083816),(1324,130307027828941),(1325,3514711),(1326,576509136654090295),(1328,8781713157805590659281),(1329,82209907541635740163252238),(1330,576491542320398358),(1333,282281160218219458583758716934),(1337,2434166482744992868098160277864488),(1343,9187550532427432263849),(1345,15772475614),(1347,1396163716999209010),(1349,1949913),(1353,12507189738243388162054),(1356,8966176092743834116266),(1357,4722911482202137485337),(1358,62127373238289),(1361,136905573990589),(1362,139104060407995),(1363,3122383375952297372136621685297776514333548554),(1364,1932092074401251350),(1369,14630215707),(1370,544983389170769934),(1371,70374851321870),(1372,8590147601),(1373,1040428282691272873),(1374,1558314196654506013),(1377,9335169527061367455956),(1380,103366643761299),(1381,1139543212648112304),(1384,222108463186019),(1388,1071983720075436198),(1389,139100771664026),(1391,8929066404872709161106),(1392,29058318350),(1393,8929224051753676865738),(1394,157236269916174),(1399,70729097265498520244568235),(1401,129205167038618),(1406,73148646162831085275332746),(1407,73148646162831639393763532),(1408,9187568540228267884738),(1412,1085464278964994216),(1414,71939646596776408078729384),(1425,1089974476467519658),(1429,576524531696156754),(1434,1058449279075893421),(1435,8191345281055344517259),(1436,16174686379),(1438,157233853972505),(1447,19194404878),(1448,71939757254709658328088714),(1450,8966135548799832473746),(1451,139104597401773),(1453,16175055023),(1454,139100771729578),(1455,157236001693710),(1457,1288079527045980215),(1459,1094477525197996179),(1462,5132066197012267425455825563115708),(1465,109420847483397314911485994),(1466,76473708765688922161774764),(1467,12618090910408166268950),(1470,2089335797133173826439968242941962),(1471,1080966169043017775),(1473,35063091929836597465554958),(1474,252231819058159630),(1475,132503702012077),(1478,134706416558269),(1480,1071983720074961031),(1481,1139547611231699154),(1482,1139547611231617081),(1486,8966171584196203208917),(1487,16616688715103144019930474951534026758),(1489,1071985919098724522),(1490,62127104802833),(1491,1139547061408858300),(1494,1135043461848514738),(1496,8590319638),(1501,4722830383871055749134),(1502,8486321977422925709326),(1503,1540279456911474743),(1505,76171219038350535755694252),(1510,9335151511563211866284),(1511,1071958427885191337),(1513,9335142475223409205418),(1516,8781492448434943377550),(1517,15772401839),(1519,8892402627796895547568),(1522,1504261105521393678),(1523,8634076146023963771018),(1524,8670987648018593210506),(1526,8929070911221920907410),(1532,247615514129579596624601300998),(1533,623994626140594960057253593254),(1537,157236001693713),(1541,1139547611231650008),(1542,8781704123665549222057),(1545,139100771778736),(1549,74962293209714411527602344),(1550,1139547607473193129),(1552,247607957310063223079140941863),(1554,1558304301117038618),(1555,13355929156955920621615),(1557,981901281160921287),(1558,6863017556168821358738),(1562,1116992769119412278),(1563,9150242661980829327447),(1565,100954456558775988602462255),(1569,76171514199768713148104873),(1572,133603750527158),(1573,132503366410294),(1574,100059517992987),(1576,1002761658176755697778466242579),(1577,13208386729564038815782),(1578,1116996073896149165),(1579,71939831077705953421156518),(1582,13208337187767973240879),(1583,1135033558256771143),(1586,22951780374),(1591,138555110064257),(1592,136350985945208),(1594,1630361895557619754),(1596,15503941807),(1598,120960977551514),(1600,8781501462231469383848),(1602,139104060399803),(1606,16175194158),(1612,104581381609640741120475162),(1614,11544101031),(1620,1117012562744901725),(1622,2332722233172369314840953806209030),(1623,9150404784419448447030),(1625,136901815558313),(1627,136351656386614),(1628,113643749955257346237980728),(1629,8670843516337842946223),(1632,3166841946425577600608726120151796729356886022),(1640,103367622207080622914215958),(1650,130857387262120),(1656,1135044011537260713),(1658,11437499272096421175318),(1659,70373710807054),(1660,576524531696025650),(1662,11544125608),(1665,450583),(1667,8633913996085943459883),(1670,12482723863),(1671,1490967),(1672,126450682748951),(1673,1035858154019414039),(1675,11544100880),(1677,3800277003555106373646),(1680,128649974374415),(1683,9150620988537844391975),(1685,157236001693743),(1686,183623408468015),(1688,1396163716999208998),(1689,1288061932712206361),(1692,136904701575337),(1695,19193520150),(1698,11879653422),(1701,157233317101585),(1706,792729753094307879),(1707,9187527987487635800118),(1709,806175123316088846),(1710,1094498968896159890),(1711,1396207697397170198),(1714,1071953479478657070),(1715,391843957598208026),(1718,589330189383521995011975905449),(1719,2213875024314650247182),(1720,414381199000559638),(1727,1139547611231649980),(1728,8781492447334156582958),(1730,9187573052623585460403),(1733,12214042647),(1734,12765709912188457246749),(1735,1121523314097250473),(1739,6715006686787539238926),(1740,157236001628185),(1741,13356005721448725102683),(1744,131948911910927),(1745,252231818252861462),(1748,136905573605465),(1749,806229551289401399),(1751,1292565532004139034),(1752,183623811121199),(1753,131956025983003),(1755,216198623455821838),(1757,1117024664687747178),(1758,1117024663614005338),(1759,2029353540382831616014),(1762,119858981978135),(1766,14631002247),(1768,4496506894),(1772,11544100892),(1775,131952939434096),(1776,111829881506892948957519927),(1778,76171219038350535755800752),(1779,71335294344913888814252206),(1780,1099011914909302966),(1784,75264598465117808737321139),(1786,11879669928),(1787,108203104088588605979025455),(1789,139104463233197),(1790,157234122432526),(1793,1053910490579599466),(1795,1117024664419311718),(1796,139103456174248),(1798,133605293916328),(1800,8855491099955487432747),(1802,12482469904),(1804,9187577555674530676905),(1805,139100771663923),(1807,18136064257741206342279182),(1808,1080990361923018823),(1809,1288165845084602459),(1811,157233317068817),(1815,157242376814606),(1817,1080992565912363066),(1820,1139547611231256744),(1823,76473450479738993033724076),(1824,1035927973007777808),(1827,9298212957725321977899),(1828,846779546028277914),(1829,1080994214576505000),(1834,157233854144537),(1837,1288161447038025775),(1840,8855473083357954695207),(1844,1090000315997306989),(1846,252231818856939545),(1852,1288161442340200495),(1854,76473708774696121416507574),(1859,27716345878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42451a80a50821 0x29ca036c8850d7a 0x3860c9832d0b56 0x1e2a074c9350005) (w 0x2b2c450410981fe 0x53c0cc88ae8327 0x9fe0268bda84bb 0x274a140c04d0be1)) (q (w 0x2102141c34902b2 0x1d22084c44b0212 0x221430581091496 0x17c4073c04d01ce) (w 0x3a2001c0030a4e 0x32418740e781ce 0xe00180e70ed6 0x2c02073c22f0ee9))) (q (q (w 0x43f540e9867a 0x112c21240038006 0x4be294812e8213 0x3c408c811b1321) (w 0x24340498291167a 0x1c3c38488a70c56 0x24e1f782910b62 0x17ec21380c71321)) (q (w 0x3e4012839f0b1e 0x4dc38c80f701f6 0x229c52d82950266 0x22144ad89ff0e2a) (w 0x1f843bb888d0bda 0x24c3ca87db0fc6 0x2f0a049c00107de 0x149c1138de518aa)))) (q (q (q (w 0x3fc3a740c78002 0x302c0f2893881e3 0x4662308d9a81f7 0x2746f48b570d91) (w 0x27600080fb0b22 0x21ea08dc1430005 0x1ce20a1c51d0602 0xde45c28c35122a)) (q (w 0x3dc1178d0f1b2e 0x1cc1038239057a 0xc6a0f2c52d00aa 0x2a94020851d0602) (w 0xaec4e58371029a 0x221a0a6c61d05b2 0x1546cb8b85186a 0xa4e03d87388473))) (q (q (w 0x11342fb8cb90bf9 0x296c38383eb01c6 0xa4c543866b0cca 0x468780550472) (w 0x8bc45d80410612 0xa1c046814d123e 0x2f342c885850002 0xb9c30e819f032e)) (q (w 0x79410481c705b2 0x2f3430e8591032e 0xb6465d82e7050e 0x429688910a4e) (w 0x35fc1e98b92829b 0x5340de89df12d2 0xb6417380011122 0x22042d9414d8502))))) (q (q (q (q (w 0x290c6d1863508fa 0x1cc40985850262 0xaec10788750ba2 0x208c17882870652) (w 0x2e4c0078015186e 0x33400c82f705ea 0x15416c82e70eba 0x3dc000814d0fba)) (q (w 0xaf45e7870c832f 0x247c0398d5a83cb 0x7941948197041e 0xb6417382870eba) (w 0x65e0a680010fba 0x6f47248dab0579 0x43ee8287029e 0x206c2c2866283cb))) (q (q (w 0x149c066810b1026 0x65c3ae8c370a5a 0x1f745c9882303ca 0x3c17a80150032) (w 0x154173814d05ee 0x18720a6c2d90002 0x5360a68223043e 0x65e17b82f303b9)) (q (w 0x2d6a0eec2230c39 0x7245ba81e5809a 0x40ee83531646 0x2f4a0eec14d05b2) (w 0x40a681dd037a 0x20fc13c8740829b 0xc24498840c83bb 0x373400c804b06ea)))) (q (q (q (w 0x10fc21380f7022e 0xdd452d85a28473 0x642b6804b0e02 0x247c5f6822f0016) (w 0x343c0ee83a90472 0xb9c2dc843f0062 0x77c2c28aa5174e 0x6940e088c303c6)) (q (w 0x1540018dfb17a6 0x53c0a682d90002 0x77c2c88c548097 0x70616c80011186) (w 0x18cc6dd892f1849 0x343c2c88133146a 0x3ec36441df884e 0x115c0ef8e7d1726))) (q (q (w 0x14841de80f70002 0xb645648117002a 0x3ee02581c113be 0x2a946bf8e4b18a9) (w 0x45e0a782d90002 0x97c6b38b951085 0x15407d87610fc2 0x8bc4ef80f70002)) (q (w 0x115c16c81c1057a 0x3ee0a6804b022e 0x10fc07d8419035d 0xb640e082bd022e) (w 0x2e1a025c04b029a 0x402581f712d2 0x2f344ae81648097 0x12c16c80010b22)))))) (q (q (q (q (q (w 0x343c30640fb83ee 0x30740d282130062 0x407d861d1646 0x3ee025814d05b2) (w 0x45e06a8973141d 0xdbc72085bf0e85 0x368403c87310e96 0x574148876482cb)) (q (w 0x59446581171a4e 0x181c1438d30822f 0x90c31a82e702ba 0x59408b81370426) (w 0x161446b41178002 0x220430485ad0a86 0x17dc10c86350c6e 0x1fa43f281370942))) (q (q (w 0x30d44f887ed0e72 0x1540188d0f022e 0x407d814d05b2 0x30d44f88bbc822f) (w 0x40a680fb00aa 0x694303891082cb 0x57409b86590c6a 0x233439641af810e)) (q (w 0x1e41488b85045e 0x6bc42c87430eca 0x3ec02582d902ca 0x5340188117009a) (w 0x1fa208bc0011a1e 0x8720b2c769019a 0xcf45fc87e1009a 0xc5418587e30f2a)))) (q (q (q (w 0x23ec3f441af873e 0x6bc1c08391009a 0x221c55a863711a2 0x30d408b8d0f0f52) (w 0x1d5c07d87ed00aa 0x53400087bf00fa 0x23ea0d7c0010e72 0x210a0e0c117009a)) (q (w 0xfb41d4876107f2 0x84c06a41df87d6 0x69450782871826 0xc40438d0f035e) (w 0x36ea0d7c14d0002 0x3dc13d8dbd1436 0x321422b81af0582 0x16540a18087154a))) (q (q (w 0xb6402a8bcd16ea 0x1340e080fb0096 0x8bc000814d0062 0x3ee02681171506) (w 0x5340258a830e59 0xb6407d8117009a 0x1f640d984968097 0xc43bb87390fce)) (q (w 0x35fc47d8dba81f7 0xabc09c82c50006 0x23640008055021e 0x16a44c64117809a) (w 0xc1cf8d7f177e 0x26c231856b01ea 0x18142c286010d9e 0xb1413089ed0296))))) (q (q (q (q (w 0x18d447886331306 0x26e0268849027a 0x20f404d86fd055d 0x18cc46c8055022e) (w 0x6cc42481a713a6 0xc40d880011a0e 0x63c0fd409b8096 0x18d430381551a62)) (q (w 0x26a08bc63711ca 0x6cc4298815087e 0x4841ce409b8062 0x19ec1d5861105aa) (w 0x9840a586210c02 0x26c41e810f055e 0x274c1398a8702ba 0x6c40d3813d0b92))) (q (q (w 0xc40d988151092 0x181c319892f11b2 0xa343b3409b8c6a 0x181c04d81551a62) (w 0x26e01881b30c6a 0x3f414886b104bd 0x391c04d80548243 0x184c08381f50262)) (q (w 0x56c09e81a702aa 0x341c0d988151092 0x26e0008031054e 0x172c708856b0071) (w 0x260c157809b0bea 0x118c098863311b2 0x181430986cf020e 0x5540fa81a7027a)))) (q (q (q (w 0x2124610815d02b6 0xa9c68381b3102a 0x217204dc0010062 0x181c0904107809e) (w 0x1e1c69980c90c6a 0x205442480010fce 0x1ff4083898d0ece 0x97c3b3410783de)) (q (w 0x2b6c701822f01ee 0x43f385c916ba 0x17cc02788608243 0x2174083812110c6) (w 0xa2404d4107834a 0x32412b88cb170a 0x1e1c3a283f11a42 0x43f381ef0ece))) (q (q (w 0x12c3fe88151092 0x14c46dd85f510c6 0x17cc411409b820e 0x24241f44107904e) (w 0x101c26983a50702 0x12c40a5897f0a8a 0x2644bd80490512 0x185c31386f3008a)) (q (w 0x1f41c8835d1d0e 0x1dbc3a68225019a 0x214441288270fde 0x6ac09e80010bea) (w 0xf3a090c5a1036a 0x1244498433074a 0x11404c897f01ca 0x206442581ab0c2e))))))) (q (q (q (q (q (q (w 0x21dc72d404580fa 0xb5c0bf40e58002 0x1d342fa87468263 0x8fc119897e8287) (w 0x9c4137815502b6 0x1fbc2fa87e8831f 0x17d440d41af8002 0x25c43e441b1904e)) (q (w 0x1bc02241c1834a 0x161404c809701d6 0xa2417385c30426 0x15408b81c1050e) (w 0x4dc31b88770c32 0x1da40028da10192 0x10da022c0010bea 0xeac1d2812700de))) (q (q (w 0x3e405582d30246 0x25fc346867b0176 0xa24133814b0c42 0x6ac0d9813d0382) (w 0x18b40ad81550c6a 0x1e406481370c66 0x1e44658055012f 0x21a43b782190192)) (q (w 0x40228851104a 0x2142022c143035e 0x3142075c84b0bea 0x2640a5897f0092) (w 0x4f43b480050512 0x25c3b740498356 0xd740ad80490bea 0xb9c10984a51196)))) (q (q (q (w 0x31941f481c1050e 0x18dc08b88f10c32 0x6bc03c81370c6a 0x1541f780eb0362) (w 0x40228d0f0002 0x86468d40458286 0x25e03c886910b6 0x1da400289fb10a9)) (q (w 0x50c69c80970bea 0x5fc0d78d0f00aa 0x26c056804505ae 0x224a04cc0010096) (w 0x25fc12383110746 0x188433081b30152 0x1220e0c13d0356 0x704139815b03e2))) (q (q (w 0x4f43b4824d0512 0x12f409040498356 0x17d410c809708f2 0xfac5df835d0092) (w 0x319404c83ef094a 0x181c478861900aa 0x4dc31a86370c52 0xb840bf81871a1e)) (q (w 0x3ac03c804505ae 0x6bc05681430362 0x11604d80010096 0x43f485f70fd9) (w 0x1140258c6e8093 0xe4c5318406808b 0x48c093806f078e 0x2ec07c80ab05a6))))) (q (q (q (q (w 0x52c310897f0cf6 0x6cc09e8b850512 0x55431a85f50356 0x18cc31688cb02b6) (w 0x32409b86370c32 0x2a9c252406f80f2 0x63c001809d07de 0x18a4303806f04ce)) (q (w 0x1e409b88cb0c6a 0x1cec5bf8e470192 0x2442fa87590ef2 0x1fe43f987f11c22) (w 0x4f400080451a0e 0x11604d81b50366 0x9c40ae88fb0ff5 0x13409b86350c0e))) (q (q (w 0x263402880790522 0x7bc02787590e76 0x1be022809b0366 0x150469385f310b5) (w 0xaf416b804f085a 0x9c4117815d16ba 0x1140d28001170a 0x4dc31a860700de)) (q (w 0x8bc5d6409980f2 0x15043648d2704e6 0x18d4303800118e2 0x1bc5c38079026e) (w 0x11842434121808a 0x48e0008d2710b2 0x3e405583ad00a9 0x56c133897f0176)))) (q (q (q (w 0x10b417382131196 0x48400181230a82 0x26d429880010f1a 0xa4403c81370c6a) (w 0x1140378287170e 0x6ac14486050dbe 0x4f404c828d0136 0x3e42e4863e81f3)) (q (w 0x188402282910a62 0x4f404d81ab0512 0x1140278099051a 0xba41758d2c8133) (w 0x2e1207cc63711a2 0x17cc14888511c36 0x484027884e8243 0x3e402281a50132))) (q (q (w 0x2660378079026e 0x1db207cc04f0089 0x12c090c76f0be6 0x266037809901f2) (w 0x18d4303808f04dd 0x7dc11780f70266 0xce2047cb5d15b6 0x1bc04c808f009e)) (q (w 0x1fba037c045034a 0x13c3f685f30096 0x43ec808f8002 0x264687806e8133) (w 0x404d81b3008a 0x1be1158a56808b 0x26e3f785f30fd9 0x48419c865d0192)))))) (q (q (q (q (q (w 0x1dba07cc001009e 0x2a1c02a41238bea 0x1e40fc86570c0e 0x343c32e41278002) (w 0x1140008143031f 0x70603782130367 0x7c600083a704a5 0x24403f849706dd)) (q (w 0x1bc109804503e2 0x1be0e0804b0382 0x7060e68daf01b1 0x7c6000804b04a5) (w 0x42c22b804b0139 0x1da2085c5911afe 0x49c03c8219170a 0x42c024836f024f))) (q (q (w 0x37a10ec287008a 0x292c3ec87e101ee 0x1ddc39c81f315ca 0x3f415940df8002) (w 0x18cc46c804b0fb2 0x15dc5c2877701be 0x158c10e8039010e 0x4173828703e2)) (q (w 0xe6037822f008a 0x48403c8b850135 0x50a0f8c0010672 0x7c402781af024e) (w 0x1141738287024f 0xe601c806f045e 0x8645bf80bf10d1 0x50c687806f81aa)))) (q (q (q (w 0x2fe6378001015a 0x2152037c06f0285 0xc720f8c85b0bea 0x1264019c1a30066) (w 0x37c469c84bd0802 0x876637818302fe 0x87405fc2d7017d 0x15406b897702a6)) (q (w 0x21c0d7822f0002 0x94c6788130843b 0x4c66378001043a 0x25dc10ec0790285) (w 0x7c40ae805501ae 0x11400081af0262 0x4c62f88039045e 0x8e63e185bd1725))) (q (q (w 0xdbc15688db1a95 0xb8411c80910642 0x94c162822f008a 0xe416c8251016e) (w 0x4c416e870d0002 0x40c741318072 0xe41718130831f 0x90e2298d388263)) (q (w 0x7c412180bf02fd 0x6bc06b808708d6 0x4c4026805518de 0xe411780450002) (w 0x116a098c04f017f 0xab433b860b010e 0x11421882d700a2 0x4c401c82c5045e))))) (q (q (q (q (w 0x91e0a782de8487 0xa4403c8d270cb1 0x48404783390192 0x26a047c001024e) (w 0x23c123409b8002 0x150401c822f008a 0x23e09880bf0486 0x163a098c22b002d)) (q (w 0x23445f24243887e 0x2bc31b87fd0fee 0x2be1c3804508b6 0x100a123c46b0619) (w 0x165422e85610986 0x1b242bc85e10bbe 0x13416280af0d8e 0x4c4386824303ee))) (q (q (w 0x94c12880b70166 0xb7405f800105b2 0xe60438039011e 0xce40ae80791b7d) (w 0x23e02781210136 0x17cc42c40af808a 0x10b42a080b390b6 0x387a05fc04f05ae)) (q (w 0x1e34098c07901fa 0xb1402285f30242 0x13c02883390136 0x1e3a126c0af017e) (w 0x4c604d81210262 0x142129c07909d5 0x13c19c824d0262 0xb1402280af017e)))) (q (q (q (w 0x13c04780b280a3 0xa92047c0450a82 0x14400082e7009e 0x17cc4304051811e) (w 0x160c001408f90c6 0x14410980f8815f 0xb40994051808a 0x4c600083fc817f)) (q (w 0x125c349424d83ee 0x84c1148d171bb2 0x144022804b049a 0x1a4c1298d16849b) (w 0xb6416e825f9bb2 0x144022824d058a 0x46878658849b 0x35bc47d895884f3))) (q (q (w 0xa4402180f28513 0x200c3ac84350346 0x343c18682890972 0x116c31a862900aa) (w 0x1340fb800102ba 0x1dda021c1530456 0x10c04c873904a6 0xb64170808704f2)) (q (w 0x1440228001058a 0xfbc2d94043849a 0x13643f2845d08f6 0x13e42c285250a9a) (w 0xa1c2f585e90be2 0x1fb4115804d05ce 0x1f8204cc00103ee 0x264213843f13ae)))))))) (q (q (q (q (q (q (q (w 0x18d449786e31102 0x9e406f87770c66 0x1f9c04381f70002 0x93402880450002) (w 0xd2402e40998086 0x8ec4e98b9f00bb 0x256410a826f0462 0x211c40887fb0f0a)) (q (w 0x47208d1310a6 0x56c0ae813b030e 0x181c319828704f2 0x18dc47281f90c6a) (w 0x53c173872d08b6 0x26411581ef0072 0x114043824d0086 0x10e028804d11f6))) (q (q (w 0x309c26e8343111d 0x5740ad84650c02 0x7f4321802d0476 0x52c30980c9170a) (w 0x20643b486e311ca 0x18cc31b87af1096 0x37f40ed82c70432 0xdbc07e8253092e)) (q (w 0x1246dd809100fe 0x53c0c382a30e5a 0x10c01c804503de 0x14617382870b92) (w 0x36dc5bf823d0381 0x2660218045039a 0x2646db85390fd1 0x42c001804b039a)))) (q (q (q (w 0x13e42f5843f0262 0x14402180450002 0x3ec07b891e8133 0x1fa439c82191b6e) (w 0xe402281ef0002 0x9ac0ee40df8086 0x70426d81fd068a 0x18dc5bf86e311ca)) (q (w 0x73406c8db70c66 0x166a079c043008a 0x42c17f85bb14b2 0x10fc4f685eb0262) (w 0x1d1207dc5ef05ce 0x2394079885d0f26 0x26406f80d90c6e 0x14402580fb008a))) (q (q (w 0x2bbc5ae40518086 0x3660008e2e8133 0x3434022821302e5 0x196c30580d9026e) (w 0x264022821303f2 0x1460f7803900a2 0x26610980430365 0x36643185f510b9)) (q (w 0x9e204cc0510131 0x173c66040df808a 0x8cc65640f38b9a 0x12642dc857b0006) (w 0x3dc07984d908be 0xd244e987ff057e 0x146d883810612 0x18b440c876910d2))))) (q (q (q (q (w 0x1a6c37586330432 0x7c4570813701aa 0x5540ae815b04d6 0x11c09f80df02a6) (w 0x60c09381d50286 0x36404c82e7050e 0x14463781af01d6 0x1460218039008a)) (q (w 0xfbc4bd80e50c4d 0xb5c6ef80471a72 0x20640a180eb18de 0x2661a083490ed2) (w 0x1ffc11e823b14d5 0x4ec133826b0132 0x6bc0ae81f102b6 0x250a04cc3491032))) (q (q (w 0x126402a830902ca 0x1ffc16b8ddf097a 0x136422f8099055a 0xb14022800109b6) (w 0x7c40a980d918de 0x1b8c46c81af02ba 0xf7204cc043000a 0x129407b83171392)) (q (w 0x11c69c80f30802 0xe40f782d71bbe 0x3ac0d88c6f0bde 0x7c40ad81550276) (w 0x20640a181af02ba 0x39602188690ed2 0x8f4321805916e5 0xac4156861313a6)))) (q (q (q (w 0x13fc07287ff0592 0x11440c88690132 0x3640758051058a 0x5740ad81550276) (w 0x23643168043035e 0x39540d740998dc6 0x1dbc0fc865b0c16 0x11404c85f50432)) (q (w 0x396a04cc0430286 0x195431981f90432 0x11400081430132 0x17d441f40998086) (w 0x117c2b380ae81cb 0x33409140f3873e 0x3ee0d7800102ca 0x1f0a04cc09901bd))) (q (q (w 0x110206fc92b0912 0x7e40a982130066 0x8f4626403383fa 0xc00082b1055a) (w 0xe4407488d48247 0x2ddc39d8b7f0fee 0x1fcc3ec8759019a 0x236447881230ffe)) (q (w 0x15401986550cae 0x37c1f784010006 0x11400082a31a72 0xb6416280430072) (w 0xe0a019c0510132 0x11040fc83090a7e 0x19d40a988e511a2 0xc11e82ad130e)))))) (q (q (q (q (q (w 0x38243e086c51256 0x401986931bbe 0xb140218039008a 0x14404c82dd05b2) (w 0x390410c8e608067 0x406fc1fd03f2 0x37da074c043008a 0x3bc3fd84d90a66)) (q (w 0x48c3ff87fd0fb2 0x195c46c86e3136a 0x24ac00180e90caa 0x11400080330d92) (w 0xb6416280430072 0x14ba019c0510132 0x97a01cc04303de 0x1140198039097a))) (q (q (w 0x26416e82d9058a 0x94c1b7403380a2 0x24403f8043008a 0xb1404c82d90066) (w 0xce043804300a2 0x15201cc04d0be2 0x14600080fd1ace 0x27204cc0fd1b5d)) (q (w 0x46248d7f0f96 0x164470c8e3881d3 0xb741f240ef9256 0x112c10c83168247) (w 0xcc02285f1031e 0xce02180390286 0xe63ff85f51009 0x17fa021c0e51089)))) (q (q (q (w 0x30844e98b9f068e 0x4ec0ad823b0462 0x22d46e88637022e 0x50c03e81351cda) (w 0x11c02180eb035e 0xc13083c8808b 0x69c4ae826f055e 0x260c30380fd04ae)) (q (w 0x18d43ac876511b2 0x12c0aa815d0c66 0x3544658b5f0bea 0x15468780790432) (w 0x1cc43a7876910f2 0x1d5c3ad87630ea2 0x168401984cf0002 0x19cc69940d5809e))) (q (q (w 0x8f423b84710ad6 0x4e42138d7081cb 0x1bc0f38272824f 0x1be0d880330a52) (w 0xe0209cca830065 0x119c11e81bb00b6 0x193c36786df090e 0x9c412c861f0c0a)) (q (w 0x181c4da88d104e6 0x1ebc0028217042a 0x232c32c86350c6e 0x25c0ae81370bea) (w 0x50c10e81f10192 0x1601984cf01d6 0x16e0008b7f06c1 0x1f2204bc43f16d9))))) (q (q (q (q (w 0x2e0c406415b850e 0x8b40ce82250efa 0x143c286815b05ce 0x7bc2f485eb0b0a) (w 0x170a0b2c033010e 0x278a0adc5dd02b6 0xa1c17385c5003e 0x56c2f38585005e)) (q (w 0x25c0b2842708ae 0xc11e80551a1e 0x16c0f7800101d2 0x168406a80050096) (w 0xcc043804f0272 0x115c2f08aa2803f 0x1d0c4ac8a9c805f 0x13d419e81e910aa))) (q (q (w 0x25e019856308da 0x8f404b81a5048d 0x168400286a90006 0x343c02a808700b6) (w 0x2e40b7405b8002 0x104c5718aa307de 0x16c26f84e10bbe 0x12c00080551a1e)) (q (w 0x8441628033010e 0x4e4002802f05c2 0x7c2d0804f01aa 0x39a42a2401f8be2) (w 0x2e941bd824f067a 0x69407e8033153a 0x1f6439c8219092e 0x27202dc0010fca)))) (q (q (q (w 0x25e2c88517094a 0x90405d83af0155 0xaba04ec0fd018a 0x16a055c2c7046e) (w 0x2a0c3f2405b88f2 0x2394468809700b6 0x1f646fe86370c12 0x6bc3bb89f10096)) (q (w 0x400f87dd0fd2 0x7e027803303de 0x8cc11f831505dd 0x2e0c0ab8569068e) (w 0xc0ea83a911e6 0x12ec183859300be 0x6c429a85c50b0a 0x3fc2298d39035e))) (q (q (w 0x260c49780470086 0x134225801d0c66 0x16e0008055009e 0x8bc0228b350071) (w 0xb840c187c903aa 0x15406a8033050e 0x3fc10e81af0002 0x134023844b0086)) (q (w 0xb9a022c04f003e 0x167403484691bce 0xcc0f78511123a 0x70c0374069860a) (w 0x16741178573125a 0xc140bf851100d2 0x181c022853500b6 0x7469c81170c6a))))))) (q (q (q (q (q (q (w 0x6bc10e8047000a 0x112c22980551a1e 0x13c06a801f009a 0x1601980010b42) (w 0x19c6688de11005 0x2e8c279800308be 0xb8c07c81a51532 0xc042848c1b0426)) (q (w 0xaac04d85ef0066 0x18cc4c184550242 0x74092863511e2 0x21c00080550896) (w 0x17a00fc04d18de 0xcc23480db0a16 0x2af43c640458bde 0x16e1d4828519a2))) (q (q (w 0x31bc092801f0089 0x368a00fc04d0896 0xcfc693891501c2 0x3fc55e840f0742) (w 0x21bc427878d1952 0x14c4155809b0002 0x317426580b318de 0x16c001801f0166)) (q (w 0x24bc47889b518ca 0x7419c86330c6a 0x468780550242 0x21c22582ab0136) (w 0x1da200ec005009a 0xe7c0d4401f8bee 0x17dc0d6881a808b 0x16e2678823020e)))) (q (q (q (w 0x2332033ca4f0005 0x2a0a034c033003a 0x232a037c033003a 0x5741b780791a1e) (w 0x2a0c1738e070426 0xa9400e80490246 0x760198001000a 0x7bc0a4861d1c7d)) (q (w 0xb740c940978066 0x7429180970452 0x1a4637401d8066 0x76002801d00d3) (w 0x1db2034c00500d1 0x183c433401f803e 0x32409b82190c6a 0x5741b7807904ca))) (q (q (w 0x1bc00280491c0e 0xd416c80dc8093 0x148c11582fd0326 0xd4024801e806b) (w 0x16c00e806900de 0x1601981ef000a 0x43c06b83a9024d 0x1bba00ecb630c66)) (q (w 0x7402a403392ba 0x140a68030803b 0x381c4fd8054806b 0x149c00f811306de) (w 0x1401880010a5a 0x4c45ed8c0c803f 0x1401882e7009a 0xc200fc01f006a))))) (q (q (q (q (w 0xf9201ac00503ca 0x7c10f82270446 0xe1200fc0050062 0x135417780230052) (w 0x274302870306c6 0x18dc46885a101ca 0x4f44d082cb0156 0x18cc46c82b3036e)) (q (w 0x9cc67a818b01fe 0xa9c52686350c0e 0xa6a011c23d080a 0x4f40c580230ec6) (w 0x2ac67a82730596 0x236430389a10566 0x168452686330c6a 0x8f415380ff080a))) (q (q (w 0x8c30e86928047 0xc10f8cb30b92 0x7c68181f7074e 0x3762011c0050062) (w 0x14018801f1966 0x14018821f0046 0x32cc00087c08047 0x14018801f043e)) (q (w 0xa401186c48053 0x14018821f1966 0x42c00f4023803e 0x176c0168e328053) (w 0x60400181f71a06 0x7c000802906a6 0x98c00280310046 0x8e00f81f70002)))) (q (q (q (w 0x1d840e6802d1a65 0x1f843c08dc50fee 0x146457f40498002 0x12421f82ff0bd6) (w 0x87c01483530006 0xc400f80230002 0x2bf2014c04d000a 0x5c71c87a5022a)) (q (w 0x32cc014861d0026 0x14018801f0046 0xb942554023809a 0x14018852b003e) (w 0x7434940298046 0x32cc30e87c10f4a 0xc417380330006 0x7c0fb8029000a))) (q (q (w 0x3d200ec0010046 0x5c026843f077e 0xcc00e82ff0c3a 0x32cc000802905ce) (w 0x14018801f03ee 0xdb4038401d8046 0x7b40e584f30bd6 0x7410f81bf0a1e)) (q (w 0x1401880230a56 0x1413f8030803b 0x8e171801c803f 0x822014c22f1351) (w 0x3274009800d0112 0x8c002803119fa 0x122006c01d05ba 0xb641628ab312da)))))) (q (q (q (q (q (w 0x2fa009c023003a 0x35540bb40338046 0x26f418980ed073e 0xcc07b895915fa) (w 0x2b8c57f835103a6 0xb7400080551a1e 0xbc296801f05b2 0xc4011801d009a)) (q (w 0xa8c1408211000a 0x1644001823d001a 0x12400980548093 0x42c285910006) (w 0x152c55980328027 0x7dc00f89fd0006 0x343c00e802f0bca 0x4e02680010026))) (q (q (w 0x4c11c808301dd 0xb74000800d0546 0x3600f801d05b2 0x4e70385a506dd) (w 0x1b4c31b88d1013d 0x2e74559800100aa 0x2f7c039838708b2 0x7c224820d0abe)) (q (w 0x154009852705ea 0x24d41cf80230002 0x14018800d009a 0xac43578676805f) (w 0x2f7c22c8b9d1566 0xbc12e81a50abe 0x15468780130a4e 0x7416c82c50002)))) (q (q (q (w 0x13449a800d003e 0x14018839f05ea 0x2c2409140138046 0x7416e80050062) (w 0x8c0068013005f 0xabc11785828027 0x3f4099863311b2 0x74162807f1a06)) (q (w 0x7c02689350d92 0x14018800d0026 0x2acc11789288067 0x315c4e2858102a6) (w 0x156c68784590bbe 0xcc293825d0abe 0x449a86c90026 0x7c00e82d9058a))) (q (q (w 0xc4006802f009a 0x2fa009c023000a 0xd403f8d0301fa 0x4c0018023001a) (w 0x234427e87e4801b 0x27d40d286371576 0x3f40c487571416 0x88c01a87e90e72)) (q (w 0x400687c10eee 0xb7416280050062 0x13f43fd400d803a 0x340fb873b0ffe) (w 0x18dc468801d05b2 0x7c2968d6c8027 0xb7400686930446 0x14018801d05b2))))) (q (q (q (q (w 0x8c00987a88047 0x343ec8d030e76 0x15400e82d90002 0x23bc09b40138002) (w 0x315c03d81531a06 0x1cec3ac855b0522 0x244401852704ba 0x1f6434982230026)) (q (w 0xb7416c801f001a 0x140188001003a 0x1b9412280b2801b 0x157c1c384551506) (w 0x44c581a1181a 0x89c04d8d030a4e 0x34002803118de 0x9ca009c00d0672))) (q (q (w 0x54c01b806501ce 0x31c5fd858d0392 0x181c0a78527020e 0x31bc1138d030c6a) (w 0x4c04d80050062 0x2eb4001401d801a 0x18d44da8c53003f 0x249c15a80b3093e)) (q (w 0x724364808f0342 0xc400082270892 0x7425c8013000a 0x31f2011c00d18de) (w 0x31d419e82ab1392 0xbe006810709ba 0x15741558a1518f9 0xe141c3833d068a)))) (q (q (q (w 0x8c017847f0dca 0x234431986e3029e 0xce404d8d030c6e 0x22f403980b30986) (w 0x249c15c81a50a4e 0x11240e4808f0342 0x463782270972 0x4c0028031003a)) (q (w 0x340c3d44013801a 0x34009809b0672 0x10c40f581308027 0xc40068c6f044e) (w 0xa00ec013000a 0x23ec4aa40238af6 0x89c00e803b0026 0x140188c6f0a4e))) (q (q (w 0x760278013801a 0x274c5cf81b700b9 0x3f4118823b1ba2 0xaf40ac81610072) (w 0x181c09f822f04e2 0x1ec3198635141e 0x1dc29580d90f52 0x60c15182e103aa)) (q (w 0x140188001050e 0x2b40d78d0301d6 0x740f881430026 0x169402a402f801a) (w 0xc1178583073e 0x407e802d055e 0xb140f88013015a 0x2364448802f05ce))))))))) (q (q (q (q (q (q (q (q (w 0x1401887a90c66 0x740a181af1a06 0x1d401c402d801a 0x740098001005a) (w 0xb60028031001a 0x53c019c07505bd 0xbc173802d00ee 0x4c00280310002)) (q (w 0x24ec06c402d801a 0x3ac48781eb125a 0xb1409f8143015a 0xc02a8c790086) (w 0x2aec1258039047a 0x9c414382e704e6 0x1cc09b86350c0e 0x6bc6818153041a))) (q (q (w 0x4009800d003a 0xc4016852d0416 0x63411a402f800a 0x123c245802f07de) (w 0xc02a822f11e2 0x2aec1258039047a 0x9c414382e704e6 0x1cc09b86350c0e)) (q (w 0x6bc6818153041a 0xb429680130416 0x3400e80050062 0x2a2c2e2402f8002) (w 0x181c1388287005e 0x54c03981370c6a 0xb4296820b041a 0x4c00280311a06)))) (q (q (q (w 0xb6006801d035e 0x74006821f02fd 0x14018802d0446 0x4c0008032805b) (w 0x14018802d03c2 0x264515402f801a 0xce01681a5047a 0xb46598df505cd)) (q (w 0x140188013005e 0x7c43448282805f 0x11741c3893505a2 0x1440ea814301d6) (w 0x18dc46882871b46 0x236415882cd104a 0x6bc6818a2b0c66 0x6940df80d901fa))) (q (q (w 0x6f401c8013015a 0xc4016802f0306 0xb4201ac00d000a 0xde006844b023e) (w 0x2e9463c8c5f00a9 0x24bc0a180011932 0xdc01a842710d2 0x18cc46c82b1059a)) (q (w 0x6940d78d031456 0x2b40de803901fa 0xb40178183037e 0x140188013001a) (w 0x282c01c402f803a 0xb9c1628075008e 0xb40d280050062 0x4c43c800100aa))))) (q (q (q (q (w 0x2a2c0174035801a 0x88c10f8cfc806f 0xee01680050062 0xa1c2dd802904dd) (w 0xfac359866d006a 0x6c40d7831301f6 0xdc296852703e2 0xc400080550076)) (q (w 0xfbc009800d000a 0x233c0234029805e 0xa1c0c181bd0072 0x740d78055006a) (w 0x3400280310002 0x760148003005a 0xa40018033008d 0x402a80fb035e))) (q (q (w 0x14018801d044e 0x741138039001a 0x1d400680050062 0x400280310026) (w 0x17b2006c889000b 0x38c4454013800a 0x112c5f3401d800a 0xb60028ab88053)) (q (w 0x222a017cb670005 0x1a9c1014033800a 0xde0028a2c806b 0xe6097816d0141) (w 0x11a41eb84b91c19 0x70c16b808a8077 0x17bc67240438896 0x1e9421486c4808f)))) (q (q (q (w 0x134225805f0f7a 0x161c5954049800a 0xa027c0050752 0x15e40014051925a) (w 0x1762be800280b7 0xa032c4690005 0x158c12a40699176 0x1c600285ac80df)) (q (w 0xa03ac0050b5d 0xeec0014077876e 0x20e00285d480ff 0x11b2044c5930005) (w 0x14532408b8ac6 0x2460028a5c811f 0x2b0a04bc4a30005 0x1c2c00140998ac6))) (q (q (w 0x276002888c8137 0x237a04fc0051129 0x140e240a1800a 0x2b600288848157) (w 0x28d2059c0051441 0x1ca400140b9800a 0x2fe36a80028177 0xa062c3370005)) (q (w 0x158c51e40c79376 0x3662b18b8c81ab 0xa06ec0051131 0x291c00140e19352) (w 0x39e2b18b7481cb 0x33da074cb550005 0x357400140eb800a 0x3be3da800281db)))))) (q (q (q (q (q (w 0x2ec207ac0051775 0x158c59140f9800a 0x3f62b18dfa81f7 0x2402083c0051491) (w 0x3614001410b800a 0x44e2b18978821f 0x166a08ac56315f9 0x383400141178ac6)) (q (w 0x18e03180028243 0x10a2091c00514a9 0x1455b4125800a 0x4be00289e4824f) (w 0xdfa098c00502d5 0xc8c0014133800a 0x47608e80028273 0x33e209fc56315bd))) (q (q (w 0x140354143800a 0x2f605e800280d7 0x2520a4c00504f5 0x1454d4095800a) (w 0x53e0b38002829b 0x23020abc5630335 0x2c400141598ac6 0x1b6002806c8163)) (q (w 0xa002c0050125 0xec00140398072 0xe02180028077 0x2b2021c5230325) (w 0x4c43f3409384ee 0x12c51587d88263 0x343c3bb80ad0c16 0x163c07b80b882b7)))) (q (q (q (w 0x129421e83e9073e 0x296c5bb87e10fba 0x343c02a83ef015a 0x32bc002875682c3) (w 0x343c5bb81610fda 0x56c3f780ad14b6 0x282002c05507de 0x1720adcb7711e2)) (q (w 0x304586405d845e 0x58644b80b28183 0x17203ec07d01e9 0x2aa4056405d8b0a) (w 0x59e1d4814282cb 0xca03ec21900f9 0x389c3a2416b9a06 0x29c54983b482db))) (q (q (w 0xc4c0918165078a 0xcc05c8053010a 0x201c681816480a7 0x1f6a053c2ed05d2) (w 0x942053c0a70002 0x2d420b7c70d0006 0xc1405f83570076 0x3b40b780bb0606)) (q (w 0x66403285290be2 0x46c0bc817b0136 0x3b205fc0090016 0xdac1b6845d02de) (w 0x5d404485b7060e 0x14a405f80c50976 0x2c04d819900ca 0x22608d817b001e))))) (q (q (q (q (w 0x5f205fc04d1505 0x2242948065126a 0x3b40878038818b 0x17a01cc06501d2) (w 0x18c01c8011017a 0x194294817d018a 0x22408d809b0332 0x143c04b40398002)) (q (w 0x5c413a870d044a 0x2e8c1838ad900a2 0x117202fc0650a52 0x302031c04d0bba) (w 0x18c04b8a7f006a 0x3b41de805f01d2 0xccc1ab80bb0022 0x3bc0288307065e))) (q (q (w 0x1942948ba3029e 0xc7201ac03905e2 0x2e8c07783570012 0xd418180390a52) (w 0x16dc072403580ca 0x194615805b012e 0x30b2028c0bf0072 0x2c01f803d0b72)) (q (w 0xc740728003015e 0x117409080bb1856 0xe4032852914fe 0x15c400f400380a2) (w 0x19c1808003012e 0x1942948a6101b6 0xf605f803905e2 0x14a401e830501b5)))) (q (q (q (w 0x83c5a8403d80ca 0x2e4401f85570076 0x14a418e80e50012 0xc1406383030072) (w 0xd401e84e9017e 0x30ac04b403b80ca 0xc1c1bb83730006 0xf405f803905e2)) (q (w 0x440e740038076 0x1c3458680ed0162 0x31c5ef819503fe 0x14a41808ad90666) (w 0x2fc01c82f100ca 0xd401e81e309d2 0x4d2001c0030076 0x54201ac081021a))) (q (q (w 0xe6295812b17b2 0x343c22980950b89 0x1c201dc0010546 0xf62538481064a) (w 0x2b43058b3d0ed1 0xfe00087e901ee 0x1bd2015c02b135d 0x34aa028c0ad0c16)) (q (w 0x1fa401880ad0c16 0x2f9c5ed88310492 0x112c01f80b70022 0x924015405f80a2) (w 0x39e4018402b8022 0x2b430588310eea 0x1ea43a34063807e 0x1fa406b80ad0c16))))))) (q (q (q (q (q (q (w 0xfc41880630056 0x25fa015c05100be 0x29c300403f814e 0x17e053860280a3) (w 0x6e2031c0a70959 0x29c5be4065814e 0x1e053800680cf 0x23a029c0a700a5)) (q (w 0x312a02ec09f00ba 0x468740718002 0x25600081f28113 0x19204bc0cb02d1) (w 0xd1463a84d703b2 0x26e0b08c5280cb 0x6a201bc0f7006d 0x53404780ad0aca))) (q (q (w 0x1f7204fc291019a 0xc4c07540a78002 0x2de06480f88163 0x1e2205dc5850105) (w 0x82401840b5816a 0x15c02c812e817b 0x2fe0de803080b3 0x3e407b80731b01)) (q (w 0x3062f780b90066 0x210a062c089020d 0x31e056860b1c46 0x13c068812515a1) (w 0x1d443b0876f00c6 0x77c01280c707f2 0x15468780330172 0x1340568a5b0002)))) (q (q (q (w 0x32c52640258896 0x122027c0ad0c16 0x112c04940498182 0xc2049c0011a1e) (w 0x317c05b80491b1e 0xc2402a804d0fde 0x25c6c78852818f 0x12406881250062)) (q (w 0x2b452d860b1b32 0x31c1d481650612 0x12602a83a902ca 0x12404bc7a90e81) (w 0x24c22580ad0c16 0x960008d0f004a 0x3dc01880390ecd 0x34fc092875900e6))) (q (q (w 0x1d5c5b180330172 0x182c01287610ede 0x402a8d0f015a 0x72012c44b009a) (w 0x760c483f90196 0xe63d180531075 0x126225804f0311 0x32c027c0c10241)) (q (w 0x14e225803b0312 0x122049c22f01e5 0x76012801d00a6 0x465b84e50e9d) (w 0x1d843af80ad0c16 0x1d62024c01d0896 0x742258761018a 0x4687804e803b))))) (q (q (q (q (w 0x112c024803b003a 0x27c154401d804a 0x2b452d81571a1e 0x2b4022805c804b) (w 0x401240458522 0x9600e844b0312 0x388a024c1230fc9 0x210c00080ad0c16)) (q (w 0x44405c404f8896 0x112c02280538fc2 0x740c4804f004a 0x192012c0011a1e) (w 0x1b4091810708ca 0x182c01a80ab0dc6 0x2b452d86990042 0x112c3b04021868a))) (q (q (w 0x9407880b8808b 0x9402280011a1e 0x4c4538096804b 0x112c02a801d02b6) (w 0x82022c0011a1e 0x30403187fd0d9a 0xc5408380f90172 0x50405088f107d6)) (q (w 0x1272010c0ab0dc6 0x17bc22f80931abe 0x20fc1be8a18809f 0x84422883d0066) (w 0x11c09c8053009e 0x23c41f583e90612 0x4c05086e30cda 0x15400e80030156)))) (q (q (q (w 0xec0008d0f009a 0xe012844b008a 0xe406081070ff5 0xec04881210626) (w 0x1540248025008a 0x112c001801d1a1e 0x300c3a140038002 0x36343bb401d8fca)) (q (w 0x4ec0fe40218fc2 0xc47d4025827a 0xee0018bda8073 0x116018800316b5) (w 0x2a0a023c0031199 0xec01840498006 0x13600185f08077 0x13e01880031269))) (q (q (w 0x402029cd550061 0xe244f4405d810a 0x2543ec4091871a 0x75c02881628127) (w 0x4b408580f500ae 0xc202bc0cf01a6 0x340c0494095924e 0x2e43d48e148127)) (q (w 0x182c04980ad0c16 0x1172049c001015a 0xc52c40978006 0x2ae001899c813f) (w 0x2cda060c0031381 0xc08a40c58006 0x31e29580308007 0x742064c1c90061)))))) (q (q (q (q (q (w 0x71c01840cb83de 0x3461038030819b 0xc206dc2050061 0x87c01840e58402) (w 0x3ae448803081d3 0xc2076c1ef0ee5 0x106c01840d581aa 0x3c620a803081df)) (q (w 0xc2079cbe90061 0x32cc01840e181c2 0x406492803081f3 0xc2083cc810061) (w 0x12ac018410d9c92 0x4460cb8030821f 0x9ca018c1450061 0xc240b2411582ba))) (q (q (w 0x1fe03f80ae8237 0x1ae42d806b0e99 0x24a090c7a90e89 0x3e430e4123854e) (w 0xa2092c09305b2 0x24c16180d502b2 0x32606480928257 0x24a034c0690125)) (q (w 0xb0c049412d857e 0x2fe05f8092825f 0x24a066c0cd0125 0xb5c049413985b2) (w 0x4f615a80928277 0x24a076c0ed0125 0x2ac049414195e6 0xbe01780928157)))) (q (q (q (w 0x24a06ac0d50125 0x3cc049414595b6 0x406080809281e7 0x24a083c1070125) (w 0x43404940c5818a 0x3ee07d8092821b 0x24a08ec11d0125 0xf5c049413f827e)) (q (w 0x53e48f8092829b 0x24a003c123000d 0x444049404b8096 0xc601880928223) (w 0x15a032c12300c9 0x40c2b740578246 0x24e06780a3014a 0x1a6018806900fd))) (q (q (w 0x2d7c139807300a5 0x14e33688a701ae 0x40c3f78caf0ad1 0x28e4a2885880ff) (w 0x1fba052c13d01cd 0x382067c7e50a6e 0x20fa070c13d0b3e 0x3ca073c8551482)) (q (w 0x3ca063c0c71326 0x492063c0c701aa 0x192079c145017e 0x22c063406580da) (w 0x43c083809480db 0x25664682211886 0x218c08f846100c9 0xd405986e710b6))))) (q (q (q (q (w 0x26201ac013114e 0x19621f8117013e 0x13f407181050e89 0x1a643058b5f003a) (w 0xac0598897015a 0xfbc032807f008a 0xee452d896b030a 0xa405680a1073e)) (q (w 0x15406a80c90062 0x7401d812a803b 0x4fc0648002803b 0xe06a801d0016) (w 0x2e21d80770b1d 0x27f200ec0cd00d1 0xa0406286cb191a 0x612018c43f0486))) (q (q (w 0x4c52d8053196e 0x3bc032c055015a 0x4bc017839f045e 0xc01d86c9003a) (w 0x51c018859f00b6 0x2c00e802f025e 0x76001803b0d92 0x2b41f78a5b0309)) (q (w 0x31f41ac836b012e 0xc6014839f087e 0x343c0cf811b0081 0x43402a82e7011a) (w 0x38406880e501b6 0x1540058031009a 0x740048029073e 0x192001c0030076)))) (q (q (q (w 0xc097822f01e2 0x740048029073e 0x2940a740038076 0xc05f806d008a) (w 0x4dc0938dc48013 0x20f2005c0ad0c16 0x7641d88450a6e 0x1ea401a81190e85)) (q (w 0x182c681805d0242 0xa605986e7015a 0x2f0c13e81991ac9 0x7441f4031991a) (w 0x48401480e6803b 0x2b430582631a06 0x69400e80b30dce 0x2c6c5402980da))) (q (q (w 0x2e056860b026e 0x884018803580e6 0x1b405f80090052 0x340c13940098006) (w 0x4bc005822f0526 0x4c33680bd02a6 0x351400b813e8017 0x2e01a800b01d2)) (q (w 0x23a004c0030012 0x40409840179a06 0x5c3f087ef0fd2 0x8bc09e82e7050e) (w 0x3514025835b003e 0x694004800319fa 0x32436480cd017e 0x2b43058a12802f)))))))) (q (q (q (q (q (w 0x5e0228016803f 0x1f9c3bb8a230fdd 0x14c02a40298fc2 0x2b435e80290026) (w 0xbc077812f045e 0xc01d8145025e 0x1fa2001c009002e 0x1d0a004c7e7019e)) (q (w 0x1d1c00bc7450a6e 0x52402a4029872a 0xe001803181ee 0x340c01987a90051) (w 0x182c09280950012 0xc0d280bf015a 0xa601d812b0076 0x1e3c3c285370f0d))) (q (q (w 0x340c05c8db301fe 0x49404a801d0012 0x2c00181a5017e 0x482004c03b0052) (w 0x182c7108c5f09f6 0x15404480ad02ca 0x2bc0118585073e 0x33f407c82c5027a)) (q (w 0x3ac01d8045017e 0x357c05e400b809a 0x19b401980730526 0x224097822f0026) (w 0x2c017812f01de 0xc4001800901e6 0x37a001c04f0002 0x69405988e5010e)))) (q (q (q (w 0x1e400b40098006 0x1c5c035400b9b42 0xac0558c3b084e 0x2b940304013810e) (w 0x2b430586990026 0x56402a8087016a 0x3ec09f812f058a 0x4e00481450006)) (q (w 0x17044f784c50181 0x61200bc0ab01b2 0x59c1d485851b52 0x2b434c8a5b00c2) (w 0xa8c02a8087002e 0x4bc386822f02b2 0x5e0a080fb027e 0x1fbc42d8d0f0229))) (q (q (w 0x5b200ec02b0bb2 0x2ac213801d1a1e 0x27438a80ad0c16 0xb1400180a10c0e) (w 0x9cc0fa800a803b 0x343c02a8021003e 0x28430380ad0d7a 0x3b4117801d0ba6)) (q (w 0x51407d813f025e 0x4c00b80ad0c16 0x4d2004c0030012 0x32a005c03300ae) (w 0x2ce403780430022 0x5140a7813901fa 0x4e02380088023 0xa00bc0b70ec9))))) (q (q (q (q (w 0x2a008c0090022 0x2394056860b004a 0xa2c136400b8166 0x11cc0a5401d8466) (w 0x11846fb80510952 0x24c06981b50356 0xcc012810b0016 0x25ac059889711ca)) (q (w 0x284303815d003a 0x28ba010c003010e 0x34c0c881b500be 0xcc07a810b0126) (w 0x57424180a112d6 0x21c011c0b3112e 0x843db80a310c2 0xec2010c0030a62))) (q (q (w 0x1b6436e869f00c6 0x50c1e2832d095e 0x9a413589ff00ea 0x161c04e870702aa) (w 0x64403a402981a6 0x7ec0fe803f051e 0x24c0698029003a 0x182c0198b5f026a)) (q (w 0x239404e8707015a 0x2844b586070166 0x161c42988470f4e 0x8442c885b010e) (w 0x154200ec5310006 0x96c38b808306d2 0x372003c0a9000e 0x164003815f004e)))) (q (w 0x2b43058033026a 0x2844b5856b0e2a 0x1c1c0598897007a 0x32bc3f38087013a) (w 0x1fc3f781030fda 0x743ca87e30fca 0xc00980a112d6 0x3c0110012))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,1589294),(2,119309226369078),(3,9150620995139075784819),(4,8855473089959722958963),(5,477438189041475598),(6,287),(8,9335088435876171300979),(11,126450682748975),(13,13087326224),(15,1490958),(17,21377026279407790071524577756815434329301763506190),(18,166029410197518),(22,213009),(25,180238),(27,1269807),(28,1974503),(35,1974507),(36,1925351),(37,253),(39,1892398),(44,58830448975883),(47,1841990940500246534),(51,255045873156951779398740230154),(56,16174686262),(62,508963386433069073),(69,15436898419),(72,2292159900726768337505959981170694),(73,111834272426507672301527059),(77,517972787999858726),(78,413),(80,420),(83,1597494),(86,428),(88,56630687907854),(89,424),(93,1711502556964683836),(110,517972787932479526),(129,8634112154473641828406),(132,120410617757850),(136,15772180526),(137,136905372278899),(142,100615649935474),(148,15053083657681976754216),(150,12617924762),(153,481941791085092944),(157,1548461),(166,132506923581613),(178,47834259308566),(181,450574),(196,86),(269,563012083009314833),(773,3514655),(849,1080944184179867760),(992,100067102228534),(1138,3481903),(1205,3449203),(1291,1085498367919587497),(1447,19194404878),(1672,126450682748951),(1695,19193520150),(1707,9187527987487635800118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xc26780870015 0x8a009c003002e 0x2394012800b08c2 0x168429880870166) (w 0x3444019400b8006 0x4c00180870016 0x2ea005c009000e 0xb9c2e384f9058a)) (q (w 0x355c03882a3142e 0x14c40a685230f82 0x4b2009c09d0e2a 0x16242b5822f0276) (w 0x25ac3f181d500ce 0x17c09440178142 0x7ec01383270322 0x1f0200ec0dd0136))) (q (q (w 0x16400e80170226 0x14c401981350126 0x182c3f787950b42 0x25ac05988e5015a) (w 0x1f9c08187e50142 0x1fbc0028013010e 0xc00880070016 0xc01b80090116)) (q (w 0x7c0438002800b 0xc043816a800f 0xc10d87388013 0x1243f787e70fd2) (w 0x12c00480050072 0x3dc08e40018002 0xc69f81350186 0x3400180870002)))) (q (q (q (w 0xe0078001800e 0x2002c2f50001 0x640004007802a 0x2e17980008013) (w 0x2006c79b0001 0x5ac053400f901e 0x13c008c001010e 0x403e801a8027)) (q (w 0x204c35180a70006 0xc00380010026 0xb400d40158012 0xc000810901ee) (w 0x59200bc00b000a 0x35c18981330122 0x5ac04080850312 0x5c4068111102e))) (q (q (w 0x29c000800d001e 0x4c40986a3002a 0xc00380090002 0x403d801a800f) (w 0x2d3c08440038006 0x204a002c0050016 0x20341a280b1009e 0x624056860b000a)) (q (w 0x11c40b80110006 0x1000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h90 h95 h96 h107 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4062,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1159,(R u112 Z2266 112),Z3325⟩,⟨(R u39 (R u15 Z315 15) 39),(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3632⟩,⟨Z625,(R u98 Z1735 98),Z2767,Z3840⟩,⟨Z966,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2963 u125 125),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4099,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1212,(R Z2325 u125 125),Z3405⟩,⟨(R u1 Z417 1),Z1429,Z2652,Z3703⟩,⟨Z690,Z1799,(R Z2805 u114 114),Z3882⟩,⟨(R u82 Z1011 82),Z2065,Z3071,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z139,Z4130,Z139,Z139⟩,Z1254,Z2361,Z3491⟩,⟨(R Z484 u2 2),(R (R Z1497 u95 95) u125 125),Z2691,Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1855 39),(R Z2880 u55 55),(R Z3908 u72 72)⟩,⟨Z1057,Z2115,(R (R Z3119 u123 123) u128 128),Z4018⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2499,Z3559⟩,⟨Z573,(R u96 (R u80 Z1644 80) 96),Z2729,Z3801⟩,⟨Z937,(R u34 Z1911 34),(R Z2911 u128 128),(R Z3930 u76 76)⟩,⟨(R u82 Z1107 82),Z2174,Z3222,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4082 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),Z2294,Z3335⟩,⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1397,Z2621,Z3639⟩,⟨(R u15 Z631 15),Z1746,Z2782,Z3859⟩,⟨(R u18 Z971 18),(R u39 Z2014 39),Z2972,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4114 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1223 96),Z2335,Z3434⟩,⟨(R u1 Z426 1),Z1452,Z2656,Z3716⟩,⟨(R Z695 u16 16),(R u34 Z1810 34),(R u127 Z2843 127),Z3886⟩,⟨Z1026,Z2076,Z3090,Z4006⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,Z1273,(R Z2380 u78 78),Z3498⟩,⟨(R u15 Z518 15),Z1507,(R Z2696 u114 114),Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1868 39),(R Z2884 u55 55),(R Z3915 u72 72)⟩,⟨Z1064,(R u34 Z2125 34),Z3177,Z4024⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1349,Z2525,Z3575⟩,⟨Z581,(R u34 (R u1 Z1663 1) 34),Z2736,Z3808⟩,⟨Z948,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),(R Z3936 u76 76)⟩,⟨(R u82 Z1119 82),(R (R Z2193 u47 47) u59 59),(R (R Z3226 u125 125) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1181 u95 95),(R (R Z2302 u47 47) u61 61),Z3343⟩,⟨Z366,Z1404,Z2633,Z3665⟩,⟨Z663,Z1755,Z2789,Z3866⟩,⟨(R u18 Z983 18),(R u39 Z2021 39),Z2992,Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4120 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,Z2339,Z3460⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),Z2671,Z3722⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1827 98),Z2859,(R (R Z3895 u72 72) u76 76)⟩,⟨Z1037,Z2086,(R Z3094 u59 59),Z4010⟩⟩,⟨⟨⟨Z194,Z4151,Z194,Z194⟩,(R Z1282 u90 90),(R u112 Z2466 112),Z3524⟩,⟨(R u15 Z525 15),Z1520,Z2707,Z3787⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u90 90) u114 114),Z1887,Z2891,(R Z3920 u76 76)⟩,⟨Z1072,(R u98 Z2145 98),Z3193,Z4030⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3591⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1689 65) 98),Z2749,Z3823⟩,⟨Z952,(R u98 Z1942 98),Z2946,(R Z3941 u78 78)⟩,⟨Z1130,Z2226,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4095,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1192,Z2311,Z3395⟩,⟨(R Z378 u16 16),(R Z1416 u32 32),(R Z2644 u123 123),Z3686⟩,⟨Z677,Z1770,Z2799,Z3875⟩,⟨(R u82 Z1000 82),(R u112 Z2051 112),(R (R Z3013 u90 90) u114 114),Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1245,(R Z2355 u48 48),Z3465⟩,⟨Z455,Z1481,Z2680,Z3737⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1839 98),Z2874,(R Z3901 u72 72)⟩,⟨Z1044,Z2097,Z3112,Z4014⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4156,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1290 18),(R u112 (R u80 Z2476 80) 112),Z3540⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u96 Z1530 96),(R (R Z2722 u55 55) u61 61),Z3793⟩,⟨Z926,(R Z1901 u103 103),(R Z2906 u128 128),(R Z3924 u76 76)⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),(R Z3201 u61 61),Z4034⟩⟩,⟨⟨(R u15 Z308 15),Z1375,Z2594,Z3596⟩,⟨(R u15 Z619 15),(R u34 (R Z1729 u2 2) 34),Z2753,Z3830⟩,⟨Z962,Z1955,(R (R Z2959 u123 123) u125 125),(R Z3945 u78 78)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2233,(R (R Z3290 u32 32) u48 48),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1167,(R (R Z2273 u76 76) u107 107),Z3327⟩,⟨(R u15 Z317 15),(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3633⟩,⟨Z626,(R u98 Z1736 98),Z2768,Z3849⟩,⟨Z967,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1213 96),(R Z2326 u125 125),Z3412⟩,⟨(R u1 Z420 1),(R u96 Z1438 96),Z2653,Z3704⟩,⟨(R Z692 u16 16),(R u34 Z1800 34),(R u127 Z2834 127),Z3883⟩,⟨Z1021,Z2067,Z3087,Z3997⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,Z1256,Z2363,Z3493⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),Z2692,Z3747⟩,⟨(R u82 (R u65 Z859 65) 82),Z1862,(R Z2881 u55 55),(R Z3912 u72 72)⟩,⟨Z1058,Z2117,(R (R Z3120 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4161,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),Z2511,Z3560⟩,⟨Z574,(R u96 (R u80 Z1646 80) 96),Z2730,Z3803⟩,⟨Z938,(R u34 Z1912 34),Z2912,(R Z3932 u76 76)⟩,⟨(R u82 Z1109 82),Z2179,Z3223,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1177 u95 95),(R (R Z2297 u47 47) u61 61),Z3337⟩,⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1398,Z2624,Z3641⟩,⟨(R u15 Z632 15),(R u39 Z1751 39),Z2783,Z3860⟩,⟨(R u18 Z972 18),(R u39 Z2015 39),Z2977,(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z113,(R Z4116 u107 107),Z113,Z113⟩,(R u96 Z1226 96),Z2336,Z3439⟩,⟨Z429,Z1453,Z2664,Z3718⟩,⟨(R Z697 u16 16),(R u34 Z1811 34),(R u127 Z2847 127),Z3890⟩,⟨Z1027,Z2077,Z3091,Z4007⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4145,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1274,(R u127 (R u112 Z2411 112) 127),Z3500⟩,⟨(R u15 Z519 15),Z1508,(R Z2697 u114 114),Z3771⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,Z2886,(R Z3916 u72 72)⟩,⟨Z1065,(R u34 Z2126 34),Z3190,Z4026⟩⟩,⟨⟨⟨Z249,Z4165,Z249,Z249⟩,Z1355,(R Z2537 u114 114),Z3578⟩,⟨Z585,(R u34 (R u1 Z1666 1) 34),Z2739,Z3809⟩,⟨Z949,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),(R Z3937 u76 76)⟩,⟨(R u82 Z1120 82),(R (R Z2195 u47 47) u59 59),(R (R Z3227 u125 125) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,Z2303,Z3363⟩,⟨Z372,Z1410,(R Z2641 u123 123),Z3668⟩,⟨Z664,(R u39 Z1763 39),Z2793,Z3868⟩,⟨(R u18 Z985 18),Z2027,Z2994,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4121 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1239,Z2348,Z3462⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),Z2673,Z3724⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1828 98),Z2870,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1038,Z2088,(R Z3095 u59 59),Z4011⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1283 u90 90),(R u112 (R u80 Z2468 80) 112),Z3536⟩,⟨(R u15 Z529 15),(R Z1522 u32 32),Z2710,Z3789⟩,⟨Z917,Z1888,Z2892,(R Z3921 u76 76)⟩,⟨Z1074,(R u98 Z2148 98),(R Z3198 u61 61),Z4031⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3593⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1692 65) 98),(R Z2750 u125 125),Z3826⟩,⟨Z953,(R u98 Z1943 98),Z2947,(R Z3942 u78 78)⟩,⟨Z1135,Z2227,(R u63 Z3265 63),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4096,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1198,Z2313,Z3397⟩,⟨Z406,(R Z1420 u32 32),(R Z2645 u123 123),Z3688⟩,⟨Z678,(R (R Z1793 u103 103) u107 107),(R Z2800 u114 114),Z3876⟩,⟨(R u82 Z1007 82),(R u112 Z2054 112),(R (R Z3015 u90 90) u114 114),Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R u112 Z2356 112),Z3467⟩,⟨Z460,Z1490,Z2681,Z3738⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2876,(R Z3902 u72 72)⟩,⟨Z1048,Z2109,Z3113,Z4015⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4157,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1293 18),(R u112 (R u80 Z2479 80) 112),Z3542⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z1535,(R (R Z2724 u55 55) u61 61),Z3794⟩,⟨Z934,(R Z1904 u103 103),(R Z2907 u128 128),(R Z3926 u76 76)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),(R Z3202 u61 61),Z4036⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1381,Z2598,Z3602⟩,⟨(R u15 Z620 15),(R u98 Z1730 98),Z2755,Z3832⟩,⟨Z963,(R u39 Z1959 39),(R (R Z2960 u123 123) u125 125),(R Z3947 u78 78)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2239,Z3317,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1168,Z2276,Z3328⟩,⟨(R u39 (R u15 Z318 15) 39),(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3635⟩,⟨Z628,(R u98 Z1739 98),Z2779,Z3854⟩,⟨Z969,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2965,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4101,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1215,(R Z2328 u125 125),Z3417⟩,⟨(R u1 Z421 1),(R (R Z1444 u76 76) u90 90),Z2654,Z3706⟩,⟨(R Z693 u16 16),(R u34 Z1801 34),(R u127 Z2837 127),Z3884⟩,⟨Z1023,Z2068,Z3088,Z3998⟩⟩,⟨⟨⟨Z146,Z4132,Z146,Z146⟩,Z1259,(R u112 Z2367 112),Z3495⟩,⟨(R u15 Z513 15),Z1500,Z2693,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1866 39),(R Z2882 u55 55),(R Z3913 u72 72)⟩,⟨Z1059,(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4162,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1341,Z2512,Z3572⟩,⟨Z579,(R u96 (R u80 Z1649 80) 96),Z2732,Z3805⟩,⟨Z940,(R u34 Z1916 34),Z2922,(R Z3934 u76 76)⟩,⟨(R u82 Z1113 82),Z2185,(R (R Z3224 u125 125) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1179 u95 95),(R (R Z2299 u47 47) u61 61),Z3339⟩,⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1402,Z2627,Z3642⟩,⟨(R u15 Z633 15),(R u39 Z1752 39),Z2787,Z3861⟩,⟨(R u18 Z974 18),(R u39 Z2017 39),Z2978,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4118 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1231 u72 72),Z2337,Z3452⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2665,Z3719⟩,⟨(R u15 Z735 15),(R u34 Z1813 34),(R u127 Z2850 127),Z3891⟩,⟨Z1032,Z2080,(R Z3092 u59 59),Z4008⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4147,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,Z1277,(R u112 Z2463 112),Z3505⟩,⟨Z522,Z1510,(R Z2699 u114 114),Z3773⟩,⟨(R u82 Z901 82),Z1877,Z2888,(R Z3917 u72 72)⟩,⟨Z1069,(R u34 Z2134 34),Z3191,Z4028⟩⟩,⟨⟨⟨Z261,Z4166,Z261,Z261⟩,(R (R Z1363 u31 31) u59 59),(R Z2538 u114 114),Z3579⟩,⟨(R Z586 u16 16),(R u34 (R u1 Z1668 1) 34),(R Z2747 u125 125),Z3816⟩,⟨Z950,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),(R Z3938 u76 76)⟩,⟨Z1126,(R (R Z2196 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4093,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1185,Z2307,Z3366⟩,⟨(R Z374 u16 16),Z1414,(R Z2642 u123 123),Z3683⟩,⟨(R (R Z665 u78 78) u79 79),(R u39 Z1764 39),Z2794,Z3873⟩,⟨(R u82 Z997 82),Z2030,Z2997,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4122 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1241,Z2349,Z3463⟩,⟨(R u65 Z450 65),Z1478,Z2678,Z3733⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1836 98),Z2871,(R Z3899 u72 72)⟩,⟨Z1039,Z2089,(R Z3096 u59 59),Z4012⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4154,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1285 u90 90),(R u112 (R u80 Z2470 80) 112),Z3538⟩,⟨(R u15 Z530 15),(R Z1526 u32 32),Z2719,Z3791⟩,⟨Z922,Z1898,Z2897,(R Z3922 u76 76)⟩,⟨Z1076,(R u98 Z2151 98),(R Z3199 u61 61),Z4032⟩⟩,⟨⟨(R u39 Z304 39),Z1369,(R u34 (R u18 Z2560 18) 34),Z3594⟩,⟨(R Z591 u16 16),(R u98 (R u65 Z1694 65) 98),(R Z2751 u125 125),Z3828⟩,⟨Z960,(R u98 Z1944 98),Z2948,(R Z3943 u78 78)⟩,⟨Z1141,Z2231,(R u63 Z3266 63),(R Z4054 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4097,Z88,Z88⟩,Z1201,(R Z2323 u125 125),Z3399⟩,⟨(R u1 Z414 1),(R u96 Z1425 96),(R Z2646 u123 123),Z3691⟩,⟨Z681,(R (R Z1794 u103 103) u107 107),(R Z2802 u114 114),Z3880⟩,⟨(R u82 Z1009 82),(R (R Z2060 u72 72) u103 103),(R (R Z3016 u90 90) u114 114),Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,(R u112 Z2357 112),Z3488⟩,⟨Z471,(R (R Z1495 u95 95) u125 125),Z2682,Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z2877,(R Z3905 u72 72)⟩,⟨Z1051,(R Z2112 u107 107),Z3117,Z4016⟩⟩,⟨⟨⟨Z218,Z4158,Z218,Z218⟩,(R u18 Z1296 18),(R (R u112 Z2482 112) u128 128),Z3543⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R u96 Z1541 96),(R (R Z2726 u55 55) u61 61),Z3799⟩,⟨Z935,Z1905,(R Z2909 u128 128),(R Z3927 u76 76)⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3220,Z4037⟩⟩,⟨⟨(R u39 Z310 39),(R Z1388 u95 95),Z2604,Z3613⟩,⟨(R u15 Z621 15),(R u98 Z1731 98),Z2757,Z3835⟩,⟨Z964,(R u39 Z1971 39),(R (R Z2961 u123 123) u125 125),(R Z3948 u78 78)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2243,Z3318,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4081 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1171,Z2283,Z3333⟩,⟨(R u39 (R u15 Z320 15) 39),Z1394,(R (R Z2620 u55 55) u59 59),Z3637⟩,⟨(R u15 Z630 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2781,Z3858⟩,⟨Z970,Z2011,Z2966,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4102,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1217 96),Z2329,Z3432⟩,⟨(R u1 Z424 1),Z1447,Z2655,Z3707⟩,⟨(R Z694 u16 16),(R u34 Z1802 34),(R u127 Z2841 127),Z3885⟩,⟨Z1025,Z2070,Z3089,Z4005⟩⟩,⟨⟨⟨Z158,Z4141,Z158,Z158⟩,Z1260,(R u112 Z2369 112),Z3496⟩,⟨(R u15 Z517 15),Z1506,(R Z2695 u114 114),Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1867 39),(R Z2883 u55 55),(R Z3914 u72 72)⟩,⟨Z1063,(R u34 Z2122 34),(R Z3123 u128 128),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4163,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1343,Z2513,Z3574⟩,⟨Z580,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2733,Z3806⟩,⟨Z941,(R u34 Z1917 34),Z2932,(R Z3935 u76 76)⟩,⟨(R u82 Z1115 82),(R (R Z2191 u47 47) u59 59),(R (R Z3225 u125 125) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4089,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1180 u95 95),(R (R Z2300 u47 47) u61 61),Z3341⟩,⟨Z363,Z1403,Z2630,Z3661⟩,⟨(R u15 Z634 15),Z1754,Z2788,Z3864⟩,⟨(R u18 Z981 18),(R u39 Z2018 39),Z2991,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4119 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2338,Z3458⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),Z2670,Z3721⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1826 98),(R Z2855 u103 103),Z3892⟩,⟨Z1033,Z2083,(R Z3093 u59 59),Z4009⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4149,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1280,(R u112 (R u80 Z2465 80) 112),Z3521⟩,⟨(R u15 Z524 15),Z1519,Z2700,Z3774⟩,⟨(R u82 Z906 82),Z1886,Z2889,(R (R Z3918 u76 76) u78 78)⟩,⟨Z1070,Z2140,Z3192,Z4029⟩⟩,⟨⟨⟨Z262,Z4167,Z262,Z262⟩,(R (R Z1364 u31 31) u59 59),(R Z2539 u114 114),Z3582⟩,⟨(R Z587 u16 16),(R u34 (R u1 Z1669 1) 34),(R Z2748 u125 125),Z3817⟩,⟨Z951,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),(R Z3939 u76 76)⟩,⟨Z1129,Z2223,(R u127 Z3260 127),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1188,Z2309,Z3392⟩,⟨(R Z377 u16 16),(R Z1415 u32 32),Z2643,Z3684⟩,⟨(R (R Z666 u78 78) u79 79),(R u39 Z1765 39),Z2795,Z3874⟩,⟨(R u82 Z998 82),(R Z2037 u48 48),Z3003,Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4123 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,(R Z2350 u48 48),Z3464⟩,⟨(R u65 Z452 65),Z1479,Z2679,Z3735⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),Z2872,(R Z3900 u72 72)⟩,⟨Z1043,Z2096,Z3111,Z4013⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1286 u90 90),(R u112 (R u80 Z2474 80) 112),Z3539⟩,⟨(R u15 Z531 15),(R u96 Z1528 96),(R (R Z2721 u55 55) u61 61),Z3792⟩,⟨Z924,(R Z1900 u103 103),Z2898,(R Z3923 u76 76)⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),(R Z3200 u61 61),Z4033⟩⟩,⟨⟨(R u39 Z307 39),Z1370,(R u34 (R u18 Z2561 18) 34),Z3595⟩,⟨Z618,(R u98 (R u65 Z1695 65) 98),(R Z2752 u125 125),Z3829⟩,⟨Z961,(R u98 Z1948 98),Z2958,(R Z3944 u78 78)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2232,(R u63 Z3269 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4098,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1210 96),Z2324,Z3403⟩,⟨(R u1 Z415 1),(R u96 Z1427 96),Z2647,Z3697⟩,⟨Z689,(R (R Z1798 u103 103) u107 107),(R Z2804 u114 114),Z3881⟩,⟨(R u82 Z1010 82),Z2064,(R (R Z3017 u90 90) u114 114),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4129,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,(R u112 Z2358 112),Z3489⟩,⟨Z472,(R (R Z1496 u95 95) u125 125),Z2690,Z3741⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1854 39),Z2879,(R (R Z3907 u72 72) u107 107)⟩,⟨Z1053,(R Z2114 u107 107),(R (R Z3118 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4159,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2488,Z3553⟩,⟨Z568,(R (R Z1551 u78 78) u90 90),Z2727,Z3800⟩,⟨Z936,(R u34 Z1906 34),(R Z2910 u128 128),(R (R Z3929 u76 76) u107 107)⟩,⟨(R u82 Z1103 82),Z2172,Z3221,(R Z4039 u107 107)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1389 u95 95) u123 123),Z2610,Z3620⟩,⟨(R u15 Z622 15),(R u98 Z1732 98),Z2762,Z3837⟩,⟨Z965,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2962 u123 123),(R (R Z3950 u78 78) u107 107)⟩,⟨Z1156,(R u112 Z2261 112),Z3323,Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
