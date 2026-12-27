import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2521582 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102266796662930) (lf 139103322218709) (lf 3490127)) (node (lf 11745222791) (lf 12685090993) (lf 136905372803303) (lf 3441023)) (node (lf 972878684850651272) (lf 15906480331) (lf 203416228479026) (lf 12214362166)) (node (lf 3825606697) (lf 14832804051) (lf 2056439) (lf 3825606697))) (node (node (lf 13355901063) (lf 101717107859607) (lf 53332555735073) (lf 3424615)) (node (lf 10134659219) (lf 56630151012359) (lf 138004481728715) (lf 136349106503696)) (node (lf 51131384602653) (lf 114912858267791) (lf 2040055) (lf 136351925076026)) (node (lf 129205167022219) (lf 135254427353238) (lf 3514795) (lf 129205167022219))) (node (node (lf 5033517067) (lf 136351858475160) (lf 1917155) (lf 3375473)) (node (lf 116558702747794) (lf 7047094345) (lf 132507057873101) (lf 10469269532)) (node (lf 1261710) (lf 53331750363153) (lf 136905641107641) (lf 15033213024)) (node (lf 11142112670088899674126) (lf 16711885001) (lf 3440943) (lf 11142112670088899674126))) (node (node (lf 1171471) (lf 1548349) (lf 1108013067185963206) (lf 3408249)) (node (lf 12282159239) (lf 5302214667) (lf 13577380161132188794928) (lf 13825064995)) (node (lf 30239724199943) (lf 132506252353681) (lf 14020102025498824769596) (lf 136355548954736)) (node (lf 11879702673) (lf 5570650139) (lf 3350935) (lf 11879702673)))) (node (node (node (lf 9799024774) (lf 3825639475) (lf 139103322218653) (lf 3440987)) (node (lf 7600842263877932630150) (lf 1507504) (lf 131957033582792) (lf 83572547584016)) (node (lf 3959660571) (lf 14027432077) (lf 8121131061) (lf 126456051843126)) (node (lf 32438747488267) (lf 16443449557) (lf 8658067553) (lf 32438747488267))) (node (node (lf 40133852274697) (lf 1107986125593821334) (lf 106390194929471084095471648) (lf 3309929)) (node (lf 12013723795) (lf 15503794375) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 121506572230805) (lf 114363102478478) (lf 2023607) (lf 15435874371)) (node (lf 1548465) (lf 53332287332377) (lf 3522841) (lf 1548465))) (node (node (lf 11476787339) (lf 11584834534455804051498) (lf 958565) (lf 3482023)) (node (lf 10268893331) (lf 15638012103) (lf 139104396091597) (lf 10469531676)) (node (lf 53328528777241) (lf 114912858316945) (lf 1121531563521802424) (lf 136354475212896)) (node (lf 97318524477583) (lf 123709622493337) (lf 3359031) (lf 97318524477583))) (node (node (lf 43433863553039) (lf 1548475) (lf 1108012517094375590) (lf 3539321)) (node (lf 48932092846103) (lf 129206509478091) (lf 132507057660081) (lf 100067235512366)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 139105067245757) (lf 88859811120682653817520134)) (node (lf 16174686353) (lf 1558297153620230170) (lf 3227973) (lf 16174686353)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 1135030266232471708) (lf 3375457)) (node (lf 114908697059465) (lf 811075) (lf 59930565173291) (lf 102264245534736)) (node (lf 10537361547) (lf 1695823) (lf 68727597867061) (lf 138550679928886)) (node (lf 12550791339) (lf 9003002018649834406036) (lf 3162371) (lf 12550791339))) (node (node (lf 109961364447366) (lf 66524279136281) (lf 15101296856) (lf 3457387)) (node (lf 14161436819) (lf 127007486173319) (lf 68727060930667) (lf 113259898847256)) (node (lf 990878240020267148) (lf 53331750412365) (lf 13872528070710125199448) (lf 16912449603)) (node (lf 1941693) (lf 66526963769369) (lf 3309861) (lf 1941693))) (node (node (lf 13624500363) (lf 103916399648923) (lf 1612345848116297766) (lf 3424627)) (node (lf 10268893319) (lf 14027399305) (lf 1974385) (lf 126454307012636)) (node (lf 352291) (lf 132506252353743) (lf 16980598971) (lf 16912449637)) (node (lf 96218677297294) (lf 136904298930329) (lf 3522871) (lf 96218677297294))) (node (node (lf 113809185431691) (lf 139100906021021) (lf 62129454243881) (lf 3391869)) (node (lf 119307280507029) (lf 1679437) (lf 132506990543024) (lf 123156980039726)) (node (lf 127005875298439) (lf 14295916691) (lf 1139548161054703804) (lf 127005875298439)) (node (lf 3691421747) (lf 8389402717) (lf 3162439) (lf 3691421747)))) (node (node (node (lf 10134610055) (lf 11437260579666835947542) (lf 6510338127) (lf 3539297)) (node (lf 936828446616682632) (lf 1745101) (lf 1630362445917274154) (lf 9664503824)) (node (lf 837755303000948874) (lf 12322848423588720590862) (lf 16913465589) (lf 12483076154)) (node (lf 15772115115) (lf 16577519767) (lf 3350935) (lf 15772115115))) (node (node (lf 2885804043) (lf 12416639129) (lf 1859683) (lf 3244397)) (node (lf 46731190542357) (lf 5436416071) (lf 13429734148749317144652) (lf 128653061865496)) (node (lf 990895282651824268) (lf 62127843434513) (lf 136905775554745) (lf 128656685744206)) (node (lf 26941189316623) (lf 14564368537) (lf 3244331) (lf 26941189316623))) (node (node (lf 112710479093899) (lf 1126003273486450858) (lf 128108608643271) (lf 3277173)) (node (lf 12282159251) (lf 1663051) (lf 70926084186161) (lf 138548935098396)) (node (lf 1368103) (lf 132505178579089) (lf 68727329366109) (lf 138553901154406)) (node (lf 62125695688721) (lf 6376104011) (lf 3440955) (lf 62125695688721))) (node (node (lf 13892722831) (lf 16980091037) (lf 66528037642281) (lf 3539325)) (node (lf 828746454143238280) (lf 7315529805) (lf 7852417075) (lf 131953073193006)) (node (lf 126456052375686) (lf 6241820755) (lf 1056863) (lf 126456052375686)) (node (lf 3959873587) (lf 68725987057749) (lf 3359055) (lf 3959873587))))) (node (node (node (node (lf 1138823) (lf 12483739827) (lf 123709890928797) (lf 3539279)) (node (lf 13892706439) (lf 12617973936) (lf 132506789404873) (lf 3473791)) (node (lf 1269787) (lf 13758980237) (lf 2007157) (lf 113261912113206)) (node (lf 7046832169) (lf 16443416787) (lf 2048246) (lf 7046832169))) (node (node (lf 13356032135) (lf 1107986675685277862) (lf 53332287299617) (lf 3457383)) (node (lf 10403094675) (lf 12027628456416746422278) (lf 138004481728683) (lf 138548129792016)) (node (lf 85837127663781805736280084) (lf 113813078204559) (lf 16712130743) (lf 138550948364346)) (node (lf 1450155) (lf 135254024700054) (lf 3547567) (lf 1450155))) (node (node (lf 9597722763) (lf 1531963) (lf 827491) (lf 3408241)) (node (lf 1237015) (lf 7047159881) (lf 16175177963) (lf 95667980976156)) (node (lf 1228942) (lf 62128917192721) (lf 136904835801273) (lf 126458870415456)) (node (lf 11142112670088899641358) (lf 14564270233) (lf 3457327) (lf 11142112670088899641358))) (node (node (lf 25839664226315) (lf 68723570860085) (lf 1108013067185963174) (lf 3424633)) (node (lf 1253401) (lf 58829174300683) (lf 13577380161131920359472) (lf 15033172003)) (node (lf 56628540203047) (lf 8265082710607389065360) (lf 14020102025498287898684) (lf 138554572243056)) (node (lf 16174686383) (lf 1558297154291384394) (lf 3547567) (lf 16174686383)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 139103053717661) (lf 3473755)) (node (lf 1187857) (lf 581699) (lf 136355080093896) (lf 85771570872336)) (node (lf 3959644179) (lf 15906611405) (lf 8389566549) (lf 128655075131446)) (node (lf 58827831894059) (lf 14564368533) (lf 8658034801) (lf 58827831894059))) (node (node (lf 84122371432583) (lf 1515577) (lf 106390194929471083827036192) (lf 3359083)) (node (lf 14161207443) (lf 13490512007) (lf 1126029664986939562) (lf 100065759117336)) (node (lf 121506572230797) (lf 114363102445710) (lf 2039929) (lf 15704342595)) (node (lf 1450125) (lf 66526426865689) (lf 3490077) (lf 1450125))) (node (node (lf 13624270987) (lf 11584834534455804051482) (lf 1892455) (lf 3539313)) (node (lf 10268893331) (lf 13490512009) (lf 16980517101) (lf 113260167282716)) (node (lf 53328528777233) (lf 123709085573321) (lf 1121531562716496056) (lf 138553498501216)) (node (lf 96768768688294) (lf 136903762026649) (lf 3408183) (lf 96768768688294))) (node (node (lf 43433863536651) (lf 12685107357) (lf 1908841) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 129206509461643) (lf 132506789224625) (lf 102266258800686)) (node (lf 100617059360903) (lf 696403) (lf 139105067180253) (lf 100617059360903)) (node (lf 16174686353) (lf 1810525) (lf 3260741) (lf 16174686353)))) (node (node (node (lf 9597689991) (lf 7852236853) (lf 1135030266232406172) (lf 3440993)) (node (lf 114910844559503) (lf 11953940565911115726914) (lf 59930564976683) (lf 9664225296)) (node (lf 12550643867) (lf 44535523106831) (lf 112434676557187076642734132) (lf 12482797626)) (node (lf 11745452171) (lf 16577667271) (lf 3187075) (lf 11745452171))) (node (node (lf 109961364504713) (lf 66524279119897) (lf 15101296848) (lf 3506539)) (node (lf 7748434236364146507923) (lf 15503777927) (lf 62129722712141) (lf 123155503644696)) (node (lf 990895282651873428) (lf 53331750412361) (lf 13872528070710125199416) (lf 123159127523406)) (node (lf 1433647) (lf 66526426767385) (lf 3326245) (lf 1433647))) (node (node (lf 15944059559947) (lf 138001394393243) (lf 1612345848116068390) (lf 3473779)) (node (lf 12282175639) (lf 15638143177) (lf 70926084186217) (lf 128653330300956)) (node (lf 417827) (lf 123709085573265) (lf 16846250171) (lf 128658296356966)) (node (lf 1450033) (lf 136903761928345) (lf 3211577) (lf 1450033))) (node (node (lf 9731956871) (lf 1548445) (lf 66527500755017) (lf 3416479)) (node (lf 119309428007063) (lf 5436448843) (lf 132506722107568) (lf 11677769774)) (node (lf 100067236438150) (lf 14228807826) (lf 1139548161054572732) (lf 100067236438150)) (node (lf 3959857203) (lf 6510321693) (lf 3211591) (lf 3959857203)))) (node (node (node (lf 11208351879) (lf 11437260579666835849238) (lf 778319) (lf 3309923)) (node (lf 936845489248256140) (lf 14228750536) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 1286173) (lf 12322848423038629232654) (lf 16645005524) (lf 126456320278586)) (node (lf 15771984011) (lf 135254427451590) (lf 3416479) (lf 15771984011))) (node (node (lf 5033287691) (lf 16711622839) (lf 7181492323) (lf 3309933)) (node (lf 86321931657363) (lf 5973286983) (lf 13429788191944845590604) (lf 131951596797976)) (node (lf 10403111055) (lf 62128917192781) (lf 136905775456441) (lf 131955220676686)) (node (lf 34637770743847) (lf 15101272265) (lf 3326251) (lf 34637770743847))) (node (node (lf 10537279629) (lf 1126003273486450842) (lf 128108608643239) (lf 3309941)) (node (lf 12282159239) (lf 5302231115) (lf 62129454063665) (lf 11677319203)) (node (lf 30239724216359) (lf 132506252353737) (lf 68727329366077) (lf 131957099724906)) (node (lf 1450159) (lf 6376103963) (lf 3473723) (lf 1450159))) (node (node (lf 113811198713999) (lf 4228341815) (lf 108807456308923179341512744) (lf 3359103)) (node (lf 972861642219094152) (lf 7315628109) (lf 203417436569682) (lf 136351119769646)) (node (lf 3288670247) (lf 7852433491) (lf 1056831) (lf 3288670247)) (node (lf 3691405331) (lf 68725987057741) (lf 3408207) (lf 3691405331))))) (node (node (node (node (lf 1204359) (lf 12215279762) (lf 139103322218701) (lf 3359067)) (node (lf 113811198697607) (lf 1540280) (lf 136904835915977) (lf 3506559)) (node (lf 32437539397643) (lf 14832771277) (lf 8389599349) (lf 123157516910646)) (node (lf 7046897705) (lf 14295916693) (lf 8658067577) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 1107986675685277846) (lf 106390194929471084095537232) (lf 3211625)) (node (lf 14161191059) (lf 12027736542807803314182) (lf 1126029664987136202) (lf 85772107743256)) (node (lf 85837127663781805736280076) (lf 114363102478534) (lf 2023655) (lf 13825065027)) (node (lf 1548459) (lf 1777753) (lf 3383707) (lf 1548459))) (node (node (lf 10403029131) (lf 33539064487963) (lf 860261) (lf 3441009)) (node (lf 30238247673875) (lf 14027399367) (lf 139104127639757) (lf 100066027552796)) (node (lf 10335993998) (lf 123709085573325) (lf 1121531563521933528) (lf 128657893703776)) (node (lf 11142112669538808283150) (lf 16711884953) (lf 3506479) (lf 11142112669538808283150))) (node (node (lf 25839664226311) (lf 68723570860061) (lf 9076843046387410583718) (lf 3449251)) (node (lf 31338296188951) (lf 7181262859) (lf 132507057856721) (lf 15704342563)) (node (lf 56628003266567) (lf 8855378520966094717072) (lf 139105067245805) (lf 138555109113976)) (node (lf 1450129) (lf 1558297154291384346) (lf 3178821) (lf 1450129)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 139103053652125) (lf 3490139)) (node (lf 44533509398543) (lf 614467) (lf 136355549880520) (lf 95667175669776)) (node (lf 3959644171) (lf 14832738445) (lf 8389566517) (lf 131953610063926)) (node (lf 58827831861259) (lf 16443482325) (lf 8658034785) (lf 58827831861259))) (node (node (lf 110511187435657) (lf 66524279136309) (lf 123709890961617) (lf 3391851)) (node (lf 12013756563) (lf 15503843527) (lf 1126029114627145898) (lf 102264782405656)) (node (lf 121508719730837) (lf 113813011087502) (lf 66528306077785) (lf 16107044931)) (node (lf 1941681) (lf 66526963769417) (lf 3178789) (lf 1941681))) (node (node (lf 11476885643) (lf 11584834534455803985946) (lf 57731273252903) (lf 3359091)) (node (lf 10268893319) (lf 14564335817) (lf 16175177933) (lf 123155772080156)) (node (lf 53328528744465) (lf 132505178595529) (lf 1121530463204868280) (lf 15704342629)) (node (lf 96768768688270) (lf 136904298930377) (lf 3424567) (lf 96768768688270))) (node (node (lf 43433863536647) (lf 16980091067) (lf 66528037642343) (lf 3219847)) (node (lf 84628054252200188107210760) (lf 113263389532298) (lf 132506990739664) (lf 11677491246)) (node (lf 127005875364007) (lf 5704933395) (lf 139105067180221) (lf 127005875364007)) (node (lf 1466419) (lf 6510321749) (lf 3293509) (lf 1466419)))) (node (node (node (lf 10134560903) (lf 1499191) (lf 1135028616360984732) (lf 3490145)) (node (lf 114910844559497) (lf 1679561) (lf 1630362445917470794) (lf 113259361976336)) (node (lf 12550627475) (lf 12322848423588720623686) (lf 139104933028053) (lf 113262180548666)) (node (lf 15772016811) (lf 14564253847) (lf 3293443) (lf 15772016811))) (node (node (lf 1138699) (lf 66524279021593) (lf 15101264080) (lf 3539307)) (node (lf 15944596496403) (lf 1035941177416278150) (lf 68726792478797) (lf 10201374744)) (node (lf 990895282651873420) (lf 62128917192783) (lf 13872528070710125068344) (lf 13825253454)) (node (lf 26941189349415) (lf 15101272277) (lf 3162407) (lf 26941189349415))) (node (node (lf 86321394720907) (lf 138001260109979) (lf 1612345298024710182) (lf 3506547)) (node (lf 12282159251) (lf 14564270217) (lf 62129722695761) (lf 131951865233436)) (node (lf 811043) (lf 132506252353741) (lf 138555311341754) (lf 131956831289446)) (node (lf 26941189333009) (lf 9150593986187708924056) (lf 3359035) (lf 26941189333009))) (node (node (lf 113809185431687) (lf 2072765) (lf 66527500754985) (lf 3441021)) (node (lf 119309428007061) (lf 6241755211) (lf 1085497268139327664) (lf 126455514972206)) (node (lf 126456052433063) (lf 1744981) (lf 1139548160517701820) (lf 126456052433063)) (node (lf 3557187603) (lf 8389369941) (lf 3342663) (lf 3557187603)))) (node (node (node (lf 13355835527) (lf 11437260579116744491030) (lf 1843297) (lf 3342691)) (node (lf 936845489248239752) (lf 1630279) (lf 130307900334283) (lf 128652524994576)) (node (lf 33537319477275) (lf 114912858300615) (lf 16913440980) (lf 128655343566906)) (node (lf 129205167055019) (lf 118761350283414) (lf 3449251) (lf 129205167055019))) (node (node (lf 2885902347) (lf 136901614297241) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 117108525670547) (lf 7047028807) (lf 13429788193594314358860) (lf 136349643374616)) (node (lf 10335993998) (lf 53331750395921) (lf 136905641238745) (lf 136353267253326)) (node (lf 25841409253391) (lf 16711950553) (lf 3359023) (lf 25841409253391))) (node (node (lf 112710479126669) (lf 1126003273486385306) (lf 128108608413863) (lf 3252619)) (node (lf 1237127) (lf 58829174317131) (lf 13577380161132188991568) (lf 12214255651)) (node (lf 56628003282983) (lf 123709085524113) (lf 14020102025498824900700) (lf 136355146301546)) (node (lf 11879702673) (lf 6241804363) (lf 3506491) (lf 11879702673))) (node (node (lf 11745222795) (lf 4228341807) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 972878684850667668) (lf 14027432139) (lf 203417436569650) (lf 138550143057966)) (node (lf 3825541159) (lf 6241853525) (lf 778303) (lf 3825541159)) (node (lf 3959840787) (lf 68725987057693) (lf 3440975) (lf 3959840787))))) (node (node (node (node (lf 1204363) (lf 12483715218) (lf 123709890863261) (lf 3391835)) (node (lf 13892968591) (lf 1540272) (lf 136905372803273) (lf 3539327)) (node (lf 1946378251) (lf 15906513101) (lf 8121131093) (lf 12214640694)) (node (lf 1400875) (lf 14832836821) (lf 8658067569) (lf 1400875))) (node (node (lf 13745036271623) (lf 1107986675685179542) (lf 106390194929471084095537184) (lf 3228009)) (node (lf 10403111059) (lf 13893181639) (lf 1126029664987136170) (lf 10200834072)) (node (lf 103914386186389) (lf 936862535504150670) (lf 16577781943) (lf 15033172035)) (node (lf 1941675) (lf 66526963769429) (lf 3522833) (lf 1941675))) (node (node (lf 10403045515) (lf 32439015923739) (lf 893029) (lf 3457393)) (node (lf 30238247673863) (lf 14564270279) (lf 16980484331) (lf 102265050841116)) (node (lf 18143888220177) (lf 132505178595533) (lf 1121531563521933496) (lf 131956428636256)) (node (lf 97318524510351) (lf 136904298930389) (lf 3522863) (lf 97318524510351))) (node (node (lf 43431850270727) (lf 68723570810909) (lf 1108013067185733798) (lf 3473785)) (node (lf 48930482233367) (lf 99740291179273090748661770) (lf 132507057856689) (lf 16643981347)) (node (lf 56628540137479) (lf 8855446076609772716176) (lf 139105067245789) (lf 56628540137479)) (node (lf 1974449) (lf 1558297154291318810) (lf 3195205) (lf 1974449)))) (node (node (node (lf 4764852231) (lf 4094107701) (lf 1008927826794610844) (lf 3318163)) (node (lf 82209907429036952849072140) (lf 680003) (lf 1925227) (lf 100065222246416)) (node (lf 10537361555) (lf 8707854109071898132620) (lf 68727597867093) (lf 136351656640566)) (node (lf 10994520702000933650442) (lf 14832803989) (lf 8657969249) (lf 10994520702000933650442))) (node (node (lf 109960827576454) (lf 66524279136297) (lf 123709823844560) (lf 3441003)) (node (lf 14161240211) (lf 13893165191) (lf 1941613) (lf 10201096216)) (node (lf 846763051944411276) (lf 1712209) (lf 66528306077753) (lf 16643981379)) (node (lf 1548429) (lf 53332287234073) (lf 3195173) (lf 1548429))) (node (node (lf 13624369291) (lf 11584834533905444192282) (lf 1612345848116297798) (lf 3391859)) (node (lf 1253527) (lf 15638077641) (lf 16980484301) (lf 10469810204)) (node (lf 319523) (lf 114912858284177) (lf 16980599019) (lf 16107044965)) (node (lf 96768768655502) (lf 123709622395033) (lf 3473719) (lf 96768768655502))) (node (node (lf 9731956875) (lf 16980091067) (lf 62129454243913) (lf 3375485)) (node (lf 101715094462613) (lf 128656552321162) (lf 132506990739632) (lf 113261375242286)) (node (lf 127005338427527) (lf 679955) (lf 1139548161054703836) (lf 127005338427527)) (node (lf 32439284441139) (lf 6510321741) (lf 3342661) (lf 32439284441139)))) (node (node (node (lf 13355786375) (lf 11437260579666835947558) (lf 794719) (lf 3514795)) (node (lf 792713258540826760) (lf 1745097) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 12550627467) (lf 12322848423588720623630) (lf 138555110105300) (lf 123157785346106)) (node (lf 12550758539) (lf 14161600663) (lf 3326211) (lf 12550758539))) (node (node (lf 1812062219) (lf 11511025036863824265240) (lf 123709823844560) (lf 3178861)) (node (lf 29139004497941) (lf 1646665) (lf 68727060930637) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 53331750412305) (lf 13872528070709319761976) (lf 126457662455886)) (node (lf 26941189349391) (lf 16711885013) (lf 3162411) (lf 26941189349391))) (node (node (lf 9731940491) (lf 846779546229620890) (lf 135805324288227) (lf 3539315)) (node (lf 1237139) (lf 15638012041) (lf 62129722695729) (lf 136349911810076)) (node (lf 1315106070263562274) (lf 123709085556881) (lf 2072701) (lf 136354877866086)) (node (lf 62125695688745) (lf 6376104019) (lf 3391803) (lf 62125695688745))) (node (node (lf 11745239183) (lf 16980091037) (lf 66528037642313) (lf 3473789)) (node (lf 119309428007049) (lf 7315497035) (lf 7852548179) (lf 128654538260526)) (node (lf 126455515504774) (lf 5973385299) (lf 1139544861982818492) (lf 126455515504774)) (node (lf 32439284424723) (lf 8389369885) (lf 3162443) (lf 32439284424723)))) (node (node (node (lf 11208417415) (lf 101717107957911) (lf 53332555800657) (lf 3359079)) (node (lf 5570256915) (lf 56630151028807) (lf 138004616011979) (lf 131951059927056)) (node (lf 33537051025421) (lf 114912858300559) (lf 16712130791) (lf 131953878499386)) (node (lf 129204361715851) (lf 135254427451542) (lf 3482023) (lf 129204361715851))) (node (node (lf 5033385995) (lf 16711622809) (lf 1884387) (lf 3285391)) (node (lf 116558434312338) (lf 5973352521) (lf 139104396091627) (lf 138548666662936)) (node (lf 1261718) (lf 62128917192777) (lf 136905641238713) (lf 138552290541646)) (node (lf 11142112670088899674150) (lf 15101272217) (lf 3408175) (lf 11142112670088899674150))) (node (node (lf 13758505101) (lf 1126002723126591642) (lf 127008828350631) (lf 3375481)) (node (lf 1499287) (lf 7181295691) (lf 13577380161132188991536) (lf 12482723875)) (node (lf 56628540153895) (lf 132505178546321) (lf 14020102025498824900668) (lf 138554169589866)) (node (lf 16174686383) (lf 6241804315) (lf 3522875) (lf 16174686383))) (node (node (lf 13892706443) (lf 4228309039) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 972878684850667656) (lf 14832738507) (lf 203417436438578) (lf 102266795671606)) (node (lf 7046766631) (lf 14564368595) (lf 210015311609918) (lf 7046766631)) (node (lf 102816619585683) (lf 68725718556701) (lf 3457359) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9e34b81d90de1 0x1da619a84190629 0x1dae1458291089d 0x1db60a7815508a1) (w 0x187a3b7c2cd0535 0x19942e047718cfa 0x1d223bac6210ee7 0x1ada3bbc74308da)) (q (w 0xec435d47798762 0x1d0a3bdc7610e8e 0x198a3bcc7570ef2 0x1994322477d8cca) (w 0x14cc271877f8cc6 0x1e0e1e1829a8f03 0x184a3c2c67d0b79 0x14c2331c6630cca))) (q (q (w 0x19ec2bf478788da 0x19f430847898b4a 0x1e3633e867a8f17 0x10ac3c7c57f0c22) (w 0x175633e85d48f23 0x1e4e3aa83430d35 0x11543cac59f0c45 0x1e363c6865e8f2f)) (q (w 0x8ac11247998afe 0x1e7600c832a8f37 0xcac3cfc2fd0edd 0x1e8e33e86408f43) (w 0x15fc27187a58cf6 0x17a432e86388f4f 0x6fa25dc2930976 0x1e1432047a982c6)))) (q (q (q (w 0xfcc36a47ab837e 0x1a16342857e8f5b 0xcb23d7c0cd0285 0x62c0e047a18f42) (w 0x1ece06f81448f63 0x1ed6164845d0915 0x1ede16282cd0741 0x13b230fc7a30c3d)) (q (w 0xdfc3cf47b9897e 0x1ef625f84a48f77 0x10d23dfc3d10201 0x78c14447c1879e) (w 0x1f161a884348f87 0x4fa3e3c5250b05 0x33c0a147c9819e 0x1f3604381408f97))) (q (q (w 0x1f3e1df80cf01f5 0x1f4637480870e05 0x1ba43e9c07d0011 0x1f5e2d2866e8fab) (w 0x17fa30ac6170c29 0xd6c21a45ff8c92 0x180630b86008fb3 0x16742e645c58b8a)) (q (w 0x181633e86048fb7 0x16842ee47dd8c22 0x1f7e33985d68b43 0x19ba2d0c5a10c19) (w 0x44400447e18c0a 0xa223f2c10f0fc7 0x17ba3f3c2850352 0x1fa62d982930b32))))) (q (q (q (q (w 0x1014200834b0535 0xc923f5c431086a 0x1a042bf47ed855a 0x1fbe1a284328d03) (w 0xf3c1e4829b080a 0x100414d47f18fd6 0x6b414347f3880a 0x1fde13a85750feb)) (q (w 0x170a3c1c3b90f05 0x1fc39947f98b3e 0x1fc00447fb8012 0x1e163c2866e8ffb) (w 0x1ffe39980870de1 0x1d2a400c3450535 0x19f42e44803882e 0x201e2948224900b))) (q (q (w 0x202628d83070add 0x1924341480b8536 0x170e2bf85c3101b 0x168c2e3480f8386) (w 0x20460c981cc8b8f 0x9d4409c1db050d 0x205e0fc821c902b 0x50240cc6730ce1)) (q (w 0x207608b881b80fe 0x1bfa40fc1db0df9 0x21c0e6482184d2 0x209608b80089047) (w 0x1bfc13f81db0dd5 0x1c0c40e8008904f 0x20ae2f282929053 0x1c8c416c275050d)))) (q (q (q (w 0x9fc40f482f904e 0x16642d948318e22 0x193c27f459982ae 0x15442c145b38b36) (w 0x20d603e81409067 0x45441bc0c9027d 0x20ee0d182589073 0x2241ec2690506)) (q (w 0x72a41fc117022a 0x6742554841833a 0x21c0a248438aa6 0x211e3ef85ca908b) (w 0x92a424c21d0496 0x1f5c2fc484b83f2 0x213e33e85f8909b 0x214e18c88518c22))) (q (q (w 0x181a42ac35b0fe5 0x8fc3df46078ce6 0x1cfc1a887628f7f 0x1c4442a870c90af) (w 0x16242c2874890ab 0x162c2c7874890b3 0x1c142c6870e90b7 0x1d2c40a86f090bb)) (q (w 0x1dce3b985cc90bf 0xa1a430c22b0a91 0x219613a886383ce 0x302433c2390fcd) (w 0xa6a096c38f025a 0xd14219832505fe 0x21ae050812c90d3 0x13c4436c1a70395)))))) (q (q (q (q (q (w 0x114a437c35103be 0x187c271487188da 0xe3c09480c08c3f 0x10ec3a248738146) (w 0xee41b8839e90eb 0x13bc167848a8773 0x16343b0487789e2 0x13ca42dc85b0e8e)) (q (w 0x191a43cc2cd05a6 0xfdc3a546478b3e 0x6c4255487b8d9a 0xa641b3487d834a) (w 0x14e41204367852e 0x18ae33e862a90ff 0x1dfc29b48818cbe 0xac4195488389ba))) (q (q (w 0x9940c5824c910b 0x22263328650910f 0x1d1c378886d09dd 0x11ac3bb815902c6) (w 0x197c2e58533042e 0x193432785a50b36 0x10ec2be857909fa 0x1d2c28287450e86)) (q (w 0xbf4177486d8e92 0x2236195832d1117 0x58c3a381e30de1 0x172c29982170eee) (w 0x193c2d2859b0cbe 0x15e427e886d0c9a 0x1d143a1843b0afa 0x21b63a4874b0a0a)))) (q (q (q (w 0xa1a447c5290481 0x7e438b82691076 0x8ac2c0886d03da 0x20ee29487050a4a) (w 0xcaa33ec67d0c99 0x14142b0486d855e 0x224e00281189123 0x172a012c2af0049)) (q (w 0x193244ac64f0ce6 0x13f43ebc5610fae 0x225e2bc81f904ca 0x14da44cc10f027d) (w 0x35c004489b8cbe 0x220a44fc0dd113b 0x220e2bc84b108da 0x14cc2ae88190cc1))) (q (q (w 0x20ee20b883a9143 0x228e12d81a504bd 0x1cca41dc5211075 0x19ac2c848a58836) (w 0x55c00085ad114f 0x22ae28385349153 0x22b638a80790d21 0x1ffa457c6730c9d)) (q (w 0x22c620b87ff8836 0x15f427e88950431 0x22ce0c581c4912b 0x1d243e482310d65) (w 0x15841eb84fa916b 0x16942cd866f0c9e 0x74c0e185bd0b7e 0x58c142828904c2))))) (q (q (q (q (w 0x1842be85790ffe 0x1d2428285290e0a 0x14943a1843b0a42 0xf5e41d874b0e8a) (w 0xf5a2dec019027d 0x164400043d7882e 0x206432145918b26 0x1ffe010832a8b27)) (q (w 0x16fa45bc50509fd 0x22ee2eb88b98ce6 0x22f60e881a3039d 0xca45fc1f90431) (w 0x960ba802505a2 0xce390818b0df5 0xa120bac4171149 0xf6c12548a584c2))) (q (q (w 0x19bc2ec88a50ac2 0x193432885a50b3a 0x15f42bc81f909fa 0x97c06b820487b7) (w 0x126c0898187028a 0x1c5c2c083d910f6 0x14843a4850507b6 0x14943a187450876)) (q (w 0x105c41d85290e0a 0x22521ecc3d71006 0x14840a280c3116a 0xbba44ac5290e0a) (w 0xabc196832b068e 0x1d1c44a883f022e 0x18bc1ec855d0962 0x19442d2859d0cde)))) (q (q (q (w 0x1c5c2bc84fd0c9a 0x14843a4850507b6 0x14943a187450876 0x105c41d85290e0a) (w 0xf661eb880302ea 0x20fc08b82af1119 0xcb402880088c5f 0x97c1cc80dd01ae)) (q (w 0xf640f6862f028a 0x10ec28283db0e2e 0x1d1438287490e86 0x16044018175082e) (w 0x148429483d71076 0xd3414d43d78a4a 0x15f40fc824e87b3 0x18be0b181c487b7))) (q (q (w 0x50a2d1c5a30bbd 0x193600485df81ba 0x1152328c0c30289 0x1754337480382c6) (w 0x50a41dc24b0bab 0x167c2e7488d8106 0x1fec175832c912b 0xe6406e80d7113e)) (q (w 0x13c25648b58622 0x230e2c088c1809a 0x1b34132883b0ac1 0x7e4004810f10f6) (w 0x15f42bc883f0e2e 0x50a41dc1030e96 0x5d420b83d7116a 0x4fc461883b0106))))))) (q (q (q (q (q (q (w 0x1d2421f8505116a 0x14a429085250e0a 0x105c3a583d702ea 0x20ee257855e87af) (w 0x22d629085050e91 0x13bc27882cf06c5 0x12402584ac918b 0xd0c0ec84e2918f)) (q (w 0x232e25f84a69193 0x7143b381870e8e 0x17342ce85c10386 0x16043788163042e) (w 0x17e2466c3d70afa 0x227c09f45f98f46 0xf6a3d1c17505d6 0x6740e648cf8bae))) (q (q (w 0x20fc0fc871691a3 0x21c03c8083119a 0x1c1421f814300c2 0x227c29287430a52) (w 0x1e8e0ba87a3009e 0x8ac466c2750509 0x1e8e20b83d70f46 0x1402423c847042d)) (q (w 0x147c21f48d383f2 0x10fc26384a491ab 0xf5c3d185810a4a 0x18be2be862e8f47) (w 0x146a46bc0ab027d 0x22e432748d98712 0x18c632486308c9f 0x19260d281a90399)))) (q (q (q (w 0x22e60e8801f02f1 0x50a44ac8950c45 0x146c2b743998732 0xa6417f830111b7) (w 0x1e8c1eb858105de 0x1c121ebc04f0a42 0xf5c0a048dd882e 0x18b6339862c87af)) (q (w 0xcb40ba48df8b96 0x9221ccc39907ae 0x120c27643d78b46 0x238e20b874291c3) (w 0x4fa472c0d7027d 0x1420b8717107e 0x105c3fd48e781ae 0x23a60ba83110106))) (q (q (w 0x1c5a473c8e70732 0x239a475c115082e 0x105c3a248ed8316 0x13b23d1c7a311da) (w 0x166c46748ed895e 0x238c46e862f0b7e 0xe6403088e50206 0x239c3d185250a52)) (q (w 0x1e8e1c685748b37 0x22c41cc859b11d1 0x19ac2fb43998732 0x17de282873e8b37) (w 0x22458c351085d 0x20c3d748cf8106 0x239e16a809c91bb 0x158a477c26d0ae5))))) (q (q (q (q (w 0xed414d48f18962 0x23ce1d1839f054e 0xe7c47ac2c70569 0xa9c1d048f78746) (w 0x12c427048f98776 0x1886332862091f7 0xa6a332c2ad0659 0x1edc1cf88fd870e)) (q (w 0x21c19448ff860a 0x240e1c084309203 0x137a3ddc7bb0741 0x12460df84510922) (w 0xa6a482c48b09d9 0xeec14d49078712 0xabc1d14909876a 0x86c3b981be9217))) (q (q (w 0x24361a884f08ee7 0xa6a487c3cd0535 0x242421a4911858e 0x2456484839c9227) (w 0x151248bc3810535 0x2bc09f49198a3a 0x2b409f491b873e 0xe6a48fc229123b)) (q (w 0x19cc2fd4921863a 0x188c24845d78bae 0x16742cf86410b82 0x17242e685cf0b4a) (w 0x15e4118846d0436 0xdca248c1630afa 0x12242a2459d8702 0x12460ec84908b3f)))) (q (q (q (w 0x16962a2838d0861 0x158a2e4c34b1001 0x62c25881c10f0a 0x1fd22e6c57d0af2) (w 0x21c19647858362 0x248e0bb82289003 0x35409f8925815a 0x1bc0188098924f)) (q (w 0x445385e49253 0xa401385e58526 0x3ac07680b9016a 0x7dc4544027828e) (w 0x187c228402983de 0x1cf205cc46d02c6 0x15e405c40eb8836 0x3b6481839e8173))) (q (q (w 0xa6a0f7c2410509 0x1bc0a041f786b6 0x229e20d87028c3f 0xdca481c41b0d61) (w 0x24b61d0892b86fe 0x24c600e892f8746 0x14499c0dd0286 0x10d41828430926b)) (q (w 0x24e60538142926f 0x1fa40ab493b8282 0x10cc16684308fd3 0x24fe1c4856e927b) (w 0x1bc24a0c2cf0869 0x104a4a1c6ef0832 0x10aa208c4110532 0xb1c1cf44138686)))))) (q (q (q (q (q (w 0x15cc37e49458746 0x117e22f843e928f 0x14d24a4c3570865 0x14143c6c57f0f1a) (w 0x25363c784269297 0xf8c4a7c6070cfd 0x16241f889518afe 0x149421f4953882e)) (q (w 0xb6c17085e492ab 0x255e1de839e85c3 0x256624d82470a01 0x256e1cb83950721) (w 0xc24aec4b10929 0xa6a00bc0170596 0x243a1e7c3cf0792 0xd540fb490f878e))) (q (q (w 0x13cc0d684ec83ef 0xa6c18384a892bf 0xc24b0c2cd0f3e 0x258e04e809b0026) (w 0xe8a0f8c1f10fd1 0xfc41f34965855a 0x13c023832892cf 0x13ec30b865492d3)) (q (w 0x1e40a146558c1a 0x11bc19f84dc92d7 0x25be463808892db 0x25c60a481110d85) (w 0xa124b9c3330855 0x19fc2bf497584ee 0x25e61fe894c92ef 0xfcc37e82710d85)))) (q (q (q (w 0xfc44a3897b87e2 0x25f61f8894c928f 0x19fa4a3c3eb128d 0x19c62bf86710ce6) (w 0x17bc14946738aba 0x15fc40686228bdf 0x188e37c846d089e 0x151233fc07f0659)) (q (w 0x1e2c212480d89ca 0xcbc18a467b8cf6 0x25fe2d186868f17 0x13724c0c57f049e) (w 0x1be423687870efe 0x178c2e8477f8dea 0x15fc10c86870ba3 0x261613286c29307))) (q (q (w 0x261e1cd8021073d 0x2626194801d0649 0xcb24c5c2650495 0x8ac144498d8042) (w 0x26462e8821c931f 0x264e4c382b50735 0x10ba4cac3bd0b3d 0x1e643c34997877a)) (q (w 0x89400f81769333 0x4cc361499b8446 0x1e963d2857e933b 0xa4a4cfc46d089d) (w 0x164c2ae45e98bd2 0x123423049a189ba 0x269624085449347 0x269e0c382d90955))))) (q (q (q (q (w 0xf5221bc32f086d 0xf561cd83a301a6 0x11fa2f6c5ed0525 0x26a6227845502fe) (w 0x15fa4d5c3bd1325 0x214c215467b8cf6 0x183630b860c935b 0x1be24bfc97f0afd)) (q (w 0x188c37a49af9332 0x26be4d786f48c47 0x264a4d8c27b0dd5 0xbb24a1c943076a) (w 0x26ce25384a500a2 0x19fa4bfc97f0495 0x15bc37e467f85d6 0x26de1f583f1136b))) (q (q (w 0x253e2bf894f07c9 0x10cc4dcc3870869 0x26f623585309377 0x50a4dfc2ad0735) (w 0x270e09f89c1808e 0x26924e2c07f119d 0x14944b249a58a3e 0x1e1e2c5878692cb)) (q (w 0xa9223dc44508f5 0xa3417342a58516 0x11f6222847c85cf 0x144a23fc44508fd) (w 0x111c25e45138892 0x12e622384b8897b 0x5a20c7c151031d 0xa2c1514169829e)))) (q (q (q (w 0x10f60aa843c8547 0xee2410c2391041 0x105c4b343b98196 0x209e11c882692cf) (w 0x10c2209c58f0825 0x8e441749c78806 0x212613d8848905f 0x25f2170c28d05c1)) (q (w 0xa54434497d882e 0x16562ca800090d3 0x55a000c5970001 0x16bc0ab45978b5a) (w 0x55e2d881568b5b 0xa4a2d7c5e70525 0x1a1c2bf42938bd6 0x15fe341857e8b63))) (q (q (w 0x169a2d5c6170b55 0x178c2d445a78bc6 0x178e33585f08b53 0x16da2dac66b0b69) (w 0x19b42d645b78cd6 0x16be33685ae8b5b 0x17a22f3c65d0c4d 0x18fc14945e98cba)) (q (w 0x165630785948527 0x16ea2f5c60f0bd9 0x178400045bb8bc2 0x110c148843c8003) (w 0x178613e8886887b 0xc922f6c58912f9 0x181c2fd45f1853a 0x185e11d86e88c1f)))))))) (q (q (q (q (q (q (q (w 0x4244c5462784f6 0x9ec06f86e88c7f 0x87e10f82008cbb 0x1bba335c30b09e1) (w 0x11d43f4466d8836 0x26142b0468388e6 0x1382343c3eb080e 0xbbc4c648878f4a)) (q (w 0x2616264890492fb 0x1844c5c1030281 0x17fc306831707ce 0x263616f857f0d0a) (w 0xc944e4c04b05dd 0x26fc37749cb8656 0x273e0d684f2939b 0x1be44ae86310afd))) (q (q (w 0x1f841f349d18dee 0x9941fb81090ac6 0x275614e89a293a7 0x2fa4ebc273050d) (w 0x28609f81310142 0x1bba4ecc4071291 0x276e16c82df0fda 0x2776235815908cd)) (q (w 0x22443c4b1110d 0xe8a06cc0d901c2 0xd4421949df8566 0x74c130828693c3) (w 0xc7444f891493c7 0x1e1425289b305d6 0x12c437b843f0702 0x1be41f5832f1342)))) (q (q (q (w 0x11b414d84010dfa 0x100437e85050df2 0x17f24f2c6f50536 0xa8418c45fd9112) (w 0xb82033c06713cf 0xf941f389e986de 0x3744b749eb8836 0x27ac081813f0282)) (q (w 0x1df4299847300ce 0x19d4115884f0c0a 0x13a42ae82890cde 0x1b6c37989b3095e) (w 0xcbc21f86fb0a0a 0x106c37a83610d1a 0xc5a033c3510dde 0x7b403084fd0bfa))) (q (q (w 0xc52239c8a30282 0x17fc48a85fd853a 0xf9c004860b01ba 0x11cc0818115022e) (w 0x14a4374827b0dd6 0x1bdc21d898d05be 0xfac1ba858300ce 0x100437e85050702)) (q (w 0x1bbc20d86f5065e 0xa6c37d89e506a2 0x11ce4dc829a80cf 0x11ca305c7e107c9) (w 0x213418a406780ce 0x11ce25882df0aba 0x2732033c7c700cd 0xa123f0c41b0a4a))))) (q (q (q (q (w 0x454102484d8456 0x25be12e891584b2 0x26524dcc51f0b05 0x14842c149958a42) (w 0x263a033c067139b 0x138c299898f83a6 0x19dc33a86470efa 0x154c37582650ac2)) (q (w 0x11b44d084b10dee 0x279637c85050dea 0x1bdc22089d508e5 0x11ce37c86fb0a0a) (w 0x994084860b0ac1 0x19bc32e87888c17 0x275637582650ac2 0xe7c37784730aa6))) (q (q (w 0xfac19789e5137e 0x27b637d85050b02 0x12c437b85530dd5 0x27be2b0855d04ca) (w 0x14ca4f6c9ed0869 0x11b435486e90462 0x23cc37a80cf01be 0x1df44f687e11286)) (q (w 0xfac37c89ef0cea 0x100c3618381070e 0x1bec28280670b02 0x27b614d84010dfa) (w 0x264a4f8c48b12bd 0x16041c083870f8a 0x27ce4f6829b00ce 0x275232ec65d0dd5)))) (q (q (q (w 0x74c04749d58a0a 0x9840a0828700c2 0x1584081811d023e 0x169c303881907ce) (w 0x1a3418a86030bf6 0xb7c1f5832f06c2 0x27542a986f7086a 0xe6c1cf86ef053a)) (q (w 0xe1c1f589f3137e 0x160420186c30702 0x1bf437d850500ce 0x23e4f6829b0802) (w 0x1f844a1835113e1 0xe041c389ed011e 0x23e03385810536 0xf9208ec6270dd5))) (q (q (w 0x47e2b0863f09f2 0x25dc33787df0c0e 0x169e08482650f12 0xc522fdc6eb023a) (w 0x10d22fcc4dd0bf2 0x12c416f85f9065e 0x1bbc2fd85530dee 0x1b0c37c859f137e)) (q (w 0xa742a2846b0a92 0x15822fcc5810736 0x1f144d544f989f2 0xe041f585f9134a) (w 0x23c20184010dfa 0xe1c0338581071a 0x1f142cf45f98536 0x23c2fc87e11286)))))) (q (q (q (q (q (w 0xe041c680670b02 0x2682033c29b070e 0x10fc23689b3095e 0x22047c5050dea) (w 0x19c21845f981aa 0x17ee25784dc80cf 0x180e28284b10efd 0x50a313c01b0011)) (q (w 0xed4033477f8186 0x140c27d40678536 0x250e2f586288fc3 0x18ea4f6c5270b05) (w 0x1bd225cc4b90bd6 0x12c00449f18a4a 0x180e30186f893e7 0x25724fac0730285))) (q (q (w 0x141421d87871102 0x261c05380089103 0x129437b49f7873e 0x27ee1da843093f3) (w 0x154c37e83f713a9 0x79c14449d58a9e 0x27fe130856093fb 0x12dc3f44a01850a)) (q (w 0xa240e984e29407 0x14dc115852f140b 0x197c29886410cbe 0x40c061813e8a5f) (w 0x28261348286940f 0x40c0994a0b83ce 0x1e963d284dc941b 0x15be28a84c70add)))) (q (q (q (w 0x13ba507c369073d 0x140c2a44a118986 0x42408f4a138456 0x14144da411f87ee) (w 0x24dc03349b58a06 0x195632a83e2942b 0x3c609f80f10261 0x4e409a80a3017d)) (q (w 0x14d411588068263 0x1ba408c877d015a 0x1a1c13d80470cea 0x2754375813f0286) (w 0x101c36185050aa6 0x11ac4af86f88ceb 0x1df4337853113de 0x1a1e1f586090c0a))) (q (q (w 0x1a3433485a9004d 0x2411889290a6a 0x37c06e80d70dd2 0x40c083813f0186) (w 0x1bdc16f868707ce 0x1b0c1df86a90cea 0xfac2038305061a 0xbc436d86ed0de6)) (q (w 0x28541d286ef00ce 0x9e37d85050b06 0xda418c829d0745 0x1bac0a1860b00c2) (w 0x19bc2a989d5109e 0xfdc4f289ef08e6 0x1be437d85050dde 0x9ec43386e8820f))))) (q (q (q (q (w 0x44c07844738dd6 0x741d140f188e6 0x1974004814308e7 0x43c089811106e6) (w 0x41c36180f10142 0x10cc197830906aa 0x28540338299004e 0xdcc1d140278b06)) (q (w 0x11c0448005003a 0x1ba406f813f0286 0x10cc375835704f6 0x9c37e84050aa2) (w 0x9e03382990b06 0x1be437b82df1101 0x255437a8905094a 0xc2c17f83050a4a))) (q (q (w 0x3c62c086fb00ce 0x14944aa860313f1 0xcbc17e830706aa 0x1bec03380f10866) (w 0x10ca078c581074a 0x3c437e84051016 0x19c14c80270b02 0x13b2013ca150dde)) (q (w 0x8ac50040f188d6 0x14144bb894b1032 0xb7c4a8410787d6 0x15841fa87e88b53) (w 0x8cc23b828504c2 0x14bc40c822b046a 0x1be44bb87891296 0x41c219832f06aa)))) (q (q (q (w 0x1bcc28283bf0d52 0x19c17886db0dda 0x10ca083c3a50df6 0x8d60338405060e) (w 0x268c37a846d0a5d 0x1e243008315053a 0xd5416f86f90d0a 0x10cc37b8441065e)) (q (w 0xa6411a88db0a9e 0x8d603384050df6 0x8d42c088090865 0x9c08386fd080a) (w 0xe9437780670532 0x12f424a4027942a 0xfac4bd8574820f 0x180e13b8574846b))) (q (q (w 0xfcc2ba82770d85 0x3c152460b87d6 0xcd418b8769054b 0x1bcc28481568cbb) (w 0xf7427d46758db6 0x197416f843d0cea 0x16bc2f585f30c36 0x1374236847908ee)) (q (w 0xfb41f786ed0de6 0x18043408889066a 0x19d63c486410d0a 0x1bec33a84af0c05) (w 0x1a1e1f986c307d6 0x202636183eb0c05 0x11ea405c3350cf5 0x13dc3c68531030a))))))) (q (q (q (q (q (q (w 0x41c340877d0876 0x16bc2f486250c72 0x18b416f85a906d6 0x7ac346447b92ee) (w 0x1896197833709e2 0x10ec24a4867884a 0x12bc25f86f705be 0x149430586f51103)) (q (w 0x25dc31686870df2 0x13c24bdc6ef0de2 0x279625f89d583d6 0xcdc23d868d0dee) (w 0x109419783330662 0x1bb437986850c2a 0x1bec40586f90dfa 0x1bc42c1897b13df))) (q (q (w 0xa924bdc6fd0dde 0x125418b83150876 0x1be425f86f705be 0x180430584af0cea) (w 0x1bec4bb86850c5a 0xfbc20f85af0be6 0xe9c1d686ed0de6 0x42fa460b8df6)) (q (w 0xdbc01e89f9801e 0xf9c3b483170cba 0x181c16f85a90932 0x1a1430089770c5a) (w 0xdc4fc4a01866a 0x1da418b865d06de 0xde19a83e307ce 0xda44fcc0cf073d)))) (q (q (q (w 0x10f450cc4fb142f 0xdc16d85eb0c36 0x1374296846d1402 0xeb436d86ed0de6) (w 0x22241d886a9074e 0x18044bb86070d02 0xcd43c486410d0a 0x102c206829a9403)) (q (w 0x40c030813c9437 0xda414e83e50632 0x287606789f90742 0x181c1d886a9066a) (w 0x287e342860112ee 0x12fc37b8a170b51 0x28863128428942f 0x285c51084231439))) (q (q (w 0x1aa43778a1f0df2 0x18044bb86070762 0x20b250bc6850c2a 0x11b450ec4e303a6) (w 0x279c4f54a1f866a 0x1f243e5810300c2 0x1be44408a210846 0x285c29286f5143e)) (q (w 0x18b430086150c82 0x25dc34287890c0e 0xeb437786db0de6 0x279e1d886a9074e) (w 0x279a4f5c4390a01 0x25ec37d86ef0c16 0x18f24bdc6fd0de2 0xe9433d49e78b32))))) (q (q (q (q (w 0x1bc437c83350cf7 0x288646986ea942f 0x1be437d86750de1 0xe2446d46758dde) (w 0x1bc433a84af136e 0x1bf43778a1707d6 0x27be1d289ee8ceb 0x285e342861510cd)) (q (w 0x1bc249fc387127d 0x27be4bd86ef13de 0x18b444087c70de9 0x24fc46d488192ee) (w 0x27bc1f588811447 0x1bf4377897b0cea 0x22064ac83e88ceb 0x22041b5836f0bc9))) (q (q (w 0x137424d84b3031a 0x1bd4236843b053e 0xc5c14e800f1346 0x1bcc37c83350ed2) (w 0xb7c37d86db0dda 0xc542f982a492b3 0xeb420f85af062e 0xe1450683e8854b)) (q (w 0x132c4ac441f86d2 0x1a14300857f0c8e 0x22244bb86070c5a 0x11042a886eb0d02) (w 0x25ee2c0854f0dee 0x1f2443383b10d51 0x181c16f83e70206 0x219e342861512ee)))) (q (q (q (w 0xe6c14e86250629 0x107e13b841e8c4b 0x40c20f88d706e5 0xb7c312836907d2) (w 0x1a1430089770c0e 0x219c1f986c307d6 0x15fc323895912f6 0x222431686850c02)) (q (w 0x25dc30385810882 0x153c37b86fb0d02 0x267220fc5510dd6 0x1e32312c1030212) (w 0x18941f484f7109a 0x132424a829b0716 0x1bdc257856d0ad6 0x181c2a886eb0a9e))) (q (q (w 0x15ae1d289770c5a 0x1094199833108f5 0x15b613b857688f7 0x1b0c13b88d90aed) (w 0x15ac23d83eb07e6 0x2564268841f074a 0x18b430086150c8e 0x1a142bf88890c0e)) (q (w 0x1bac16f868112ee 0x153c2a886f70882 0x1bcc37e86750b02 0x1bbc37d86f10dda) (w 0x138c0c08532883f 0x11b421e418188f2 0x82c10784fd0a66 0x17ac30d818102ae)))))) (q (q (q (q (q (w 0xe9c2ae8561096e 0x1df440c8647075a 0x25dc2bf880b1112 0x60619a85050d02) (w 0x6042b5c4b10ab9 0x25dc40c83f10a0a 0x1074188841e8303 0x1bb436d86fb0302)) (q (w 0x11b44f846258de6 0xe9419a84dd1402 0x219e1b4839a8ceb 0xadc37686f30975) (w 0x256614e886691af 0xb6c4bdc76907c6 0xb6e1d383a511ae 0xb6c46bc9551365))) (q (q (w 0x1bf418886f70a9e 0xb6e25786fb052a 0xb6c16f8a1f006d 0x60437e860d0c02) (w 0xadc37986ed0db6 0x202c33a86850c4a 0xb6e37d857f0c8e 0x1bf437b854f0c15)) (q (w 0x1bcc37686db0302 0x2202305c2db0df6 0xe40c7800106de 0xa94150843b0936) (w 0x182c16f8769062e 0x222430686010db6 0x17bc4bb862d0d02 0x1bcc1f785e90b72)))) (q (q (q (w 0x1a1431282b70dda 0xb6c1f686fb066a 0xa9613b82868073 0x1bdc2a7868705b5) (w 0x1b6c37d81810dfa 0x55a0c0c6f30dda 0x1144271850902f6 0x1974236843b0f0e)) (q (w 0x1a043be8621066a 0x60416f857f0c8e 0x16bc2f585f30072 0xadc16d83ef07da) (w 0x1bcc34286010c4a 0xe637d86db0dda 0xe6c0bdc0ab06e5 0xb6e15481818742))) (q (q (w 0xa5c4d9843f12aa 0x107c2a784bf052a 0x107e1d2841d0dfa 0x16e62b0826110c5) (w 0x25dc40c841f0a0a 0x1bdc37c83110df6 0x182e08187c8883f 0xaa4292848308c1)) (q (w 0x197629289048c4b 0x107c16f860b07cd 0x183401c83b10d52 0x285a20fc6fb0d0a) (w 0x23b2305c6fd097e 0x1414298855d08d6 0x2064340877d0c16 0x1854212832f12ee))))) (q (q (q (q (w 0x6140ab460b8d0a 0x17ac2988561041e 0x11ec1b585051296 0xcc430586f70b52) (w 0x206420f84250666 0x1a044bb86150efa 0x1b6c37686f30d0a 0xcc601c86f90df6)) (q (w 0x27e4081836907c9 0x154c2c1441f8f92 0x182e069817288f7 0x9dc33ac1eb050d) (w 0x5340a4868d0d86 0x1bf413b88628d0f 0xcc41f883f30d86 0x118201cc0390df2))) (q (q (w 0xb3c27743318552 0x7ac279478789e2 0x27be0f58288933b 0x12ea4efc0e113bd) (w 0x12ee23684dd05f6 0xbd617d82f50929 0x15aa2f3c5e70c71 0xb24231456b8a0a)) (q (w 0x3c422749f188d2 0x149415983a081e3 0x2836102825e9403 0x285e16682d30f71) (w 0x344065c0cb0011 0x1bc4188802681a3 0x7dc2194a1f8072 0x1bc449e8a1e944b)))) (q (q (q (w 0x9142b04a278072 0x181c40c84ff07ca 0x91634089771112 0xa1407f886b0201) (w 0x9a40cc825c81ff 0x13fe4fd8a248203 0x21ae14b82c50301 0x27ee01383bb0fb1)) (q (w 0xb6e14b852505b5 0xe4378831113f5 0x28ae43584349453 0x23a516c48312bd) (w 0x10d4197886b0b02 0xfac2b586f705b6 0x287c14a83bb144e 0x28a437c89771032))) (q (q (w 0x1bc437e86fb0622 0x24f4013408f8072 0x1bdc2fd89b2804f 0x15fc4c685810c8e) (w 0x10fc197886b08da 0xb6c21a86f90dea 0x1fcc20283bb13f6 0x23c188802707d6)) (q (w 0x9e37d80390de2 0xe625281a70959 0x10a2047c0dd1401 0x53434645fb8f1e) (w 0x50444f86a900de 0x11f23c7c13f0f92 0x8ec141447d9286 0x64037889c931b))))))))) (q (q (q (q (q (q (q (q (w 0x5024fdc13f0282 0x8c0b94a1f80c2 0x8a2513c46308c2 0x36c0b88a29840e) (w 0x152c11f86a8945f 0x202c21483a50292 0xcd401386850c2a 0x261c44e839e9463)) (q (w 0x13b40f483629467 0x121c14d4a3589de 0xf041db829a946f 0x147c24283309473) (w 0xf4c1e5829a8663 0xf4e11f82888797 0x269451dc38d1231 0x1dba51ec4810a3e))) (q (q (w 0x24623b7c387060a 0x13b251fc297090e 0x8fc1424a418982 0x291611f854a9487) (w 0x13f223ec18308f9 0x16640c7850d03e6 0x16ee36d86f30b76 0x17bc1fc850b0ab9)) (q (w 0x125c26e84710b76 0x12c417182dd12da 0x1bcc37c89d1066a 0x19bc320843b0dda) (w 0x18b434088890f12 0x5ca16ec6f712ee 0xe84232801f0442 0xa5c16789188a17)))) (q (q (q (w 0x165c2db818e8b77 0x1a0444484fa831f 0x25b64e680268b6f 0x28d2523c46b08a5) (w 0x120448c82990986 0xda44fb4a498b02 0x1e3c081811107ca 0x184430686c30852)) (q (w 0xfc43c486850b4e 0x292437c833513ef 0x1bf4013831105b6 0x154c37585810de2) (w 0x40c4fd4a4992da 0x28fc4c9836907ca 0xcd419b86f90d1a 0x1834013831113ee))) (q (q (w 0x292437e83f10d0a 0x25b42c085530dd6 0x131c301496d8de2 0x153c4dc49f78a9e) (w 0x29264b6802713f7 0xfac1f989f70d85 0x25b4526c6f11497 0xbf40d184f0949f)) (q (w 0x12fc25289b3094e 0xa544d94a518a9e 0x26ca529c43f0912 0x28c436189f7081a) (w 0x1be4263854f14a6 0x1484188843f14a2 0x1bc44b68a49149e 0xa64033496d804e))))) (q (q (q (q (w 0x28ac50a4067852e 0x25b64b680270a42 0xcd425884f71341 0x16a416f86f913a2) (w 0x179250ac6f707e2 0xa8414f803d096a 0x10ec227849b092a 0x259c50a84810dea)) (q (w 0xdbc30686210c5a 0x1a14340897706d6 0x1b6c37686f30b52 0xfc437b82df004e) (w 0x28d437c4a1588d6 0x140c2ae84af0962 0x24642a282970532 0xc443c4866f0a42))) (q (q (w 0x28541f886f7004e 0x28ae4b686f10dfa 0x60211ac5510469 0x1b0c13c85770a2a) (w 0x28c614e83eb07e6 0x28c440582bb006d 0xcd43b484dd095e 0x112c28f84810df2)) (q (w 0xb7c01386db0dda 0x19042358a2b0de2 0x1a1430686010f12 0x201bc96d0dee) (w 0x1bac440818d06de 0xfbc1f682350bde 0x126c36d86ed0de6 0x16a251ac495095e)))) (q (q (q (w 0xa7c2908a3510ce 0x10ec227829d0542 0x222431680370dea 0x1a044bb860d0c42) (w 0x25b437b82df0d0a 0x11ac0138a2b0de2 0x137415e847c806f 0x1be419a876909c2)) (q (w 0x1bb437984af0996 0x17f223ec44b0a56 0x17f62768461065e 0x17f437c8a310ed1) (w 0xfb41f7851f08fa 0x13f40fc86169463 0x14842a2854b0a06 0x125425782350dd6))) (q (q (w 0x18b451886f50876 0x25dc32086011112 0x11043c486850d02 0x1bc44b686f705be) (w 0x185e01b80271456 0x25ec2fec5fd0df1 0xcc414d82f108fa 0x1904300860d06d6)) (q (w 0x11043c486850b52 0x1bc44b686f705be 0x147c2a285150c2e 0x11f65158027006e) (w 0x91c375855104bd 0x151428184fd03da 0x126c08181870a42 0x1834444862d07ce)))))) (q (q (q (q (q (w 0x10ec342868112ee 0xdc30b847d0dea 0x1bdc16f80271456 0xfac21b403792da) (w 0x16a427b855c848f 0x190433784dd048e 0xdc16f878913a2 0x25b437b86f90962)) (q (w 0x147c48c846b0902 0x1bf401b8067004e 0x10de2908180848f 0x12bc078847d853a) (w 0x188431681f7092a 0x10ec340897713a2 0xb7c37e82470dea 0x19c013896d0dee))) (q (q (w 0x1fcc21840f1806e 0x121401b80f1048f 0x1e2c4cb4617804e 0xcc428587f3053a) (w 0xb7c22086850c02 0x152c078896d0dee 0x9c28f80370c2e 0x26a42f384bc8663)) (q (w 0x125416082f909aa 0x18843168315089e 0x1a1434089770c02 0xcc437a843b08fa) (w 0xdc03380f10aae 0x1bcc4b686f705be 0x27a201bc0270a56 0xd644ce40f186d6)))) (q (q (q (w 0x1aa42f6814d0d1a 0x1be42408a39078a 0xdc1d280271016 0x153c2c142c187e2) (w 0xb044fd86fc8663 0x15b4361447d804e 0x13741f583f3095e 0x1be432083351016)) (q (w 0x11ac29e84810f12 0xb0437e8037074a 0x1ee437c450b804e 0x17f22f3c32f066a) (w 0x118414e8769099e 0xdc0138a390a3e 0x180428582c10dfa 0x40c09f450b8d0a))) (q (q (w 0x11f4220850a8bfb 0xb7c4fd86f688fb 0x9c16086fd08fa 0x13044ea42c18de2) (w 0xcbc19b8a390d1a 0xfc440584250df2 0x1bc401b83a5004e 0x1be223ec7890c22)) (q (w 0x142e213880b0d0e 0xf1426286a9136e 0x184437883a51472 0x1bf42a7853d0f12) (w 0x14f6013803708fa 0xa8414f8a350a15 0xb7c21d86fd089e 0x11ac29e86f7142a))))) (q (q (q (q (w 0x18343c486110de2 0x18b434088890c42 0x1a141e286a912ee 0x9c1d282c10dea) (w 0x524404453d806e 0x13142f3842b084a 0x1bc423e86fd0a9e 0x1aa451c87890c22)) (q (w 0xdc01383a5078a 0x7ac27a447d8a7a 0x10940a6832f0d1a 0x1bc41f882dd0bda) (w 0xf1435487890c22 0x14f401b8027074a 0x18b421d8495095e 0xb7c16086f512ee))) (q (q (w 0x1bc216ec47d0dee 0x1aa43c486110a16 0x1bf401b83a5078a 0x28d2285c02705ba) (w 0x10ec16f82a1053e 0xccc0068a348a7b 0x14f418a831b08aa 0x10ec16e86fd0a16)) (q (w 0x18b423e86f705be 0x180430686211112 0x1bd4342868112ee 0x2902160c6f10582) (w 0xef416042dd83ee 0x23b2013c027006e 0x19bc212855d065e 0x15c201bc3f10c22)))) (q (q (q (w 0x9a414142c18996 0x47e132811e88fb 0x40c285c0790281 0x179e15684608a7b) (w 0x25c403c889f0285 0x185e0a6878f0d1a 0x1bbc1e286a9129a 0x1a1e1d286f1004e)) (q (w 0x113a3b4c3691465 0x1e2e14e86f50876 0xe6a3c7c3250fda 0x1e2e1b489bf0f16) (w 0x20263c782d912a6 0x271444cc0d71131 0x23b601386ef0652 0xb64175876912a5))) (q (q (w 0x169e2d386c311da 0x9c37785530dd6 0x202437b85830ed3 0x188423580270dde) (w 0xdc44e248098d02 0xabc3ce83a091db 0x202640486fc8f3b 0x160c25887690ded)) (q (w 0x157425784ed0df2 0x151428187890cde 0x167a3b4c6fd1012 0x102c2b748098a2a) (w 0xb643c583e28adf 0x11bc3f4478b8f1e 0x1bac27681f30df2 0x1bb437985510aca))))))) (q (q (q (q (q (q (w 0xbc42c1846b0db6 0x13f414d817f06d6 0xa74153845509f6 0x145437a81810876) (w 0x11ac2a285e70a06 0xcc437b84410f16 0x18343b480270dde 0x1a0444486210d0a)) (q (w 0x1da614b88088acb 0x107a3c7c1670dd1 0x185c35486850c1a 0xcbc3c486110852) (w 0x1bbc37886870aca 0x1c4004441f804e 0xcc437e407180ea 0x20ac2cd82e68acb))) (q (q (w 0x1404106851285cf 0x145414d420d89f6 0x166e26385708a27 0x22b7c54f0add) (w 0x1404374803503f6 0xda4069889f0bea 0x441cd83a10546 0x113c228829d0576)) (q (w 0xcaa0fdc6db0dda 0xab43f6879d13e6 0x1536281854c8beb 0x227220fc521083d) (w 0xf8c1b483a30032 0x185c21386110c0a 0xba417587830d52 0xab43f6832b05b2)))) (q (q (q (w 0x1a1e1d280270dde 0x1bc22b2c5050ac9 0x2ac1d046878d0e 0x17d64df82ad0bea) (w 0x1a1e01386ef0d0e 0x153c14d84c511b5 0x19ee197867a9013 0x128424e89b50ca9)) (q (w 0x10e4038832d05b2 0x268c1b3838106e2 0xab416d83690302 0x1a1c33d86fb137e) (w 0x107c37880270dde 0xe942b289ae893b 0x1bac2d386fc8943 0x9c37785530a9e))) (q (q (w 0x27fc14345658b06 0x169e2a786fd0a0a 0xc74175889f0741 0x74c25785a7094a) (w 0x159419784e309ba 0x25dc40c80270dde 0x11b4250857f0c8e 0x1be424e86f5087e)) (q (w 0x127620f86fb0de2 0x1e243be89bd006d 0x128628280378d02 0x160c1d2854f0dfa) (w 0x27e435445658df6 0xdc12283b106d2 0x1bf428285530dd6 0xa9c0c040378a9e))))) (q (q (q (q (w 0x159401b4245852e 0x12419440378df6 0x127401b85828acb 0x1aa201bc41f0de2) (w 0xe941d883a101a2 0x1df43cd8536893b 0xda405883e30c12 0x5cc14c80d907aa)) (q (w 0x12c00d82ef0012 0xcac4ed83a505a6 0x107c37d85f50fda 0xab4234846b0dee) (w 0x1bbc01b84410bce 0x37c4b240b1804e 0x9c37788ed01b3 0x5ca2d3c01b02e6))) (q (q (w 0xf8c001836901b2 0x169c19682d905de 0x1bc421286110c0a 0xd1c14d832f08d2) (w 0xb3c20f82ad1346 0xdc22085e70162 0x182a058c0270dde 0x12741d086a90006)) (q (w 0x2c406cc3a50762 0x1bec37882ad08d2 0x1bbc01b8441083e 0x198c21340b1804e) (w 0x442f982a2893b 0xcec28384510b5e 0x188c4d7846d067e 0x9c37686f30df2)))) (q (q (q (w 0x169e34086210dea 0x227c304c3690745 0xcac16c804b07c6 0x11ac4e743e3864a) (w 0xa74153844f120a 0x10942d386f507c6 0x184421d80270dde 0x1884342860d0f12)) (q (w 0xf8e37d86f50d02 0x1e2c2d3c52d1431 0xf8c1d283b10d52 0x183421d80270dde) (w 0x1a0444486210d0a 0x16ba1f1c6fb0dea 0x7ea305c5f30676 0xe941d886a90b4e))) (q (q (w 0x9c1f1832f084a 0x18843c486110876 0x1bec37a86811112 0x17ac0be815683f7) (w 0x141c284853708a2 0x26bc236833f0676 0x1b6c37686f30df2 0x18843c4865f0876)) (q (w 0x1bda1f1c6f50d02 0x16bc2f941fb83f6 0x10a430582a28b4f 0xdc05881fa8b5f) (w 0xa2201bc41f0de2 0x8ac34680b183ca 0x197c21285370686 0x1be423687890c22)))))) (q (q (q (q (q (w 0x9d437e41fb8dea 0x14940fd88630942 0x128614b840e83f7 0x1bc420f81fb0df5) (w 0x8bc501460b806e 0x15842ae8533041e 0xd0c50246558a0a 0x190411580b10d1a)) (q (w 0x166e13a859a8cc7 0x108c50e467b8b02 0x14cc281867a8847 0x19bc32a86fd0cc6) (w 0x1bb437987890cbe 0xeb429486e90db6 0x1bd437c846d074e 0x19bc2dc46558a4a))) (q (q (w 0x1bec37e85050f12 0xa9c18e865c8b73 0xe741b489508cbb 0xb6417580d10cba) (w 0xe942dc84bf094a 0x182c32a83b10d52 0x2554378841f0df6 0x9c37780370b02)) (q (w 0x4421185ae8b73 0x11b42b584510dfa 0x1bb437986f90c46 0x1904308843b004e) (w 0x1a0431087890cde 0x1bd40fd83a7075a 0x57c22844238a4a 0x12d40f8415f88ea)))) (q (q (q (w 0x7c6282855d09fa 0x7e4375826d10c5 0x7c437e842309fa 0xeb41d3862102be) (w 0x19bc340888903f6 0x149437a843b0f12 0x1bb436d85290dd2 0x16b42f941f18de6)) (q (w 0x113c22880110546 0x57c0f885090a5a 0x1a0431081fb075a 0x1bd42dc86f70876) (w 0x1bcc29485250dd2 0x1bec37880270db6 0xca201bc037083e 0xa74227415f85b2))) (q (q (w 0x7ee00d817283e3 0x5da20fc23b0509 0x34c1d08227055e 0x185c35483c5047a) (w 0x8f617f88fc81a7 0xa1a211c9dd0a6d 0x12d6136847583ca 0x16be342860d07cd)) (q (w 0x242dcc2eb0651 0xba419245f380e2 0xf661a383d88c17 0xab43f689c90655) (w 0x8c4211821a8cab 0x259406180df0dd2 0x13c0a04423855a 0x13c2331c32d0cbb))))) (q (q (q (q (w 0x17ac32d467b83ce 0x179e24085e68d0f 0x36615680d908d1 0x1bea3c5c2b10659) (w 0x36629285e701b2 0x1bf23cdc18d0935 0x23b6378803707e2 0xcbc34680790655)) (q (w 0x1e24308842b0826 0x254637c80270dde 0x2400c892b12c9 0x1fb42fa832b0096) (w 0x108a2fac2ad0a4a 0x174429287a106fe 0x1bec309877d0c32 0xab44a84423855a))) (q (q (w 0x184e01386ef0de2 0xba421187830d51 0x26fa211c2ad065a 0xab429283a10156) (w 0x12fc2a786028c33 0x5cc05283d492a3 0xc0c00d8299026e 0x1fb419586550bea)) (q (w 0xab4292844108d2 0xe0c1c489be814b 0xd1c272829b0aee 0x179c3128279014a) (w 0x184c4a8844108c2 0xfcc36188ed07d6 0xab429286f1006e 0x2592052c0270dde)))) (q (q (q (w 0x108a09bc0af014e 0xbf417789bf1472 0xb6402783e906d2 0x184430289c5065a) (w 0x4dc2fa832f0856 0x149415680a50206 0x29601386ef0de2 0x1c62f9807110d9)) (q (w 0x1aa411882270dd1 0x56411583930f06 0x114c29b839112b6 0x1bec4d7846d0a06) (w 0xa6c1b880bd0ade 0xcac174829d054e 0xfac03880790652 0xdc1f986c311da))) (q (q (w 0x197c37a80270dde 0x10ac19786810c42 0x1e2430884130d1a 0x113a038c6f10df2) (w 0x28d426a84510022 0xf8c10683dd092a 0x183437a85570876 0x25dc457862d0d0a)) (q (w 0x17ac32d86810c42 0x1bb437986f9067e 0xdc37883ef07da 0x9e403886f684f3) (w 0x23b43c486110856 0x4400040718de2 0x1144227863d06de 0x11ac25e8881031a)))))))) (q (q (q (q (q (q (q (w 0x126c11a84ed0dd6 0x272c16c84c9092a 0x155c36d86ed064a 0x1bdc21d84d107de) (w 0x256c08780b28003 0xdc405e850303da 0xca44e284fb0a02 0x125414d82d907ba)) (q (w 0x11ac27684af0992 0x414e82a7089e 0x22bc310842b065e 0x1a04308860d0c5a) (w 0x10ec3c4868512ee 0x1bd40388a4b0dee 0x1bc41f986c3014a 0x1bbc01b83eb11da))) (q (q (w 0x293401b4071804e 0x5cc1108548814b 0xe841c189a3003e 0xb6c23480d90302) (w 0xe9429282ad137e 0x28d406f878e8167 0x13ec1b483dd073e 0xb0c29085450a06)) (q (w 0x113c22a86fb08d6 0x23b401b86f10c46 0x1a14306843b074a 0x18844bb88af0c5a) (w 0x219a05ec6f50d02 0x11b437d820d0a42 0x196c151801108a2 0xaec41585eb0bc6)))) (q (q (q (w 0x1bcc37c80bd053a 0xfbc47685570dda 0x9c378803707da 0x25dc457843b074a) (w 0x2f637a86810c42 0x148428a880d0ad9 0x251c51086e881b3 0x160429483690706)) (q (w 0x1aa406783a1073a 0xa6c06c86fb0762 0xfac0008347069a 0x10ec1d283f30d86) (w 0xf7408340018dee 0x18ec4d4852d09f6 0x113c16185eb0c52 0x2f42688001053a))) (q (q (w 0x183431688af0c42 0x10ec34289770d02 0x1bdc22080b30dea 0x1bb43798071014a) (w 0x23b42ab80270dde 0x1bc401b83ed07de 0x118416989a28003 0x29632f853080e3)) (q (w 0x236a059c0790651 0x83205ec2990992 0x9cc43140d98d0e 0x1e4156832a820f) (w 0x9dc0878132831b 0x1a340a686a90176 0x23b41f585f5031a 0x401b83f30d86))))) (q (q (q (q (w 0x4ce01386ef0de2 0x44400482ef0f15 0x6362a789c50a16 0xbbc33280930549) (w 0x153c1a4818d000e 0x6360d685768127 0xa14143823f0a36 0xd9c0a686a904ee)) (q (w 0x4cc1f580930d1a 0x23b401b83f30d86 0x9c37786f10002 0x34c3c740938f8e) (w 0x115437d846f146a 0xb6414e8623089e 0x183437c83290656 0x1a0444486210d0a))) (q (q (w 0x10ec2c089770c5a 0xdc37a854f0dee 0x1bbc378800111da 0x25f400440d3804e) (w 0x4ce28581430222 0x4cc30b83b90d51 0x34c1a4834f0536 0x42c0854f00f2)) (q (w 0x23b437883f30d86 0x24c01386ef006e 0x4ce1f587f681a7 0x34e06988ed006e) (w 0x74c37d846d09c5 0x9dc1428287047e 0x34c346814d0d52 0x24c37a87890c82)))) (q (q (q (w 0x1b0c47680010842 0x1be4378803707e6 0xdc1f986c3020e 0x14144d740018de2) (w 0x19c2e48432806f 0x24e01386ef0002 0x244a069c0d5027d 0x19c2e48093080e)) (q (w 0x24e01386ef0002 0xab437d8905006d 0x403385c9077a 0xc2c1d280270dde) (w 0x10cc20a829510d2 0x403385c9086a 0x24c37e80270dde 0x24e2d0824c806f))) (q (q (w 0xf3411ac7f30865 0x1bbc03385c904f3 0xa960008037004e 0xeec153c7f31011) (w 0xa94000803700ce 0x172411a8036854b 0x401386ef00ce 0xa5416389ca806f)) (q (w 0x19c2e482a5006e 0xde01386ef0002 0xa541638a171395 0x9162908244854b) (w 0x19c2e480370869 0x600080270dde 0x132c27685431199 0xde265867a804f)))))) (q (q (q (q (q (w 0x162437e858f0df2 0xb0e26584ec8577 0x15d42b984c90a25 0xa0a181c48704ea) (w 0xd3e275854304ea 0xd3c1b3c1e709dd 0x13ac416434f8996 0xa6a1c4c4cb06ce)) (q (w 0xc142b88391871a 0xb3c272830304ea 0xc0c26583668607 0x1be41c482ba8607) (w 0x1bc42c486fd0b1e 0x161c33d86f88577 0x133448743678002 0x161437d85870df2))) (q (q (w 0xd9e1b384350002 0x264a1c4c0010576 0xe2437e43938a42 0x10c41c083928713) (w 0x1bec0fb83c70902 0xaec1c4835b0b0a 0x437e85870df2 0x1bec1e385a48727)) (q (w 0xe4c29080010b0a 0x1be437d838903ee 0xaec37e85870b0a 0xf343f943898002) (w 0x9e613c84348727 0x162c37d83890576 0x9d42bb43d58002 0x1bec1de824687c7)))) (q (q (q (w 0x108600086f90b16 0x16042a285670861 0x2734000858b0df6 0xf541de8421059e) (w 0xaec37c858b0df6 0x8d21eac3890002 0xaec21a82c305a6 0x8d61ea83890002)) (q (w 0x18ca161c3b503ed 0xb0c21844218c02 0xf5411a81f70802 0x8d600082bb0712) (w 0x13b215dc5a30499 0x1bea161c29b0616 0x162437e858d004e 0x1bec1a7858f0df2))) (q (q (w 0x1be42c486fd0b1a 0x132c1f140278b1e 0x86444a844e869f 0x23fc1cd80c3053a) (w 0x8ec21d86e903f2 0x1bdc375846b0456 0x153c2a885450a92 0xd3c1c083030b02)) (q (w 0xa6c28a89a50dea 0x9c01b8347069a 0x162437d86f90dfa 0x8d4000858d0b1e) (w 0x1be41a88366804f 0x437e82350b0e 0x1fba01bc0270de2 0xc0e1e6890f0fe6))))) (q (q (q (q (w 0xdc01386f1046a 0x162c4f086f8869b 0x41a686fb046a 0xa943f980270de2) (w 0x1bec2c586f906a2 0x1bc411a8001069a 0x2122000c037004e 0x43f5434d83f2)) (q (w 0x9c3788235006e 0x9e1a2890e8003 0xa0a01bc1ad0ae1 0xb4c246423583a6) (w 0x89c06a820685a7 0x143c501434f8446 0x4241f243678a22 0x154c48a81008713))) (q (q (w 0xf560d7809a879b 0xe7407d83850181 0x45c004801d0026 0x1f2441c81430226) (w 0x2ac00440c1819e 0x43c0044385803e 0xefc1d043e3808e 0x121e42984248847)) (q (w 0x97a272c0cf0d55 0xec427244ed833a 0x7840e744e58e1e 0xcb41a482ee8a1f) (w 0x14b613285628693 0xabc1d0837f0f41 0x11e450145379216 0x68412f456f88ee)))) (q (q (q (w 0x1686282870e8ae7 0x169620384030535 0x5ca27dc50509f5 0x7322f1c01b0392) (w 0x5e40e841df83be 0xf1c16e890e8bcf 0x17d608981408be7 0xbb2302c0870285)) (q (w 0x160425684a70602 0x185e1a984328c27 0x2442311c1e513ad 0x1896194832b05fe) (w 0x258a314c0170131 0x962319c09d05ae 0x241231dc25d015a 0x1e4381463d8616))) (q (q (w 0x196e08485e08cab 0x1a1e05389690011 0x23c236dc2610499 0x1e0e13285e10baa) (w 0x15123c5c62108a1 0x122448c478f9476 0xe6c1c283a08fdf 0x2a400c8008870b)) (q (w 0x203604381749013 0x221edc18707b5 0x504475811701ba 0x22415c7170286) (w 0x5e445e482d8152 0x2004445832a9093 0x1eee3dd832a90a7 0x179a433c80d0285))))))) (q (q (q (q (w 0x13c0268801055a 0x37c06b80090282 0x20340ba886701ba 0x198e03f8662901b) (w 0x50c09f813711d1 0x5d41568663113e 0x219e0b984688cc7 0x2492434c1f9042d)) (q (w 0x50c09f88e90106 0x5d4406839901be 0x1b6c143486d8cc6 0x6de2be81d3036e) (w 0x93236dc7850951 0x9841a648819176 0x40c20b882b050a 0x10fc36d434d8282))) (q (q (w 0x13e02786db809a 0x62c0df81b70c5d 0x1fe43ef804f0e8a 0x8ac10d85cf0b96) (w 0x5044158103069a 0x37406b87fb0012 0x112c0ba83110afa 0x203420b86f102c6)) (q (w 0x11ac2798746809f 0x70c22981d30ece 0x1bc42be87f90f2a 0x62c3a241b7901a) (w 0x6dc2e78816869b 0x2bc1d1829d0642 0x184474807911d6 0x15f40278143027e)))) (q (q (q (w 0x1bc40b181750732 0x212a027c80d082e 0x8ac434462f8afa 0x176c3178261050a) (w 0xa7419081b70b9e 0x40c47580af0746 0x4fc03088e900f2 0x58c02780c30286)) (q (w 0x1bc40ba83990afa 0x21b4382880d082e 0x13e20b866311c6 0x1dca0bac7770e8d) (w 0xd3438b41b78afa 0xe66423824a869b 0xa6a317c2ad08d1 0xab443342a98552))) (q (q (w 0x1dce0bb8a288cc7 0x20360b2815d1151 0x12a240bc1d90d21 0x169c151482b887e) (w 0x76405c42a38516 0x169e2e381be8173 0xab433287bb12c9 0xa4422188a88f77)) (w 0x211e03481c28887 0xe8c1cf801d11e9 0x10db 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(11,13355909257),(18,38219544414985683354194524661586444423),(19,1121520016837714127),(20,2028404386284037923460473700827142),(25,9150422825756194070571),(27,1139548161054310577),(28,137454725906634),(39,1835103),(51,1013427025824710702),(56,74962477695182193261486278),(71,15503917191),(73,12802319643320634392602),(80,8117522241875204046988),(82,15200693644017212915800),(88,1507473),(89,114363102478481),(92,2454451367624186462040841685164049),(94,9335178537559492624589),(96,14497046681),(101,84122774093958),(104,10268893322),(105,12282183827),(108,61479310120979048118855463603131711554),(117,136353267253343),(118,1108009217888526486),(120,30226208005707572233650182),(127,995414277253963912),(128,137454725587098),(131,1974429),(142,9187316319954550644782),(143,7708172398800220013483080171347997),(150,121508719665298),(152,8117522258917835604108),(153,16980590685),(155,127007485812883),(171,1819509228529057826),(175,114363101986891),(180,10847144912192706764806),(186,9150666050929376960608),(189,14228807831),(192,135254427467974),(198,1139544860908814513),(199,247605539200129039993695125514),(219,235225534455054903770786086934),(239,132502896590990),(247,136352059801752),(248,1612398074985767010),(251,132506252378321),(253,100067236438159),(262,112443752373287389384835154),(271,837771247530205330),(282,12617973809),(286,121510599155912),(290,136903694868681),(291,139103322177736),(316,139104932864208),(329,14794739153262386675778),(337,30226244894692669781499910),(338,9335137988118201360585),(339,9335169523212338495688),(340,127007821758663),(349,15975159623998677270554),(352,1139548161054744764),(353,8892375600151817486536),(361,136355549880537),(365,15503917257),(366,8892389116998885998797),(368,247613398214211335395356065798),(371,2150183031385254387290908018622474),(378,1630361895557636173),(385,1139547610023665871),(408,16980558059),(420,70729872118832601561677962),(422,8634085135073625366571),(423,1107987775264055462),(435,20771641895413477735266988153133924386),(450,1108004268877865098),(452,12765570287955020832797),(456,134705007132872),(457,1139547610023698649),(460,153522700935649406041897353242),(476,135254225658003),(485,136903761952921),(486,1058449279075926186),(487,123709622419609),(489,16711549081),(490,936852638154236046),(491,15975159623998677336106),(492,132505379938511),(493,11585325446056640962586),(497,86322065825926),(520,138553499295900),(521,106389641527148872540094481),(527,16711647415),(528,2974031),(529,1108009216680075414),(539,136903694909638),(542,194620672491619),(545,29922832677008415867879430),(559,15235342503),(569,1108000967121559687),(570,1540241),(573,16510705851),(574,12550865072),(575,13282196226605859799080),(579,2596388618048186536252679733690382),(584,20106865613482366968483541180318138385),(590,113945981302062516437450784),(592,1008927826257715356),(602,16980074641),(604,277331515939669829996165791810),(605,33615965075103633936962293803352315611877976113218),(606,1639378441600868428),(626,9150404798711757217846),(630,9224430485583491883162),(636,114852675792873177769017395),(637,1666400589724794962),(639,16175079644),(645,13892796561),(647,96218408689806),(649,1139547611365736648),(662,114852675792881974466011165),(663,124524082331787358938792016),(667,1107999317854109831),(670,13892722715),(678,1121523865061097589),(690,936862535503929483),(693,114852675792889122701271132),(694,1139544861982818461),(695,20771641885508748347590385332159676450),(697,9224430485583491711115),(703,233105055793214),(712,14351864145614343323654),(713,3121521),(714,14942159955973048975366),(715,1747451634491129890),(716,1842027226665910306),(717,139105000128747),(718,14832787602),(719,75264709168105197135397064),(720,1116992771535577142),(721,3547451),(722,123709890822301),(723,15975159617400802197542),(724,38689574254288855445921854),(725,3514653),(726,1769969632627982370),(727,4722789871817119481882),(728,237503102304318),(729,229255959691314),(730,3186983),(731,4722888954308798857278),(732,1058460275534053515),(733,9298280544711256711369),(734,10335936647),(737,166584602312766),(738,2744623),(739,3547439),(740,123709286916303),(742,20771479611372406942638275606601916430),(744,3547447),(746,3121467),(747,2744635),(751,1163399),(752,94905289007684416478355482),(753,100067437764751),(754,2028448957264014187361744988487686),(755,8486322025257252274310),(756,14647165200672710262850),(757,14942313105852063088706),(758,563003285641347104),(759,15052993570294320398402),(760,114363102478407),(761,9187564045425740357849),(762,12550643854),(763,1135020363916157006),(764,100615448510598),(765,38689205319407381120532512),(766,1228827),(767,3481935),(768,3514703),(769,1139548160517701789),(770,13892968598),(771,3416411),(772,135253219000403),(773,1058460275534569670),(774,3514715),(775,2842959),(777,9113750042583590322314),(778,3514721),(779,123709823770769),(780,127008090218643),(783,10335953035),(784,3449191),(785,1286289),(786,8154438278260954095758),(787,91819019985034),(788,7674741834561635860620),(789,3383659),(790,3416427),(791,1108012517094449318),(792,3481963),(793,8597119583838369095820),(797,1126003273486385299),(798,74962293182699961126068424),(799,11585118262331840020509),(803,3481969),(804,12685009038),(806,9799057546),(807,3039535),(808,10335928343),(810,819734856371650614),(813,11585118287070851620893),(814,13624262795),(817,74357461319989075511722118),(818,127007486197902),(821,1085489020191482032),(822,113261375381550),(824,209465555796030),(825,38690238436163497690366014),(826,16174776465),(829,16175169744),(830,3383667),(831,129206509420683),(832,230906032537662),(833,2454431560583631633390943951290402),(834,235304079048766),(835,936862532349649030),(877,1058472369826521227),(947,8264925050529462878257),(948,76473745677191467822153941),(949,196819561537603),(950,196819561537571),(951,14832836817),(952,3383655),(953,609136019426047986247255867526),(954,2941231),(955,9150621011627119288416),(956,9150621011629736509529),(957,9150666047626010296409),(958,3449209),(959,1163287),(960,316949224343254281945193316400),(961,2596457948433337581042625440620570),(962,237),(963,132506990485680),(964,227057741840446),(965,1896072624640639014),(966,38690090862203211029659704),(967,9298280544712330551512),(968,38689205319405182097276960),(969,8855473062466563088465),(970,3481959),(971,1914086473058533414),(972,207266532540478),(973,13355924648406880313355),(974,1108004269549281415),(975,119311240405195),(976,977397681265098894),(977,9335178535909889581244),(978,38689795678274732618809406),(979,38689795660254835611516976),(980,91277699689437103546294314),(981,13613976375965979590694),(982,1080949679992873053),(983,10268819591),(984,91277847263391892245962766),(985,12282183822),(986,136355079839911),(987,135253957615766),(988,1139543212648366288),(989,1108012515818913934),(990,9335178533710799323338),(991,1121520012542247048),(992,123709018415257),(993,16174743727),(994,132506252411087),(995,2048231),(996,1261721),(997,1253518),(998,13892968602),(999,123705326993544),(1000,819733752497750062),(1001,96217066496134),(1002,6715272446999947296814),(1003,13688060632172052840508),(1004,132506252411081),(1005,3449143),(1006,2892123),(1007,3416379),(1008,203426093613138),(1009,86322065850502),(1010,10537361542),(1011,184),(1012,247613398103517356856889901090),(1013,139103322177743),(1014,127007553347786),(1015,623997044508981743849286828232),(1016,139103322103961),(1017,139103322218696),(1018,1941692),(1019,16980590812),(1020,3481903),(1021,8264798949191549976654),(1022,113809252540550),(1023,936862532081139847),(1024,113813011087535),(1025,13208332681418425950255),(1026,3383607),(1027,101167352135830),(1028,98416425296010),(1029,316946805790553202896428195902),(1030,2089335797133173826437219128328202),(1031,38689094494803559316766734),(1032,96768768458891),(1033,1540271),(1034,2072751),(1035,6862837375892594237487),(1036,3416445),(1037,13892796555),(1038,13893066891),(1039,138550344384558),(1040,851282044666724406),(1041,113811266068650),(1042,102814740267142),(1043,6863022058668063973434),(1044,6899902018972895789110),(1045,1062978720112394410),(1046,98416425255046),(1047,6863022045471978283066),(1048,1135007173534777407),(1049,16980558011),(1050,11745312907),(1051,10336018579),(1052,12550611091),(1053,14020592919508079771708),(1054,137451504337074),(1055,12550627462),(1056,1058448728581857446),(1057,1062978718233223343),(1058,113811198787734),(1059,91276814245717717129936913),(1060,1035927981598556294),(1061,11584834534455804092442),(1062,1540153),(1063,3383631),(1064,2892111),(1065,8634008580482332213386),(1066,68010231755555856700014646),(1067,9298172437973059895374),(1068,136354475286653),(1069,136355549806721),(1070,1117015865105063990),(1071,123153624596526),(1072,1121531563521802297),(1073,1974460),(1074,2072817),(1075,74357461319984127709397126),(1076,11437260581316170539046),(1077,135254427443401),(1078,9076834027641941180559),(1079,1085491219147382950),(1080,13208413754460270542886),(1081,14832328853),(1082,1053965465020031072),(1083,1117025214578606256),(1084,132505715417264),(1085,1135030261869445213),(1086,137454725710013),(1087,1112523810551546008),(1088,11179006164834193850394),(1089,2535600816102068336287974356025400),(1090,1040445877024571527),(1091,316950433158366405036788400176),(1092,3449203),(1094,13892763783),(1095,136356019249304),(1096,14020102025499160313916),(1097,837755303000883335),(1099,309520072286103623964014600221),(1100,1286291),(1101,15200693644016407478328),(1102,10134569094),(1103,1237130),(1104,316950433453554850310979813432),(1105,137451504287898),(1106,1507389),(1107,113261912252470),(1108,247607957051741242705001398278),(1109,13872528070708245995576),(1110,837748151007264784),(1111,3416435),(1112,1085491220020134095),(1113,91277847263391892178780174),(1114,1112512261652389984),(1115,1666400589724663858),(1116,8486322025257252348046),(1118,11745411214),(1119,11437260581316170539030),(1120,1126029114626760843),(1121,1112518315744649355),(1122,72846488503903778604712080),(1123,1126029114626662539),(1124,111225898279992692725637137),(1125,9335178533710799323306),(1126,2072760),(1127,113809252540554),(1128,1058448728581857422),(1129,1666385743700254775),(1130,16712130787),(1131,9224484555720880668876),(1132,16645005529),(1134,13892788359),(1135,2974007),(1136,1085497268072218825),(1138,1261715),(1139,8006823787225169404044),(1143,1139548161054572731),(1144,114852675792884724251983932),(1145,9076811509643871879318),(1147,9076834027641941180550),(1148,1108009217284448406),(1149,111225898334040836727767088),(1150,121510599164104),(1151,1108007018462584982),(1152,114363102478511),(1153,113259898986520),(1154,9150670557827942711496),(1155,134704738697416),(1156,15101272268),(1158,1085497267669557424),(1159,136904298930380),(1161,15101198540),(1163,121510196510920),(1165,135254426960019),(1166,12013715603),(1167,1107986124788383891),(1168,9076770977247359787211),(1169,74357424232830200660017286),(1171,9076834012796386697350),(1172,62871522002217068255076486),(1173,14564352146),(1174,1108001520098656402),(1175,135253219000466),(1176,1107967981504290951),(1177,16509976711),(1178,2015367),(1179,15101264077),(1180,10403078286),(1181,1204366),(1182,15101296841),(1183,1139548160517677269),(1184,128108205899977),(1185,13318999627365622546498),(1186,135254024724630),(1188,123709823754385),(1189,38690238458673798842925112),(1190,38689205319407381657403424),(1191,4722789871817656352794),(1193,563003285238792254),(1194,2023651),(1195,1121531562246684822),(1196,135254426411079),(1198,13356005721448725102666),(1199,16175136976),(1200,8670987647470515396778),(1201,7674746351355872551052),(1202,127007687565462),(1203,1558314197057093658),(1204,114363102093451),(1205,13892763793),(1207,1126003273486483626),(1209,871548476862227118711013711904),(1210,16980050077),(1211,228707009282110),(1212,316950432568012044583183843357),(1215,38689094494810157191938074),(1216,38689094494809606832078874),(1217,38689094494807957900247062),(1218,76473708761179823231574216),(1219,135254427451527),(1220,114363102478471),(1221,1163291),(1222,136901815623856),(1223,466993),(1224,15975159621249294188566),(1225,9076834030940744958152),(1226,9187577558973267321032),(1228,316949224343254281396377288766),(1229,9076834013346746745006),(1230,132506722107537),(1231,13208413754460270772294),(1232,316950433269073898775002185808),(1233,74962477695182193261347014),(1234,1121530463808970968),(1235,1126029664985899051),(1237,75264709105046554672742600),(1238,2596388618048038926270742678208526),(1240,837765192430837806),(1241,9224435015574619799756),(1244,16779256039),(1245,15101239504),(1247,1108012516423385295),(1248,10403102859),(1249,1228939),(1250,13892731023),(1251,123709555384477),(1253,1053956675907190982),(1254,2048249),(1257,38690238400127002747559965),(1258,132506990542993),(1259,1441949),(1260,123708816728209),(1263,1108012516020510855),(1265,499761),(1266,1139543212648169617),(1267,1643868843061608482),(1269,203424885522482),(1270,16779108535),(1271,16174743697),(1272,1108012517094400166),(1274,10067517575),(1275,139103993299101),(1276,135254427451545),(1277,139104932946151),(1278,1974456),(1280,127008089751687),(1281,20771479616325677961960456857401491490),(1283,221207),(1284,1532080),(1285,1974459),(1286,9224214310052061986962),(1287,135254426959955),(1288,132506923630768),(1289,1121531561641943097),(1293,139103053611165),(1295,1261583),(1297,9335178537559157080281),(1298,132506252443860),(1299,9076843046387410452654),(1300,9076635854412245549202),(1302,132506654998729),(1303,9076838518045885481095),(1307,1121528814004502732),(1308,16711885004),(1310,9298280541963484373208),(1311,9298280544712934490313),(1313,16711647385),(1314,1121531562716496025),(1315,1612416766616059942),(1320,1139543212648317134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521582,get4 s2521582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dce3b9801b1451 0x222e00d801d08d1 0x1c7a44ac5050a65 0xcbc0af48bb89e2) (w 0x88c06d882c82bf 0x58c3a14223844e 0x10d420185c8905b 0x1840a148db8862)) (q (w 0x23a6041888491c7 0x892475c23d0865 0x15d2112c0d5123a 0x7c0a148ed899e) (w 0x242e004808311eb 0x185c21a89bb0c49 0x1faa30bc07906a6 0x6c443b43038606))) (q (q (w 0x13c2488c2870c4b 0xa1c1a889158362 0x24962208a269233 0x1f9a4a3c20504b1) (w 0x1fc32e49518456 0x25b6088814092b7 0x13f2029c0531151 0x20b438248a98876)) (q (w 0x25c626184a6905b 0x9724bdc335062d 0x16c24bec4a70362 0x113418a43d787ae) (w 0x15ec32385ff09c6 0x2040a149978afa 0x9fc4d849a9819a 0x208413e86e8935f)))) (q (q (q (w 0x1c324d8c239135e 0x26d6197833909e2 0x15f41f3860f062d 0x160422f83a2936f) (w 0x1c2c4ddc87d0952 0x26d44db82d905be 0x6940e680610362 0x2bc0e583f70212)) (q (w 0x1f4434780c9027e 0x208436287110faa 0x1dc0d9827504e6 0x8e40d289a9039a) (w 0x1f5614382691362 0x26d616f8339136d 0x22ee19783391175 0xb6416f89bb0e39))) (q (q (w 0x2bc0e588bb136e 0x1a4409f83f70206 0x32441786c70e2a 0x1dc3ea800904f6) (w 0x734030808700fa 0x6940d889b11352 0x1f56143826904e6 0x7340e580470c4d)) (q (w 0x9f40ed86e88c4f 0x1f52417c23904f6 0x81412b48bb83b6 0xfdc4da86ee9363) (w 0x207c37b8061138a 0x251c2a885530286 0x44c00486c3019a 0x1be44d88103022e))))) (q (q (q (q (w 0x794346883910c6 0x265c228468d8346 0xb7c3b8846d0876 0x19bc33b87090672) (w 0xfdc2b5888b0e06 0x20c438584410106 0x16042a885530286 0x3344a381d30af6)) (q (w 0x26c4089883f0d8a 0x794386868f1072 0x9fc38781a31416 0x20bc41388bb0d1a) (w 0x8fc11c87d50502 0x97431d86268cef 0x15c41c6851a8c77 0x6c0a1468d8aea))) (q (q (w 0x127624e85348fab 0x207e00d808702ed 0x25ba413c52708d1 0x1e8c28d482f84de) (w 0xad414b83728f47 0x1e8c28c48318742 0xcdc1a1873a8a33 0xfc41f986d88f47)) (q (w 0x251e41f87169177 0x21b24cbc4c310ed 0x37c0a149b593be 0x1bc413e8946936f) (w 0x21b40b680889377 0x259440f49bd8a52 0xcd4279871e903f 0x18444278319065e)))) (q (q (q (w 0x1b1c45683f3084e 0x22b6030857d0af6 0xcbc19a84f30df1 0x109c308884f0632) (w 0x9f436186ef07e6 0x1842be857b115a 0x1b0c0a486a88ddf 0x1ab40a486c68d87)) (q (w 0x1bbc361827d109f 0x1bbe04583a503ca 0x7941ab805f0139 0x1ed437789bb1212) (w 0xa741cf810f0476 0x5b44de8677002e 0x8a44db881f10da 0x2405783a3015a))) (q (q (w 0x20c202fc0df0a52 0xec435246ef9256 0x270402f481f8dae 0xcdc4d6405f81be) (w 0x4fa418c57d0af6 0x28a202fc0df00be 0x37c294805f000a 0x17e02f80df0faa)) (q (w 0x50c3e9c0810fa5 0x1b1a3eac00901ba 0xa1a456c71707e6 0x72c0ed89ad834a) (w 0x20c24e0c1db1377 0xe7c1d183a5053a 0x51c1de87051063 0xf8c05786c5073e)))))) (q (q (q (q (q (w 0x1dc3e8868f027e 0x1406b81cd00c2 0xf8e13d81b30a42 0x1aac1f187d30399) (w 0x17c13d81db0cee 0x251a13dc1db135a 0x51c1cf8831077a 0x9cc09f86c7015e)) (q (w 0xa1c38a869101ae 0x178c04380770fa6 0xf8e29080610102 0x7c00481db1021) (w 0x1ab41f1814301ae 0x17c33b89c104f6 0x47413e86fe84f7 0x47602f827b135e))) (q (q (w 0x17c08e86770481 0x72c040817880bf 0xb7c18a411d839a 0xc5616f831684f7) (w 0x25021f1c04d1171 0x4e2169c48d05a6 0x178e20384330612 0xa6a3e8c11511c9)) (q (w 0x1cc004481186e2 0x24b44da483180de 0x45c0048083003a 0x1f442908932925b) (w 0xa1c0d189b1107e 0x17c134823b0fa2 0x250628286a29267 0x27162be857b0939)))) (q (q (q (w 0x45c0a0804904b9 0x19dc44785829393 0x68c143488f9266 0x223c2c0892e939f) (w 0x1f4406e8143003a 0x24dc20a488f80be 0x24cc12049d18862 0x45c09f80df0cee)) (q (w 0x17c3e8888f0012 0x504404825a8cef 0x95c05489b084b7 0x223e21d87089013) (w 0x1a3a12dc9c904b5 0x9a4142493380d2 0x45c0a049c98cee 0x27760ed8a0893b7))) (q (q (w 0x277e14a82970829 0x21ea0e3c1c7050d 0x277c49e487b9176 0x27a6054813e93c3) (w 0xa6a4f9c16f039d 0x73a4ffc35706ba 0x103a502c019003e 0xe3450d83050fe6)) (q (w 0xd8e14c8362881f 0x137a50ac3350851 0xb407d4a1788da 0xa5c0fb8a2c9433) (w 0x15c42078574943b 0x288624084ee881f 0xb7c3428601062d 0x1840e64a2b8836))))) (q (q (q (q (w 0x28c625f8570945b 0xa6a519c2df07cd 0x1415a4a3586be 0x1e9251dc3730302) (w 0x125a3d2c5870962 0x121414d4a418316 0x292e11d847c9493 0x21643a5858d0ec9)) (q (w 0x15b650d856c90b3 0x1e5e21d87970afd 0x9f613e81090b5d 0x17e121805f0fcd) (w 0x16be00180230709 0x247a526c23b0fcd 0xb3c1c840d581aa 0xe4621a89370862))) (q (q (w 0x264a48fc0af073d 0x21da164c39b0592 0xa22527c1cb02da 0xf3c3ec4a5383b6) (w 0x20fc3d94a55852a 0x1c3419a87028f67 0x2966236870894af 0x10cc52dc3b50b91)) (q (w 0x1676057859c94bb 0x23ea080c5530201 0x161444848fb8b0e 0x23c62c388f09123) (w 0x21aa52fc0cd13e9 0xb34152486b859a 0x5560aa8442854b 0x26aa221c58f1429)))) (q (q (q (w 0x1451749ab8a42 0xb9e14682e6942b 0x1e0a491c5291245 0x644da47838b0e) (w 0x26662c58998936b 0x252a494c0031251 0x161c4d0494b8b0a 0x202e2c7880a9343)) (q (w 0x15ba501c4471405 0x111c1b3456f888a 0x20360a7880c86cf 0x26f2341c4450d05) (w 0x162c29749bd8036 0x26fe29289be8a5f 0x912317c5250c5d 0x10644bd42458782))) (q (q (w 0x110e20c84428783 0x28522b5c58b0ad5 0x1494331497b8a4e 0x26d629489b48cc7) (w 0x16a2405c4191015 0x21c42945a98836 0x12ee2c584ba942b 0xa12239c01908e5)) (q (w 0x19241434a2f84e6 0x298e21d845094c3 0x1fa2449c0031125 0x90414144b38966) (w 0x245648a828694cb 0x299e39f83370d45 0x29a634583370d95 0x5de103800502ed))))))) (q (q (q (q (q (q (w 0xd3a103c10f01a5 0x1343134a6b8476 0x118c4f8848c94db 0x16b42e98236891b) (w 0x16b608483e6846f 0x174e3ac846d0ec9 0x224f8c07d12d9 0x1dc0a14a6f808e)) (q (w 0xe041b2842e94e3 0x2292539c2970532 0x20642b548a58456 0x160a53ac8fb0c86) (w 0x5ac0044a778aaa 0x35400442238446 0x1a5c19c873294f3 0x29f6132889094f7))) (q (q (w 0x29fe3a9846d0eb9 0x201a540c2df0935 0xe0c1cf48078cee 0x292e0f38a4a9507) (w 0x1a32542c52908f5 0x1464160468d8aa2 0xff44e242c18996 0x101c48449c58762)) (q (w 0x11f60ed847c950f 0x1d8a544c3830a39 0xe343f74a8b8a0a 0x2a3e2368532951b) (w 0x2a462a9819d0c75 0x14a549c3e10a01 0x49409180b5016e 0x2d6286859880a7)))) (q (q (q (w 0x2de478859311f5 0x129a091c5510ae1 0x146409141258aa6 0xe8c16388fc8247) (w 0x64113450d873e 0x133427845938036 0x48e0d6812291fb 0x224254ac1ad094d)) (q (w 0xc6a338c5850ce2 0x1ab254bc6850c02 0x70254cc05f1392 0x1ae441581871102) (w 0x1ab413281090b9a 0x2434487d103b2 0x18403f80790d76 0x15f44c48329120a))) (q (q (w 0x1a9448086a90fda 0x242411e830b080e 0x10b41f589030776 0xe044df43298a56) (w 0x173602785c90ede 0x242430cc6190011 0x1fb419582ff00fe 0x1734474804f055a)) (q (w 0x24061de84348b9b 0x10d40274989809e 0x1af419484349537 0x1faa194c989009e) (w 0xca435f87f30776 0x8ac44a4329809e 0x1df44488261050a 0x138c32186451032))))) (q (q (q (q (w 0x21c53048958af2 0x22540e981d90d52 0x1afc4ca86bd08da 0x1fcc35d838d0d12) (w 0xd2c1a885c906a6 0x173435b8329065e 0xca6481804f07d6 0x1736000805f0dd5)) (q (w 0x96244ac54f1195 0x120451342598aa2 0x13f432781be9197 0x2a7616f87328c9f) (w 0x2a7e02f827f0dfd 0x58c52088df042d 0x237e0fc827f0876 0x250a12cc26d04b1))) (q (q (w 0x60c23f82f706f6 0x126c28084fd057a 0x237c0df845108aa 0x1e543fc843b0316) (w 0x172c45785cf0c62 0x9fc0b181f9042e 0x5640c381ca86f7 0x237e48b898688ff)) (q (w 0x245e37f818b0e15 0x1a224a1c0c3073d 0x21a24c3c14b0292 0x16042d7486980be) (w 0x1c2c18a87028b5f 0x7042e28316862b 0x169e2d385b08b8b 0x2a8638781630ead)))) (q (q (q (w 0x15fa551c09f0a01 0x25fa552c05f0b0e 0xf643dc497f80be 0xe442a545178a2e) (w 0x2a9e2c083d10a92 0x2461688091005d 0x1c2c554c1630ea5 0x2902555c1c30f62)) (q (w 0x7841434aad8962 0x17c4e48714955f 0x161c19c88869563 0x24e04983e69567) (w 0x4fa3ccc7990a65 0x2ad6089825b84b6 0xfe61fd83f90bdd 0x5a21fdc3ad12e5))) (q (q (w 0x5a60df81c1001a 0x16620dfc15910d1 0x137a117c22f045a 0x20da2adc5330ab6) (w 0x16d40b44973821e 0x1d444241698b2e 0x16d6318849680eb 0x187a442c3f10851)) (q (w 0x9ac55a4ab78222 0x2ae61b084f0956b 0x10d215dc2bb0b61 0x100c4ff4abb86a6) (w 0x2afe21a8abd8862 0x2b0606181590439 0x124e2b1849307cd 0x2212561c1db13ad)))))) (q (q (q (q (q (w 0x10d2442c5870686 0xb442794ac593fe 0x6c0bc42d785ae 0x2b2602f8788958f) (w 0x10c21c4c3f30711 0x4e21e3ca25078e 0x17c425438b8716 0x10cc1e489fe9097)) (q (w 0x7e44bf4acb8862 0x21e4185829a959b 0x18cc27a487989e2 0x5840ad80288c67) (w 0xeb42124acf8312 0x17c0c583d695a3 0x75e0eb836687af 0x243a1b3c05f0731))) (q (q (w 0xe662198435080e 0x2b4e0a0893b0231 0x55c21e850909f9 0x12fc278461b8c36) (w 0x2b5e1b0843295ab 0x13ca43cc38710f1 0x9840f74ad986a2 0x2b762a0843095b7)) (q (w 0x28da56fc1ad0955 0x133627884f3099a 0x133626683591469 0x12f251ac18b0491) (w 0xd7c27949e793ce 0xb64193435f8906 0x1e9e23687a6946f 0x27641cc890f1579)))) (q (q (q (w 0xd5c487843095c3 0x7dc1cc4ae38866 0x22043d84ae58806 0xd743e047b18316) (w 0x220613a84748f83 0x119a573c03f05cd 0x73c0004ae9853a 0x74c03081590372)) (q (w 0x21604289f28373 0x27ce0d881a91441 0x1e8c34a83350d3d 0x2bae2c387468f47) (w 0x15d20eec1dd0399 0x2bb650d829b0992 0x1c32407c163101d 0x1e42577c68f0686))) (q (q (w 0xfc43514af1866a 0xa3c2d4872a95e7 0x2bde08486ca95eb 0x2be62ae82f90971) (w 0x17ec30382f307cd 0x1d721f7c3ef12ee 0xbcc5734afb8066 0x170e2e181c495cf)) (q (w 0x3c61f380f107c9 0x3ea568c33315a1 0x1cea57ec387071e 0x13ba57fc7390962) (w 0xfc43af4b018362 0xd9e0fc83669607 0x1656085810d0b29 0x298a4d0c4b11341))))) (q (q (q (q (w 0x2a4c24d4b0582c6 0x1d7c432875a9527 0x1c7c5478720960f 0x16243b14b098e36) (w 0x62c3ad4b0b8b1e 0x205c38f4b0d8e3e 0x272454f85cc902f 0x2c3e1348474953f)) (q (w 0x2c4635883b10e79 0x1a22589c3b10e41 0x2c4419b86a10762 0x1a2a58ac4270852) (w 0x261e4c386a5029a 0x2c5e35f83b10ec9 0x299a589cb130d59 0x2c66215842707e2))) (q (q (w 0x2c6458a83f1162d 0x2c4419a877a9633 0x2c4620e84270852 0x2c6e35881490d95) (w 0x2bcc0a683f10d7d 0x1aec0a486d495e7 0x2c6e58d880b163b 0x4bc09a838f017d)) (q (w 0x7940f387a2817f 0x2c86293847a963f 0xc400b82d50741 0x25c02584a8802f) (w 0x66c26184ef08b6 0xe8a0cdc1eb00ae 0xd643da829b06e2 0x2426184f109de)))) (q (q (q (w 0x5c41af80170336 0x252c3b1419b83d6 0xd7e4a5873e85ab 0x116e391818b0ebd) (w 0xab403882db1345 0x28a40b880089647 0x30c14e86089453 0xd7e1af873c8c13)) (q (w 0xcd4592c2d50ec1 0xab41d04b2786be 0x226e3c4889a9653 0xab43d04b2b88da) (w 0x131c28c859a8f43 0x146a263c54f04ea 0x232228cc8d91506 0x5dc1a748c988da))) (q (q (w 0x2a2c45441779336 0x994338434f8eb6 0x2a0e25886729337 0x1e4453383fd14d1) (w 0xff440f4a67929a 0x261c5338b15162e 0x206a533c7890c22 0x164c004481b8222)) (q (w 0x1976037865c8b27 0x2206dc0db13e9 0x20c44db4b15956e 0x2c6e58d894c936f) (w 0xa1a112c2250b25 0x222c9c1e71602 0x2cb60238089026e 0x462493c005124d)))))))) (q (q (q (q (q (q (q (w 0xb440184b2f808e 0x2712018c0970136 0x1c8c39086c70a0a 0x1b5a04bc05f0d5a) (w 0x26e3908765023e 0x37c09f8b2d0285 0x10c13980be938b 0x81c00481110282)) (q (w 0x2cce4bd89c49663 0x1dcc0a14b358366 0x1dce29480df124e 0x25a59ac1b3166a) (w 0x155204bc05f109e 0x17e44db80d50336 0x27b40d7803100de 0x1f9c11d82390a4e))) (q (q (w 0x2cd40f5867501b6 0x8ec33a81eb0c4a 0x2cc22fccb350fce 0x79401840db81b6) (w 0x240378141008a 0xd7c59384868c4b 0xe8c1cf829d074a 0x1dcc0578527026e)) (q (w 0x4fc0a1806110f6 0x36c04b80df136e 0x8e411d8b350bf2 0x10740d987e70456) (w 0x8a412a8144812f 0x36e29381711116 0x201a048c0130121 0x153c2cd417181be)))) (q (q (q (w 0x92e02f824a8453 0x93a126c05f0499 0x17c124424f80be 0xd7e02f863e8493) (w 0x9ea243c5250f75 0x105c1c4427b8836 0xfee20c83fa8713 0x22122cdc58b142d)) (q (w 0x17c3d84417882e 0x18fe2c68ad08bf3 0x29ca3d8c58b1191 0x5440c7437f86fe) (w 0x12e622384b8831f 0x232a049c05f0125 0x54c56747bb8a3e 0x203e13f880e900f))) (q (q (w 0x2602427c44713cd 0x154c4be488580be 0x232e02f8aaa9193 0xaea014c1530051) (w 0x17c08f415380be 0x48e2a88122823f 0x14a15dc41b152d 0x15f454f4053828e)) (q (w 0x22fe02f88be92fb 0x18fa1fdc58d07f5 0x106c51944198832 0x260602f8a348c7f) (w 0x221a166c2cd0b75 0x7a426645bb8b0e 0x3c620d80f083d3 0x2092266c5251645))))) (q (q (q (q (w 0x37c3e8813f01b6 0xd8e14b836281b7 0x1f4409f892d0285 0x1d841a78754904b) (w 0x221e0d58286869f 0x44c1358207017e 0x209404b492d8472 0x48a04bc0df0a52)) (q (w 0xfcc345482584da 0xa1c20f88248d17 0x132c278441f84da 0x9b43fa868c904b) (w 0x25ec4408b2c93cf 0x4fc0a189e70ee6 0x14a41124a1781be 0x37c09f8143008e))) (q (q (w 0x89411d8a16844b 0x1d1204bc1b3012e 0x6ec2284a178962 0x1a720ddc43b092e) (w 0x28ce0c58b0d03b2 0x1dc431581bb0f11 0x6ee258859b0c82 0x166e135892d0509)) (q (w 0x1b62496c3210285 0xfdc3634a358212 0x2a5e023808894e7 0x2a7e44d894b0ba5) (w 0xe2e201838b0861 0x1d243a5887b0ce1 0x2b3e1e784349557 0xf2621883c91449)))) (q (q (q (w 0x2a5e0a18a97027d 0x2b4621888d90319 0x239e21a88e712c5 0xb52591c1090da1) (w 0x5b424642d5953e 0x141435f4b278a4e 0x1a9453e86be9663 0xb5e16b802e966b)) (q (w 0x1d2c3a287770375 0x6ee3a387430e92 0x2449b88df0861 0xb5408b83a513c2) (w 0x249c06f8677027e 0x25c0dd822b0a52 0x233c39e41bb83a6 0x50c09f8ab3022e))) (q (q (w 0x14a449380df0cee 0x1d843ae84750d42 0x89414081bb0eca 0x83c0c741bb83a6) (w 0x157c299817d0082 0x1df42288495092e 0x19143b8862b1032 0x141426f86410c86)) (q (w 0x1bdc23684b10876 0x1bcc37d86fd0dea 0x166c0dd418f8df2 0x63e12181d3031e) (w 0xa8a0ddc7670e8d 0x1e22008c4510022 0x63c50444df8cee 0xdfe1bf8372831f)))))) (q (q (q (q (q (w 0x1d2c28287770f31 0x21b22cdc7470e92 0x50c3e8883106fe 0x14a406f86770b36) (w 0x11ec0c7437f8456 0x76434d462b8a52 0x1f43d946438eaa 0x7fc113822302d6)) (q (w 0x14a406f81710cee 0x44c533837e82d7 0x50c09f89b7010e 0x37c0b582250fa2) (w 0x11f40c7416b8c56 0x14a423d816b0472 0x5c62948a7682d7 0x994555418f82d6))) (q (q (w 0x2c2426f865e83ff 0x1372111c22b0a0a 0x1db429984e303ae 0x1b420ebc46d0ed6) (w 0x2cd41d981d71336 0x10d4218832f07d6 0xe9411c80970b36 0x19bc32f822b05aa)) (q (w 0x1e54323805f0f12 0x5ac1128223154a 0xc6c438873683af 0xe8416c829d0646) (w 0x1840ac82210952 0xa1c0e681cb0362 0x75c2e681db032a 0x10fc55285ff0f2a)))) (q (q (q (w 0x88c02f82d5074a 0x8ac0b58529031e 0xfac33841d7844a 0x1dec36a843104ca) (w 0x17c16a83a503ae 0x89411c822b0446 0xb642d641d782d6 0x74c14381a50952)) (q (w 0xcbc3c283eb09c6 0x181c3a584350862 0x25dc32083a5162e 0x1b6402f8ac9153e) (w 0x75c3b185d30e46 0x8ac0c7816b087e 0x1dca0c7c2250472 0x5ac0c781d79586))) (q (q (w 0x16c42d1809a831f 0x25dc30387890cde 0x63c0b5872100be 0x1c5a04dc16b03ae) (w 0x5ae3a586cd03fe 0x2cb44da892b1401 0x1f4409f8143136e 0x2c8422084cd01be)) (q (w 0x2424076418f8136 0x258a076c35713fe 0x79423a80ed035e 0x37c4e2816b13c2) (w 0x89433b823912f6 0x26c0c785cd012e 0x5b44e040978a52 0x4fa04bc09b012e))))) (q (q (q (q (w 0x25ec06f82070fc6 0x25e0c780970136 0x110425181db0395 0x26c0b68b270f8e) (w 0xe945074097812e 0x1dcc50580968137 0x63e1fb8a7c82d7 0x14a423d844101b5)) (q (w 0x66c06a40db93da 0x36c0b88b331452 0x4fc0a18239008e 0x5ac29480df044a) (w 0x78c48840db812e 0x5c20b5c09701b6 0x5b40e58191032a 0x25c06d81e302d6))) (q (q (w 0x36e3b989e7012f 0x36e06d8815012d 0xfcc22187dd0c7d 0x42431f416b8212) (w 0x25c4408b328337 0x2b4414341d781b6 0x75a0ffc40904ee 0x2c9a0ebc09713ce)) (q (w 0x149c19881d70882 0x25a06dc09701b6 0x51204bc0db10ca 0xe944a140db80de) (w 0x81e028856483af 0xa6a110c6ef11ed 0x6941604223930a 0x2412112c54f112a)))) (q (q (q (w 0x272c19282950602 0xa641a38222844f 0xb060d288948473 0x22a21a3c31f05d9) (w 0x3840a1437f8bee 0x128e20d873688fb 0x11f426fc0051261 0x1cea070c0e10a52)) (q (w 0x106c2fb447d8836 0x166e025832a8acb 0x16b647c881111e5 0x248a2e9c2cd06c9) (w 0x2406980ad0c0a 0x50a056c0df01c2 0x2b606f80ad00fe 0x23dc11080af01a5))) (q (q (w 0x384056852901be 0xed41dd8222815b 0x886219804e81a7 0x7b413087d71151) (w 0x88e2bc825f04ba 0x1cfa12fc41b0e29 0x1fc2dc45298836 0x110427f89a28b73)) (q (w 0xeec484823d0c16 0xcac0258619077a 0x38402787ed055a 0x1a522fbc0ad0a4e) (w 0x68c25446058836 0x117c4de817111ce 0xe8c00480d50fa2 0x8f43f9830b061a))))))) (q (q (q (q (q (q (w 0xeec484859d008e 0x10d409f8143077e 0x17dc06f80e1009e 0x35611080ad0a4e) (w 0x50c0b8c0af14dd 0x106c3654221827e 0x24241838a22847b 0x117e218830b877a)) (q (w 0x17de2be87ab11f5 0x2714023816d14f1 0xed44ff813f0286 0x37c06a80e1009e) (w 0x88206ac0ad0a4e 0x149c06a839f01c2 0x22fa056c0df015a 0x242206ac0c30456))) (q (q (w 0x130448440df85d2 0xeec06f87ed120a 0x149419840df9162 0x8862bc88a081c3) (w 0x27d2315ca8d0b3d 0x106c57f464581ba 0x15e457a87248ddf 0x37409f46f38afa)) (q (w 0x106e20d87388deb 0x4fa37bc0cf14e1 0x3741ce46f98b3a 0x1f9a37ec2af0df7) (w 0xefc056876b8482 0x16b23b6ca9b009e 0x1bea2d6c04f01ae 0xa5c1b980090556)))) (q (q (q (w 0x11ea155c04f0776 0x26243b646fb8a3e 0x20d408b85548edb 0x244c987f30f8e) (w 0xa6c1c088ff01ae 0xc14027842d11be 0x1cd402947738eda 0x17e42ee80690b56)) (q (w 0x56c08482650bc2 0x229c0db814f02c2 0x14e0c5823d015a 0x74c0dbc2410511) (w 0x1bcc20d80530b57 0x229c118852907d6 0xd8430280eb015a 0x14e481876d009e))) (q (q (w 0x1fcc0298a0b04bd 0x23fc4fc80c30b4a 0x13c216829b0702 0x1dcc336876d060a) (w 0x45c3c1825e80a7 0xd9423e861f0206 0x14a41f5841b00a6 0x242d2823d0fe6)) (q (w 0xa6c1c088ff01ae 0xc14027842d11be 0x21ac3b9866d0eda 0x2443e740538eda) (w 0x17763b6804f0f96 0x3740a1801d0739 0x50402482228bc3 0x1f442f08009022e))))) (q (q (q (q (w 0x8f41c0889704be 0x169414d85290aca 0xfac05688a70fe6 0x1db4182804f085a) (w 0x106c21d858101d6 0x88e02985250946 0x13c21686f90739 0xf8c41a46f38eda)) (q (w 0x240a1f1c0ad00fa 0xf8c067866d0922 0x1bcc06180d70556 0xd74162847d0c0a) (w 0x1494251822306b6 0x229c20d80eb00a6 0x14e3b6804f015a 0x168c32d89db04bd))) (q (q (w 0x1bbc03784dd0c96 0x11ac004836508fa 0x151433680d7134a 0xe343b988ff1356) (w 0x237c294823d0702 0x15e43f985a50536 0x13c216841b065e 0x14c290876d060a)) (q (w 0x1db4029852110d6 0x88e27f804e80a7 0x23ea155c431009d 0x2064323855f13c6) (w 0xe9429a86610cce 0xcbc2bc82310556 0xf8e05688a70eda 0x1f2c09f84df02e1)))) (q (q (q (w 0x12461df80cf13f2 0x1bbc2b283e31206 0x11f4075804f0a52 0xf8e20d80530446) (w 0xe541598815152d 0x1824280407180e2 0x1dc433e88bf133e 0x11b421d852f100a)) (q (w 0x97c0fc80710946 0xed418589ff0aa2 0x8c42208431074a 0x2b4453876d065e) (w 0x14c111847d01d6 0x1c602783e30836 0x240c111c3bf0861 0x1c6029804f00e2))) (q (q (w 0x10c423e83a51105 0xcbc027823109fe 0x3ac05688a70eda 0x88c02743e38a52) (w 0x240c22f83e28c13 0x160429284a30c12 0x106c3b6804f00e2 0xef4218407180a6)) (q (w 0x14c027807107c7 0x155412981ee80a7 0xe6c19085830282 0x2b407185c90702) (w 0x14c3b6804f085a 0x33c496842280e3 0x1db402780710652 0x13c21687eb00a6)))))) (q (q (q (q (q (w 0x13a038c0530eda 0x10c4071c76d14b6 0x1c6038804f00a6 0x2424129c5a50861) (w 0x1db4027834b068a 0x108e3fe81408837 0x225c38f883f0fa2 0xe043b18a8b0dfa)) (q (w 0xaac3f586d507d6 0x1724484841b0876 0x1c343b0875b0eaa 0x1db41a88345015a) (w 0x16ac53a441b809e 0x106c05687590ea6 0xfac2e4838f0bba 0x1db40278525065e))) (q (q (w 0x21222d5c0e30556 0x196e056864b810e 0x2e63b6832f0171 0xcbc35189411341) (w 0x29d438846618eda 0x10ec33081d90172 0x11b43b6832f015a 0x76428287808173)) (q (w 0x1c2c34e875f0462 0x2b42d5846d0172 0x1774194841b06a6 0x1bf432d8067071e) (w 0xfac2e485790702 0x149419780e30556 0x1db4027805300e2 0x2bec41f825a8173)))) (q (q (q (w 0x76405b85f704c2 0x2a843ae86a10eca 0x1bf432d80670172 0xaac1f585c90702) (w 0xcbc056857901c6 0x13c2c0876d06a6 0x14c03885250836 0x1c648487ea80cf)) (q (w 0x13c029834500ce 0x26fc4ca40678eda 0x2de1de8381071a 0x2e61a585c90862) (w 0xef4029876d06a2 0x25ba029c04f00ce 0xb141cd40678b02 0x106e0d2811c81c7))) (q (q (w 0x168c45f8a071095 0x99444886790ba2 0x229c29483eb047a 0x160446b45ab815a) (w 0x16ac2d2878510d6 0x229c075825f0462 0xc140278053015a 0x92a194c3290eda)) (q (w 0x172c0a087df0206 0x227c1b2821900de 0x26ac47f89a50186 0x218411e838104ca) (w 0x7e41c885a50536 0x97c290878f10d6 0x2b42be8529114e 0x1db4182804f085a))))) (q (q (q (q (w 0x40c1ed423d8652 0x30c21c813f12c2 0x168c33e88bf09fa 0x14d4334865f0ba2) (w 0x7e415583a5076a 0x15e407582310aca 0x8f4029876d009e 0x97c05688a71206)) (q (w 0x8f611e804f07c6 0x230c125c8c70281 0xe042f0800904bf 0x884236847d03ee) (w 0x255425189b3095e 0xc143e885830a4a 0x1db402783eb085a 0x229c11880530aa6))) (q (q (w 0x227c4714221815a 0x6842e381d90382 0x11f4302866d030e 0xc1c42184ab0cd2) (w 0x1e7c29a81f713fe 0x15e41d283b51212 0x154c3b6804f0afa 0x884155856500a6)) (q (w 0x229c07582310aca 0x8f405685291206 0x14c11e8553139a 0x50436d8118815b) (w 0x26fc1cd8321063a 0x17242d285ad0702 0x16041a5834500a6 0x1db4027842d015a)))) (q (q (q (w 0x3ac484843081d7 0x1db402780ad068a 0x374041814481d7 0xbac44e81428343) (w 0xe0401c86fd063e 0x13c02984310b92 0x1db41a289090eda 0x3ac2c18955009e)) (q (w 0x37444640eb815a 0x1f4411ec0090443 0x2b605680eb103a 0xe2075c491009d) (w 0x16044aa893705da 0x50c09f804701d6 0x33c02783bf00a6 0x167430440eb815a))) (q (q (w 0x1f2c09f8321073a 0x2b43b683bf019e 0x1db2056c0eb009e 0x2b42a7804f08be) (w 0x97c44f40eb80a6 0x1fcc4aa82c50de6 0x1db402780eb0b06 0x13e02980ad0a9e)) (q (w 0x16143b140538f12 0x161c3b040ad8b16 0x278c47840eb8b0a 0x424132809284bf) (w 0xbb616f82ab809e 0x169212fc25f11f5 0x58c2e1431d8fb2 0xc14335431f809e))))))))) (q (q (q (q (q (q (q (q (w 0xe4633a868e8653 0x87a1edc3050c79 0x2b43b240a98152 0x117e50b8746843f) (w 0x10d223ec2df12b9 0x12fc3c3435d86ba 0x128614a84a08923 0x128e39e858b0e75)) (q (w 0x12ae3ae858b0eb5 0x14a63ab858b0ea9 0x15962c583390d41 0x11f22bcc3bb0fe5) (w 0x3ac10f447d8872 0x1a6c0b1868e81d7 0x15f608987c8843f 0x16ae39985890e7d))) (q (q (w 0x264a22fc45f0e95 0x1c322d6c381070e 0x1d2a2e1c75502c6 0x253a2e5cb0b15d6) (w 0x16b451d45dd809e 0x17541af45e19326 0x2a1c16d45d5831e 0x13c24e45f78b4a)) (q (w 0x10ae027842a893b 0xf9a213c04f084d 0x13c1f243e7809e 0x10a6027842887cb) (w 0xfa2212c04f0849 0x13c18b43e9809e 0xc660278318862f 0x253218dc04f0635)))) (q (q (q (w 0x13c2094605809e 0x1826027894a8827 0x1e3231ec04f1305 0x13c2d8465b809e) (w 0x198602786808b63 0x1a12333c04f12ed 0x13c2bf4669809e 0x19ae02788848aff)) (q (w 0x274a08fc04f023d 0x13c564466d809e 0x602780008cf3 0x9f233ec04f0f21) (w 0x13c3d2427d809e 0x1a1602787968d03 0x17ea2dbc04f0b6d 0x13c4cc45fb809e))) (q (q (w 0xc5602783148db7 0x19ca2e2c04f0b89 0x13c2e64673809e 0x19c602786708b9b) (w 0x24a377c04f12fd 0x13c5594093809e 0x124e02784928de7 0x16ea1ebc04f07ad)) (q (w 0x13c2d345bb809e 0x1be6027880e8b4f 0xfba0dcc04f0371 0x13c0a943ef809e) (w 0x1bf60278b1082a7 0xb523b6c04f1599 0x13c59542d5809e 0x1dce0278b248ee3))))) (q (q (q (q (w 0x2c623bbc04f1505 0x13c44d477d809e 0x1e0e02789788f03 0x25a3c4c04f1635) (w 0x13c5784097809e 0x13e02787a68f1b 0x23c8c60d0cd1 0xfdc1554797839a)) (q (w 0x24e08480928557 0x20ba0bbca4b02ed 0x6426f47998aa2 0x1e9611f87e689bf) (w 0x1e9e1d483af0bdd 0x119c3d5c29d0631 0xb7c0c585c48f67 0xd2c05b85c88faf))) (q (q (w 0x1f8e43c84348fbb 0x190421482fb09c1 0x179217dc33b0c22 0x27204fc379013e) (w 0x26219dc0fb0ede 0x1f40ef412b8256 0x10c443980fa900b 0x45c2a98572901f)) (q (w 0x20460038a6c8ae7 0xe72417c18b0cd5 0x149415a47ab8f56 0x21264fc8843873a) (w 0xc5a1a3c2fd068d 0x154c276460f8c1e 0x6a40d7809c89db 0x21860e580009097)))) (q (q (q (w 0x193a436c1d10001 0x193e2bd816303f2 0x10ca438c93f1449 0x27fc2194873880a) (w 0x22161ae82469107 0x91a164c2c90a89 0x14540f442478fb2 0x1bfa0f4c4cb0ada)) (q (w 0x1456465871b0df2 0x103a448c1090ed9 0xc429440f897e 0x129417e89b290a7) (w 0x138c0298640912f 0x22862c3873e9137 0x23b20eec19503b9 0x16cc33348a784de))) (q (q (w 0x22a61d980f08b67 0x18ea458c5ff0afd 0x231e0ce81e304d2 0x26c2465ca4d012d) (w 0x16f42fa48cf84d6 0x202409f45bd8226 0x29542d283c89013 0x23b61f8842691af)) (q (w 0x64413481db0c75 0x23ce318857e8323 0x1fca47cc3430851 0x1a3247dcacb0f82) (w 0x15440d3c96f034e 0x68c13682868d1b 0x1a1247fc55112de 0xfcc1f34903853a)))))) (q (q (q (q (q (w 0x248e0f1811c9223 0x197a493c2310cb5 0x215433d492b80a6 0x161438885810aea) (w 0x2174387858b0e1a 0x161426587108cf7 0x19ec387858b0e1a 0x1c3c2c2871104ea)) (q (w 0x17c4e486fe8cf7 0x714519881690ab 0x76c502492d8386 0x16241fe85fa9263) (w 0x24e649c87cc927f 0x22e2488c1091221 0x5040a1804d0a4a 0x50c498893b0012))) (q (q (w 0x9d408f87109173 0x183433785a3050e 0x215433480530b62 0x2408a86ff0d8a) (w 0x76c45c808100fa 0xa1c28f841a9263 0x106e0ed89310cf6 0x2233dc2650ce1)) (q (w 0x20403e88e591ca 0x106e561841b1172 0x177a45cc0d1027d 0x141433949318102) (w 0x250e1de80ea9277 0x10cc21a83bb0fe6 0xf924a5c747065e 0x126a1f2c581141e)))) (q (q (q (w 0xd4c05948f391e6 0x253613086708167 0x16c22b9c2050ae5 0x148c04b494f9322) (w 0x132e265887692c3 0x1a82335c1f90cd5 0x69a4b1c6890462 0x2ca20d3c26d0b02)) (q (w 0x9c412d49778a4a 0x235425349798226 0xd1e025834691ab 0x19824bdc76f10f1) (w 0x190c379478b8f16 0x1d4c3ac87550d36 0x21d643a874292ff 0x260e2e480270ed1))) (q (q (w 0x229e2028551114d 0x1d1a4c4c55312e1 0xc23d1c7a314f6 0x1bc202bc00300ae) (w 0x67409246c38d86 0x1bc61bb82e6824b 0xc622d5c8650b55 0x17241cc49918672)) (q (w 0x76c40849958e06 0x50c05380210012 0x200640080870f9a 0x24e2408c2eb1215) (w 0x8c50a490b810e 0x1440e788110012 0x242c04381db039a 0x204655888019002))))) (q (q (q (q (w 0x9fc40889c90dd5 0x15ec46546eb80be 0xcaa375c6eb10aa 0x3aa408c32d05fa) (w 0x228439d49399102 0x23642bc818c9143 0x216c13a82870fd6 0x293446584a301d6)) (q (w 0x10cc0f388788947 0x216443cc3510f8a 0x26662518a6b1197 0x25c4cdc23b13f9) (w 0x5da4ccc4a31332 0x79c11d898d13e6 0xc0424f89ca82ef 0x2b6427887b5064a))) (q (q (w 0x25c42c835103ce 0x128c2c1899902ee 0x148c465896082ef 0x25a0bbc4a302ee) (w 0x1634350449f90b2 0x21940bb48cb8d2e 0xa943f941778946 0xa961a887eb0866)) (q (w 0x1cf24b0c8650945 0x266604b898d8b0a 0x128c4b0873f1336 0x128c3e1817782ee) (w 0x2664432873e8f87 0x1f0e25187c30476 0x1ed40b684c3044d 0xd4456c886f09e2)))) (q (q (q (w 0x209a113c1e30476 0x5b422081cf0642 0x216426584c7104a 0x78c11d8097044e) (w 0x5dc0f187c30512 0x15440c8416d8946 0x25c20f80ea82ef 0x128c505816c8323)) (q (w 0x73e14c82dc82db 0x28c2113c55111dd 0x6644c4423b8a9e 0x64e0c9880485bb) (w 0x1ea220fc55112f1 0x163c47c44a384fe 0x1ea62c488ec8997 0x2da176c3f705d9))) (q (q (w 0x163c17d40b7852e 0x148e291806685f7 0x127206fc35101bd 0xa5c2d6449d8b1a) (w 0xf6e14a83da8b5b 0x1dda3dac05f0fad 0x162c02747778b0e 0x1f0e0678848809f)) (q (w 0x231a04fc28f013d 0x1c2b947d78aa6 0x9be137868c8ae7 0xb522adc58b0ab5) (w 0x9fc02940ad815a 0x1a362c5877085ab 0x24ea18fc27f063d 0x163c3c647718b0a))))))) (q (q (q (q (q (q (w 0x103e2a7840e8f1b 0x2b2185c42d0615 0x90441e40ad8a56 0xc3d083848483) (w 0x198c317888b055a 0x1e8608486cc870b 0x25c42d8865093d 0x201643180ea893f)) (q (w 0x1a7a2b2c5651295 0x1a82412c6a10b16 0x19d2413c6a30b0a 0x24e41b081eb07aa) (w 0x77c00043d5893e 0x209c4028069034a 0xf542bd816d10ca 0x205400041df80c2))) (q (q (w 0x20940758069100b 0x5b42bd83d503be 0x76c53041df80c2 0x77e0ef809687ab) (w 0x18ce0d781b10c65 0x24a412c1e71229 0x1b643af845b05be 0x1d7401982ec8127)) (q (w 0x6cc04985850dae 0x1c842c287228067 0x20f622c839a8127 0xf9a424c2d90952) (w 0x2126424860f8c1e 0x2122437c6d70212 0x6944378585146a 0x164c1c083eb0126)))) (q (q (q (w 0x105421688770a4e 0x2094197809706aa 0x77c08388651416 0xa1c0d8816d093e) (w 0x293c000452783ce 0x5b41f585270066 0x6c40d28261020e 0x24c2bd81e7050e)) (q (w 0xce4328a0b012e 0x42451a85850dad 0x127c01984fe8a4f 0x2fe02180be8067) (w 0xda0c8c0330321 0x9d420082870a36 0x162c39048498fee 0x131c255486f8e3e))) (q (q (w 0xa1c2e681d30f6a 0x15944378275102a 0x64404b893901d6 0x127c20e81df0066) (w 0x1b52019ca4d02da 0x211a04bc6d90b0e 0x1e2a0b6c6970ece 0x4720c8c74310ea)) (q (w 0xf0453d4195832a 0x108418b41df862e 0x2cc4758aba8783 0x114a210c9e106a6) (w 0x18426d8327053a 0xcbc18f84a302c6 0x24141dd842e864f 0x5640b1886c893f))))) (q (q (q (q (w 0x15961e58a4489b7 0xb0e1c3876f0585 0x2af23b3c3350e3d 0x1e2e4ec89131212) (w 0xe042e4859b0fd9 0x28f22cdc2ad137e 0x1752161c4810586 0x1f142f045d583f2)) (q (w 0x15da3dac3bd0a42 0x13ac244484795ba 0x12cc3ae44eb859e 0x11c423786e70e5e) (w 0x138c270844508da 0x10142008a4888df 0x13ac21a44718862 0x16042a2447188e2))) (q (q (w 0x14e42c144b38ae2 0x11c425985670fce 0x11c60d48431035a 0x12ce2c0851b0ae1) (w 0xc5a275c7910c7d 0x11c40f7453985be 0x159e0198275050e 0x7ba2b8c18b02a5)) (q (w 0xb6a373c03304ee 0x12c30c42db9212 0x14943ce87ed0656 0x46008844e8f23) (w 0xbce17982f90929 0x5f60c2817d08a1 0x1c6a17cc5890ce5 0x1c2a3cec71d0876)))) (q (q (q (w 0x8c429486d911e 0x8e04381d10bce 0x12b62c089550959 0x2a0401e82a10bc9) (w 0xbcc15c836f06d6 0x16a421d863f0636 0x18c42ff82df0a72 0xa86334860d0afe)) (q (w 0x1aaa179c0610f95 0x54a1b7c0331486 0x1ee20a9c6ef100e 0x33409e45a9881e) (w 0x53433e45e580e6 0x11ac0f847b9866e 0x1ffe00c87fe83e3 0x10d2429c589160d))) (q (q (w 0x272436340ed81da 0x13543b8488b80be 0x13560298611084a 0x1b12104c2090c35) (w 0x1b043678033045e 0x1b342ab88ba911f 0x15bc105861a918f 0x162c2998a8f08f2)) (q (w 0x17bc2f5888f0a0a 0x19c43b88889096e 0x1b2436086cf0cc2 0x82e28287770b16) (w 0xe9c1d680530cbe 0x231c36686d70b16 0x14c26a80a4896f 0x162c36688c7096e)))))) (q (q (q (q (q (w 0x16da052c6d70a0a 0x166430e843d06d6 0x19c43b8820f0ade 0x162c36486c10d9e) (w 0x14c40c285050eee 0x141436d858b0a6a 0xdae36b858b1256 0x14cc271822b0469)) (q (w 0x9842c58477057e 0x82c1ba89d0896f 0x19c4320865f096e 0x162c1b583a500a6) (w 0x29436b85050aae 0x1b041fa856e8417 0x98411a436b8d92 0x8b41b5855f09c2))) (q (q (w 0xcbc30485310456 0xfac2188433074a 0x14c337865f0c82 0xcc36285050b16) (w 0x29636b820b014a 0x36a105c1b1094d 0x1a429c40db8222 0x7ec00f8536845b)) (q (w 0xa6a0fdc62f0cc6 0x38c4c942359022 0x8d6156823481c7 0x215202bc06f00ad) (w 0x19dc3f3436b935e 0x179c0cf8008896f 0x135601987d30bbe 0x472270c51f0239)))) (q (q (q (w 0x13ac399453593e6 0x42436b44eb8e8a 0x82c54a8a908a6f 0x1e0a105c553033a) (w 0x229431e45998b0a 0x70c40381530bdf 0x70e2d885c70382 0x98411581530435)) (q (w 0x70c0e982870512 0x10ca0a9c5b10ba2 0x124420741c38fc6 0x2b1c468440f95aa) (w 0xd1430544919082 0x166c46f86188c17 0x2424489843106ca 0xd1e1a384a88b37))) (q (q (w 0x261208ec4e70239 0x2fc0a044e7852a 0x7d41b68500817f 0x18dc31c85910bd2) (w 0x60c26b84bd109e 0x169c15e803b001e 0x16c42e38a63038a 0x199c457857f0f2a)) (q (w 0xee21d88f305ee 0x1af41538b310db5 0xe9417487ed0d6e 0xef41da89090776) (w 0x267a0c1c6b10dd6 0x162c2bf87950be2 0xed435885c90dd6 0x1a0a0fac3bd0d7a))))) (q (q (q (q (w 0x19bc298855f041e 0x16dc02983790cbe 0x14142c286090ee2 0x8e448286bf095e) (w 0x1af417886af0d4e 0x218217bc6b70876 0xae423781d3036a 0x11444cf818702b2)) (q (w 0x19043ca801111e6 0x15fc284850705b2 0x11b436d81f500a6 0x10ec17b86bb0b16) (w 0xeec1d286b50d6e 0x242417883bd0d7a 0xed435885c90dd6 0x13fc26640118d72))) (q (q (w 0x1fb417f83bd0882 0x1ac41da85c90022 0xf6c06f40119212 0x6d40c186ba836b) (w 0x172400882e90fda 0xed448483bd0d62 0x141425b86da8023 0xe9435e82a70d7e)) (q (w 0xef435b83b50776 0xf6c260849e8307 0xef40c186bb03ee 0x1f1a0c1c3b51212) (w 0x19e435641b58aa6 0x1614298865f036a 0xe9415386bf0a0a 0x11ac1de86bd0776)))) (q (q (q (w 0x60c1da8909039e 0x15bc2f58208839f 0x22942b0855f07ea 0x141435a86af0d4e) (w 0x198444480530cde 0x14c423b81850b16 0x141430480530cbe 0x123c48482f1074a)) (q (w 0x1af42c581830896 0x6160e786bb077a 0xed40c282a70d7d 0x1ab20c2c3bb077a) (w 0x60c0c2805f036a 0xe5447182ba8307 0x14c42358461053a 0x161416f80530cbe))) (q (q (w 0x154422086bf0a0a 0xef435e83a50f8e 0x149400881830d72 0x17fc13d4185896e) (w 0xce44d1857f053a 0x1aea0e7c4d10b16 0x1a2422081cf09fe 0xef435e89091292)) (q (w 0x12dc29280110d72 0x7d61dd87f30306 0xfac2d2867b0d49 0xef435e83bb09fe) (w 0x1afc0c286ad096e 0x11040e7420983ea 0x73c318847c8573 0x1e2c34485850afe)))))))) (q (q (q (q (q (q (q (w 0x1aec258866d0d4a 0x7d435f85850412 0xeec0c286ad05be 0x60c35c83bd0d7a) (w 0x61625b85250022 0x1fcc2a8830b0865 0x2a6436d85050d7e 0x1af435d83bb074a)) (q (w 0x73e0c286b7077a 0x141c4cf829f0fd1 0x1b6c310821102fa 0x1ab402f86610f02) (w 0x162c236843b039e 0x1ad435786a70d76 0x1ae448482f1074a 0x61435b80110306))) (q (q (w 0x8da0e7c3bd0d7a 0x5f427e81f903e6 0x141433086211112 0x139c35f85850c12) (w 0x1adc35a86a70876 0xe94356805f0d7a 0x6140c186b91212 0xed40e781f7077a)) (q (w 0xef40c280d282fb 0x34e1da81cf03ee 0x78c35480690df1 0x60e01986ab03a6) (w 0xa0c27a82611075 0x27bc23586890306 0x197c337822b0a62 0xe944e480530cb6)))) (q (q (q (w 0x7dc0c286b70022 0x16140be83b5039e 0xef435e80d30d7e 0x1af406986bf0a0a) (w 0x141435e4011877a 0x1a240c1828881a7 0x1f14358417d93de 0x1afc2c2801102fa)) (q (w 0x5f611586bd0d6e 0xcc0f18b0114c9 0x160448183a08307 0x86c0f680c30482) (w 0x60c3548163042e 0x197c0be853308d6 0x2a642d880530ba2 0x161400880330d56))) (q (q (w 0x34c35b86b90d7a 0xc7435240d38d7e 0x10bc274863a82fb 0x19cc2af83eb04c2) (w 0x141402984af0cde 0x6742c18955024a 0x154c35f85850022 0xb6425641839532)) (q (w 0xc7c18b8187030b 0xcbc1b0868900d2 0x4406f842f0d62 0x37e54c857f0bfe) (w 0x74c2788351112d 0x12bc25381870946 0x19bc06f83eb0aba 0x25542d880530b8e))))) (q (q (q (q (w 0x2a6435e86bf0b0a 0x2a1435585530b06 0x141435e81830d52 0x1adc06986bd0d7e) (w 0x1584132817c81a7 0x19bc218801107d6 0x1afc2c2801100a6 0x34c356805f0d7a)) (q (w 0x34e35e86bf0a0a 0x178206fc0110861 0x148400880df147e 0x34e00887c501a6) (w 0x5f61a882ad0f21 0x9ea0c1c0110869 0x11ec35641cf9162 0x73c35c867104ca))) (q (q (w 0xe04352839b053a 0x161427f83eb0806 0x5f435885250d7a 0x7dc197801101a6) (w 0x5f635f84b70306 0x5f40faca3d0861 0x44123801101a6 0x154c3e386b681a7)) (q (w 0x16ec27186b908da 0x190433889e30b16 0x1fcc19786bf00a6 0xd74218843507d6) (w 0x1aec2c58a990022 0x764027417d81a6 0x1adc21f820b0d52 0x1ddc35c85530f8e)))) (q (q (q (w 0x34c35f86bb0a0a 0xcbc21883eb1532 0x1af40be8689086a 0x5f600885670022) (w 0x174a104c0110acd 0x24dc105c7dd161e 0x14840698011086a 0x44218820902fa)) (q (w 0x1484435836482fb 0x9944484209860a 0x1fcc35286bf0b0e 0x37c104835d0f16) (w 0x1ab401986ab0022 0x10d406986bb02fa 0x99437740df8022 0x2e40c142118b0e))) (q (q (w 0x2e6069801101be 0xd2c1a283530b35 0x1afa06fc52501a6 0x1a9421887f30baa) (w 0x1aac0088297138e 0x1af40be86ad0066 0x2b0423341838172 0x149416282cf0f6e)) (q (w 0x85c49b8364842f 0x16c42e8818313fe 0x1ab454c801103f2 0x2e435e858b02fa) (w 0x1aec06f80330d56 0xcc0db40df81a6 0x190427181d30307 0x11b40be86ad0cf2)))))) (q (q (q (q (q (w 0x162c06f86b7065e 0x34c35d80b90d7a 0x16ca008c011086a 0x7e4338876d07be) (w 0x11fc12440b98a0a 0x7e42e885a310d2 0x37e44c800881a7 0x1afc2c788650d75)) (q (w 0x17bc3b6417d8b12 0xcc54c86ab03f2 0x8de0f08626842f 0x45c06182170d59) (w 0x1bc0a081430206 0x1914359817d0012 0x19d4130876c842f 0x90608480330d56))) (q (q (w 0x1e2430083a50f55 0x90435d83350cd2 0x18403c80af0d62 0x35c3568143027e) (w 0x1a941f982170fa2 0x5f6359817d1532 0x85e386858f0e09 0x906136803311fd)) (q (w 0x7ba14fc51f08c5 0x1a2c21342cf8066 0x163c1a642f78826 0xd162e68865161a) (w 0x1ed21a6c58f10a5 0xdb61e38ae513c2 0x6cc43284410f76 0x1d6c1a687450066)))) (q (q (q (w 0x91c2bc84fe86f3 0x116c1a68745072b 0x6cc1bc8afb0b0a 0xf7e3ad8a0b0eb6) (w 0xa1c0d6842d108d 0x9e43f382750ace 0x161c3af84d10956 0x1e941a6874507be)) (q (w 0xf7e1ef84d10956 0xd1438b858908b5 0xd161ef818b0366 0xf7c0c5839510dd) (w 0x10b4162843687eb 0x9e41f184010fe6 0x61c019879907ea 0xef450580ea87eb))) (q (q (w 0x263439f441387ea 0x148416185e0885b 0x24dc1058430885f 0x82e0758521086a) (w 0x1a7a21bc2690a45 0x82a228c6a30b0e 0x82e1fa84131416 0x104e04985551399)) (q (w 0xf7c0c583f50416 0x282c3cc85ca8417 0x61c019820b068a 0x1c342c5870e8417) (w 0x16243ac43458066 0xd343a243df8e86 0x128c3ba8b04869b 0x1c142c4871087eb))))) (q (q (q (q (w 0x14842a3445b8066 0x1c3a230c3f508d6 0x802231c7110b0a 0x2a601980a9123a) (w 0x160a100c0331011 0x2a4100843704aa 0x79c07582850346 0xa1412080a88403)) (q (w 0x14844ab40a98402 0x2a605482868403 0x2b144ff83d111cd 0x81412889e884ab) (w 0x2a605480330406 0x1c82101c03308c5 0x1c8a128c7170b1a 0x216221bc7170b12))) (q (q (w 0x263c434446393e6 0x17643fc87db0946 0x58c0fc82490bb6 0x98422d820b08cf) (w 0xf7a237c269086e 0x118e431846f08c6 0x80e10584670405 0x1b14176890d0e05)) (q (w 0x119c38882730362 0x82c019820306f2 0x104c130846309a2 0xde64bd83c68407) (w 0x1f12101c2690405 0x9cc368437986f2 0x1d4c1bc873705da 0x11043dd87590e36)))) (q (q (q (w 0x80c134820b0066 0x1b5a101c1b308c6 0x82c216827305da 0x16143ae82690126) (w 0xbb623189190406 0x93403485d7062d 0x149c197885705be 0x9cc04984d1104a)) (q (w 0x80c41382ed0ebe 0x984231820b04d2 0x80c0d88ab88407 0x21940f3828708c6) (w 0xbb61e084988407 0x1a414381eb1195 0x9660d1825886f3 0xf0638f858f0e2d))) (q (q (w 0x104e36a858f0d99 0x25d4209810502a9 0x56c0b0822b041e 0x17043ed821d0432) (w 0x93c0198203042e 0x7042df87df0492 0x1d6a0aac20b0af6 0x922107c75f0b0e)) (q (w 0xb7c10744138052 0x8ac281846088c7 0xa34269837b0c9e 0x1114316849b092e) (w 0x128c21d83f50b7e 0x163c3aa437b8a56 0x2a4c12743f58e86 0x11163ef862d115e))))))) (q (q (q (q (q (q (w 0x7ec399858f0e75 0x93a0fdc0331502 0x7ec31a85a31316 0x11142df81c100c2) (w 0x11040e9820b0af6 0x6cc05482590782 0xfd40fc851f0406 0x2a412c83c106f6)) (q (w 0x7ee101820b03a6 0x4fc03080c302a9 0x74c081810b0282 0x2a412c83c103f2) (w 0x1dfc10c410b8406 0xa14030857b0456 0x2a412c83c103f2 0x1fe43ed81c10406))) (q (q (w 0x42c12785db0bb2 0x15ec1e081f903f6 0x96410181d30416 0xe4c23840a98152) (w 0x42e14281ad108e 0xa1a054c2870152 0x2a41a6810b8216 0x2a408582168153)) (q (w 0x151a054c2030066 0x9d4054410b8ad2 0xa1c0e984a28153 0x119c22282610b7e) (w 0x21bc29481f90876 0xcc2c08551144e 0x12ac1a2820b0366 0x2a442d82d30882)))) (q (q (q (w 0x212442d41558406 0x2a610180a902aa 0x228403484630b89 0x74c0d5838b0b92) (w 0x9cc1cc8287065e 0x172c075820b0af6 0x172a0aac2030152 0x80c05480eb07c6)) (q (w 0x2a44a185ca83f7 0x2dc1b242178406 0x10d449b89e113a2 0x55407581fb042e) (w 0x80c05485cb0116 0x1d8c155871e8117 0x1842e282ed09b2 0xd4c450846315a6))) (q (q (w 0x6bc02b88e7065e 0x11d40f28b0f047e 0x83c105857b0fce 0x22c2288ae1012e) (w 0x2a410185cb01d6 0x12042f981f48117 0x10c204bc08b0a9e 0xef43e287d90bc2)) (q (w 0xc204bc581012e 0x6940d78459068e 0x7941c082870736 0x1224104829b11be) (w 0x1e3c3c287dd059a 0xef42188937086a 0x22c2c0854f012e 0x2a656f8286812f))))) (q (q (q (q (w 0x1daa04bc0971399 0x7ac55c41558066 0x70e1b081c283eb 0xe9421a41fb83d6) (w 0x25e04b81548407 0x82e04584c701d5 0x29543f98871048d 0x82c04b854f097e)) (q (w 0xf2404b420f8116 0x160441e42178416 0xa1c0d2887d0952 0x149c034860f05b2) (w 0x7dc2d2842d0702 0x1e1c4bd832f06a2 0xfac0f384f109de 0x22c0fa8827042e))) (q (q (w 0x83c1058a0b0126 0x24e105808b0986 0x24c52a848b0b25 0x3f2049c0970416) (w 0xbc0028015025a 0x10d407f809505a2 0xf4452183d30862 0x5604b8093047e)) (q (w 0x69441589211325 0xa6c29f83830506 0x1e1c51084f109de 0x148451c81e70986) (w 0x79c50840938116 0xa64432851c812f 0x28e42a440938126 0xbf404989710b02)))) (q (q (q (w 0x288414181a51056 0x79c04584c309e2 0x130c0f38a21087e 0x19fc00440938116) (w 0xe841cd80ab0442 0x15c00440fd8116 0x38c1b180ab01ba 0x3f400a81810742)) (q (w 0x173c3ca8453053a 0x10fc16e843710d2 0x8ac11f85430a76 0x11ac1ef81630126) (w 0x130c04b8a2109e2 0x22c432845b03ce 0xcc42e54093802a 0x24c00a85210116))) (q (q (w 0x1ef422b83308127 0xe342d4829b05fe 0x12fc2a785750476 0x2164045885b04ea) (w 0xc5a04bc0150126 0x171c2ff81c1134e 0x74c2bd86570ca6 0x16ac1bc88e1065e)) (q (w 0xe3404b84830a2e 0x12fc2a7840f0aea 0x216404582750476 0x25e00a809310b6) (w 0x13f40fc824104a1 0x8ec281803310ba 0x216c045885904ea 0x25e04b80150126)))))) (q (q (w 0x216404b84390449 0x54049885b0116 0x216c0f3840e812f 0x22c00a809310b2) (w 0x216442d808b0582 0x25c21f80150126 0x22e2bd8805002b 0x2bf2049c5810215)) (q (w 0x105416b81930196 0x70c46b89a90652 0x3ac0f181550792 0x15ec00a800110b2) (w 0x76c00040978116 0x65c57b002a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(8,15100739608),(10,1056815),(11,1107969081284305030),(17,8634112168222034092202),(18,38219544414985683354194524661586444423),(19,1121520016837714127),(20,247607957310063223078670909446),(24,6493938540813246103686),(25,183),(27,1139548161054310577),(28,137454725906634),(29,11693395893230424735572845840942262963305479192610),(39,4464621029225822404656),(41,27717009470),(43,96767224979595),(47,516155),(51,1112492474604372138),(56,139103322104012),(58,1040445877024596103),(66,1040445325188653191),(69,2072705),(71,15503917191),(72,14026924169),(73,9335183041708271575224),(75,2031745),(77,135249997275219),(79,2028471242300489109506482273075206),(80,8117522241875204046988),(82,9150287690828867944476),(84,1126029113016418474),(86,76171182108771459246047288),(88,1507473),(89,123708951314577),(90,15089999666575975972898),(91,9187559536327816552655),(92,38690238458656204777807927),(94,9335178537559492624589),(95,6936682921528885657739),(96,14497046681),(101,1450113),(104,10268893322),(105,130872714015360478022664247),(106,1396217599444344887),(108,61479310120979048118855463603131711554),(109,86321730297995),(111,10537222278),(112,16980467943),(118,1108009217888010385),(120,856684733725530249477381898246),(127,995414277253963912),(128,15772115098),(131,1974429),(142,72846525437937515333279914),(143,114860719424489438734409757),(145,1139547057784578225),(146,1062978719843836079),(149,66800826086393288456257672),(152,8117522258917835604108),(153,16980590685),(155,127007485812883),(169,21269676336945844846341055246007189518),(170,2031768),(171,1819509228529057826),(175,113808983597131),(180,411078048925834402793591721246190301675554),(181,34156102444237646553415709),(182,50182900531478451346508692682512392230),(184,116008879775878),(186,9150666050929376960608),(187,16980074671),(189,14228807831),(190,1008892088639692824),(193,16644440216),(194,135805458006091),(198,1139544860908814513),(199,1711436585998180381),(200,579425459884903672785565892646),(202,1058472368484516015),(205,12765628834749975322653),(208,13892796551),(211,1139547061744001206),(218,15772475579),(219,136351657099416),(220,34088149114895),(221,8855446057364291846193),(223,1396207697665654839),(227,103365838463119),(231,4722848412015541141566),(235,135254023806999),(238,129204361502862),(239,827011653689239581708784320526),(244,9335174030108822577297),(247,136352059801752),(248,1612416773058781282),(251,132506252378321),(253,16175079569),(255,139104865755293),(256,136904298872982),(257,15101198425),(259,114363102224523),(260,9187559534127987933328),(262,112443752373287389384835154),(264,4612194957624229470234),(271,8486322008206566809616),(272,1695879),(273,15101296793),(275,139104597278907),(276,16980541675),(278,12322906970383876218897),(279,15089981642828732096546),(282,1040448076048302222),(283,788223403681267857),(284,76473708761179823164465352),(286,13892731018),(288,2072763),(290,16711803081),(291,139104395993304),(292,1414163272303001642),(293,1126029114626752651),(294,1414163272302936090),(295,1414162721943142426),(297,123709555277981),(298,9187491975183559958668),(301,137451571470490),(303,114861530230040104836759632),(311,139104865444022),(316,139104932864208),(317,1504261104783188038),(318,4722780854721253335069),(329,14794739153262386675778),(335,1121523866068074662),(336,21269818405432119328031707900124872718),(337,30226244894692669781499910),(338,139104395993295),(339,9335169523212338495688),(340,127007821758663),(348,337600986493097177922155729292961396539409),(349,4722722307926835838990),(352,1139543212648317117),(353,9298280541963484373192),(356,75264709168099698637684942),(358,1135044011805515977),(359,16644538520),(361,136355549880545),(362,227057741520943),(365,127008694173897),(368,247613398214211335395356065798),(371,262473514573395310948597170186),(377,1253391),(378,1630361895557636173),(379,871556941077111500176368533536),(380,4612208495364301094974),(381,15200626076826045120544),(385,139104932864207),(389,1139548159779479761),(394,100953939941889616323723278),(395,1504246261309063182),(396,1504246261309030414),(397,1504245711217672206),(398,1085491220087242909),(399,4722830383870988599310),(403,487334531986583714675317283691045404925994),(408,16980558059),(413,547222695745580433061920735368),(420,70729872118832601561677962),(423,916151800548483178192161341490),(430,123709555286161),(431,1414199006430904349),(435,2213875032013177929754),(437,102266796621887),(438,1135044011470143713),(439,136901814566936),(447,916151798998420677817390448690),(450,74357461319991825968578734),(452,1558298802887548957),(453,1013427026764472460),(456,1085470876503556112),(458,16980517089),(460,136904298856605),(476,135254225658003),(483,136905372737756),(485,136903761952921),(486,1058449279075926186),(487,123709622419609),(489,16711549081),(490,1433742),(491,4722848401019082522671),(492,132505379938511),(493,1117025214175879373),(498,12766277421270802595866),(499,190221686226970),(500,190221015138330),(503,4722803374368858832922),(508,123315045737123898500644930),(509,12987052816778052313120),(519,1139543212648005808),(520,138553499295900),(521,52174227238944534428444759335098204166),(523,12987070839973862440977),(524,12987052816778924777545),(525,135801901277238),(527,16980074653),(528,1135030815048302737),(529,113809789436038),(530,12987084341976316444752),(531,12987084341976316444704),(532,12987084341976316379168),(533,12987084341976047943712),(535,76171514199759366091555016),(542,194620672491619),(545,12987016787981905813536),(559,9298240005718076661856),(569,135254024249479),(570,1540241),(573,16510705851),(579,127007485771918),(582,9150693078025170075814),(584,8671005645374336925871),(585,7708172342585058639872488351555610),(590,36574286124867380446691360),(592,123160135016604),(598,135805458268330),(601,9335169529810146459836),(602,16980074641),(603,63),(604,33853944816845430664527938),(605,4103505916690493054526937070523963172245274690),(611,16980574443),(613,12987016787981905428497),(614,1117024664487215311),(618,129208052736146),(621,6272532552837344190503),(623,16509952135),(624,9187591037882687938730),(626,9150404798711757217846),(629,579423645832091459789945028634),(630,1058448728716075162),(636,114852675792873177769017395),(637,1666400589724794962),(639,16175079644),(645,13892796561),(646,1108007018462544022),(647,96218408689806),(649,1139547611365736648),(650,6125867125761287662362824324538382),(652,136355952631958),(662,114852675792881974466011165),(663,15200662114420969373776),(666,75264524452934591073083562),(667,1116978477548396571),(668,1504261104783187982),(670,13892722715),(678,1121523865061097589),(685,7627097172625338603273428251639856),(690,1121531562716397721),(691,139103322177688),(693,14020088512500718198876),(694,1139544861982654621),(695,2535600816102142132265419658395682),(696,4722848401019082498074),(697,129205167112331),(700,139103322218713),(702,12550643865),(703,28455206974),(712,14351864145614343323654),(713,1974504),(714,14942159969718018203654),(715,1747451634491129890),(716,37783396411920545948631069),(718,14832787611),(719,75264709168105197135397064),(720,1116992771535577142),(721,3547451),(722,123709890822301),(723,4722645732437975711782),(726,1108011967003140302),(727,138003206168711),(728,28992077886),(729,576524529481269298),(730,1914089222441812010),(731,576524530555174974),(732,129206576603275),(734,12550643847),(737,8855473083357954695207),(739,3547439),(740,123709286916303),(741,138554573062273),(742,12483674158),(744,3547447),(746,563016477834666013),(750,576511335341735962),(751,1163399),(752,9076834033689926680776),(753,1013422628717961364),(754,84672664182919),(755,8486322025257252274310),(758,563003285641347104),(762,12550643854),(763,127008694313117),(764,32340979549718945017839630),(765,4722803382616404246560),(766,1228827),(768,3514703),(769,1139548160517701789),(770,4722803382616941117472),(771,3416411),(772,563016479780880440),(773,1058469621383405766),(774,3514715),(777,9113750042583590322314),(778,3514721),(779,15101190289),(783,10335953035),(784,3449191),(785,1286289),(786,83572682793094),(788,7674741834561635860620),(789,623997044508981743849622405320),(790,3416427),(791,127008761307302),(792,3481963),(793,8892267496166158172305),(798,4722645736836559159318),(799,1558304301116940314),(801,8855473062466562695215),(802,1187975),(803,3481969),(804,12685009038),(805,1035941725963935878),(806,9799057546),(808,10335928343),(810,819734856371650614),(813,4722911482202137542712),(814,13624287371),(816,28186771518),(817,8523413689381267292294),(818,127007486197902),(819,27918336062),(820,28723642430),(821,576493191587774490),(824,563016480049315900),(825,4722929496601989447742),(828,27717009467),(829,4612231004563995844637),(830,4722803380417380991008),(832,4612194984016132833342),(834,4722848424659320815654),(835,936862532349649030),(838,4464621029226359275576),(865,8264925057129149480993),(877,4464634545523806371902),(883,139104865198232),(885,639039),(887,576493741612089370),(888,2150183032896596138257680794451978),(889,37783101309046415067316241),(890,1261703),(891,11745304721),(892,4722830383871055749134),(893,136904970133691),(894,7140022271288023457899419850735648),(947,8855274878243026100282),(948,76473745677191467822153941),(949,16644489368),(950,576493741612130330),(951,14832836817),(953,76171477301707687070253112),(956,9150621011629736509529),(957,9150666047626010296409),(958,7140032177226189380179675566579744),(960,4722911475605067776056),(962,237),(964,4868288383326301830103629057163326),(965,15100780689),(966,4169401058206027333664),(969,8855473062466563088465),(970,3481959),(971,792727002435534894),(972,139100771762346),(973,13355924648406880313355),(974,1053968769124950074),(975,119311240405195),(976,1008892084880891931),(977,1080987069696835665),(978,2039961),(979,123314123386405014953541657),(980,1585335794821431328),(982,1080949679992873053),(983,10268819591),(984,111225640025575111036100625),(985,827018303740869996306848407566),(988,38689205292378635322466321),(991,1121520012542247048),(992,123708548259985),(993,7969939309027394789510),(995,2048231),(996,1261721),(997,1253518),(998,13892968602),(999,123705326993544),(1000,1532051),(1002,11745247370),(1003,132506923262127),(1005,3449143),(1006,9187559536327816519887),(1007,3416379),(1008,203426093613138),(1010,10537361542),(1011,184),(1013,139103322177743),(1014,127007553347786),(1015,623997044508981743849286828232),(1016,139103322103961),(1017,139103322218696),(1018,1941692),(1019,16980590812),(1020,3481903),(1021,8264798949191549976654),(1022,113809252540550),(1023,114363102060679),(1024,1695919),(1025,13208332681418425950255),(1026,16979050542),(1029,4169401060405654708286),(1030,255045873673483133110011969546),(1031,8302007695911230292104),(1033,1540271),(1034,2072751),(1035,8855274904080005603375),(1036,3416445),(1037,13892821131),(1038,13893066891),(1039,9150287705671201398812),(1040,851282044666724406),(1041,113811266068650),(1044,6899902018972895789110),(1046,8486511180284925698087),(1047,4722848400468722704410),(1048,9799082127),(1049,16980558011),(1050,11745312907),(1051,10336018579),(1052,12550611091),(1055,12550627462),(1057,74659139300512378932871302),(1058,113811198787734),(1061,114361894051976),(1062,1540153),(1064,2892111),(1066,12214329398),(1071,123153624596526),(1074,2072817),(1075,74357461319984127709397126),(1076,1396148323836420134),(1077,16510492873),(1078,1053968768856514614),(1081,139103322112205),(1082,1053968771675086944),(1083,1117025214578606256),(1084,16175079631),(1085,138553498763357),(1087,1112523810551546008),(1088,2072721),(1089,123709823811729),(1090,139103322177681),(1091,1540237),(1092,3449203),(1093,10469498908),(1094,13892763783),(1097,102265051635847),(1098,1139543212648317098),(1099,9224435015574619824334),(1100,1286291),(1101,4722875446807511941168),(1102,10134569094),(1103,1237130),(1105,137451504287898),(1106,499769),(1107,139103322087611),(1108,57491565236875469790014392609678761990),(1109,13872528070708245995576),(1110,1008908581582118970),(1111,3416435),(1113,91277847263391892178780174),(1114,1112512261652389984),(1115,1666400589724663858),(1116,10336018570),(1117,138548934877277),(1118,11745411214),(1119,1396148323836420118),(1120,1126029114626760843),(1121,1112518315744649355),(1122,72846488503903778604712080),(1124,1058470169796755610),(1126,2072760),(1127,6899902032168579448978),(1129,1666385743700254775),(1130,9224493568967516709034),(1131,132506251927705),(1132,16645005529),(1133,123709555335325),(1134,13892788359),(1138,10335895686),(1140,127007553347719),(1144,14020088508102268911676),(1145,4722848421910810181674),(1146,11208343687),(1147,9076834027641941180550),(1149,139103321661585),(1150,132505111470256),(1151,139100838912182),(1152,16711950544),(1155,134704738697416),(1156,15101272268),(1157,13892968595),(1159,136904298930380),(1160,1558298802350678045),(1161,15101198540),(1163,8633913996085943459883),(1165,135254426960019),(1167,1108004265992044691),(1169,1085493966248730794),(1170,9076852054136756551854),(1171,38690090862199910749888537),(1172,7674746338161263214731),(1174,6125881982250684735367682497757198),(1175,135253219000466),(1176,1433735),(1177,6715263404610951700495),(1178,2015367),(1179,15101264077),(1182,15101296841),(1183,4612122911575868964893),(1184,1134986279055695888),(1186,135254024724630),(1187,1008891537675518010),(1188,123709823754385),(1190,851249057170686014),(1191,4722645736286467702806),(1192,57),(1193,563003285238792254),(1194,2023651),(1195,1121531562246684822),(1196,135254426411079),(1197,13893197963),(1198,13356005721448725102666),(1199,16175136976),(1201,9150269686871960772624),(1202,127007687565462),(1203,1558314197057093658),(1204,114363102093451),(1205,13892763793),(1206,10537255051),(1207,1126003273486483626),(1209,10537345171),(1210,16980050077),(1211,127008090218646),(1214,12215238719),(1215,5111761502069724527670798754234415),(1216,11585037196439035723823),(1217,626472924587552504399689031887),(1219,702645114417979425),(1221,1163291),(1224,12322933991431280402446),(1225,9076834030940744958152),(1226,75263934260707022521090102),(1227,1117025214511497392),(1230,132506722107537),(1231,13208413754460270772294),(1238,1441963),(1240,6936818044912077586578),(1244,16779256039),(1245,11812593830),(1247,127008090243279),(1249,1228939),(1252,1531967),(1254,2048249),(1255,1540267),(1258,132506990542993),(1259,1441949),(1262,1532079),(1263,138553297805468),(1264,138553566240924),(1266,1139543212648169617),(1269,203424885522482),(1271,16174743697),(1272,11745337483),(1275,139103993299101),(1276,135254427451545),(1277,139104932946151),(1279,123709286916241),(1280,127008089751687),(1281,2535581007851665260734022372622370),(1285,1974459),(1286,9224214310052061986962),(1289,1121531561641943097),(1290,1053956125547159690),(1292,7969898747490334834833),(1293,139103053611165),(1294,132506655137993),(1295,1261583),(1298,132506252443860),(1301,4722848412015541075982),(1302,96768768688143),(1303,1507485),(1307,936862535235256395),(1308,16711885004),(1312,13355929156955920621615),(1315,1612416766616059942),(1320,1139543212648317134),(1321,1507503),(1322,132506252288153),(1323,8855364996965891448886),(1324,8486321995566612815926),(1326,123709823852751),(1327,10268844167),(1329,1612347497450889254),(1332,7600761199081552486428),(1336,11745280145),(1337,837755300987248698),(1339,138554975797434),(1343,9150639029324163661929),(1347,123709890961565),(1348,16913440979),(1354,1126029114626941098),(1355,927837190817448070),(1358,1008919573410086987),(1360,9150620988537844391975),(1361,1666385741552508947),(1363,1130540410768654489),(1364,8634112112688173015079),(1366,109412398870107956040917039),(1367,12617900177),(1370,16778748061),(1371,10537279627),(1373,123709555335313),(1375,123709554925713),(1377,1433757),(1378,123709555376273),(1381,123709823328401),(1383,123709018439833),(1385,102265051529354),(1387,132506252443793),(1389,136351656902717),(1393,136904298954897),(1394,1121528813467705501),(1395,262473514573408822846990909467),(1396,1108013067185471559),(1398,76473782548146221928120477),(1399,8855256889684113629238),(1401,9297843639464321851425),(1403,927827290380263451),(1404,4237315833064222388369022851401518292576829506),(1406,995412625906122888),(1409,1135035756072149085),(1410,13208350699117684908079),(1411,128651182866538),(1415,1532049),(1417,9150422813660022513722),(1418,86321461862534),(1419,9298275989428407902297),(1422,8855139800492855271457),(1423,113261576724561),(1425,1035913683047768091),(1431,837755303000948879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521582 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e2bd80150f2d 0x38c040807d1139 0x3ae2bd80150002 0x3ac09f80af12ad) (w 0x38c040807d0012 0x401985cb09c2 0x25c045857b002a 0x14d4143408b8196)) (q (w 0x22c06580970066 0x562bd80150002 0x5600a89cf034a 0xcc38181e51265) (w 0x54515875c8117 0x177433784f8812f 0x32e00a80530dde 0x226a071c0150cd1))) (q (q (w 0x29fc3ad40eb802a 0x42e034869081fb 0x1c5403484750d21 0xcc13a88ff04ea) (w 0x11a44bf8736825b 0x86c00f802102c6 0x45c06187db0012 0x5040a18661022a)) (q (w 0xcc220896f0b02 0xa14115827f00c2 0x68c23a8a0b002a 0x6f44a7401f8116) (w 0x5413f866b03f2 0xcc1e6801e8303 0x9a40d18243025a 0xa44c5882e803f)))) (q (q (q (w 0x4b60c585a702b6 0x1a4c34e801f0d22 0x1a4035806d0d32 0x9fc0f2806103a6) (w 0x1c52035c0150116 0x1c9413f8061025a 0x18c03287390e6a 0x1ac00f80150d2a)) (q (w 0x7e04581e503a6 0x50c08180c30301 0x1a44031c0610282 0xcc03483cd00cb) (w 0x79404581a90346 0x18c38a406b803e 0x68c01983cd00c7 0x1ac00f808b0352))) (q (q (w 0x1ae523854a803f 0x19601980650d1d 0x19403480630e05 0x153c49240638066) (w 0x5421540658b02 0x4b600a84268117 0x14ca0c9c0150a61 0x5426e41bd802a)) (q (w 0x7d600a85628387 0x10a2105c0150abd 0x54212420f802a 0x86600a8560842f) (w 0x22aa112c01509c5 0x54302423b802a 0x96600a863c84a3 0x196a029c01500a5))))) (q (q (q (q (w 0x542d84283802a 0xb5e00a86608557 0x15fa16ec0150ccd 0x5408f42ed802a) (w 0xbf600a8678823f 0x9f2194c0150cf9 0x54515427d802a 0xd1e00a8684868b)) (q (w 0x17ea1a6c0150b6d 0x543394353802a 0xaee00a82ba86c7 0xf5a1bcc0150925) (w 0x542d3437b802a 0xe4e00a86f88707 0xfba1e0c01515f1 0x5437e43c9802a))) (q (q (w 0xf7e00a876c87af 0x1e021f1c0150ef9 0x5429643ef802a 0x105600a878887eb) (w 0xc7a16ac01505a9 0x542ee431f802a 0x109e00a8514884b 0x23ca214c0150cd5)) (q (w 0x540c8442b802a 0x10b600a85b28323 0x20ba193c015064d 0x544934437802a) (w 0x111600a85708873 0xa82228c01509d5 0x540a942a1802a 0x114e00a87b882a7)))) (q (q (q (w 0x73a01dc0150075 0x5405c41cf802a 0x5600a82f68173 0x1c5a17bc087090d) (w 0x206430387df023e 0x115e3a584b705ba 0xd4a22dc1870851 0xde4126446187e2)) (q (w 0x93608483f704ca 0x179a1bcc26507bd 0x1f6001807d033e 0x208a0cfc10308b5) (w 0x21c332800900a2 0x119e0fc825888c7 0x11be176843b0b69 0x1c6a238c5c70555))) (q (q (w 0x10b223ec71d068e 0x168c0f989810426 0x11b453142138556 0x120e2fe843688ff) (w 0x1bfa243c1d31375 0x122e38e871b160a 0x15b2249c3eb04a1 0x24a24bc6c5099e)) (q (w 0x1c52049c2850912 0x122638f87170f1a 0x10dc02682370001 0x50406b81030232) (w 0x8de02f85510286 0x242e680d70905 0x7e411b806f00ee 0x52436386c50da6)))))) (q (q (q (q (q (w 0x15444c3864502fa 0x8de019841d0a9e 0x29c43658a69039d 0x7e421b8001010e) (w 0x40c2a8888b0d8e 0x10dc40241cf827e 0x1544348805f03f2 0x12660fc84368907)) (q (w 0x126438a82df0575 0x29c403c85cd06d6 0x1840e7814b0906 0xcc09f85510206) (w 0x1a3c31f8654839f 0xfcc071814b0c1a 0xa740e788550d8a 0x11c08c80af0746))) (q (q (w 0x1f2c067813f0206 0x8dc01985510b02 0x7cc23c8168839f 0x171c3238225009e) (w 0xbb41a18917086e 0x1c3434785cd0556 0x1c3c0f381e51586 0x1b74383854f06de)) (q (w 0x9dc2a886ff00be 0x794347416983a6 0x9dc1438169029a 0x16741ce4169839e) (w 0x2241ae84a0839f 0x7402387e5056a 0xe7c20d85250286 0x19143474237873a)))) (q (q (q (w 0x215425084530fca 0x52412842b58e0a 0xf0c15a86aa8907 0x1c2a15ac3a50776) (w 0x1c3431f868f13ca 0x944405860d0296 0x40c382841101c6 0x1dbc1d283eb0e06)) (q (w 0x2294338449f8d8a 0x1c3c250c7110c12 0x21541de84050947 0x3c2255c3a507d6) (w 0x38c30686150832 0x18a4229868e81e3 0x148435583a309be 0x2c078870f078a))) (q (q (w 0x12ac382849f0fca 0x1b74383829b061a 0xfac381810310aa 0x8dc1c3876f074a) (w 0x1c0c11b82b50b3a 0x3cc144400b8b3a 0x1c34355868f03d6 0x94440581490296)) (q (w 0x1c12078c3a510aa 0x1c0c00580f10af2 0x1b6a078c3eb0d8a 0x1c34212899f09ee) (w 0xa74163829b0472 0x1c3c1c383a507d6 0x8de38482d70c42 0xfac1f382d90649))))) (q (q (q (q (w 0x8da15ac76f0206 0x40c07882b5055a 0x1b1437f867b0e22 0x38c30683eb0e1e) (w 0x1f2435540f190aa 0x15e438282510292 0x1c3c078867b0e22 0x1b1442a83a507d6)) (q (w 0x120c38240f18dfe 0x8de1e283bd0d56 0x21541d283eb01e2 0xfac11b40f18d8a) (w 0x124a11bc6c5074a 0xad62bc8705074a 0xad40a584b50d1d 0x1c3c25085790e0a))) (q (q (w 0x1b141d283eb046e 0x984257820a846f 0xe941f98250856b 0xc9642a86c5058f) (w 0x1c140a48855058d 0xf1435583bd058f 0x20fc3e443878d8a 0x1aac34784198c8a)) (q (w 0x1b1419281490296 0x15cc1a2870a864b 0x18419780091052 0x20fc0a084330fa2) (w 0xc943828525126a 0x1c32192c855046e 0x1c442d086db144a 0xe9448483b5114e)))) (q (q (q (w 0xe1c3878855046e 0xe421a2c3250e12 0x19c40a5870d04c2 0x16841fe85990db6) (w 0x1c3c42a86c5074a 0x1c4446c82268723 0x1c241a287050722 0x215411b8387064a)) (q (w 0xa541de82a6846f 0x8dc07842a78532 0xffc119856e81e3 0x19ec304820b0326) (w 0x1c0436e82650b42 0x1c3c42a86c5074a 0x1bfc17e866f0cbe 0x14bc15c8a588327))) (q (q (w 0xa9c185870b0b02 0x172438181930e22 0x2894219870d065e 0xed41dd8855074a) (w 0xbf438783bf0022 0x1a3c11b86ff077a 0x3c648480f11292 0x19ea0c9c6c5058e)) (q (w 0x2204347420b87fa 0xfcc096814b0467 0xbf4308820b0e22 0x64c35583c50e1e) (w 0x8dc37f80f10e0a 0x3c642a86c5074a 0x64e14d83090141 0x137c2c089550949))))))) (q (q (q (q (q (q (w 0x40ec85f90e16 0x1e7c0a180610102 0x1a3c49e829b060e 0xed4512870d1106) (w 0x44c37f81030866 0x3c442a87e501ba 0x8dc1308130846f 0xed414d8309077e)) (q (w 0x64c0788433127a 0x3c449e8433076a 0xe642514131877e 0x4c41f5876f0812) (w 0x4c60788855074a 0xa0c28187f50aed 0xe9413b82850456 0xb140e787c88327))) (q (q (w 0x1f2a11bc0cf0ede 0x8dc14d8afd0122 0x1c1211bc305019e 0x286c3f986c50292) (w 0x1b1413b8474854f 0xae60a681490d1e 0x51c34780f106b9 0xae438284090d8a)) (q (w 0x244a153c6ab054e 0x8dc0a58705080a 0x8de15388810d1e 0x33c1e18a010fc9) (w 0xd0c02787c90e12 0x1c3c43281d30e1a 0x25d413b823f050e 0x1c1450d82a710aa)))) (q (q (q (w 0xae611b86c50812 0x36c50c80bb0011 0xb1e55b80d081b7 0x286206dca1b01b6) (w 0x36c2f280cd0252 0x1cc09540db9436 0x154068412b8bca 0x22e202ac13d0132)) (q (w 0x4ac3f2805500de 0x286c01680db0ede 0x8dc36282b90d1e 0x297c3f2402d854e) (w 0x150407a86e680ab 0x9dc218818d0bc6 0xdbc28d84968133 0xa6414a82770236))) (q (q (w 0x53404c870481b7 0x2204347802d01b6 0x26613b828712ea 0x24f421889070319) (w 0x40c0b440db84ee 0x1fdc0d5870b026a 0x26406d870513ee 0x2660168277050e)) (q (w 0x52c38280f10861 0x220434780990d8a 0x4c449b402d805a 0x1c3c10588208133) (w 0x21541e98289050e 0x524355802d0e22 0x1a3c0f280db8e0a 0x1b1404c87050296))))) (q (q (q (q (w 0x46e30882168133 0x2b2c0f280db0d89 0x19bc2b781f481b7 0xa0c02983ef0a22) (w 0xa1c115826107ee 0x215438086dd0512 0x1c341ba802d0e22 0x220c38783a515ae)) (q (w 0x5243828ae30862 0x79436280db0d56 0x1c141e7843081b7 0x1a3c0a3814b0d56) (w 0x36e04c86c501b6 0x4ae06d802d0821 0x2561e980950f7d 0x1c3c0f2894d050d))) (q (q (w 0x2b3c14d838f012a 0x1c443e083eb10aa 0x3dc04e4095805a 0x24dc0f2809d8512) (w 0x36c04a8305061a 0x35c07640958256 0x2b4c03980090a42 0x4ac487826900ae)) (q (w 0x2561438099012a 0xb438888550ce1 0xa1c13080db07d6 0x2560f280950e1e) (w 0xb4401780910f5d 0xf4411f843501fe 0x51c3e586aa805f 0x26636280950d1e)))) (q (q (q (w 0x3b609581310869 0x244067880f0f91 0x1aac04c80ed0ede 0x36c04a868f028e) (w 0x3e2048c12b0d8a 0x1540a0409581a2 0x2ec41840558122 0x25206dc0550133)) (q (w 0x15404c805500de 0xcec09c40958122 0x3cc04881e504e6 0x254048805b01ea) (w 0x256163809080b7 0x16c04a80db01f5 0x1f9441b405b8122 0x16c01580911062))) (q (q (w 0x221c09c402b80aa 0x108a02ac09104e6 0x25646e805b8fca 0x4ba04cc09112e6) (w 0x4444b6804304e6 0x2c09f40db8122 0x15404c80db01a2 0x13c50087088017)) (q (w 0x1c3c218870d0f46 0x8fc07a81d303ce 0xac42a8285050e 0x4a409380bb0012) (w 0x244068813f0016 0x4fc0778a2e8057 0x2c048802b0222 0x24400580bb012a)))))) (q (q (q (q (q (w 0xae2c088d48017 0xac21a82cd04a5 0x24409881ad0346 0x1bcc4ca402b805a) (w 0x1c4442a802b0e16 0x6ac0d4838b03a6 0x24455f868f005a 0x2b94386402b8262)) (q (w 0x4c404884310056 0xfac4a681ee8057 0x215401584310e1e 0x4c4005802d0e22) (w 0xac4eb80908057 0x534311868e8057 0x2c355802b0e0a 0x2974218400b8122))) (q (q (w 0x101c1a589128057 0x1f92015c02b0b4a 0x13e0a1814101ba 0x160401c405580c2) (w 0xb642fb886b087e 0x38c3008315062e 0xd2c381832f10aa 0x15421a84310b4a)) (q (w 0x9c46d40918262 0x15641a940958732 0x1c5c45683528133 0x34619782168177) (w 0xe8206dc0610725 0xaa443340ed853a 0x5ca077c5250006 0x14840f740f38066)))) (q (q (q (w 0x2207ac2770066 0xdcc32680f508e6 0x2fa07ac40b1132 0x9dc44c80f50222) (w 0x1014484888481eb 0x1a34073825881ef 0x1a4407cc05f03f2 0x1a6c4b186a1034e)) (q (w 0xb6c104869f10d6 0x1fcc03883951226 0x1014019802d028e 0x8c407c86c681f7) (w 0x21ac36886d7034e 0x244c16d82090daa 0xcc0168071072a 0x3ec3f980f5080a))) (q (q (w 0x54a038c01101ee 0xcc01686c30302 0x3de02f87270e82 0x1a5c35981470d99) (w 0x3d40388881130e 0x11cc290826e80e3 0x1f2c0198717128e 0x1d1207ac0cf027e)) (q (w 0x8fc42f84c70932 0x167407a88cd0aae 0x1c4067813f0206 0x1a4207ac033005a) (w 0x1a7207cc6c70296 0x7e421b86d30296 0x17343e4810301f2 0x8fc40a84c704de))))) (q (q (q (q (w 0xcc01680f5119a 0x1fc4031402d80e2 0xaac03285c7084e 0x4091803703a6) (w 0x131c169828712fa 0xcc4328275102a 0x1004038802f0a36 0xea41e0402d805a)) (q (w 0x19bc107812d0886 0x2c2f640378c22 0x18e0988705074a 0x2bba032c99d0d1d) (w 0xe140e4807b09e2 0x18bc29282350602 0xa5419787030fda 0x13244ea40f58532))) (q (q (w 0xcd419b870d0d1e 0x11041f8871101ea 0x1c141288329065e 0x3d600583a50262) (w 0x9441f5819301e1 0x17b43888a390e1e 0xe94098870510aa 0x153c07a40fb8016)) (q (w 0x1c3438180bd0472 0x22043478343066e 0x1c1400583a50652 0x3c420682950262) (w 0xf7406c40bd81f6 0x10ac1a083ed1112 0x21b4194825105ae 0x1c2c00587010e0e)))) (q (q (q (w 0x22c428831481b3 0xe14381833700d2 0x2c220891701b2 0x180a045c36b0dd2) (w 0x22c206854f098a 0x14ac38882f10532 0x7a4386408b8a42 0xa540988705066a)) (q (w 0x10aa06cc0fb01e2 0x1c2c48b80f510da 0x1ba407d82d905d2 0x245c23740f586d6) (w 0x1c2425784c50e16 0x1c0c07a87ed061e 0x1a3c02e832f01b2 0xdac05e83a50116))) (q (q (w 0x1ba438880f1081a 0xca4098870501f6 0x1c1400583a506d6 0xd0c119405d8262) (w 0x2bb438688550652 0x1c4402e855104e2 0x1c14078800b074a 0x3ec14c82950262)) (q (w 0x24c402ec4b700c6 0x18c4f880de80c7 0x1b3202ec05d01e2 0x222416b406388ae) (w 0x19e01980668117 0x2f6478881905b9 0xe4a06cc3bf13f1 0xfcc26540f583a6)))))))) (q (q (q (q (q (q (q (w 0x1c14386868f0d8a 0xa644ad82ee81f7 0xbac44f40ff82f6 0x1ff419640ff81fe) (w 0x2ac07f839701ba 0x3fe0b183468157 0x11040778471084d 0x79c47e40ef8002)) (q (w 0x7540b084128247 0x11140e088b3020a 0x34c000818b00d2 0x1a5c15585c70b46) (w 0x48c1ec83590e66 0x1d0439382890456 0x1c14132805f0e8a 0xdea069c2990066))) (q (q (w 0x78c000810583f2 0x99402f874501a6 0x34e01987050d9a 0x704030898b0931) (w 0x40c582ab0b8e 0x17c3a281d303c6 0x48e38b80330e0a 0x49e13081030889)) (q (w 0x414382610209 0xcc382805f0e8a 0x1dc06988c4820b 0x217c32481b1010e) (w 0x41c08281b3050e 0x77a069c1230e2e 0x18403b8105953a 0x17c3a280e30c02)))) (q (q (q (w 0x22fa091c7330e2e 0x6fc45e41298186 0x1c5c02f82d70fb6 0x2852095c0330e0a) (w 0x21ec228888d0042 0x5dc0898117128e 0x8608182431392 0x4ac3a380870245)) (q (w 0x1d1a010c02101a6 0x843e680d30246 0x1d1c30081048247 0x48c4e48a0b01c6) (w 0x1ccc3a2806100ee 0x119a082c0210f9a 0x4140a0412380be 0x8ac52940218042))) (q (q (w 0xa4427d40218042 0x41616b8889051e 0xa342e6818b0855 0x4ae389805f0522) (w 0x4be4df80ab12ed 0x21417b80d708c5 0x28b418d408583c6 0x38c2158601030e)) (q (w 0x78c04287250263 0x282c389805f0256 0x216148828d0516 0xa44146828b0261) (w 0xa3c14888d28257 0x4d602f81318116 0x1cac09a81b50e25 0x78c2794085810a))))) (q (q (q (q (w 0x1c4c0ce8125023a 0x21421f82150262 0x4e60988712823b 0x10fc09284e90921) (w 0x21410a811d0272 0x11543ca82ec823b 0xa2c08e86ed02c6 0x47604287290522)) (q (w 0x9fc38987d70dd9 0x4aa08ec11d00be 0x78c505871300be 0x13ba092c11d0e56) (w 0x125423584af03c6 0xbb43108631089e 0xa2c09286eb05ae 0x4743958291051a))) (q (q (w 0x3fa092c0850e52 0x1cac09286ed04fe 0xa2c0428729023a 0xa441458802810b) (w 0x1ca437d872a81ff 0x188431880ff12ba 0x41416b82ed0e5e 0x1cb413f8291051a)) (q (w 0x1bb41208731010a 0x1bb413f813081ff 0x1c4a07fc0ff0e26 0x27243894105826a) (w 0x476071805f80be 0xa34276810307d1 0x1e643984125851e 0xbb40c3863112ba)))) (q (q (q (w 0xa34092872b0856 0x21439682150522 0x3fc08e860d00be 0x7b40458500810b) (w 0x17c1478291010a 0x182c484405f820a 0x17c0198700810b 0x61c0c283e680bf)) (q (w 0x38c22884290c1a 0x2422045c7a10e0a 0xcbc51b40ff9292 0x47625b80e2820b) (w 0x14a092c4b70555 0x12dc194412b896e 0x4d625b82588263 0xb7209cc4b7127d))) (q (q (w 0x23ec044413d896e 0x5a600380050fe2 0xfac3d682230e8d 0xe720bbc837021e) (w 0xefc3e787c30596 0x1405780a30192 0x994065417b906e 0x40c0bd87f10ec6)) (q (w 0x1b54002883f0e3e 0x12dc0bb8837021e 0x52c4b5869e82f7 0x1bc20a5c7470daa) (w 0x944020818b0682 0xc7c21283530792 0x184043800104fa 0x1d3c4b587cb0d3e)))))) (q (q (q (q (q (w 0x10625b87550622 0x1020c0c4b704a1 0x1441f871f0206 0x52c3a381770daa) (w 0x4dc064810f02f6 0x106019870d106e 0xb643ad854f0151 0x61c488863f0ec6)) (q (w 0x10a4306826104ca 0x40c25b80e307be 0x1b54002883f0e3e 0xcc3868837021e) (w 0x1cec0bd874702ee 0x2c7409640418082 0xda44f540a98f5a 0x9e2087c9650cc6))) (q (q (w 0xd7c3a387631306 0x226429086d50152 0x87407482310ec2 0x408785c310d2) (w 0x7e402086bb000a 0x168c2e880530c22 0x1c3416e88af0556 0x116c2f340e9896e)) (q (w 0x211404382f70206 0xcc002870d01d2 0x26c1c440e981ae 0x26e36a87470152) (w 0xcbc21984050ee5 0xa743b083190462 0xe8c4ab83a51212 0x43e25b873b073e)))) (q (q (q (w 0x43c2908adb07bd 0x4fc56980af00c2 0x1c06b80e30c02 0x3a412180410d76) (w 0x1c3444c86d50212 0x26a087c4b70066 0x1844306877b0a42 0x1eb402980e3082a)) (q (w 0x43c06b84b70e8e 0x14e02080e91132 0x14e02987d10e3d 0x70204dc8731225) (w 0x12dc0e240e3896e 0x43e25b821a81d3 0x254a09bc4b70439 0x12dc304414b896e))) (q (q (w 0x5ee25b85ec82ef 0xb5a0c2c4b70505 0x12dc1764193896e 0x69e02f84ba833b) (w 0x16420d4c05f0525 0x17c50141b580be 0x625b8000837f 0x1a020e0c05f1019)) (q (w 0x12dc1a341c5896e 0x77e25b834c8393 0x12e20f4c4b706a5 0x12dc1b141ef80be) (w 0x82e25b867083eb 0xaea10ac05f07f1 0x17c0144217896e 0x86e25b83828053))))) (q (q (q (q (w 0x6e210ec05f0781 0x12dc1e441b9896e 0x8ce02f85948447 0x1a32056c4b70159) (w 0x12dc1f74235896e 0x8e625b8424846f 0x24b2128c05f0f4d 0x12dc2154253896e)) (q (w 0x9be25b897e84b3 0x6420b6c4b702d9 0x12dc2164191896e 0x9e625b843884e3) (w 0xa8213ec4b709b5 0xbe213fc4b700be 0x12dc0754283896e 0x29625b80a481d7))) (q (q (w 0x54e02f84b702a5 0x32a145c4b708a5 0x12dc05c40cb896e 0x17c25b803a8173) (w 0x25e25b80968077 0x19ea077c4b701dd 0x17c01b428d896e 0x17e25b8488806f)) (q (w 0x2f2147c4b708c1 0x12dc23740bd896e 0xa4e25b88b28523 0x84a14ac4b708f9) (w 0x12dc05d4213896e 0x26625b80988177 0x1f72045c4b70115 0x1ffc343429986a2)))) (q (q (q (w 0xa9e29084b28543 0x10da003c007017d 0x132c34740bf83fa 0x7a2154c70d0e0a) (w 0x171c21342ab865e 0x171c09242b9824a 0x298c3ca819c8577 0xb2e13083de858f)) (q (w 0xb461a884e9112d 0x165a16bc2e30f35 0x78c0db41b5836a 0xb6e47a8008836f) (w 0x9240a08261038d 0x61c21481f90206 0xb1c0dc827e838f 0x25041d882788373))) (q (q (w 0x141413c42498d42 0x1b9c3118248858f 0x5360a680330016 0x421481890369) (w 0x50c09f80770206 0x30c06380c502fe 0x89c36388bf10d2 0x1744281850900e2)) (q (w 0x4940c282370db2 0x1b3c36b823102ee 0x5344c3881f0d82 0x536019800b0292) (w 0x4da0bfc2310245 0x17440fc886901ca 0x229409a40e5824a 0x40c0c2c1f907be))))))) (q (q (q (q (q (q (w 0x206c11e41898186 0x2c3c36341b59132 0xa2113c1490c46 0x434087816102b6) (w 0x49409a81530ba2 0x39c068884a8053 0x406b8029002e 0x8ac03080770012)) (q (w 0xa24018805710f6 0x11d40d781e51102 0xcc005812b0c22 0x89c3228521083a) (w 0x188c0a486cf029a 0x11c1398006802f 0xa629084df0012 0x5c4c3804f1132))) (q (q (w 0x5f44c34017829a 0x98416740d1883a 0x1b9c35f8af30416 0x13c44c80290d7a) (w 0x5e00b80d10c46 0x137a014c0110d65 0x20b4072404f8a4a 0x19340408001009e)) (q (w 0x44c08887170012 0x226401480330016 0x2544091404f802e 0xcc005871701a3) (w 0x5c027813f0186 0x50444f8049119e 0xcc44c804f027e 0x39630f8008809f)))) (q (q (q (w 0x191412187d1128e 0x1e841bc86cc81cf 0x3dc3a5410d8e2e 0x1e84019800b021a) (w 0xc40f080170e2e 0xa436681470d2e 0x1140738645002e 0x1bc0a180c30282)) (q (w 0x13c36681470d2e 0x1d2a018c0170052 0x484132808b0662 0x424c83df0e8a) (w 0x227c0a1896b00ee 0x39c38b87a10062 0x13c36681470d2e 0x5c01480330016))) (q (q (w 0x22142bc80fe8063 0x1c841638722809f 0x8040f281828117 0x2b4c08c813b015e) (w 0x191447280310f16 0x1b445440e7961e 0x151418c808b0e42 0xe6c2d68459053a)) (q (w 0x97c38e84ad0952 0x190433786010c1a 0x1c8c38a87190dbe 0x614095811d0e3e) (w 0x10c41f5859d071a 0xd5c3c289ff1212 0x30c494832f06c2 0x45c026804513c2))))) (q (q (q (q (w 0x13c05981430206 0x19740378ab70c3e 0xa4019800b01ce 0x1b1a022c031002e) (w 0x614036c691028e 0x44402381430186 0xa4019800b0206 0x4d2037c045002e)) (q (w 0x34403640b392a2 0x282068c0330016 0x190a050c3b5150e 0x12b4077825302c6) (w 0x100c2d281f710d6 0x10c449b84350bee 0x34409285c70142 0x5c01480330016))) (q (q (w 0x4fc06180450366 0x10c02480610062 0x10e03781410096 0x12e34f81470da9) (w 0x1a844b182350d35 0xbfc1d283bd0fda 0x1be4898433086a 0x1a6c0c1806101e9)) (q (w 0x10c409780b715a6 0x21e403785c9076a 0x2b4c06d86d080df 0x2de2e483b5025e) (w 0x1b44068c2310469 0xe941de87ed0dae 0x244c219843505fe 0x1bc0a381d9016e)))) (q (q (q (w 0xcc00588790096 0x11401880170052 0x224c37a406f8086 0x6cc0378ad30112) (w 0x552037c043008a 0x227c1ce40b7877a 0x100c2d28373058a 0x226405b8431086a)) (q (w 0x10e018804300de 0x1be35181470db1 0x14ac10583f70149 0x1bc0258261016f) (w 0x14ac167826b04da 0x5c01480450086 0x9ac105806e81b7 0x4d40f6825704c2))) (q (q (w 0x50406183eb0092 0x45c54b839509fe 0x8c40d98003103a 0x502073c0330016) (w 0x5da077c6f50112 0x4ec00e839d074a 0x1bc32681b30112 0x6cc07781130b3a)) (q (w 0xcc00582310fa2 0x39c43c839509fe 0x11400b802901b6 0x1a8206dc0310086) (w 0xd92073c6d7028e 0x159c14c89df085e 0xef42188937086a 0x11400b802901ce)))))) (q (q (q (q (q (w 0x22206dc0db0062 0x9ac2de802b000e 0xc406d85f50226 0x10e02180450366) (w 0x1484166842f0411 0x12c14680a4808b 0x114073818303c6 0x2b0c036807100de)) (q (w 0xa4021800113ba 0x10c41f58435002e 0x88432540458062 0x40198045025e) (w 0x175405240458086 0x6dc037804b00e3 0x39c4ee806d0136 0xcc0058ac3077a))) (q (q (w 0x402280170052 0x15da06dc0310086 0x3be13c85030596 0x40c2e88129027d) (w 0x8c41d280ef024a 0x3bc038806e81df 0xd543b783070096 0xef448480e701b6)) (q (w 0x2c561806d008a 0xc400b80290066 0x5e021800113ba 0x78403b81a50399) (w 0x10c0008017155e 0xe6c22e81ca802f 0x17841c683810a8a 0x9545718abb06ba)))) (q (q (q (w 0x6940d783bd0a42 0xc655781e10306 0x10e218835d0bc1 0x10c2022c3bb06b9) (w 0x29436a404b81fe 0x75c45f406d8db2 0x14640c6406f82ee 0x9d43d28581050e)) (q (w 0xa9a038c0cf0fee 0x102c143850d035a 0x16740168275081a 0x5c06787c900e2) (w 0x20b40b6402d9102 0x2960ed800080e3 0x76c54a82b90001 0xcc14389cf03a6))) (q (q (w 0x29cc2b5871c81b7 0xf7c33787210e46 0x129c000804105aa 0x6c40d281cb10ee) (w 0x25cc06d82610502 0x25540bc80090fa2 0x11c03085810a4a 0x8fc3e481030f96)) (q (w 0xcc005802d0fce 0xc841874041802e 0x4ac08d40db8646 0x22404e832f00c6) (w 0x251a031c3a510f6 0x72c0ac836701f2 0x6bc06d80630dee 0x98414081b1034a))))) (q (q (q (q (w 0x8ac08187cb008e 0xcc00587e70fa2 0xee414d83a3073e 0x36420880cf128a) (w 0x25cc02087c9015e 0x222005c02d002e 0x6b40d581db01b6 0x1044005828708ea)) (q (w 0x3644a283a30536 0x11c4b980af0772 0x10401687c90f96 0x11c0048017019e) (w 0x2e00b87c90f96 0x275a016c1a5139d 0xb4309842703a6 0x11c03080330afa))) (q (q (w 0x4067888d0f92 0x255429287cb0102 0x9a44e780668083 0x1f2426f80411126) (w 0x5c00582bb0f96 0xc30984de8017 0x1061d2812e802f 0x1692031c1030595)) (q (w 0x206484843110d6 0xefc08880590141 0xdc4421839e80b3 0x14c004409d81ae) (w 0x20604089128143 0x3b206cc2b3125d 0xd2206dc319074a 0x1d600180750562)))) (q (q (q (w 0x39e1f9800b03d1 0x1d7c19a81ef07e9 0x1d3401a888105ce 0xd620c871d07e6) (w 0x4fc0518a190f85 0xd400480c912d6 0xe24111836906ee 0x474337860d1222)) (q (w 0x2c07382bf0256 0x1c7408483a514be 0x2c5201ac6d30832 0xd4051ca5f12e6) (w 0x28c36983f30302 0x219458140358016 0x4c40c083430eb6 0x28e01a869d0016))) (q (q (w 0x1b4c278832f0271 0x2c14382730362 0x3260f388650ebe 0x1ce43d8890b0001) (w 0xc643a9875d0012 0x1484023829d003a 0x1f241ce80610a4a 0x18043e580cf13f2)) (q (w 0xe94095811d0c82 0x3243ad83430146 0x11e01a869d06d2 0x27e43e48a0102e1) (w 0xe9429287cb019e 0x85411781bc81db 0xeb40d381c30132 0x1d34372875d01fa))))))))) (q (q (q (q (q (q (q (q (w 0xdf43ad87530016 0x9c4235854c8133 0xf4c0e981f9044a 0xd0c2658099047e) (w 0xe9407680c90eb6 0x28c30886410cbe 0x1c2c00580470256 0x11e01a869d0066)) (q (w 0x1b4a04cc3a50181 0x1c7409f811301ce 0x1ce419b80cd008e 0x28e01a869d11ba) (w 0x207439c83370261 0x26405188390012 0x1a7400580470e3a 0x5ec5834035806a))) (q (q (w 0x2abc34e83430016 0x1d7c1f986d304ee 0x2c0bd81810262 0x160c5058554808f) (w 0x2663ae852110ca 0x1b4c3af82771025 0x1ce419a80e7051e 0xec404c875b0016)) (q (w 0x26602380350d72 0x22f401985af02f1 0x26409789cd010e 0x11c1d283b10eba) (w 0xe12023c0350d72 0xcc09783b70882 0x24a04cc521008e 0x273412288690456)))) (q (q (q (w 0x148443288330e3a 0x1744385875302c6 0x2640238001024a 0xa7403540938066) (w 0x2ac087839b0456 0x52a035c5210186 0xe7c1b4823915ce 0xe941d483af00d6)) (q (w 0x1d7c581817b051e 0x64c2e886210126 0x1ae4005874d024a 0x58c2908311006a) (w 0x11c00080990ea6 0x1a72049c0330e16 0x444003405780ae 0x2c7c02b400784e6))) (q (q (w 0x1c36980e7066e 0x15e0498739006a 0x1a740f3863308e9 0x110c19783370eb6) (w 0x4ac30883f301ce 0x2c0498739006a 0xa2c06e80da8133 0x1a740048069066e)) (q (w 0x26436986231132 0x148408e860100ae 0xd435c80930e72 0x1c2a023c0470002) (w 0x11c3ae803302fe 0x127202bc0350d72 0x107c3af8b030a0a 0xcc38582310016))))) (q (q (q (q (w 0x1ae4023875d0762 0x15c38e86d3006a 0x884145873880af 0x4fc34e81110012) (w 0x15c06188990c46 0x11c3ae83b10da6 0x60202bc0350d72 0x1d741d8800b07e6)) (q (w 0xd435c8057008e 0x3400781c8806b 0xf401f8258801b 0xcc0ed8194801f) (w 0xfe0bd8722807b 0x11e0a8814f01d1 0x21202bc1cd0001 0x9ea042c12f055a))) (q (q (w 0xe9c10e409392b2 0xfc4147817b07f6 0x1c8439187150a0a 0x4ac33786110e32) (w 0xe9c1d6821c8133 0x19bc1f8828f02f6 0xafc10e40a38256 0xcaa055c20f025a)) (q (w 0xa3c39140c187b2 0x36e3b387148193 0xb0444a81a3081d 0x167c1b487e081cf) (w 0x1b2a076c5211326 0x19207ac739049a 0xcbc52b83370902 0x3d2032c0330e06)))) (q (q (q (w 0x3d640c86070fbe 0xd9207bc46b15d1 0x1d1207cc433127a 0x2a242cf4035806a) (w 0xa5c290839f0ed2 0x7cc131837a81fb 0x3f603580fc81ff 0x60a086c231021d)) (q (w 0x78c0c1411183d6 0x1ab40688720822f 0x1cfa068c71b0e3e 0x1ec1ea40f581ea) (w 0x1ee03d81dc8233 0x58c087822b0161 0x44b580c30e36 0x57c4b3407b80f6))) (q (q (w 0x1ec07087230192 0x174408e860d0e2e 0x61403c853d024a 0x1ee4b580c30a7a) (w 0xfe38b8041007d 0xaaa08cc1190001 0x243f28969115a 0x43c0b1871b00ea)) (q (w 0x174438b80b10456 0x30c03c8119024a 0x12644b5850b014e 0x1ec01a853d0232) (w 0x1e6020818080eb 0x21c48582db1179 0x4fc06a828480f7 0x12644c0810304c2)))))) (q (q (q (q (q (w 0xec401408783f2 0x153c4e684c68077 0x28e28280a2814f 0x884035891b0011) (w 0x64c31081250ba2 0x28c39089cd0b02 0x1ea40b185b9074a 0x1c8c38d832f0686)) (q (w 0x185438c86910192 0x2c62478001023a 0x87c2e184170eb1 0x18c09f40d582c6) (w 0x4dc11580c3050a 0x1b42031c1f910d2 0x1d6406a811f020e 0xcc058806302c6))) (q (q (w 0x174408e86150c1a 0x4ac33781250b46 0x227c49740b18002 0x206c29282ad1132) (w 0x200405880791176 0x1b3203cc075014e 0x1c5c3a5811f036a 0x47430680a700f2)) (q (w 0x4ac33781250b46 0x341f682a280f3 0x1c7c12984cb05f6 0x113415e8865102e) (w 0x1e74245871b1006 0x185409583110066 0x64c31085c7023a 0x404386910e32)))) (q (q (q (w 0x3609285d10b46 0xcbc47480f30c5d 0x3402087170262 0xd404387170882) (w 0x17442d188010002 0x11ac4af400d824a 0xd0c38f803f0916 0x1a4400680c9065e)) (q (w 0x1e401a80870e2e 0x174401988010002 0x64c31081250b46 0x13403d400d80ea) (w 0xa1a011c7cd0046 0x1840e98141024e 0x4942e382930436 0x1f4004403f8316))) (q (q (w 0x21fc11440419216 0x2444362897512e6 0x1bfc01c800905b2 0xe601983310a9e) (w 0x13603f88c30281 0x10fc02682210071 0xe601987050662 0xcbc4b582a10a15)) (q (w 0x1c441f8828f0552 0x185430687050072 0x93a01cc033023a 0x168c0f9821307c2) (w 0x8cc05f404d824a 0xb9402681570382 0x1b74383886d0936 0x5940ae813d0c5a))))) (q (q (q (q (w 0x448b803f0e12 0xe4026c0350046 0x4ba01cc0330dfe 0xe4019807580ba) (w 0x47c08386c48073 0x39c30685a30e22 0x10fc08e81250cde 0x1e601986ff0256)) (q (w 0xcc37f804d0072 0x3403a4039801a 0x177a006c0390066 0x2bc47b4017802e) (w 0x5c00480d7027e 0x92a00bc43f0c26 0x2c4c02f40399182 0xb401c8016809b))) (q (q (w 0x22ea03ac43f0a9e 0x1dc287407b81be 0x5e016801680ff 0x36c06440a7801a) (w 0x3543118b228163 0x1854031818502c6 0x30c09285d1023a 0x44e180330162)) (q (w 0xcc03a80a700fa 0x67c09f4075801a 0x1f4198889f0c26 0xcc031882d0002) (w 0x29e09285d1087e 0x226426a80710001 0x1d2c08f86cd0c46 0x4743068033014e)))) (q (q (q (w 0x19bc09285a30b8e 0x1c5c3a387330256 0x2c8a038c00d00ea 0x18c0c2862302c6) (w 0x47430a809907c6 0x1d600081250ba2 0xdc1d28a13021d 0xccc1f8817b02c6)) (q (w 0x324391871b0d5a 0x174409587190e2a 0x1c5914037824a 0xdc031818502c6) (w 0x30c067858100ea 0x400b89c30072 0x123c09285d1007a 0x1e21f8a5109a2))) (q (q (w 0x20b444c84d50001 0x168c08f80630d9a 0x494337860d0ba2 0x1c5c3a582fd023a) (w 0x10fc5288033000e 0x1f22003c00d00e2 0xf5c06b83a5123e 0x185403d80090302)) (q (w 0x188c45d4037823a 0xe606783e307ae 0x185401c89c3006d 0x3842928935023a) (w 0xf9201bc00d000e 0x14c06b844315ee 0xe943d186230012 0x183403d818103d2))))))) (q (q (q (q (q (q (w 0x2ca01ec11d0c2a 0x7e401e89c30186 0x147c4dc89350162 0x3400380e1006e) (w 0x1874117806e806f 0x13f41b4843d0a4a 0x7e42258505116e 0x64c44481250ba2)) (q (w 0x7c07b8990807b 0x1e8c34b81bb01d6 0x9cc3118001050e 0x147c03181591586) (w 0xd7c366803d0e92 0x49430085d10b46 0x1ccc3a581f9023a 0x1d0438b86e30e8e))) (q (q (w 0x123c00680e1006e 0x40c1f2401f800e 0xe9400480d7027e 0x474306807b0302) (w 0xf8c11589ee806f 0x270c06180cf026a 0x149449a87c7006e 0x2640fc811d0c2a)) (q (w 0x34432848f09a2 0x164a01bc007003e 0xf43a4406f8902 0x1d0438b86e30e96) (w 0x7c432806f006e 0x14e2003c007091e 0x1c5406d804d05e6 0x270c0c48834803f)))) (q (q (q (w 0x21c40a8000806f 0x174408e8601003e 0x3401a81250b46 0xdfc39e403d800e) (w 0x21c000404d8e6e 0x168c2e887d500e3 0x110c03d8005024a 0xe41a7804d1386)) (q (w 0xd401e80b103f2 0x64c444811d0c2a 0xb2201cc007001a 0x3c04f403d8a42) (w 0x6041788185067e 0xe9451c80c30262 0x140c1b4803d11ee 0x59c27e85011262))) (q (q (w 0x21c031843b0002 0x1cd4370873b03f2 0x168c2e887150e6e 0x14840c98889024a) (w 0x11ac0e2820c801f 0x14ac01e854506d2 0x24c0ef403d8a42 0x6a432c803d0a06)) (q (w 0xdf417a80ed056e 0x17c06d8443074a 0x180438c871f0f3a 0x64c444811d0c2a) (w 0xf6290813d0c5a 0x205445d89f100f5 0x24c408e86150886 0x14c01b8008809b))))) (q (q (q (q (w 0x21c0008931009a 0x168c2e8800f007a 0x1c01a8039024a 0xec520400f801a) (w 0x4416818b155a 0x1d1c010874310ea 0xcc3a087170dc6 0x18b40c98621006a)) (q (w 0x3e003800f027a 0x110403181590919 0x7c29281250ba2 0xd408e8601001e) (w 0x287a00fc00d000e 0x23c05d85390fca 0xe9438a811d0c02 0xde01a805f01b6))) (q (q (w 0xe639d84870449 0xe418c80611179 0x1fc235829d0f46 0x40ac829f08d2) (w 0x110401a808700c6 0x168c2e8811d0c02 0x147c0958641024a 0x1c006801f006e)) (q (w 0x84038400f801e 0x17442d1800f0e2e 0x3e0038035024a 0x78c4d680331245) (w 0xfc4189827e803f 0x1e7439188030192 0x1c6436f87150e36 0x7c00088650c42)))) (q (q (q (w 0x7c00080870326 0x4942e885a301a6 0x149453b4021806a 0x340108865006f) (w 0x1c52003c00f000e 0x2cbc3e5400f81ea 0x106c19840218f92 0x4cc0f440398066)) (q (w 0x343828a570a9e 0x1c4201dc033000e 0x1c1452b803b051e 0xee00680070066) (w 0xa3c387806500f1 0x134424787070146 0x1c4401987050066 0x1c006803b10ca))) (q (q (w 0x154362403b8066 0x474300816b062a 0x1c3401a87030dfe 0x2194019870514ae) (w 0xf600680070076 0xcc3828a57051d 0x1c01e8711001a 0x2a8c21b404d8066)) (q (w 0xfc07f81c103fa 0x1c24436800105ae 0xcc383806f003e 0x4f431681931112) (w 0x259c27285fc803f 0x183400f82df02f6 0x1c440268033023a 0x1c0c38286ff007a)))))) (q (q (q (q (q (w 0x34003803b006a 0x5405440078066 0xe940978778801b 0x185443d812c802b) (w 0x224c3e6401f823a 0x2aa4031403b8082 0x4942d185d1010e 0x3441d287ea807b)) (q (w 0x8c00087f1007a 0x20540b4403f8066 0x7fc026c7cb0042 0x11b40dc80ea80a7) (w 0x1b7c39087150e3a 0x25c39e40558e32 0x1840e9822508da 0x71c0ac827d0396))) (q (q (w 0x168c2e8805500c6 0x1560958641024a 0x1b5439d819b0eb5 0x18341f580550e3e) (w 0x15604d832f023a 0x1cf43ae80610a71 0x71c077815903a2 0xe9418380d100c6)) (q (w 0x474300843101f2 0xfc09285a30ba2 0x13c20e80530052 0x1d4a029c09b065e) (w 0x1c6c59187370c7e 0x2b0c02983eb00aa 0xfe01f811d0c1a 0x1c6c390846d0915)))) (q (q (q (w 0x1884019803d0e3e 0xfc00040538326 0xfe00384c700a6 0x13c02ac2090861) (w 0x10c202fc901077a 0x17a017c3d1005e 0x1c01f805f8606 0x984426855a807f)) (q (w 0x1c8440b80b708da 0x58c031871f0e46 0x1c60c7875880cb 0x19bc032871b0eae) (w 0x4ac2e886410cbe 0x10840368001024a 0xcc110802b0082 0xc2015c03f000e))) (q (q (w 0xb141b240318dee 0x10c449b8435039e 0x10606783bf0f92 0x89411b832f0405) (w 0x4ac320846d0462 0x1c8408f876480cb 0x194038871a80eb 0x1b40c181d300ea)) (q (w 0xc402080291586 0xcc03e89310142 0x168c08e860d083a 0x196095866f024a) (w 0x18c08782310e41 0x1c6c05c875880e3 0x98403881631542 0x30c0678029059e))))) (q (q (q (q (w 0x19400080171386 0x4942e8841d0066 0x5e01f80070056 0xcc01180530001) (w 0x1960f080008057 0x114322859d0f85 0x1041df87c90096 0x10d2025c02b0083)) (q (w 0x2b41d2893706ca 0x278403680750462 0x107401480311586 0x4942d1811d0c1a) (w 0x14c000812b0cde 0x1c00b804b0056 0x9c0354017807e 0x5040a18ad312d2))) (q (q (w 0x18c40b839300c2 0x174430b809502c6 0x9e0c98621024a 0x1c6c3ac811f0da1) (w 0x18342d1866f004e 0x408e81250256 0x9e01980950076 0xae1de80551201)) (q (w 0xc629083bd0085 0x97a013c0270056 0xa74030895d020a 0x1c8c38e879d14e6) (w 0x18c14a82530e3e 0x190409285d10b8e 0x4f4316812b0cde 0xee01980230002)))) (q (q (q (w 0x1d4c3ac824d0da1 0x401d81630e36 0xcc04a80230842 0x4942d1811d0c1a) (w 0x8e013812b0cde 0x8e011802b0062 0x5e003803f002e 0xb444cb403190ca)) (q (w 0x10fc1ad85e10b02 0x13fc1ed89131212 0xee00b800710f2 0xefc00280af0f85) (w 0x235c52a80210f92 0xc72010c879000b 0x109a01fc4ff150e 0x40e9803d0216))) (q (q (w 0x3c08b81830222 0x4942e3813d007e 0xec010803310f2 0x3e0188017000e) (w 0x3c010c86506d9 0x6fa007c007002e 0x7d410c806d04ce 0x10c423c83eb0bee)) (q (w 0xe941d583b3037a 0x1c8404585050462 0x131c36f871f0e46 0xa4095866f0cbe) (w 0x5e20e80850082 0x20421880590011 0xc629285f71132 0x8dc10b847705c1)))))))) (q (q (q (q (q (q (w 0x1cfc1d2829d0476 0x8441cf83a30ea2 0x40c00480a1015e 0x50c09f89c300c2) (w 0x22fc06180c7018a 0xc403680750462 0x5c0fc8063029e 0x149402089350052)) (q (w 0x18342638085083a 0x4942d185d1023a 0x5e095866f0cbe 0x2014c1b302e5) (w 0x6cc044403182de 0xf60e580008077 0x2020c1e30001 0x22f4000404380ee))) (q (q (w 0x960d980248097 0x2a5a029c1b30cc5 0x2abc00040558366 0x1b60d9816c80b3) (w 0x203ac1170001 0x2c00340018072 0x1940218056800f 0x152201cc059034a)) (q (w 0x15941e584850a26 0x147c53b4043847e 0x16608480ca80af 0x1960038085001d) (w 0x110418182a50999 0x1de003800f00ca 0x19403b8037001d 0x2c00740658016)))) (q (q (q (w 0x5c0328004801f 0x1eca002c00f000e 0x1a410e846b0052 0x1d41d583b3037a) (w 0x24d4045823107d6 0x1a4428284ff0a4a 0x1c8c39086ad0e2a 0x123c03280330e32)) (q (w 0x19bc32f81fb09a2 0x219408e86010256 0x140078007002e 0xf6020803c8053) (w 0x61445f82310a6d 0x4449a80550186 0x1c032803f0a4a 0xb40318159007a))) (q (q (w 0x4942e880050052 0x1c007801703f6 0x8402f8026800b 0x8fc5534011800e) (w 0x2b1404e8624802f 0xef40158645008a 0x1bc00b8065000e 0x1c00280111372)) (q (w 0x1f9402686ac800b 0x30c0ac803100e2 0x1840a081430096 0xe434883390a72) (w 0x4942e8811d0c02 0x1438e8007001e 0x8b2008c0650e2a 0x13c34840178672))))) (q (q (q (q (w 0x4743008011002e 0x1c54002871d000e 0x1232008c71f00ca 0x14220800f0a4a) (w 0x4942e8806302b2 0x1401b88650022 0xf4449b400f801e 0x1a008c51f0086)) (q (w 0x9e007801780be 0x3c01380570045 0xf1a002c005000e 0x844328a1d0586) (w 0x160078007000a 0x444281d90d1d 0xcbc14682250e22 0x10c421a864107d6))) (q (q (w 0x24436280f105fa 0x1bfc386846d0066 0x143878709000e 0xfac14640018066) (w 0x3c412384310e22 0x1c04886c50dfe 0x1c3c0008033000a 0x1c0a000c033000a)) (q (w 0xa3438887eb0336 0x1b14078843107d6 0x1834019870b0122 0x1c3c000800f823a) (w 0xcc00280070dfe 0x47a00bc0170003 0x494337860d0b46 0x1bfc010c2fd023a)))) (q (q (q (w 0x1c4400380910d8a 0x5e0198005002e 0x1c441f5826500b1 0x1bfc00b8865078e) (w 0x1400380910d8a 0x1c42000c0010066 0x1b1437f80e1051a 0x4078843107d6)) (q (w 0x1c01980050122 0x5e00280330e1e 0x1c3c003800f0dfd 0x3e0198005002e) (w 0x3c4fd80210e21 0x24436286ff0002 0x5e0028033000e 0x2f2008c0110acd))) (q (q (w 0xfac008871104ca 0x24436280f10862 0xcc385806f0e1a 0x1bfc000800f002e) (w 0x60198007000a 0x240421882cd0c55 0x257a002c3bd0a42 0xf64060829d148e)) (q (w 0x1d0c22f8290800f 0x2008c745001f 0x66400040178aa6 0x8e08980008043) (w 0x2013c1150001 0x1544000402984ba 0xc61368000805b 0x201bc2690001)))))) (q (q (w 0x20e40004039832e 0xfe41f8000807b 0x2020ca0b0001 0x11ec00040438202) (w 0x12e4648000808b 0x2026c25b0001 0x1f44000404f9362 0x15e587800080ab)) (q (w 0x202ccab50001 0x15cc000405f9146 0x196506800080c7 0x2034c3cd0001) (w 0x2074000406f8482 0x6033800080e3 0x19e22484470505 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16577429674),(2,1135044011403034849),(3,108207753141029769126404134),(5,33),(6,871582328962153368591553724448),(7,623994323983120713862490095658),(8,76171182126845790266327082),(10,9150593980686123450457),(11,2056427),(15,9298167905234562252832),(16,1925291),(17,1286299),(18,38219544414985682542528774920442273839),(19,1269907),(20,137451571331226),(21,1121528263711768720),(22,2072827),(23,136904298406032),(24,2072765),(25,183),(26,15705309290),(27,189),(28,1400971),(29,7600707155339020124207),(30,1253523),(31,1269894),(32,241),(33,1925274),(34,2015467),(35,166029410197518),(37,129207784259738),(38,16778756250),(39,846776796913549458),(41,8523413689381266964527),(42,147),(43,145),(44,2048157),(45,113809990762630),(46,14564114486),(47,16778674330),(49,15772074123),(50,1125999973810520210),(51,68726255525980),(52,129205234221226),(53,7261870236195257144322204975423526),(54,747783488887439358040958427174),(55,253),(56,1695883),(81,37783396479484438514507808),(82,1450030),(85,517287686287229437162144291390661566562336),(90,15089999666575975972898),(106,479159448174896393712337985498381757505568),(108,1108012511993675911),(113,1360113478899417102),(114,84672194420870),(116,1360112928808026126),(125,871582331471045677205097463840),(126,487335862066534817218954959122242159960102),(134,11437526291493953937430),(142,428),(146,432),(149,413),(152,53332220182560),(170,2031768),(186,9150666050929376960608),(192,53332488683552),(200,8634112177562647789606),(201,420),(206,424),(208,13892796551),(244,53332488618016),(248,1612416773058781282),(259,114363102224523),(269,26391433527334),(272,1695879),(290,16711803081),(296,15052993577442018426905),(311,623994323983120669881689301039),(346,1711498163213279348),(361,136355549880545),(399,463901001343385614),(403,59489078611643519304379446552884011050),(457,463901001410535438),(575,13208413754460539248678),(613,12987016787981905428497),(645,13892796561),(739,3547439),(744,3547447),(778,3514721),(784,3449191),(801,8855473062466562695215),(802,1187975),(808,10335928343),(949,16644489368),(957,9150666047626010296409),(969,8855473062466563088465),(977,1080987069696835665),(995,2048231),(996,1261721),(997,1253518),(1015,623997044508981743849286828232),(1020,3481903),(1021,8264798949191549976654),(1022,113809252540550),(1031,8302007695911230292104),(1039,9150287705671201398812),(1046,8486511180284925698087),(1084,16175079631),(1085,138553498763357),(1103,1237130),(1114,1112512261652389984),(1144,14020088508102268911676),(1199,16175136976),(1205,13892763793),(1254,2048249),(1255,1540267),(1327,10268844167),(1419,9298275989428407902297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521582 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x10ec4af81f10655 0x1de01b804e80eb 0x1e601b80a5050d 0x7a409883f3103d) (w 0x1f606a882c80f7 0x5c25382b50051 0x6743fc80e28053 0x4fc00c803a80ff)) (q (w 0x81402f40818282 0xec44f814480bf 0x1cc0a0408580f2 0x18e031800880e7) (w 0x362043c0170f8d 0x9e06e80270a4a 0xe403bc03300ed 0x1cca01cc0e5010a))) (q (q (w 0x7a403e874700da 0x47430a887b01f6 0x1b63d181250b8e 0xc601680310099) (w 0x20201cc0550071 0x1e401c800300e6 0x1b201cc03f0007 0x9c322806f0082)) (q (w 0xc011803300f2 0xc7c32140038072 0x61c30a807f01f6 0x2aa011c04b023a) (w 0xea40ea8251016a 0x1a8435e8393067a 0x2c5c03380a30e1e 0x123c00f807b002a)))) (q (q (q (w 0x19bc08e861510f6 0x4942e380470256 0xc7c0c38028803f 0x1c143a58743116a) (w 0x2734095866f003e 0x11421f8033002e 0x21c21f802309a2 0x5144b5806100de)) (q (w 0x5c031805901ae 0x6843e4803300f2 0xc9c34f40178006 0x86c0f4808d0c86) (w 0x61c03e800f01d2 0x19443d80fb00a2 0x47430a80590012 0x64c31081250b8e))) (q (q (w 0x142c0198079006a 0x3f43f7400f8006 0x340f483a50f26 0x4942e8811d0c2a) (w 0x7e12281930c42 0x23c40c38261009d 0x7c3a580110e8e 0x1f443d812b0cde)) (q (w 0xd408e861501f6 0x11fc35040118066 0x3400a877b0996 0x340ba8190801b) (w 0x21ec07d807d0022 0x64c310811d0c2a 0x3c2c08033006a 0x1e422080530062))))) (q (q (q (q (w 0x142c00b87c90066 0x3600181a100b6 0xcbc004820700ed 0x1aa007c1a103d2) (w 0x1d0c0a28007076e 0x3c38287fb105a 0x188409285d10622 0xc402d887b0326)) (q (w 0xcc03c844100a6 0x3400181a1002e 0xcbc3fe8074800f 0x18840c081e9002a) (w 0x1944086400f8326 0x1fec41687490d66 0x34003800f0e0a 0x1744188805b10f6))) (q (q (w 0x14c0188035024a 0x68401980790882 0x15400180170f92 0x1f2c012832a800f) (w 0x9c06e82af0c8a 0xcc03c803f0106 0x22001c0070006 0x2c001400780e2)) (q (w 0xec02480768007 0x4fc06b80190013 0x143b5400b8282 0xb4005805310f2) (w 0xcc03c80d700be 0xc09f81410032 0x1602b80430882 0xf402b80070011)))) (q (q (q (w 0x4fc0a08019000a 0x1e01f800580f2 0x10400180570055 0x84034400982aa) (w 0x1cda005c033006e 0x41c9846504de 0xa1c4e782d303a6 0x203c02e80370082)) (q (w 0x18400e80130036 0x33452f8143005e 0x1bc0058441007e 0xc03c80330012) (w 0x8840034001800a 0x2 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h79 h80 h84 h86 h95 h96 h97 h107 h109 h111 h119 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521582 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1282 u81 81) u90 90),Z2367,Z3686⟩,⟨(R u79 Z343 79),(R u96 Z1643 96),Z2678,Z3883⟩,⟨(R Z617 u80 80),(R u98 Z1937 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4036⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),(R u127 Z3253 127),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1375,Z2450,Z3787⟩,⟨(R u65 Z434 65),Z1765,Z2743,Z3916⟩,⟨Z687,Z1991,(R u127 (R u107 Z3050 107) 127),Z4063⟩,⟨Z1069,(R (R u107 Z2221 107) u111 111),Z3337,Z1069⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1444 u84 84) u90 90),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3826⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1811 34),Z2782,Z3941⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2029,Z3113,Z4133⟩,⟨(R Z1153 u55 55),(R u107 Z2257 107),Z3539,(R Z1153 u55 55)⟩⟩,⟨⟨Z300,Z1500,(R Z2641 u119 119),Z3859⟩,⟨(R u107 Z558 107),(R u45 Z1867 45),(R Z2883 u55 55),Z3993⟩,⟨Z934,Z2057,(R Z3200 u61 61),Z4163⟩,⟨(R u96 Z1216 96),(R u45 Z2294 45),Z3613,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1290 18),Z2371,Z3737⟩,⟨Z349,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2696 u84 84) u114 114),Z3895⟩,⟨(R u45 Z628 45),(R u98 Z1944 98),(R u57 Z2969 57),Z4044⟩,⟨Z1037,(R u98 Z2157 98),(R u63 Z3267 63),Z1037⟩⟩,⟨⟨Z159,(R Z1393 u95 95),Z2459,Z3799⟩,⟨(R u65 Z446 65),(R u107 Z1780 107),(R Z2749 u119 119),Z3922⟩,⟨Z704,(R (R Z2008 u111 111) u119 119),(R u127 (R u107 Z3063 107) 127),Z4091⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2236,Z3439,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1469 u61 61),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R u79 Z539 79),(R u98 Z1828 98),Z2793,Z3947⟩,⟨Z790,Z2041,(R Z3120 u128 128),Z4139⟩,⟨Z1161,Z2262,Z3572,Z1161⟩⟩,⟨⟨Z310,(R u96 (R u86 Z1528 86) 96),(R Z2646 u119 119),Z3864⟩,⟨Z575,Z1881,Z2901,Z4017⟩,⟨Z941,Z2064,Z3210,Z941⟩,⟨(R u86 Z1224 86),(R (R u45 Z2302 45) u61 61),Z3635,(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),(R Z2378 u109 109),Z3758⟩,⟨Z386,(R u34 (R u1 Z1669 1) 34),Z2707,Z3902⟩,⟨(R u79 Z646 79),Z1958,Z2978,Z4049⟩,⟨(R u86 Z1051 86),Z2166,Z3317,(R u86 Z1051 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1404,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3806⟩,⟨(R u65 Z452 65),Z1791,Z2755,Z3928⟩,⟨(R Z719 u80 80),Z2013,(R Z3092 u59 59),Z4101⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2242,Z3495,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1479,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u107 Z547 107),(R u98 Z1838 98),Z2859,Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),Z2045,(R u127 Z3154 127),Z4151⟩,⟨(R (R Z1181 u95 95) u119 119),Z2268,Z3579,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1536,Z2654,Z3874⟩,⟨Z595,Z1905,(R (R Z2909 u119 119) u128 128),Z4025⟩,⟨Z963,(R u107 Z2094 107),(R Z3225 u128 128),Z963⟩,⟨(R u57 Z1239 57),(R u45 Z2332 45),Z3642,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1364 u59 59),(R u63 Z2390 63),Z3764⟩,⟨(R Z401 u80 80),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨(R Z669 u109 109),(R Z1983 u55 55),(R (R (R Z3013 u90 90) u114 114) u121 121),Z4057⟩,⟨(R u86 Z1058 86),(R u107 Z2216 107),Z3328,(R u86 Z1058 86)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1426 96),Z2488,Z3813⟩,⟨Z472,(R u34 Z1800 34),(R Z2776 u22 22),Z3935⟩,⟨(R Z723 u80 80),Z2021,Z3101,Z4109⟩,⟨Z1135,(R u107 Z2253 107),Z3521,Z1135⟩⟩,⟨⟨Z282,(R Z1495 u95 95),Z2623,Z3847⟩,⟨(R u107 Z554 107),Z1852,Z2874,Z3960⟩,⟨Z917,Z2053,Z3194,Z4157⟩,⟨Z1192,(R u45 Z2278 45),Z3593,Z1192⟩⟩,⟨⟨(R u79 Z335 79),(R u86 Z1546 86),Z2665,Z3879⟩,⟨(R Z612 u80 80),(R u34 Z1917 34),(R u57 Z2922 57),Z4030⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2122 34),(R u63 Z3235 63),(R (R Z967 u81 81) u84 84)⟩,⟨(R u57 Z1248 57),Z2341,Z3680,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1283 u81 81) u90 90) u121 121),Z2368,Z3688⟩,⟨(R u79 Z344 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2679,Z3884⟩,⟨Z618,(R u98 Z1938 98),Z2965,Z4038⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1389 u95 95),Z2453,Z3789⟩,⟨(R u65 Z437 65),(R Z1768 u43 43),Z2744,Z3917⟩,⟨Z694,Z1997,(R u127 Z3051 127),Z4064⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R u107 Z2222 107) u111 111),Z3339,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1447,(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨Z512,(R u34 Z1813 34),(R u86 Z2783 86),Z3943⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2031,Z3117,Z4135⟩,⟨(R Z1154 u55 55),(R u107 Z2258 107),Z3540,(R Z1154 u55 55)⟩⟩,⟨⟨Z303,Z1507,(R Z2642 u119 119),Z3860⟩,⟨Z565,Z1868,(R Z2884 u55 55),Z3999⟩,⟨Z935,Z2059,(R Z3201 u61 61),Z4164⟩,⟨(R u96 Z1217 96),(R (R u45 Z2297 45) u61 61),Z3620,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),Z2374,Z3738⟩,⟨Z353,(R u34 (R u1 Z1663 1) 34),(R (R Z2697 u84 84) u114 114),Z3896⟩,⟨(R u45 Z637 45),(R u98 Z1948 98),(R u57 Z2971 57),Z4045⟩,⟨Z1038,(R u98 Z2158 98),(R u63 Z3269 63),Z1038⟩⟩,⟨⟨Z172,Z1394,Z2460,Z3801⟩,⟨(R u65 Z447 65),(R u107 Z1781 107),(R Z2750 u119 119),Z3923⟩,⟨Z706,(R (R Z2009 u111 111) u119 119),Z3071,Z4093⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2239,Z3456,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1470 u61 61),Z2594,Z3832⟩,⟨(R u107 Z542 107),(R u98 Z1829 98),(R u86 Z2794 86),Z3949⟩,⟨Z792,Z2042,(R Z3122 u128 128),Z4140⟩,⟨(R (R Z1177 u95 95) u119 119),Z2265,Z3574,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z316,(R u96 Z1529 96),Z2647,Z3866⟩,⟨Z588,Z1894,Z2904,Z4018⟩,⟨Z960,(R u57 (R u45 Z2070 45) 57),Z3211,Z960⟩,⟨(R u96 Z1228 96),Z2329,Z3637,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1306 18),(R Z2379 u109 109),Z3760⟩,⟨Z389,(R u34 (R Z1729 u2 2) 34),Z2710,Z3904⟩,⟨(R u79 Z647 79),Z1965,Z2991,Z4051⟩,⟨(R u86 Z1052 86),(R u107 Z2204 107),Z3318,(R u86 Z1052 86)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1410,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3808⟩,⟨Z455,(R u107 Z1792 107),Z2756,Z3931⟩,⟨(R Z720 u80 80),Z2016,(R Z3093 u59 59),Z4105⟩,⟨Z1129,Z2243,Z3496,Z1129⟩⟩,⟨⟨Z249,Z1483,(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R u107 Z548 107),(R u98 Z1839 98),Z2870,Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),Z2046,(R u127 Z3165 127),Z4153⟩,⟨Z1182,Z2269,Z3582,Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R u96 (R u86 Z1540 86) 96),Z2655,Z3875⟩,⟨Z601,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z4026⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3226 u128 128),(R (R Z964 u81 81) u84 84)⟩,⟨(R u57 Z1242 57),(R u45 Z2333 45),Z3644,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1366 u59 59),(R u63 (R u45 Z2396 45) 63),Z3773⟩,⟨(R Z403 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨Z671,(R Z1984 u55 55),(R (R (R Z3015 u90 90) u114 114) u121 121),Z4059⟩,⟨(R u86 Z1059 86),(R (R u107 Z2217 107) u111 111),Z3331,(R u86 Z1059 86)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1427 96),(R u57 Z2499 57),Z3816⟩,⟨Z486,(R u34 Z1801 34),(R Z2778 u22 22),Z3936⟩,⟨(R u79 Z761 79),Z2025,Z3106,Z4110⟩,⟨Z1140,(R u107 Z2254 107),Z3525,Z1140⟩⟩,⟨⟨(R u86 Z287 86),(R Z1496 u95 95),Z2624,Z3848⟩,⟨(R u79 Z555 79),(R u45 Z1854 45),Z2878,Z3981⟩,⟨Z922,Z2054,Z3195,Z4158⟩,⟨(R u96 (R u86 Z1210 86) 96),(R u45 Z2280 45),Z3594,(R u96 (R u86 Z1210 86) 96)⟩⟩,⟨⟨Z336,(R u63 Z1566 63),Z2670,Z3880⟩,⟨(R Z613 u80 80),(R u34 Z1922 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4032⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),(R u63 Z3236 63),(R u18 Z971 18)⟩,⟨(R u57 Z1251 57),Z2343,Z3682,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1285 u81 81) u90 90) u121 121),Z2369,Z3733⟩,⟨Z345,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2681,Z3885⟩,⟨Z626,(R u98 Z1942 98),(R u57 Z2966 57),Z4041⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),(R u63 Z3265 63),(R u18 Z985 18)⟩⟩,⟨⟨Z139,(R Z1390 u95 95),Z2456,Z3794⟩,⟨(R u65 Z441 65),(R Z1770 u43 43),(R Z2747 u119 119),Z3918⟩,⟨Z695,(R (R Z2005 u111 111) u119 119),(R u127 (R u107 Z3061 107) 127),Z4079⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2223,Z3341,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1453,(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨Z515,(R u98 Z1826 98),Z2787,Z3944⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2039,(R Z3118 u128 128),Z4136⟩,⟨(R Z1155 u55 55),(R u107 Z2259 107),Z3542,(R Z1155 u55 55)⟩⟩,⟨⟨Z306,Z1510,Z2644,Z3861⟩,⟨Z571,(R u45 Z1872 45),Z2897,Z4007⟩,⟨Z936,Z2060,Z3208,Z4167⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R u45 Z2299 45) u61 61),Z3632,(R u96 (R u86 Z1222 86) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),Z2375,Z3739⟩,⟨Z363,(R u34 (R u1 Z1666 1) 34),(R (R Z2699 u84 84) u114 114),Z3900⟩,⟨(R u45 Z638 45),(R u98 Z1949 98),(R u57 Z2972 57),Z4046⟩,⟨Z1043,(R u98 Z2160 98),(R u63 Z3270 63),Z1043⟩⟩,⟨⟨Z185,Z1398,Z2472,Z3803⟩,⟨(R u65 Z449 65),(R u107 Z1789 107),(R Z2752 u119 119),Z3924⟩,⟨Z716,(R (R Z2010 u111 111) u119 119),Z3085,Z4095⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2240,Z3488,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1471 u61 61),Z2604,Z3833⟩,⟨(R u79 Z543 79),(R u98 Z1836 98),(R u86 Z2795 86),Z3952⟩,⟨Z795,Z2043,(R Z3123 u128 128),Z4143⟩,⟨(R (R Z1179 u95 95) u119 119),Z2266,Z3575,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z319,(R u96 Z1530 96),Z2652,Z3868⟩,⟨Z590,(R (R Z1900 u97 97) u109 109),(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨Z961,(R u57 Z2074 57),Z3212,Z961⟩,⟨Z1235,(R u45 Z2330 45),Z3639,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1341,(R Z2380 u109 109),Z3762⟩,⟨Z398,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3906⟩,⟨(R u79 Z656 79),(R Z1979 u55 55),Z3003,Z4053⟩,⟨(R u86 Z1053 86),(R u107 Z2205 107),Z3325,(R u86 Z1053 86)⟩⟩,⟨⟨Z194,Z1414,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3809⟩,⟨Z460,(R Z1795 u97 97),Z2761,Z3932⟩,⟨(R Z721 u80 80),Z2019,(R Z3094 u59 59),Z4106⟩,⟨Z1130,(R u107 Z2250 107),Z3498,Z1130⟩⟩,⟨⟨Z275,Z1492,(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R u79 Z550 79),(R u98 Z1840 98),Z2871,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),Z2051,(R (R Z3175 u109 109) u121 121),Z4154⟩,⟨Z1188,Z2275,Z3589,Z1188⟩⟩,⟨⟨Z333,(R u96 (R u86 Z1541 86) 96),Z2656,Z3876⟩,⟨Z607,(R u34 Z1910 34),(R Z2911 u128 128),Z4028⟩,⟨(R (R Z965 u81 81) u84 84),Z2117,(R Z3227 u128 128),(R (R Z965 u81 81) u84 84)⟩,⟨(R u57 Z1245 57),(R u45 Z2335 45),Z3651,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1367 u59 59),Z2435,Z3774⟩,⟨(R Z405 u80 80),Z1746,Z2732,Z3913⟩,⟨Z674,Z1985,(R (R (R Z3016 u90 90) u114 114) u121 121),Z4060⟩,⟨Z1064,(R (R u107 Z2218 107) u111 111),Z3333,Z1064⟩⟩,⟨⟨(R u1 Z211 1),Z1430,Z2511,Z3817⟩,⟨Z492,(R u34 Z1802 34),(R Z2779 u22 22),Z3938⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2026,Z3111,Z4112⟩,⟨Z1141,(R u107 Z2255 107),Z3536,Z1141⟩⟩,⟨⟨Z288,(R Z1497 u95 95),Z2630,Z3854⟩,⟨(R u107 (R u79 Z556 79) 107),Z1855,(R Z2880 u55 55),Z3983⟩,⟨Z924,Z2055,(R Z3198 u61 61),Z4160⟩,⟨(R u86 Z1211 86),(R u45 Z2281 45),Z3595,(R u86 Z1211 86)⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z1568 63),Z2671,Z3881⟩,⟨(R Z614 u80 80),(R u98 Z1932 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4033⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),(R u63 Z3246 63),(R u18 Z972 18)⟩,⟨(R u57 Z1254 57),Z2345,Z3683,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1286 u81 81) u90 90) u121 121),Z2370,Z3735⟩,⟨(R u79 Z346 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2690,Z3886⟩,⟨(R u45 Z627 45),(R u98 Z1943 98),(R u57 Z2968 57),Z4042⟩,⟨Z1023,(R u98 Z2154 98),(R u63 Z3266 63),Z1023⟩⟩,⟨⟨Z146,(R Z1392 u95 95),Z2458,Z3795⟩,⟨(R u65 Z443 65),(R u107 Z1777 107),(R Z2748 u119 119),Z3920⟩,⟨Z703,(R Z2007 u119 119),(R u127 Z3062 127),Z4085⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2235,Z3399,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1464,(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z520,(R u98 Z1827 98),(R u86 Z2788 86),Z3945⟩,⟨Z788,Z2040,(R Z3119 u128 128),Z4137⟩,⟨Z1158,Z2261,Z3543,Z1158⟩⟩,⟨⟨Z307,Z1519,(R Z2645 u119 119),Z3862⟩,⟨Z572,Z1875,Z2898,Z4013⟩,⟨Z937,Z2063,Z3209,Z937⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R u45 Z2300 45) u61 61),Z3633,(R u96 (R u86 Z1223 86) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1299 18),(R Z2377 u109 109),Z3756⟩,⟨Z377,(R u34 (R u1 Z1668 1) 34),Z2700,Z3901⟩,⟨(R u79 Z645 79),Z1955,Z2977,Z4048⟩,⟨(R Z1044 u22 22),(R u98 Z2161 98),(R u63 Z3272 63),(R Z1044 u22 22)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1403,(R (R Z2482 u111 111) u128 128),Z3805⟩,⟨(R u65 Z450 65),(R u107 Z1790 107),Z2753,Z3926⟩,⟨(R Z718 u80 80),Z2011,Z3086,Z4099⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2241,Z3489,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u61 61),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u107 (R u79 Z545 79) 107),(R u98 Z1837 98),(R u86 Z2799 86),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),Z2044,(R u127 Z3152 127),Z4145⟩,⟨(R (R Z1180 u95 95) u119 119),Z2267,Z3577,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R u86 Z1535 86),Z2653,Z3873⟩,⟨Z594,(R (R Z1903 u97 97) u109 109),(R (R Z2907 u119 119) u128 128),Z4022⟩,⟨Z962,(R u57 (R u45 Z2083 45) 57),(R Z3224 u128 128),Z962⟩,⟨Z1236,(R u45 Z2331 45),Z3641,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1363 u59 59),(R u63 (R u45 Z2385 45) 63),Z3763⟩,⟨(R Z400 u80 80),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u79 Z658 79),(R Z1982 u55 55),(R (R Z3012 u114 114) u121 121),Z4056⟩,⟨(R u86 Z1057 86),(R u107 Z2211 107),Z3327,(R u86 Z1057 86)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1415 u32 32),(R (R Z2487 u80 80) u128 128),Z3810⟩,⟨Z471,Z1799,Z2767,Z3934⟩,⟨Z722,Z2020,(R Z3096 u59 59),Z4108⟩,⟨Z1132,(R u107 Z2252 107),Z3517,Z1132⟩⟩,⟨⟨(R u86 Z276 86),(R Z1494 u95 95),Z2622,Z3841⟩,⟨(R u107 (R u79 Z551 79) 107),(R u98 Z1841 98),Z2872,Z3959⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2052,Z3177,Z4156⟩,⟨Z1189,(R u45 Z2277 45),Z3591,Z1189⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1542 96),Z2664,Z3877⟩,⟨Z611,(R u34 Z1911 34),(R u57 Z2920 57),Z4029⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2119 34),(R Z3229 u128 128),(R (R Z966 u81 81) u84 84)⟩,⟨Z1247,(R u45 Z2339 45),Z3661,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1370,Z2446,Z3784⟩,⟨(R u1 Z424 1),Z1752,Z2734,Z3914⟩,⟨Z679,Z1988,(R u127 Z3049 127),Z4061⟩,⟨Z1065,(R (R u107 Z2219 107) u111 111),Z3335,Z1065⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1439 96),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3823⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1810 34),Z2781,Z3939⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2028,Z3112,Z4113⟩,⟨(R Z1151 u55 55),(R u107 Z2256 107),Z3538,(R Z1151 u55 55)⟩⟩,⟨⟨(R u86 Z289 86),(R Z1499 u95 95),Z2636,Z3858⟩,⟨(R u107 (R u79 Z557 79) 107),(R u45 Z1866 45),(R Z2881 u55 55),Z3985⟩,⟨Z926,Z2056,(R Z3199 u61 61),Z4161⟩,⟨(R u86 Z1212 86),(R u45 Z2283 45),Z3596,(R u86 Z1212 86)⟩⟩,⟨⟨(R u79 Z341 79),(R u63 Z1571 63),Z2673,Z3882⟩,⟨(R Z616 u80 80),(R u98 Z1936 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4034⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u18 Z974 18)⟩,⟨Z1273,Z2348,Z3684,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
