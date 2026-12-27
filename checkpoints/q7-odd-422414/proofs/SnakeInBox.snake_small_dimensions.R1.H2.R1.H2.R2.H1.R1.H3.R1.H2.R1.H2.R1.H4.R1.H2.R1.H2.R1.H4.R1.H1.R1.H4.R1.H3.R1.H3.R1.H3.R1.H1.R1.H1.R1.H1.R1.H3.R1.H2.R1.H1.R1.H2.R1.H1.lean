import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 90119) (lf 11745452175) (lf 6510338079) (lf 3539321)) (node (lf 96217938911371) (lf 68723570860061) (lf 129758144512170) (lf 131951865233436)) (node (lf 10330573015638421454856) (lf 14027415695) (lf 139104597410012) (lf 123157785346106)) (node (lf 53328528777241) (lf 14430134471) (lf 3473723) (lf 53328528777241))) (node (node (lf 13355786375) (lf 3959873587) (lf 15101296856) (lf 83572547584016)) (node (lf 5570256915) (lf 12027736542807803314182) (lf 139104396091597) (lf 10604183582)) (node (lf 10671595675) (lf 16174948553) (lf 3227907) (lf 14362124374)) (node (lf 1876149) (lf 53332287234073) (lf 3277139) (lf 1876149))) (node (node (lf 5033287691) (lf 16443154581) (lf 1892455) (lf 9664659472)) (node (lf 117108525703317) (lf 15638012103) (lf 7852417075) (lf 15704342563)) (node (lf 51129505521691) (lf 14430134419) (lf 3375385) (lf 15704342629)) (node (lf 1400875) (lf 14832787611) (lf 3342691) (lf 1400875))) (node (node (lf 918828892453707914) (lf 33539064487963) (lf 66528037642313) (lf 131951596797976)) (node (lf 87421443301523) (lf 5436448843) (lf 1892535) (lf 131953073193006)) (node (lf 10551960966121102983182) (lf 9003002018649834406036) (lf 3309867) (lf 10551960966121102983182)) (node (lf 8633913990596238000266) (lf 16980386013) (lf 3457393) (lf 8633913990596238000266)))) (node (node (node (lf 1335431) (lf 16174669997) (lf 53332690051153) (lf 3391869)) (node (lf 10671480967) (lf 680003) (lf 68727060930667) (lf 10940039198)) (node (lf 17044376608787) (lf 13960298638) (lf 139104597410012) (lf 128655343566906)) (node (lf 319523) (lf 972895731106496662) (lf 3178821) (lf 319523))) (node (node (lf 11208417415) (lf 102816619585683) (lf 7181492323) (lf 10939924496)) (node (lf 14161191059) (lf 15503909063) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 10537361547) (lf 16174948497) (lf 3350935) (lf 131955757547606)) (node (lf 56628003282983) (lf 119311441764505) (lf 3424599) (lf 56628003282983))) (node (node (lf 9597722763) (lf 170427993702422) (lf 1612345848116068390) (lf 10200834072)) (node (lf 17044108140563) (lf 14027399305) (lf 203416228479026) (lf 1335416)) (node (lf 120956816408724) (lf 7852433491) (lf 3408159) (lf 1876088)) (node (lf 32438747488267) (lf 120960373571738) (lf 3457383) (lf 32438747488267))) (node (node (lf 25840603766799) (lf 1414163272303001626) (lf 131957033582820) (lf 10469269532)) (node (lf 118208171548823) (lf 7315529805) (lf 13872528070710125199448) (lf 12214362166)) (node (lf 87421510402190) (lf 52232775721031) (lf 3440943) (lf 87421510402190)) (node (lf 7315365933) (lf 16980353229) (lf 3391859) (lf 7315365933)))) (node (node (node (lf 89070240874630) (lf 1974445) (lf 53332287299617) (lf 3539325)) (node (lf 1187857) (lf 1745097) (lf 68726792478765) (lf 10603749406)) (node (lf 32437539397643) (lf 62128917192781) (lf 8658067569) (lf 14362001475)) (node (lf 1400995) (lf 53332287348809) (lf 3342661) (lf 1400995))) (node (node (lf 1122313) (lf 1482805) (lf 1876069) (lf 9664225296)) (node (lf 12013756563) (lf 1646665) (lf 13577380161132188991568) (lf 14362001443)) (node (lf 102815008776331) (lf 123709085524113) (lf 3514795) (lf 15369764960)) (node (lf 56628003266567) (lf 123709622493337) (lf 3375457) (lf 56628003266567))) (node (node (lf 11476787339) (lf 1499315) (lf 15503777959) (lf 102264782405656)) (node (lf 47832447000599) (lf 1486229663507824650) (lf 8121131061) (lf 102266258800686)) (node (lf 1302559) (lf 14832804051) (lf 3522847) (lf 15436021862)) (node (lf 90068884478223274941366282) (lf 1810525) (lf 3391851) (lf 90068884478223274941366282))) (node (node (lf 9961448974183116652550) (lf 12550815914) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 100615985488007) (lf 15906480331) (lf 2072701) (lf 15369420854)) (node (lf 87421510402190) (lf 12617996333166656897094) (lf 3408183) (lf 87421510402190)) (node (lf 1417357) (lf 123709890928797) (lf 3178869) (lf 1417357)))) (node (node (node (lf 2617434119) (lf 32439284441139) (lf 106390194929471083827036192) (lf 3441023)) (node (lf 1204243) (lf 1876181) (lf 132507057873101) (lf 15369224222)) (node (lf 10404224881745549475850) (lf 15101206733) (lf 8657969249) (lf 16107044931)) (node (lf 1417379) (lf 66526963769429) (lf 3162443) (lf 1417379))) (node (node (lf 109960827576454) (lf 12148170901) (lf 1876195) (lf 15369109520)) (node (lf 86321931657363) (lf 7047094345) (lf 16175177961) (lf 1876003)) (node (lf 12550627467) (lf 5839167571) (lf 3244303) (lf 15033368672)) (node (lf 819750800901554310) (lf 977398781112287384) (lf 3514795) (lf 819750800901554310))) (node (node (lf 13624500363) (lf 1482905) (lf 62129454243913) (lf 10201374744)) (node (lf 47830836371463) (lf 1925323) (lf 138554908639444) (lf 11677769774)) (node (lf 52228882915343) (lf 16443449557) (lf 3309861) (lf 138554169589866)) (node (lf 129205167055019) (lf 53332555702301) (lf 3285391) (lf 129205167055019))) (node (node (lf 9731956871) (lf 33539064504349) (lf 130307900334283) (lf 10469810204)) (node (lf 7896026205551489900678) (lf 14027432077) (lf 14020102025498824900700) (lf 12214796342)) (node (lf 18144022437905) (lf 14564384979) (lf 3522871) (lf 18144022437905)) (node (lf 166029410254886) (lf 139103053717661) (lf 3424633) (lf 166029410254886))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745419407) (lf 6376054815) (lf 3187075)) (node (lf 10671480971) (lf 68723570810909) (lf 129758144315562) (lf 10469965852)) (node (lf 14563877013) (lf 13624729743) (lf 16980541676) (lf 12483076154)) (node (lf 53328528777233) (lf 118211661586583) (lf 3522875) (lf 53328528777233))) (node (node (lf 10134610055) (lf 3691405331) (lf 15101296848) (lf 85771570872336)) (node (lf 5570453523) (lf 14430052551) (lf 139104396091565) (lf 138549069316126)) (node (lf 102814874558611) (lf 14027399313) (lf 3260675) (lf 15369683030)) (node (lf 125356406571170) (lf 66526963769369) (lf 3293523) (lf 125356406571170))) (node (node (lf 2885902347) (lf 1499191) (lf 57731273482279) (lf 138548129792016)) (node (lf 954862087250813074) (lf 13490512009) (lf 203417436569682) (lf 15704809578)) (node (lf 51131384602653) (lf 117661972979858) (lf 3244315) (lf 15705350250)) (node (lf 32438747504683) (lf 14832722075) (lf 3359079) (lf 32438747504683))) (node (node (lf 1171471) (lf 33539064422427) (lf 66528037642281) (lf 10201530392)) (node (lf 118207768879251) (lf 6241755211) (lf 1761463) (lf 11677925422)) (node (lf 10551960966121102950414) (lf 1761367) (lf 3326251) (lf 10551960966121102950414)) (node (lf 8633913991695749628042) (lf 15101304989) (lf 3482023) (lf 8633913991695749628042)))) (node (node (node (lf 1204363) (lf 1433745) (lf 53332690051105) (lf 3416479)) (node (lf 11745222791) (lf 811075) (lf 62129722712141) (lf 95668115193886)) (node (lf 17044376608779) (lf 13960265870) (lf 1056863) (lf 131953878499386)) (node (lf 352291) (lf 1777753) (lf 3195205) (lf 352291))) (node (node (lf 13355901063) (lf 837769598330101922) (lf 106993846205060452603936802) (lf 95667175669776)) (node (lf 10403111059) (lf 14430036103) (lf 9298240007367613317292) (lf 12215148598)) (node (lf 12550643867) (lf 132506252353741) (lf 3416479) (lf 14362280022)) (node (lf 56628540153895) (lf 123709622509769) (lf 3490135) (lf 56628540153895))) (node (node (lf 10403029131) (lf 170427993604118) (lf 1612345298024710182) (lf 10939990040)) (node (lf 17044108140551) (lf 15638143177) (lf 2007157) (lf 16912449571)) (node (lf 120956816408716) (lf 6241853525) (lf 3440927) (lf 16913309820)) (node (lf 58827831894059) (lf 14765670554) (lf 3539303) (lf 58827831894059))) (node (node (lf 25840603750411) (lf 1414163272302936090) (lf 128108541542600) (lf 10940022812)) (node (lf 118207768879239) (lf 7315628109) (lf 1693423836756607080) (lf 117659958689846)) (node (lf 10671571094) (lf 52232775720983) (lf 3457327) (lf 10671571094)) (node (lf 1417387) (lf 14832738461) (lf 3424627) (lf 1417387)))) (node (node (node (lf 1543626759) (lf 1974417) (lf 106390194929471084095537232) (lf 3359103)) (node (lf 10035389081661512728584) (lf 1876169) (lf 68727060930637) (lf 117658348077086)) (node (lf 32437673615379) (lf 62127843418129) (lf 8658067553) (lf 15033172035)) (node (lf 1466531) (lf 66526963769431) (lf 3162439) (lf 1466531))) (node (node (lf 84122371432583) (lf 4094074931) (lf 827491) (lf 117657408552976)) (node (lf 14161240211) (lf 5436416071) (lf 1657395039200706664) (lf 14362632278)) (node (lf 10671579275) (lf 132506252353681) (lf 3547567) (lf 126458870415456)) (node (lf 88859811120682653817520134) (lf 123709622395033) (lf 3408225) (lf 88859811120682653817520134))) (node (node (lf 13624270987) (lf 1499287) (lf 1044962122311188646) (lf 10201096216)) (node (lf 30238650327059) (lf 1679563) (lf 68727597867061) (lf 11677491246)) (node (lf 18144022454295) (lf 16443416787) (lf 3178789) (lf 138553901154406)) (node (lf 102816082665643) (lf 68725987057749) (lf 3441003) (lf 102816082665643))) (node (node (lf 87420906365067) (lf 12550815898) (lf 1630362445917470762) (lf 10469531676)) (node (lf 118208171532423) (lf 13758980237) (lf 68727329366109) (lf 126456051843126)) (node (lf 18144022470681) (lf 12617996333166656897046) (lf 3424567) (lf 18144022470681)) (node (lf 1941677) (lf 139103322218701) (lf 3252619) (lf 1941677)))) (node (node (node (lf 4765048839) (lf 3691421747) (lf 106390194929469984315408416) (lf 3473791)) (node (lf 1812127763) (lf 125358554317000) (lf 139104127639757) (lf 126454441230366)) (node (lf 87421711769747) (lf 16174948557) (lf 3162371) (lf 983107)) (node (lf 1482915) (lf 53332287332377) (lf 3244363) (lf 1482915))) (node (node (lf 1138699) (lf 16443154611) (lf 1908965) (lf 126453501706256)) (node (lf 117108257235091) (lf 7047159881) (lf 16175177937) (lf 1335397)) (node (lf 6862900449933387776138) (lf 12470386349580669698066) (lf 3522833) (lf 138553498501216)) (node (lf 1035927981531652258) (lf 1008925627905540248) (lf 3539297) (lf 1035927981531652258))) (node (node (lf 95118293082253) (lf 12215287960) (lf 62129454243881) (lf 15369175064)) (node (lf 47832447049751) (lf 1663115) (lf 138554908639412) (lf 15369355310)) (node (lf 52228882882575) (lf 14564368533) (lf 3326245) (lf 16107110512)) (node (lf 6862972516324592599178) (lf 68725987057693) (lf 3375473) (lf 6862972516324592599178))) (node (node (lf 96217938927759) (lf 68723570860085) (lf 130307900334251) (lf 15369207836)) (node (lf 7896026205551422750854) (lf 15906611405) (lf 14020102025498824900668) (lf 138550679928886)) (node (lf 53328528793625) (lf 119311441748119) (lf 3359035) (lf 53328528793625)) (node (lf 166029410254862) (lf 139103053652125) (lf 3449251) (lf 166029410254862))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 1843297) (lf 3219847)) (node (lf 11745222795) (lf 581699) (lf 129207784521898) (lf 138548935098396)) (node (lf 972861642219094152) (lf 13960298694) (lf 16980541660) (lf 15369453626)) (node (lf 53328528744465) (lf 14430134423) (lf 3350935) (lf 53328528744465))) (node (node (lf 11208351879) (lf 102816619602099) (lf 15101264080) (lf 86871082516496)) (node (lf 10403094675) (lf 15503794375) (lf 139104127393965) (lf 11677319203)) (node (lf 10537361555) (lf 16175079633) (lf 3293443) (lf 126458199326806)) (node (lf 1368103) (lf 66526426767385) (lf 3342675) (lf 1368103))) (node (node (lf 5033385995) (lf 30239992635415) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 954862087519248530) (lf 14564335817) (lf 203417436569650) (lf 16107044899)) (node (lf 121506572230805) (lf 1744981) (lf 3293467) (lf 16107044965)) (node (lf 58827026571307) (lf 14161633435) (lf 3408231) (lf 58827026571307))) (node (node (lf 17043571204107) (lf 32439015923739) (lf 108807456308923179341512744) (lf 138548666662936)) (node (lf 87421443301511) (lf 7315497035) (lf 15436791990) (lf 138550143057966)) (node (lf 10551960965571011592206) (lf 52232775721043) (lf 3359023) (lf 10551960965571011592206)) (node (lf 1417261) (lf 16980353237) (lf 3506545) (lf 1417261)))) (node (node (node (lf 1335435) (lf 1974447) (lf 53332555800657) (lf 3441021)) (node (lf 11745353871) (lf 11953940565911115726914) (lf 62129722712109) (lf 100066161770526)) (node (lf 32437673631771) (lf 13557612686) (lf 25636634718) (lf 12483231802)) (node (lf 811043) (lf 53332287348821) (lf 3260741) (lf 811043))) (node (node (lf 13356032135) (lf 819754100241744018) (lf 126459139874978) (lf 100065222246416)) (node (lf 12013723795) (lf 15503777927) (lf 1974385) (lf 12482723875)) (node (lf 102815008776339) (lf 123709085556881) (lf 3449251) (lf 138552827412566)) (node (lf 30239724199943) (lf 123709622509721) (lf 3539287) (lf 30239724199943))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 15638257891) (lf 95667712540696)) (node (lf 30238650343447) (lf 8560262142083443769480) (lf 8389599349) (lf 16912769148)) (node (lf 990878240020267148) (lf 7852466261) (lf 3473695) (lf 128658296356966)) (node (lf 58827026554891) (lf 14765605018) (lf 3211625) (lf 58827026554891))) (node (node (lf 25840603750407) (lf 1414162721943142426) (lf 131957033566408) (lf 95667980976156)) (node (lf 100615985488019) (lf 14027432139) (lf 1693423836756607064) (lf 123157516910646)) (node (lf 10671571086) (lf 52232641470487) (lf 3522863) (lf 10671571086)) (node (lf 11611234445) (lf 16980353181) (lf 3506547) (lf 11611234445)))) (node (node (node (lf 2617368583) (lf 131953073684624) (lf 106390194929471084095537184) (lf 3383707)) (node (lf 14026940557) (lf 1745101) (lf 68727060930605) (lf 123155906297886)) (node (lf 32437673615371) (lf 62128917192777) (lf 8658034801) (lf 1876035)) (node (lf 1859747) (lf 53332287348761) (lf 3211591) (lf 1859747))) (node (node (lf 110511187370119) (lf 7852236853) (lf 860261) (lf 123154966773776)) (node (lf 14161436819) (lf 5973286983) (lf 1657395039200706640) (lf 15033172003)) (node (lf 12550660251) (lf 8855446076609772716176) (lf 3383707) (lf 128657893703776)) (node (lf 100617059360903) (lf 1008925627905638600) (lf 3440993) (lf 100617059360903))) (node (node (lf 11476885643) (lf 1499317) (lf 1908841) (lf 117657945423896)) (node (lf 47830836371475) (lf 15772262603) (lf 112434676557187076642734132) (lf 117659421818926)) (node (lf 18144022421519) (lf 14295916693) (lf 3195173) (lf 131957099724906)) (node (lf 129205167038635) (lf 53332555767837) (lf 3457387) (lf 129205167038635))) (node (node (lf 9731956875) (lf 12550750362) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 7896026205551489900690) (lf 14832771277) (lf 68727329366077) (lf 128655075131446)) (node (lf 18144022470673) (lf 12617996333166656798742) (lf 3473719) (lf 18144022470673)) (node (lf 1433647) (lf 123709890863261) (lf 3375481) (lf 1433647)))) (node (node (node (lf 9597689991) (lf 3959857203) (lf 123709890961617) (lf 3506559)) (node (lf 3422740499) (lf 1630279) (lf 139104127639725) (lf 128653464518686)) (node (lf 87421711769739) (lf 14027432081) (lf 3187075) (lf 16912449603)) (node (lf 1482925) (lf 66526426865689) (lf 3342667) (lf 1482925))) (node (node (lf 1812062219) (lf 1482901) (lf 1941733) (lf 128652524994576)) (node (lf 99516339626131) (lf 14027399367) (lf 16175145169) (lf 1876131)) (node (lf 1286173) (lf 14430150867) (lf 3162391) (lf 15435874405)) (node (lf 1035927981061849222) (lf 1008925627771322520) (lf 3162467) (lf 1035927981061849222))) (node (node (lf 112711552966797) (lf 1531963) (lf 66527500755017) (lf 126454038577176)) (node (lf 84023517438318590189256710) (lf 15772246155) (lf 134705476960436) (lf 126455514972206)) (node (lf 10551681742394114621454) (lf 16443482325) (lf 3162407) (lf 138554572243056)) (node (lf 8633913991695816810658) (lf 15101305045) (lf 3408241) (lf 8633913991695816810658))) (node (node (lf 10671497359) (lf 33539064438813) (lf 130307900137643) (lf 126454307012636)) (node (lf 1253401) (lf 14832738445) (lf 14020102025498824769596) (lf 12482797626)) (node (lf 53328528793617) (lf 14564384967) (lf 3391803) (lf 53328528793617)) (node (lf 166029410222094) (lf 9298167940976408625308) (lf 3473785) (lf 166029410222094))))) (node (node (node (node (lf 1204359) (lf 1433773) (lf 53332690051161) (lf 3375485)) (node (lf 96217938911367) (lf 614467) (lf 1941613) (lf 10603487262)) (node (lf 1269787) (lf 114362766901390) (lf 16980476124) (lf 126456320278586)) (node (lf 1335331) (lf 14430036119) (lf 3547567) (lf 1335331))) (node (node (lf 13355835527) (lf 102816485367955) (lf 1859683) (lf 9663963152)) (node (lf 12013707411) (lf 13490512007) (lf 8855504637150434525356) (lf 11678277678)) (node (lf 102814874558603) (lf 15101206673) (lf 3326211) (lf 128657222615126)) (node (lf 30239724216359) (lf 123709622509781) (lf 3359063) (lf 30239724216359))) (node (node (lf 5033517067) (lf 170427993702438) (lf 1612345848116297766) (lf 86871619387416)) (node (lf 1237015) (lf 15638077641) (lf 203417436438578) (lf 16107462768)) (node (lf 86321998758028) (lf 5973385299) (lf 3359007) (lf 16108003440)) (node (lf 58827831877675) (lf 14765670602) (lf 3424615) (lf 58827831877675))) (node (node (lf 25839664226315) (lf 1414163272303001642) (lf 132506789404873) (lf 86871887822876)) (node (lf 100615985504407) (lf 6241787981) (lf 66528306077785) (lf 102266795671606)) (node (lf 87421577519247) (lf 48934106587159) (lf 3408175) (lf 87421577519247)) (node (lf 4094009387) (lf 14832803997) (lf 3359091) (lf 4094009387)))) (node (node (node (lf 1335443) (lf 1417361) (lf 53332555800609) (lf 3473789)) (node (lf 6420178585566483398790) (lf 1679561) (lf 68726792478797) (lf 102265185058846)) (node (lf 32437539397651) (lf 1712209) (lf 8658067577) (lf 138550948364346)) (node (lf 1368227) (lf 66526426882133) (lf 3293509) (lf 1368227))) (node (node (lf 7305658333200028598407) (lf 837769598262853778) (lf 128658163130530) (lf 102264245534736)) (node (lf 14161207443) (lf 1035945575462789254) (lf 62129722695761) (lf 12483584058)) (node (lf 10671579283) (lf 132506252353737) (lf 3482023) (lf 15033213024)) (node (lf 56628540203047) (lf 119311441666201) (lf 3318163) (lf 56628540203047))) (node (node (lf 10403045515) (lf 12282388631) (lf 15504007367) (lf 100065759117336)) (node (lf 47830836387863) (lf 1663051) (lf 8121131093) (lf 100067235512366)) (node (lf 120956816359564) (lf 14564368595) (lf 3490079) (lf 131956831289446)) (node (lf 58827831861259) (lf 14094516378) (lf 3359083) (lf 58827831861259))) (node (node (lf 9961376916589078724614) (lf 102816283967642) (lf 1925227) (lf 100066027552796)) (node (lf 118208171532435) (lf 14832738507) (lf 1693423836756508760) (lf 12214640694)) (node (lf 10671538318) (lf 47834326425623) (lf 3359031) (lf 10671538318)) (node (lf 15906218155) (lf 139103322218709) (lf 3539315) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 106390194929471084095471648) (lf 3408255)) (node (lf 936828446616682632) (lf 1876173) (lf 139104396091627) (lf 10604027934)) (node (lf 10404098780955983101962) (lf 62128917192721) (lf 8658034785) (lf 15435874371)) (node (lf 10773348927599370633250) (lf 66526426882073) (lf 3342663) (lf 10773348927599370633250))) (node (node (lf 83572548509830) (lf 1482931) (lf 958565) (lf 9664503824)) (node (lf 7748434236364146507923) (lf 7047028807) (lf 1657395039200673872) (lf 15033720928)) (node (lf 12550627475) (lf 1728595) (lf 3211535) (lf 131956428636256)) (node (lf 127005338427527) (lf 1008925627905638552) (lf 3490145) (lf 127005338427527))) (node (node (lf 13624369291) (lf 1499289) (lf 66528037642343) (lf 123155503644696)) (node (lf 30238650327047) (lf 15772262603) (lf 139104664330421) (lf 123156980039726)) (node (lf 17044242358287) (lf 14832836821) (lf 3227941) (lf 15704457322)) (node (lf 102816082649227) (lf 68725987057741) (lf 3539307) (lf 102816082649227))) (node (node (lf 87420906365063) (lf 102816283967642) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 7896026202252887867526) (lf 15906513101) (lf 68726792364093) (lf 131953610063926)) (node (lf 53328528793629) (lf 12617996332616565440534) (lf 3506487) (lf 53328528793629)) (node (lf 25841409253391) (lf 139103322218653) (lf 3408249) (lf 25841409253391)))) (node (node (node (lf 10134560903) (lf 32439284424723) (lf 123709823844560) (lf 3539327)) (node (lf 5570224147) (lf 12027664485213765386246) (lf 130307900154029) (lf 131951999451166)) (node (lf 102815008792731) (lf 15101206729) (lf 3195139) (lf 123159664394326)) (node (lf 1876141) (lf 66526963769417) (lf 3162451) (lf 1876141))) (node (node (lf 2885804043) (lf 2007221) (lf 2007269) (lf 131951059927056)) (node (lf 99516339658901) (lf 14564270279) (lf 132506990739664) (lf 15436374118)) (node (lf 33537319477275) (lf 14295916691) (lf 3211543) (lf 15436914790)) (node (lf 7046766631) (lf 14832787659) (lf 3309923) (lf 7046766631))) (node (node (lf 918828891648401546) (lf 33539064487979) (lf 66527500754985) (lf 128653061865496)) (node (lf 84023517546404981246148614) (lf 1679437) (lf 1892567) (lf 128654538260526)) (node (lf 10551960966121102983190) (lf 14832803989) (lf 3211559) (lf 16912449656)) (node (lf 8633859947400709554314) (lf 15101305037) (lf 3441009) (lf 8633859947400709554314))) (node (node (lf 11745239183) (lf 68723570860077) (lf 129758144512202) (lf 128653330300956)) (node (lf 48929945346057) (lf 14027415751) (lf 14020102025498287898684) (lf 117660227125306)) (node (lf 18143888220177) (lf 14564384919) (lf 3440955) (lf 18143888220177)) (node (lf 1360112928808026126) (lf 6510338135) (lf 3506553) (lf 1360112928808026126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d860c4818d088d 0xc223b1c2c50535 0x7ea3b2c30d057a 0x18542e1476780d2) (w 0x1dae30a85468ed3 0x1ce23b6c5fb0ad1 0x19723b7c73308ae 0xc7418447718746)) (q (w 0x1d443b887328ee7 0x1dd62fd85f88ee3 0x1dde2fc85fb0bbd 0x15923bcc3af0535) (w 0x17ec2da477b8c2a 0x13b420c877d8bf2 0x1e0622b84e88eff 0x14323c1c76b0b61))) (q (q (w 0x17d23c2c5350c26 0x185430947878c2a 0x1e2e28685b10f13 0x1da42fa478d8832) (w 0x1da622b8781088a 0x16c43c7c6150af5 0x1d3c18b863a8f23 0x1a7c18b86248f27)) (q (w 0x1e5e29785c88f2b 0x1e242fa47998896 0x15ba3cdc50d0f13 0xb641e347878f0e) (w 0x8c02980108f3b 0xbb617687628f3f 0x18542ed47a18616 0x12dc309c6130f47)))) (q (q (q (w 0xc8c14d47a58a1a 0x1df4276431d863a 0xc04164802e8f4f 0x1eae29985508f53) (w 0x176a3d6c1d90409 0x187428647af8ef6 0x1434299861e8f63 0x178c2a645518aa2)) (q (w 0xa74186454d8ad6 0x1a2c0ec868e8f67 0x1ede072816e8f6b 0x7ea3d0c7a10619) (w 0x1a2c34787b98396 0x1ef6193830a8f77 0x12ca2e1c7a30b85 0x122422b84ef0eee))) (q (q (w 0x15340b047bf8a1e 0x1f060f785028a9b 0x12fa3e1c497097d 0xd3c17647c5864a) (w 0xf341e584210846 0x1f2624b847e8f8f 0x10923e5c2590345 0x182c2d947cd8766)) (q (w 0xc9421245b38c12 0x1f46074816a8f9f 0x1b523e9c0e902dd 0x1baa3eac68b0fa2) (w 0x1f5e0b580e701d2 0x423ecc08d02d9 0x14d430347db8d66 0x1f7e2dc85b68fbb))))) (q (q (q (q (w 0x15ca3f0c32f0849 0x1e0c20b47e38a5a 0x49409480108f07 0x1f9e305857c8fcb) (w 0x1abc3f245498a92 0x1b3400847e98256 0x1fb635b80108fd7 0x16423f7c6af0021)) (q (w 0x1fc62ad828d0a52 0xfbc3f9c31f0535 0x1fd6210842507e6 0x1fca3fbc2a90609) (w 0xd0400847f387be 0x186630c850c8ff3 0xa6c1f983190845 0x1fee3fa83b30762))) (q (q (w 0xfbe1f983ef0535 0xf323fec1f30a0d 0x1de23ffc3e905a6 0x14bc2b543a98752) (w 0x200604187ec8ef3 0x1acc401c0830021 0x3a4400c80107fe 0x20160b6816b01c2)) (q (w 0xf3a403c08d0dad 0x23436a47f98ff2 0xa6a403c80707fe 0x100c39648098632) (w 0x1af4008480b8d46 0x42406c29b0d7b 0x18542b7480f8266 0x92c29885769023)))) (q (q (q (w 0x10fc28045778a9e 0x17ec2d44813887a 0xdd440ac54b0b53 0x169e30a85a6902f) (w 0x1e8c2a348198bea 0x206e3f1854a8a8f 0x186a40ec6ab0021 0x14342b5881f8bc6)) (q (w 0x15b2410c1fd0ad7 0xfa414d456d8a66 0x2096110824c9047 0x1bb437583930df1) (w 0x20a63058608904f 0x5c2298c5310a9d 0xf7414d454f811a 0x20b6041816c9057))) (q (q (w 0x68a417c2070345 0xa32418c7230d66 0x64c13848338b12 0x10fc28148358322) (w 0x20d43e58837887a 0x1d2c36681a2906b 0x20ee12c88351073 0x14a60cb85290ab5)) (q (w 0x156e29585e9098d 0x5aa41ec0af0795 0x2106096883f81c2 0x210e20183ff0d29) (w 0x1bfa422c1eb04e1 0x5c2423c70107fe 0x15c2424c1310102 0x1e9c20d484b8fce)))))) (q (q (q (q (q (w 0x213611082688f4f 0x3b4427c12f02d5 0x214e1f083ca90a3 0xc2a0aec81b02b9) (w 0x143c39c481b8546 0x145c35048558a26 0x146439c48578d2a 0x145c37c48598a2a)) (q (w 0x20bc36b485b8dda 0x15ca417c6b70e62 0x100c36a476d8eda 0x14c047485d8d16) (w 0x1c8a42fc30b060a 0xf1a430c6990806 0x100c395486385b6 0x170c25b48658d42))) (q (q (w 0x219e35380108b87 0x2941af81450189 0x1c7c2008692814b 0x100434d40c59086) (w 0x10a434e41458e66 0x1004214873490d3 0xf6c20d486b90d2 0x21b634a86670d46)) (q (w 0x21be34c84010e61 0x21c635b84010d11 0x21ce39985170ea1 0x1c1c34d810d0cf9) (w 0x18762dc861c90eb 0x1d6a43bc55102c5 0x216642c87370a2e 0x178243cc22504e1)))) (q (q (q (w 0xe4c37145e18a5e 0xb3243ec6d510f7 0x12aa43fc32108ce 0xcd2440c43d05ee) (w 0x1fb2441c291052a 0x1094099830b0056 0x22160b7816d0156 0x13b2443c23f04b5)) (q (w 0x14b42fc8889899a 0x122428584b50bbe 0x17e61ff8739072e 0x17d4445c6150b9d) (w 0x394070880e911b 0x195c447c16f02da 0x23435b8739072e 0xc2a448c84307fe))) (q (q (w 0x1adc4474893855a 0x1efe3df8732912b 0x1efc15283bb1109 0x195c2fc830f0616) (w 0x1ce41b18891112a 0xeee42183ff011a 0xa4102820903c1 0x2ac099813501ee)) (q (w 0x5bc0b6888f04a6 0x210c04683bb0e6e 0x1cd439d86b706c6 0x72c135420987fe) (w 0x1c0433b83bb8502 0x17e608381350242 0x22223dfc19d04b5 0x15ec1cb85350bea))))) (q (q (q (q (w 0x5b444785f90cae 0x1adc39c88430a16 0x82436b87350e76 0x9cc380420987fe) (w 0x14d42b782490442 0xe5c26684ed0bea 0x38405686ed0cae 0x1ce428580c704a6)) (q (w 0x17e6421812f07fe 0x22161678337079d 0x173c2f384770986 0x4bc2fc816a9113) (w 0x1cec10480891002 0x8261b1884307fe 0x17e614e83370711 0x9c413a80b10459))) (q (q (w 0x22562fd85ea9123 0x6bc39b820d0dad 0x15c427582470ede 0x17a429a852b0bea) (w 0x10a428584c50bce 0x1cec26687350e66 0x1e8c2e748978e72 0x1dbc23987a38966)) (q (w 0x77c10687370912 0x9cc13881c100aa 0x1efc39a86b70a16 0x1cec39a87330852) (w 0x225c1108701042e 0x1c7c27186ed09be 0x21143e5476f8412 0x85c11087010ede)))) (q (q (q (w 0x137c39886b7112e 0x82438f84e30dda 0x185630a85e68edf 0xc323e5c33d0711) (w 0x13f2422c3cf0702 0xaac0174897899a 0x22660448010805f 0xb4c18183a90711)) (q (w 0x226e1a080e3079e 0x227624484570961 0xc8429a869f0bb6 0xcf4261829b0bce) (w 0xc2c1c4830f066e 0x133428582ab01d6 0x4ac13b489f8752 0x70410b82210d1e))) (q (q (w 0x173c2f38477098a 0xe8c27685f50a6a 0xb3c169889f0c8e 0x1a3428582ab061a) (w 0x228620084cd09c6 0x13e4238888b0c0d 0xc2c190869f0912 0xf441f3829b0546)) (q (w 0xb4c00883410796 0x1f9442282cf05b6 0x21c4437850b1142 0x31426684df028a) (w 0x9dc34748458802 0x13140e082170442 0x14d42e785e708ee 0x191c1d184ed0bea))))))) (q (q (q (q (q (q (w 0xb3c16d80111136 0x1004271868d0a16 0xc8444e869e9137 0x142c17a830f0536) (w 0x22741c0885e913b 0x1d404285350bb6 0xcf426180110bce 0xf3c1e683370682)) (q (w 0x100426687e51136 0x130c30a85da90bf 0xc1419b833d113a 0x185626683cf079a) (w 0xa6a44ec56503f9 0x11541c482cd067a 0x17d427684eb0716 0xb4c180889d0a6a))) (q (q (w 0x15c244ec0630a16 0x91c450c5e90c16 0x4ac3478221098a 0x1a2c0d7889d0c2a) (w 0xaac045801d0046 0x21c4437884510be 0x137c0a284e30d1a 0x211620080c5099a)) (q (w 0x70442fc21704e1 0x159c2b881ff048e 0xff2451c5e90a56 0xe241e3835705ea) (w 0xc1445184c3066e 0x1c15580230276 0x6bc031804f011e 0x228e06284df028a)))) (q (q (q (w 0x185630a8381079d 0x13f43eec7dd0bcd 0x142c1108281098a 0x1e4451868a914b) (w 0x21c402780110116 0x199c452868f026e 0x1a8c06284e30d1a 0x229e155830c9147)) (q (w 0x4dc45181390022 0x514438886f0c2a 0x199c452868f09be 0x314271868d099a) (w 0x1df420d46158d46 0xe8c0c087a69147 0x227c1858647061e 0x1004266850b0556))) (q (q (w 0x2b413947a787b6 0xf2c1fe83570712 0x1e9c00881370682 0x185416d886f05a6) (w 0xf6c452868f10e2 0x133434e88450cce 0x137c0a288690d42 0x1a8c06284e30d1a)) (q (w 0x1a7a44fc76f0802 0x115c454c487097e 0x181c27584f908aa 0x13142f385350bea) (w 0xe1c17f80b7042e 0xf2c1fe835f113e 0x1e9c0088341026e 0x1a3c438886f0a16))))) (q (q (q (q (w 0x138c34684cd114a 0xf6c30a82d305b6 0x21a435188450cce 0x1a7406284df028a) (w 0x1e9e3b784010d42 0x227e00381371135 0x7434581af1139 0x227c008879f0116)) (q (w 0x185416d87a70606 0x199c1ed88a50d1e 0x51443484cd108a 0x1a7427184df0d1a) (w 0x31443788710d46 0x763b784010d42 0x1abc33583db1149 0x10a440281350242))) (q (q (w 0x1afc361825b099a 0x1dbc008819b0d56 0x138c00e80890106 0xd5c1c4461589be) (w 0xb4c18183fd0f3f 0x4bc1a083cf0796 0xff600e861501de 0x3bc1fe811b02d5)) (q (w 0x13ba1fec01d0c2a 0x115429a86158bea 0x8540fd84bf0aca 0x9dc25488470396) (w 0xf3c0ef82d30602 0x94c05780ad0f7e 0x1f404680630a16 0xe8c40387270d66)))) (q (q (q (w 0x4bc402876f0caa 0x1c8c04180890fb6 0x4bc0b5801d0412 0x20c04483fd0fb6) (w 0x5b21fec01d0412 0x3bc00847a7826a 0x5c416d884581e6 0xc3c185489d879e)) (q (w 0x229621e84a8913f 0xc3c13587910835 0xf6c0c081cb0502 0x19d4423830b0daa) (w 0xac01482050e4e 0x1efc00881e101e6 0x41c09a81330242 0x5bc0b682530156))) (q (q (w 0x7410483fd0a16 0x96a3b7c76f0746 0x1e460cd86b309c6 0x5b405580f3101d) (w 0x8dc139480f82de 0x17de41485f69157 0x1e443b7880f0ca9 0x1dbe00e820907fa)) (q (w 0x223c0b780e90d65 0xff400e82090ede 0x1b36366880e87fb 0x1fac3b7c0ef109d) (w 0x1cb436680830112 0xff600e820907fa 0x224366c76f0021 0xe1444e47918106)))))) (q (q (q (q (q (w 0x1e44407484f82e2 0x741fe86c90e56 0x9dc37f401d8412 0x91c0e081cb042e) (w 0x8262b2856f03fe 0xff60ff876d048d 0x9ca3c8c2210396 0x2276421888f826a)) (q (w 0xc2a986030a35 0x7140e688ad832e 0x73626784ec838b 0x22be347807d0c5d) (w 0x1a82458c3a309d9 0x182c2f448b3899a 0x22de077816a916b 0x23404486a70d99))) (q (q (w 0x228412446cd8106 0xdac12448b9898a 0x14ac2fa857109da 0x142c2f385e90a6a) (w 0x9243c384ec9177 0x22ec263836d06ca 0x223c37f436d8a16 0x5aa3c3c3ff018a)) (q (w 0x201432a48bb818e 0x1cb4266872a900b 0x22fe0e581fe917b 0x5aa460c229111d) (w 0x228412648c381da 0x182c2e248a1898a 0x133439c48c58bd2 0x23262b381fe918f)))) (q (q (q (w 0x232e3a884df0e55 0x2b445082210f0d 0x20c04487db018e 0x1e1e0b580c507fe) (w 0xa450c8b30d45 0xaba28dc51d0a36 0xc24270851d857a 0x2c16d80f7061a)) (q (w 0x3b400848b3800a 0x4840b648cd81e2 0x23461d1841a919f 0x7822e2c7e70b89) (w 0x1772469c205040e 0x22cc0b845dd9052 0x4bc41e81709167 0x22ce09988b2907b))) (q (q (w 0x1fb246ac4cd098d 0x147418448d7825e 0x10a423b451d861a 0x236e305856691b3) (w 0x22cc46648dd8afa 0x88412448b381ce 0x63c0c8820491bf 0x6ea469c8d311c3)) (q (w 0x72c37141bb831e 0x1641e748e38e1a 0x239e169830c91cb 0x4ac3f2808b03b5) (w 0x102420383cd10da 0x181c27c83d10816 0x1a84266850b0b62 0x11fc0f784870d46))))) (q (q (q (q (w 0x10b416c848500a2 0x137c43788710802 0xa6a203c01d018a 0xc1425584098642) (w 0xf341c0833d05f6 0x2ac008440b879e 0x884136486d8046 0x23ae0d781fe91d3)) (q (w 0x15942bd88e90f6a 0x1a3403184070a6a 0x41c0e0814509c6 0x11fc24281ef0816) (w 0xb6426f8871085a 0x3144378401003a 0x14ce2998582880f 0x1a3c2c1c61111d2))) (q (q (w 0x441e8813709f2 0xc341c082ab078e 0x102c083840700aa 0x133424381ef0382) (w 0x1a34350847f090a 0x138c26f82d9085a 0x31443788710d46 0x101e200801d0a16)) (q (w 0xa0423f848709fd 0x1cb433a842d07b6 0xc3415582ad0e46 0x48400883ff0a16) (w 0x1846203801d025e 0x142c1ed828109f9 0x15416c86108f6b 0x14d43038191003a)))) (q (q (q (w 0x10b423f46118af6 0x110442782d90e46 0x13fc26684871196 0x142c1ed82810f6a) (w 0x213c33a47b587fe 0x1ed4427872c91db 0xffc00e88cf11da 0x181c0c88611080e)) (q (w 0xf3a308c57b0a6a 0x2243fc47b585b2 0x1440c8801d05b2 0x213e20386110ff3) (w 0x644427812f1131 0x213e203861100a2 0x7bc262842708fd 0x7d416c81db117a))) (q (q (w 0x101c1ff801d100e 0x17ac110825d0322 0x1844028857f0a5a 0x1fe42034611909e) (w 0xe1447280108ff3 0x5c407980ef109f 0x1fe60c884070ff2 0x5ac472c0af0685)) (q (w 0x23b61e783cd06a2 0x23a408387f905b2 0x704203801d0c22 0x1fe6057816a8c23) (w 0x1bfc16c813511d9 0x23b620383ff003a 0x23be2038611116e 0x213a478c16b080d)))))))) (q (q (q (q (q (q (q (w 0x23b447788f101e6 0x213e20381910c22 0x4416c8089114d 0x744278055025e) (w 0x64430888ed080e 0xe8c45188b08c23 0x4404688a6909f 0x4d402a812f03b6)) (q (w 0xb6423f81ef0816 0x138c26f86f1085a 0x83444048a38322 0x76c046830911df) (w 0x7bc476825d00aa 0x1bac270842d08fe 0x228c16c87230322 0x7430883ff080e))) (q (q (w 0x3b42a781da91e3 0xf341a883430016 0x11fc0f788f1079e 0xb6412e84e1085a) (w 0x228c39188ed0dd6 0x101c1ff801d0c22 0x6bc22546118322 0x181c1e884f89147)) (q (w 0x179c0978535079a 0x88404484c51002 0x113c45e86eb061a 0x109c216848709c2) (w 0x23b416c84850906 0x142c39186b30e5a 0x101c30883ff003a 0x65421c842c880f)))) (q (q (q (w 0x22f616c8484889f 0x7420384df089e 0x2240b744078c22 0x23b61ed84f88c23) (w 0x85c11082770e01 0x15402b848491e3 0xf4419b879c91e7 0x181c2f584fd098e)) (q (w 0x15ec2bf85350a5a 0x74285822104d2 0x76a47ac4070e76 0x121423f81ef11de) (w 0x113c16c80890612 0x101c35b801d09c2 0x1bb446388f491df 0x19dc3f6828111de))) (q (q (w 0x4bc09081330e02 0x41c203873b026a 0x1c042c184f891df 0x1fb41e3813707a2) (w 0x41c28582ab0702 0x138c376873b118e 0x121c24281c111e6 0x101c22782d908fe)) (q (w 0x7447780c509be 0xcf43cf83c68b07 0xbdc44083210536 0x160c186830510da) (w 0xb64242847f03de 0x31426f844f11e6 0x1cc435b801d11de 0x7bc2054583880e))))) (q (q (q (q (w 0x113c16c848508fe 0x23c4376440b89be 0x160c205479f89c6 0x21b6203801d0e62) (w 0x220602880530909 0x20043fcc7f9079d 0x21b4062808905b2 0x2392436c583003a)) (q (w 0x102c06248c7870a 0x160c2038731003a 0xf341a888c6880f 0x101c0b883cf0817) (w 0x7416c858310da 0x101e18b84b6803b 0x1c022c1c4cb0a01 0x132c282486d8442))) (q (q (w 0x23964258246918f 0x23be32384010cad 0xffc39584e30df1 0x18c0fd48f18e72) (w 0x1bb4200868c91eb 0x76c043801091ef 0x21140b58135025e 0x64424e880f00a2)) (q (w 0x137c227848508fe 0x23ee11084c891f3 0x10b247ec4e10859 0xa8c19a48ff832a) (w 0x208a480c30d0612 0x240e1e3882387ca 0x241609b8341079d 0x126c1e383e50535)))) (q (q (q (w 0xc3423f83810546 0x31443784df11fe 0x1fb2483c2d9003a 0xe1c01587db07fe) (w 0x4cc097830d1213 0xb64483816d02de 0x1fe609787f8920f 0x7404488f91002)) (q (w 0x8b2400c90705b2 0x22c0ed8273046e 0x21c41e783410022 0x241c242805109c6) (w 0x21bc47f847f093a 0xb6440080c509be 0x8fc26e48f9803a 0xb141c483c10a0a))) (q (q (w 0x8c18283351106 0x125c48382ab00f2 0x21bc47f847f0936 0xb6440080c509be) (w 0x42485c8f9003a 0xb141c4490d90e2 0x243e14d82a3060a 0xd0405583c707ca)) (q (w 0x126c47c890b121a 0x23fc242847f00a2 0x2004062886f09be 0x200600e82d9120e) (w 0x23e60ce84dd0f81 0xf1c09b83e503c2 0xd6426e48ff879e 0xe240ce87c1120f)))))) (q (q (q (q (q (w 0xd0409b80ab03c2 0x23e410081de9217 0xc0c48583cb07ca 0x21bc400801d11fe) (w 0x23fe062834110e2 0x23fc485c13704e9 0x1f941e54911921a 0x57412447e587da)) (q (w 0x38c1c4415d819a 0x4340ae49138752 0x19dc3cf817302bb 0x138c37686950e02) (w 0xc422a82cc8f3f 0x15042fa810109de 0x884124856f0a6a 0x189434783a30306))) (q (q (w 0x100434686a10cce 0xf2c1f2829b0f3e 0x142c1c480c70156 0x244c47784e3003a) (w 0xc6062886f0682 0x106c23883171151 0x14d429585b10ba2 0x1004285856f0ae2)) (q (w 0xc5c106869e8203 0x100428585b10836 0x167c3018552859b 0x13240e3833b032e) (w 0x14d42e785e708ee 0x40412381ab059a 0x1344267829b0596 0xf2c44d83d107ca)))) (q (q (q (w 0x1a1c34b838b059e 0x199c0c186a10d22 0x138c34682210fca 0x129c28341018802) (w 0xf0c3fe820d059b 0x1a74312868f0202 0x21ac43788430802 0x31440084df028a)) (q (w 0xc04169801d10e2 0x8840ae410180fe 0x1a54380867702e6 0x23bc080815d8dda) (w 0x18c00e88710fca 0x1e42080c0c509c6 0x4040184541835e 0x1a3c2a0868b00fe))) (q (q (w 0x574200869d0d1a 0xc0c488891311de 0x21bc40082d30602 0x18c26f814509c6) (w 0xd043f288ff0132 0x74438890d018a 0xf941f4890e8063 0xc41e783c70156)) (q (w 0x31400e890d0682 0xfa43b1403190de 0x4061e3830507ca 0x1a3434785410d15) (w 0x5760ae84010d3a 0x8b40ce81df04e9 0xf0c1f6815d04e6 0x138c4388801003a))))) (q (q (q (q (w 0x57606284df028a 0x22442e7c23b0a09 0x7bc0ef45e784e2 0x2004348c5070bce) (w 0x23bc0ae84e310e2 0xaac08082d30752 0x1c045801d10de 0x3141bc80630062)) (q (w 0x90402f814e8f3f 0x1e42828907033a 0x5741e5879f0276 0x40416983a911de) (w 0x22c00e886f0556 0xde40318031000e 0x236c2f44101818a 0x8840e584c911d6))) (q (q (w 0x1a34347868b02bb 0x57436b42418d3a 0x100439a86ed0e02 0x160a0aec86b0482) (w 0x77a120c4c3090e 0xf0413a479f91f2 0xcf40ae879f0bce 0x8c0808389066e)) (q (w 0x7401882ab0116 0x138c438886f1002 0x18c06284df028a 0xcdc13a815c8063) (w 0x1440428053079e 0x20040318031009e 0x31426f814509c6 0xefc3cf85e68063)))) (q (q (q (w 0xe0419e830d05b6 0x1004345410189c6 0xf44463415d8dae 0x17d420d88b10783) (w 0xf2a2f3c3a30b62 0x24341f287e5826e 0xb4c15182ab0536 0x31400e83090616)) (q (w 0x2432421c03110de 0xea4489838901d6 0x21bc06282d305fe 0x4dc155890c9123) (w 0xc406283cf061a 0x9d41f2879e9137 0xf0c348479f8796 0x404271889b0f3e))) (q (q (w 0x31443788710062 0xf3a348c01d1002 0x404348813905b6 0x21bc0628801003a) (w 0x218a080c03110e2 0xc341c082a31046 0xa8c411469185b6 0x1efa44dc30d078e)) (q (w 0x1a72454c0c509c6 0x140a477c7350802 0x7445484a7110e 0xc2c19084e31002) (w 0xa6c01880c50546 0xc2c44882d310de 0x1a441f2829b0546 0x21bc018889b05a6))))))) (q (q (q (q (q (q (w 0x1752448c01d018a 0x11dc2c085e38bc6 0x1c04454c1cb11d2 0x1004454868e91ff) (w 0x22441e5810711fe 0x21bc00e889b059e 0xc426f814510d6 0x23bc06284e311ee)) (q (w 0x406080815d1002 0xb4c14d81bb0f51 0xcf4186830b121a 0x4041c283810682) (w 0xc434884df09c6 0x40600e80c510de 0x51614d83210599 0x67426e81f30a01))) (q (q (w 0xcf41df830b028a 0x720a2c2d30702 0x12ec253415d8a0e 0x21bc169815d059b) (w 0x57600e87fd1002 0x210c15581bd11a5 0x138c438815d0616 0x4040a2869109be)) (q (w 0x2004062886f0062 0xa40de415d803a 0x8ec26e47a9840a 0x129c0f082730a06) (w 0xc841c487a911f2 0xa6c151830b05da 0x5140ae83e50786 0x138c438880105a6)))) (q (q (q (w 0x21bc018869109be 0x406080801d018a 0x40418683811135 0x74062886f0062) (w 0x4bc35e889a8063 0xe1c0b883810266 0x15410240c58556 0x720a2c8d30203)) (q (w 0x23a2062c031018a 0x6bc0e5844b0b8a 0x238435386af0852 0x4436186ab0d7e) (w 0x138c40082ab026a 0x4bc083829d09be 0xe1c0b880c500ae 0xd6428240c58062))) (q (q (w 0x7861c482ed02bb 0x74409803101e6 0x3141e183c50616 0x4447088668b8b) (w 0xc402b812f0b8a 0x22a4357880e8b8b 0xc409a81070b8a 0x21140f045c5859e)) (q (w 0x1714407c6c303c3 0x7440980311002 0x15c1e183c50616 0x1afc0f045c5818a) (w 0x204c01884df0852 0xf0c1e2830b003a 0x203c2e280c500ae 0x7440980311002))))) (q (q (q (q (w 0x15c1e183c50616 0x1aac0f045c5818a 0xf14409830b0b8a 0xc400e80570786) (w 0x14020f0c0c509c6 0x7840b645c5890e 0x182c2e841e18062 0x3140f0830c901f)) (q (w 0x7861a98504818b 0xf1c41e88438686 0x74391886b9046 0xc3418482bd0062) (w 0x1cc4435486f818a 0xc2415e886f07fe 0x314018801d061a 0x24240b7803090d7))) (q (q (w 0x21ac16d8031107a 0x21c6282801c90df 0x141a448c3530685 0x74437830b0976) (w 0x141c0f984a690df 0x2004169873110de 0x21be43583ff003a 0x21ac43783c302d9)) (q (w 0xc84185486f8062 0x8ec16685029153 0x2424185822d033a 0x200400e8273015a) (w 0x22cc39182db05a6 0x21ac359813502e2 0x2386062886f0062 0x23be07280e10021)))) (q (q (q (w 0x179c0e588d91195 0xc2c469830f0daa 0x142c00889090052 0x1c9c38f82cf003a) (w 0x195447088471002 0x21ac16d86b311de 0x14d4062886f0062 0x15c429585d10ade)) (q (w 0x23de21488ca91b3 0x121c28184cb1162 0x17d4285847508ee 0x14ac2e8856f0a6a) (w 0xc3c2f348f98ae2 0x110415288cb0616 0x7040e586d50f52 0x236441e882311f2))) (q (q (w 0x1c7c167801d0a16 0x211c39188010e4e 0x23bc32a88b311c2 0xc443582db0d66) (w 0x15bc29a80c510de 0x179e0b680308adf 0x19d40c0856f11bd 0x1bac32a85e70242)) (q (w 0xc406388b311de 0x1acc38f886b05b6 0x314470884710de 0x15be2438506818b) (w 0x31601880c502dd 0x174e2f585fb0ba5 0xcdc24384c308e2 0xf341e58507059e)))))) (q (q (q (q (q (w 0x23dc0d787868bcf 0x1c9c38f88f11196 0x4409788071002 0x31404186b30112) (w 0x14cc13345eb8062 0x1ea623384be8f0f 0x5aa3d7c7af03f5 0x10bc229486b919a)) (q (w 0x6bc39282a508ce 0x14d43948209034a 0x22c442785f5062e 0x1c9c40380630a16) (w 0x224008812f1002 0x1c7c0c280830d66 0xc4062807d0c66 0x1c8c41183d10bd6))) (q (q (w 0x17d4276484f803a 0x72c444853510df 0x230439288470852 0x142c42786eb09c2) (w 0x4bc40388010e4e 0x20c35980890022 0x17ac1d18031018a 0x21fc39245eb8e3e)) (q (w 0x179c01b84a70852 0x137414d83b7033a 0x141c2828303067e 0x1c9c2f583cd0796) (w 0x1ffc03e87231002 0x1acc0448011025e 0x7401880c50106 0xdc43f45e781fa)))) (q (q (q (w 0x69c0d681c4806f 0x14d42b2820903f6 0x1ca418b841b0b62 0xf9441183b7006e) (w 0x74285887107a2 0x1c84393880700c6 0x4bc04c86b10e22 0x3f404180890022)) (q (w 0x31403e8633030a 0x179c26884cb0062 0x2004391871f0746 0x1c9427086eb0d66) (w 0x208c1e640379196 0x1c9401b8303054a 0x440978723003a 0x31404186b30112))) (q (q (w 0x1fe400840378062 0x31404186b30112 0x236c2e842098062 0x1bfa1dbc47703f6) (w 0x201c0e081cb04ea 0x4409788010e4e 0x31404186b30112 0x10a4393441b8062)) (q (w 0x1baa2f3c0371002 0x14ac2b388eb10d6 0x106c2f384770ba2 0x18c01b8209059e) (w 0x4bc40388010e4e 0x20c35980890022 0x4bc4028031018a 0x1acc04180890022))))) (q (q (q (q (w 0x9d201bc0c50062 0x6bc0fe4209826a 0x1aac04188988837 0x31440180308bcf) (w 0x1aae09a82768bd7 0x1abe01881930d5e 0x31401880890bd5 0x22dc01845eb8d5e)) (q (w 0x1abe018812f006e 0x8b2359c35d0a0d 0x77c09a8273033a 0x138c0c8805103c6) (w 0xc444c80c483c7 0xf3c1c2816a8ff3 0x314018804f00a6 0x1b0c2a086be9007))) (q (q (w 0x78c2f588030ff2 0x20040fa86af0bce 0x138c06280630062 0x167a0f1c03709be) (w 0x167e2c485418c06 0xc401b81e30d99 0x11042724037818a 0xdc1b1824303c7)) (q (w 0xede16783b68bcf 0x4bc0318337079e 0x230442381cb0852 0x22400885e70dda) (w 0xffc39a86b70106 0x3141b188071002 0x23d22f5c031006e 0x1bb446088470396)))) (q (q (q (w 0x20c04480110bce 0x20041ff87350d6e 0xdc0628363100e 0x180c2cc46af8062) (w 0xa3416885890b33 0x121c26585028b13 0x17442f484730986 0x17ac35785670a56)) (q (w 0x230442384290396 0x1cd400e85e70dda 0x1adc00888071002 0x31404183ff0112) (w 0x1746018803706c6 0x7444e80b50f3d 0x201c0fa87311002 0x22435b8011025e))) (q (q (w 0xc41b180c50106 0x114a2f3c03707fe 0x13bc4118455054a 0x694265836b0a0a) (w 0x8843c8836d0492 0x17d42b985e7108e 0x15942b485350a5a 0x201c031801d0a16)) (q (w 0x1cc4400842f0e6a 0xd8c06286b70e72 0x174439984e10dda 0x7ec01b83ff0062) (w 0xd8c062880700c6 0x211a00ec0370062 0x200439a81cb0bce 0xc41b180c5100e))))))))) (q (q (q (q (q (q (q (q (w 0x7600e803707fe 0x1094018c3dd0fe5 0xc9420f40378842 0x2240468866818b) (w 0x5ac027812f06d7 0x2243db436d82de 0x159624484fe8a5b 0xe9c1d582d30535)) (q (w 0x174624484b48ae7 0xc322e3c5fb0b8d 0xf7c14d45e78552 0x17ae1ef83c68bd3) (w 0xc122fdc3570535 0xbbc1e546af8546 0x1b3623584be8d6f 0xa6a3c8c3590535))) (q (q (w 0xa6a3cfc3a70756 0xf7c3cf47b7857e 0x7e422184728fe7 0x176c2b385d50966) (w 0x160429a852b0a5e 0x1224135857b0afa 0x14ae0e5850b0502 0x13b2297c3dd0bd1)) (q (w 0x15ee2668535872e 0x11c22bec84b0491 0xb6418242418482 0x175618f88088b03) (w 0x423fcc08d0619 0x8842be464b8c96 0x111a400c8e90afb 0x142c22b81af0b86)))) (q (q (q (w 0x200e2ea84228b87 0x5b2197c32f0535 0xbd4210480580e6 0xa541dc8807884a) (w 0x129c2804809851e 0x5ba423c29b06b2 0x1fc40cb484b8156 0x108c16284208fe3)) (q (w 0x21ae1ac8500909f 0xd0a438c34f078d 0xc5c20c487f869e 0x2266041816e9113) (w 0x14122f2c5b90bc9 0x1a4316489d87c2 0x1adc1e748b38d9e 0x100c067815e8d6f))) (q (q (w 0x232e19684229183 0x1e26286878909d9 0x1e2c20a48cd899a 0x10b626f842c91b3) (w 0x11c2254c2fb0951 0xec414d48db8912 0xcac19748e18766 0x12fc0f984a8865f)) (q (w 0x23a611d82708953 0x1912477c10d02bd 0xc22478c62102ea 0x11fa47bc057009e) (w 0x17942db48f98936 0x116418a84b08b6f 0x36c40b815e8bcb 0x1a2c08e866c902f))))) (q (q (q (q (w 0x193247fc17b0302 0x18742d5490982f6 0x24361ba861d8a1a 0x2362487c6170a19) (w 0x182c30b491187b6 0x13e4304c50d0c12 0x16462c8828c8c17 0x172230bc60709f5)) (q (w 0x115c222850d103e 0x16e42d545c98dc2 0x16e606d890c8b57 0x9b440fc5330c3d) (w 0x1ddc258490d8a1a 0x161c2bc49138f02 0x1434124861f0af3 0x12c248bc0d1122b))) (q (q (w 0x9c1824919861e 0x246e19280278612 0x1a2a48ec5790499 0x9c157491f80fa) (w 0x1e6c3c042af860a 0x248e06d815e9243 0x249617d82f7083d 0x1112309c6130a19)) (q (w 0x16a41b9492788ae 0x177427c45b58b6a 0x242434545dd8962 0x4442280e31213) (w 0xb5c2f546a78d4e 0x163e2c7828c8bd7 0xa32422c1770829 0x4e41e7459f8b3e)))) (q (q (q (w 0x207e40f850c9253 0x1b72495c0db0491 0x207c13445c98b92 0x1e741ee86d6903f) (w 0x1b3a1ffc6d507fe 0xd5c212492d81b6 0xf743ce492f8846 0x6e60c781b89263)) (q (w 0x137226cc43f09b1 0x65421744dd887e 0x8b60c9822c885f 0x7720edc19103b5) (w 0x6440ef41dd8322 0x6f60c781bc83bf 0x136a117c193045d 0x64c11544db887e))) (q (q (w 0x129e21e84a68457 0x11b2234c43b08d1 0x10f4255446d8876 0x11ae21d846a8957) (w 0x241a1b5c08306d5 0x65447e4907887e 0x10b60ca842c91fb 0x1e020e8c18b03a1)) (q (w 0x10d423247818a2a 0xa1e14382d088cb 0xcea168c43709a9 0x6240d9433b8512) (w 0xa8614282a08367 0x10aa14fc285053d 0x145c458442b831a 0xb3621e82cc89ab)))))) (q (q (q (q (q (w 0x22223b4c5150ed1 0xfc421048898a32 0x7160c581c49163 0xa292c5250005) (w 0x147c00145278a4e 0x148629080028a3f 0x65a001c5230005 0x15540cb45238aa6)) (q (w 0x15562ab81968aa7 0xa320cbc559032d 0x163414645578b16 0x156630f850c851b) (w 0x14ea286c61b0a19 0x180c2de453b8b0e 0x162e30185928b0f 0x157229ec6030a79))) (q (q (w 0x181428f455d8c06 0x154e30285528a3f 0x14822abc6050aad 0x17cc2aa45218be6) (w 0xe2ec80028aab 0x1512146c5d90519 0x16bc2d145458b5e 0x14962d785248b1b)) (q (w 0x158a2c7c5af0b1d 0x161429345638b0a 0x63e0c780108a4f 0x420cdc19b0021) (w 0x61c0084195832a 0x6460c88010830f 0x420c9c1930021 0x1aec00841998332)))) (q (q (q (w 0x164e34480108b0b 0x422d1c6bf0021 0x19ac00845af8d8e 0x176636480108b7b) (w 0x422f9c6c30021 0x240d140118c52 0x3600681a28013 0x10aa007c00f0345)) (q (w 0x10ba0d1c4330516 0xbdc166442b8872 0x10be2018922859b 0xc122dcc4030b71) (w 0x7cc4524603853a 0x8ba30dc6cd0c0b 0x240c9424f849e 0x17dc3c0461f801a))) (q (q (w 0x19ae02a81de8c53 0xc1a344c0b304e5 0x184c25a46bb853a 0x13b440c83728d7f) (w 0x1b1e16982ae8d87 0x1b32364c5790491 0x41c0b648198942 0x248e0b0868a914b)) (q (w 0x1432499c605097d 0x1b7c37088db0bc6 0x36406a8526926b 0x24e61fa88ca926f) (w 0x219a49dc05103bd 0x24f6006800f0012 0x24fe36d82590422 0xf2a35fc4890d7d))))) (q (q (q (q (w 0x250e0838941866e 0xc94211494586e6 0x1ec4298815e928f 0x1b0e06886c29293) (w 0x12aa415c6db1055 0x11fc242894b83de 0x154c2e68464929b 0x173616c83cc88cb)) (q (w 0x5ba4a7c82b0841 0x223446d407780ee 0x223626684290f02 0xc324a8c1350799) (w 0x9c433495385b2 0x23024aac3c511ee 0x88448b495782f2 0x219c36880f10d9e))) (q (q (w 0x1a2c097813502de 0xc9c180862b12ae 0x41c2ac87ab0846 0x19341e383cb00ae) (w 0xe9c1a783b10daa 0x20ac36d829b129e 0x13942368452929f 0x255e0b780f10052)) (q (w 0x255a4acc0f102dd 0x2174211832505fe 0x4bc215886706d6 0xf1c1e583ff10c6) (w 0x10841d3834f10ba 0x20ac36d829b129e 0x125424987f087ff 0x218e08388ba9057)))) (q (q (q (w 0x253e099812f10cd 0x25324abc0cf10ed 0x1b6c49e494d85b2 0xfe41fd829a927b) (w 0x21ae1ab886a87f7 0x13e24adc463096d 0x84c315495d8912 0x96449e495f830a)) (q (w 0x130c051833a927b 0x3ac4844961898a 0x12da353c6a701e6 0x125c283490988ae) (w 0x1b8c48486e112c7 0x11c24b2c6e507a2 0x2582171c2eb05c6 0x13344ae42eb8b3e))) (q (q (w 0x16d62da841492bb 0x19b434583db1089 0x57a422c12b026a 0xb2c3e147838f06) (w 0x2cc1a14967858a 0xb5c2f58969879a 0x10824b5c29507be 0xcbc211496d91c2)) (q (w 0x10941c588cc92df 0x2d434449718dca 0x25bc1d384208d13 0xa3c233893292e7) (w 0xf2c19b84c692eb 0xfac1f3829a92ef 0x121417d894a87d7 0x1e2c20b494b88fe))))))) (q (q (q (q (q (q (w 0x1cc0c2862a92f3 0x1f540b686a70c9a 0x1f5636a868b02d6 0x13fa4bdc12102d5) (w 0xf6c14084170b66 0xcdc16782408b67 0x76a120c3cb079a 0x11fc242849f00aa)) (q (w 0xd5c17a8762893f 0x25f624c84be8ec7 0x141a4b4c969078d 0x3fc0b1497f893a) (w 0x4941e540938126 0xb5e16b88f881ff 0x9c413a80b10459 0x2606187842491f3))) (q (q (w 0x130a4c1c3e10841 0x108a4c2c619112a 0x11224c3c96905da 0xa541ff444988aa) (w 0xcbc4be43ff8522 0x262617a829a92fb 0x180a4c5c4a30a05 0x1f40b64603859e)) (q (w 0x252c14a8968931b 0xd3c4b4498f929a 0x1a9c0b749918f3a 0x1f5431588ff00fa) (w 0x1a9e0bd81850d16 0x19b431581211319 0x5ec0c081850d16 0x11e02385888fab)))) (q (q (q (w 0xabe18282bf055d 0x1a9a2c4c34f0f39 0xdac49146a786c6 0xb4c4b448ff80c6) (w 0x41c4a789229327 0x18c1b88337079e 0xc141848027053a 0x26560f781da9247)) (q (w 0x265e03c807510cd 0x26661ae83530f39 0x263a4cdc2951325 0x41c47f498f85b2) (w 0x267e1f583cc933b 0x126e14d849b0a0d 0xb7424280510611 0x259c43583b49343))) (q (q (w 0xd5c2c443b5892e 0x21ae15283048b13 0x1e741e683411339 0x2414433496785b2) (w 0x7bc4d0802703b6 0x267616c847f090a 0xf344aac0b312a9 0x1eca4d1c2d90f3a)) (q (w 0x41c059837111fe 0xb643ce83cd066e 0x1df63be84148f67 0x26962ca83110aad) (w 0xa7a2abc5570b29 0x18524d2c417134a 0x269e22b86158f0a 0x26724d4c6dd0dc2))))) (q (q (q (q (w 0x16c4209899d861e 0x1b5c36d842d0f0a 0x26b620884b69357 0x176c4d6899d082d) (w 0x1b6c21687850b62 0x137c36e86e108ae 0x24fe49f864c933b 0x26ac4ce89af8746)) (q (w 0x24fa4cec6d70dc6 0x137c4d488d90d4e 0x6c4d689a48d4f 0x1b842e48457088e) (w 0x10a41b186d30db2 0x171c3c285db0b62 0x1a9c1cc839f0c32 0x111a2e4c4df0dba))) (q (q (w 0x172222fc45f0356 0x267436f86a7135e 0x9222e4c6e30dae 0x36c0b146a78982) (w 0x269624b8502933b 0x13440cb81e51279 0x13bc276858f08c6 0x19341888315039a)) (q (w 0x16c42fa87d50826 0x1b64370878511b2 0x24fa0e6c6a50da6 0x7343c5841512be) (w 0x1b5c2e4887d0dc6 0x172600b82a0839b 0x23fa2fdc2ef0bf5 0x20ea3c5c107026e)))) (q (q (q (w 0xb74184493f841e 0xc2c153899710ce 0x1dca4afc9970646 0x257c4cb829b05aa) (w 0x6c14f47738db6 0xbc425f495f888e 0x102618d84089353 0x1812357c3210d5d)) (q (w 0x26a4499460585e2 0x181630286cc9353 0x178423985e5008d 0x243c2868935101e) (w 0x122436986d90852 0x21da023c6df0dc2 0x18642d483750b92 0x11d402081608b93))) (q (q (w 0x17222f2c1cf022a 0x1644419858b126e 0xf5c1e9840d062a 0x111422a89328b93) (w 0xc2c184829d05a6 0x24de14e889e926b 0x58c1ba841900c6 0x17fc3d585a70fbe)) (q (w 0x17fe27686010bea 0x180602384df0db9 0x137c227849f1299 0x180416c83cd0256) (w 0x19b41eb83d307a2 0x1b5c0e686e507b6 0x265c156830c893f 0x2cc094888310ce)))))) (q (q (q (q (q (w 0x263c1e68969089e 0x18064d1879d05b2 0x1b441b888451281 0x42f2858b0542) (w 0x106418a85c91066 0xf4435286d30db2 0x1b5c0e683d707a6 0x14c43c285b10912)) (q (w 0x243c40787b10b56 0x180436f804710fa 0xf44370849f0daa 0xf6c33683d707a6) (w 0x637286d7039a 0x16c43d585a70f65 0xc3c36b84190b76 0x11e0e683d11346))) (q (q (w 0xcf436a82a190fa 0x1e7418d83210536 0x7341e886db1346 0xae42cf45c98dae) (w 0x1b8c26684e912c2 0x16c42fa88b50832 0x1b742148785121e 0xf4c36986d909be)) (q (w 0x1b9436b81cd07ae 0xbaa2cfc6d50dbe 0x22d437184cd073e 0x137c36e8429121e) (w 0x1b4c36c86d50b3e 0x1b5c0e683d707a6 0xf2a175c6df0dca 0xcdc07f459f867e)))) (q (q (q (w 0x138449685fe81ff 0xbac36b86e3099a 0x179600086e50b92 0x111428d82b91065) (w 0x58406c836f007e 0xcdc1e581071292 0x13cc26284c30146 0x248c167847708e2)) (q (w 0x22d42e38419061e 0x16c429885ab101e 0x1e143d8890f0c32 0x1b642f286dd0852) (w 0xf4c1e886a50da6 0x1b7c36b81cd07ae 0x437285c905d6 0x1724175836310fa))) (q (q (w 0x206a000c6d70002 0xd0414d836b0642 0xf2c36d849f067a 0x1a2c09083cd05a6) (w 0xf441ed866d0002 0x28e36b81cd0dca 0x21bc2d388bb06e5 0x28c36a86e3099a)) (q (w 0xf4409083cb066e 0xf6c33680010d16 0x21f436b86e5039a 0x13a2000c6d70146) (w 0x18741b840a38bea 0x128428340d9853a 0x1b5415086d68573 0x4bc34542a189be))))) (q (q (q (q (w 0x18c08388ff02c2 0x127e187878c85d7 0x1a2c4a782ad0616 0x1b3c2a8842f05d6) (w 0x137c36a86d709c2 0xf4419b83cb020e 0x36c48f44f3839a 0x16ac44483730c56)) (q (w 0x1b843c287b10b62 0x17960dc84528b93 0x22419f829b08ce 0xf2c4ce868b06d6) (w 0xc2c03186db05d6 0x1544367830505a6 0xc2c27086cf0b92 0x1b540e683d10dae))) (q (q (w 0x13cc150842b09be 0x13cc26f86d501b2 0x137c43e86d7093e 0x12fc37040d98dae) (w 0xa742228455095e 0x11c4187830b090e 0x203c2e3841905d6 0x243c30c85b10a62)) (q (w 0x1b7c21487850f62 0xf1c1e5879d059e 0x1b740e683d10dae 0xc3c4aa42a181b2) (w 0x203c45a84190482 0x10a43c2890f0b62 0x1eac3c542418dbe 0xe042dd81db061a)))) (q (q (q (w 0x121436a841911e6 0x11c4bf830f079a 0xf4436b89a305b2 0x3642278001039a) (w 0x1b5c15082410542 0x1b7400081cd07a2 0x151c4b3404781b2 0x22443b9890112ca)) (q (w 0x2cc24b85051332 0xb6416b83cd08fe 0x427883d10f3a 0x103406c844f0dba) (w 0x60e680470dae 0x1112120c2f70535 0x15044b084e712be 0x1b8c1cf88330b16))) (q (q (w 0xb8c43d86d30db2 0x186440788b50b8e 0x436f8429121e 0xd2c06c86dd0dae) (w 0x129a000c1cd008e 0x16dc25b4047852a 0x1b8a06cc3171112 0x734000840f119a)) (q (w 0x5a2150c6e50dae 0x1ff449e41698236 0x415087d50c9a 0x636b81cd07a2) (w 0xffc2ea89710dc5 0x264a0e6c6db0002 0xfbc24d42a187be 0xbae26e850885c7)))))))) (q (q (q (q (q (q (q (w 0x7341b5c3e10845 0x436d83ff0baa 0x736299826a8003 0x251a1ffc0b50685) (w 0x1b94370849b87c2 0x145c28785150dae 0x1b22000c0010dc6 0x7cc281449f8442)) (q (w 0x151e099816c89e7 0x40c0a7455180e6 0x16de03e816e8b17 0x17a2e4c2cb08d9) (w 0x46c40e42f385e6 0x13fe14084fe8bff 0x180623084631055 0x1be22ffc11d0bfd))) (q (q (w 0x454293461d899a 0x3440e462b8226 0x130a326c6f1001e 0x4ac13a466d899a) (w 0x9410181b88d17 0x6e6004864c804b 0xc32326c1d904e9 0x6f410246a5810a)) (q (w 0xb601682048d93 0x17a2367c2d91321 0x2cc1e345e986ae 0x47c0b640b3879a) (w 0x6e637881b88da3 0x1eda36cc3270845 0xbbe184830b05de 0x3da36ec4df104d)))) (q (q (q (w 0x20721c3c02b070e 0x13e236fc07900ea 0x1f431646e189ce 0x9640dc46e3862e) (w 0x1dce152829a8dcb 0x199a1a9c35309b9 0x208c1e5478b8306 0x1ede11084c48f67)) (q (w 0x130a3eac3210609 0x8ec11644c3918a 0x2b401181929037 0x142c2f084b29057) (w 0x17440e587ae908b 0x219e07987ec8f5f 0x2622437c0ad0325 0x21ee1e783cd06a2))) (q (q (w 0x6f446942bd857a 0x22b20dec6c900aa 0x63c102487d83ce 0x884123418f8322) (w 0x224609988d69107 0x9a245dc08912b1 0x237413348c591ca 0x265423f48d783f6)) (q (w 0x1db412648dd890a 0x192a3b6c1af11d6 0xc22472c65501de 0x132215ec30d057a) (w 0x155c14f48eb866e 0x15b40fc4557850a 0xa2c21988ac91e7 0x24060d781a291ff))))) (q (q (q (q (w 0x132248fc2810d01 0x203c45a8477110a 0x4841f683cc910b 0xf341a883429247) (w 0xf3a494c929125b 0x6bc399492d925a 0x251e07287ec927b 0xc2a153c2a71151)) (q (w 0xb0619089330582 0xa441f281e10f65 0x86413d826683c3 0x22a61f885d48433) (w 0x141a4a7c0891125 0x10a42394955894a 0x157c0d949598396 0x10a4262455f8a3e))) (q (q (w 0x1204178848492bf 0x24f649e86ec92cb 0x1a024b3c0db06e5 0x25c6385869f021a) (w 0x15624c4c3db0829 0x81c00447878f0e 0x3400487ee9327 0x21c0b749958e0a)) (q (w 0x4bc41f499781ca 0x265600789949347 0x6424d5c22d04dd 0x342c949ad83ae) (w 0x1a6400786990012 0x26c61ae84dc935f 0x26d628389b38a06 0x26de04080870335)))) (q (q (q (w 0xf3a3bec77d09d9 0x26cc4bf49b9816a 0x1acc26e497f893a 0x1f063e081ef0d67) (w 0x9c24d9c0350209 0x1acc26d49bb846e 0x1ace09987ee89b7 0x26f60968705001d)) (q (w 0x26fe34183a30c89 0x22da4e0c02902dd 0xbe40a749c38236 0x22da4e2c3f50846) (w 0x133432148b7825a 0x5b40288274938f 0x20ac13949c98262 0x10a4379482b82da))) (q (q (w 0x20ae4e4882a9397 0x7644e6c2fb094d 0x8fc4dd85050a06 0x27460c98276939f) (w 0x51c0a482fd00bd 0x274e244869c85fb 0x273628189cd0a09 0xf444eac38b0841)) (q (w 0xcb4198829a93af 0x27664118506865b 0x276e03a80790b25 0x25d24eec4570965) (w 0x13224bac291065e 0x4ac1e549df912a 0x130e261844493c3 0x1b0a4f1c1cb08e5)))))) (q (q (q (q (q (w 0xb6418446c3872e 0x1cec28b875e93cb 0xfec284485590aa 0x10a43cc850c93cf) (w 0x1c341cb86508f33 0x1be41cb864e93d3 0x11b6163846c93d7 0x27b61c983970cad)) (q (w 0x27b433183950e71 0x1c7c1d1865493df 0x27ce1d1864693e3 0x27be4f789f10e55) (w 0x197a3eec7dd09f5 0x1f824fac735072a 0xb024fbc28f11c2 0xf441e542c1851e))) (q (q (w 0x27ee10781b893f3 0x17523e3c3e30f8d 0x10924fec423074e 0x135c14d49ff8f3e) (w 0x384072881c9403 0x151e04185469407 0x10b247ec43911f9 0x7cc166442d8872)) (q (w 0x13602682f2859b 0x1b72179c2570dc9 0x27b44f846dd89c2 0x276e03e89da8dcb) (w 0x17424f6c0e71405 0x3c30f45d18a22 0x225e28788968c3f 0x259a2b2c5110ac9)))) (q (q (q (w 0x39403b49678806 0x2676201899c93e3 0x234247fc18d11fd 0x6744bf48d18a2e) (w 0xbbe1ab82ee92ff 0x273a0f0c29903c1 0x67c4f349cf833a 0x248628a892093cf)) (q (w 0x1772501c50f1199 0xa3c36345dd8a22 0x256e28a895a8d8f 0x3e2300c4350c01) (w 0x257207ac0f5000e 0x1d8c17740f98a2a 0x16ce28985b292bb 0x24223d7c5110f5d))) (q (q (w 0x7bc25349098a2a 0x148429c8070940b 0x1cec0bb868480e3 0x265638289948a73) (w 0x281e00280070275 0x2c05e811b05f9 0xbf62148446817b 0xf22504c2d90579)) (q (w 0x46c4614a0b866e 0x283e16783ce941b 0x28463a984570ebd 0x76a073c0e702d5) (w 0x76e240847f00b2 0x12aa03dc07b02dd 0x63a255c48112ca 0x81c4c9800d001e))))) (q (q (q (q (w 0x3400785d892cb 0x954509c7490012 0x1416e851c942b 0x285e266872c85bb) (w 0x9ca50cc4bb08fd 0x19ac1394a1b8156 0x141a43cc19d10f2 0x7bc1384a1d8946)) (q (w 0x13343a5425184a2 0x13343f54a1f8e92 0x24006800f0bb2 0x3c0ca4a21943e) (w 0x288e21c8009001a 0x1d72512c2250c3d 0x115c2754a27899a 0x4dc4dc82729453))) (q (q (w 0x42c08485269373 0x42e09583cc8213 0x1372515c9bb11f1 0x11e4e689b5008e) (w 0x26d2516c9cd047e 0x1202517c04703e6 0x27e2518c4ab03e6 0x182444b4a33866e)) (q (w 0x1f7426246098a1e 0x28d632d80308fbb 0x239251bc4250039 0x192a472c36301e6) (w 0x2432d800d001e 0x242f94a398cb6 0x28ee3a1800f001a 0x28f600780090321)))) (q (q (q (w 0x131251fc3490aad 0x88421489e30ba6 0x29061f784208ba7 0x290e06d80cd0ca9) (w 0x291637381cb0de9 0x1fb2523c51712f1 0x2926006800f0012 0x292e2de81830021)) (q (w 0x2936006800f0012 0x293e0c181810c41 0x53c0a4804b00bd 0x193c06786ea8097) (w 0x5ec31a405f9486 0x340084a5182f2 0x29263988a4894a7 0x3400780090b45))) (q (q (w 0xb3c23a4a558e7e 0x23cc2ac4a57890e 0x2966288850c91e7 0x21f252dc0db0495) (w 0x21f60fe81f9007e 0x209252ec02302d5 0x110c4414a5f8fc6 0x15642fa857909d6)) (q (w 0x10243e144438f0a 0x6bc3a647c389b2 0x7f43dc86f514c3 0x299624489e294c7) (w 0x1c8c33a83f511c1 0xd641dc4a67875a 0x29ae034816094d3 0x163a536c0690d25))))))) (q (q (q (q (q (q (w 0x4743ed4a6f87a6 0x20ac0b54a7182da 0x29be1eb8a6e9057 0x7e40fd80150365) (w 0x1b8637084128367 0x1732091c1230fb5 0x46c41f4a738256 0x148c2ae81b28237)) (q (w 0x157650b87b68367 0x13de25a84f7082d 0x2ca41fc5e308e5 0x285c4904a7585b2) (w 0x23de47b87da94ef 0x9a402c11d1009 0xb6c1844a7985b2 0x21c3ed407580ea))) (q (q (w 0x29f608a851a94f7 0x296253fc2d91235 0x1562540c489107e 0xb5424141cd839a) (w 0xc9c2124a838932 0x10841f8832c950b 0x5a2544c425150f 0x1f1c33a40e181c2)) (q (w 0x1c8c083810d02d3 0x202411e804a8f8f 0x1b1a11ec3e304b2 0x238401b46c78632) (w 0x96410388309013 0x16442b181d09517 0xd2c1eb82bb092a 0x174425b84b504ce)))) (q (q (q (w 0x1784299878d12f2 0x29642ac8317022a 0x1c4400e871f103e 0xa821a5c5110e42) (w 0x17c46f42a1852a 0x15fc3f182a11012 0x18cc1a587c704d2 0x1c8c106820b0e52)) (q (w 0x1bac349822103ea 0x143c395434b8dfe 0x17843ef84f68ac7 0x1c7c52c87b1062e) (w 0x20c411e8511003a 0x82c10387290c66 0xd2c1408675041a 0x96432a423d8dfe))) (q (q (w 0x18cc41881790697 0x8f427bc20b040e 0xf6c4bc423d8d26 0x144400e871f062e) (w 0x2f44db88ce8f8f 0x15f41344a8d9062 0x5bc0b680c7020e 0x2a3433a8281011a)) (q (w 0x884103820b047a 0x146a11ec6ff0dd6 0xc64470457d81ae 0x81c11b8830951b) (w 0x2a460f88146951f 0x107a549c2611229 0x41c4bb4a958baa 0x25de487881f116a))))) (q (q (q (q (w 0x1e2254bc3e10039 0x53a54cc01d13de 0x108c196809506b6 0xec419640958842) (w 0x207a54dc4210846 0xb642534a9d8442 0x141c26b896905e2 0x9f42914a9f8a0a)) (q (w 0x81c54f88309543 0xf445234a9f841a 0x7438f8317153e 0x834394820b0c66) (w 0x141227bc4f70e56 0xf8454f4aa3847e 0x127a27bc69309ee 0x23440b785bb018e))) (q (q (w 0x2f432a89b7030a 0xf4431983171516 0x19d40c18a46893f 0x18cc18b801d07a2) (w 0x2a8c24f871f0e52 0x82c10388310e3e 0x127e395820d0e52 0x13dc24f823f1139)) (q (w 0x1bac37f82071062 0x28a211ec23d0e5a 0x18c467449f8a2a 0xf7419744f783fa) (w 0x23460d382468b77 0x87e089821f1219 0x26de0ff81570499 0x26dc0d681a711fd)))) (q (q (q (w 0x2434133811504fe 0x15e42b68219043e 0x25da10fc5590a66 0x220a47fc60907a2) (w 0x68c2e08529034e 0x11bc47f827b0886 0x15642bc86b10e42 0x1a4c110821f0386)) (q (w 0x23fc0e5872691ff 0x285c2ae8221043e 0x1bac3958619112a 0x1a4c37f823d0daa) (w 0x1cb438f8513003a 0x148c0898a7c843f 0x26dc13f81ad034e 0x15b448682670432))) (q (q (w 0x23fe2ac85330af2 0x15f23d7c7af0e4d 0x88446b457d81a6 0x1ca42c487ae92ef) (w 0x108c18783250baa 0xa0433a83e30842 0x20023d7c72312ee 0x23fc3d7815b02b2)) (q (w 0x1ac439087110a1e 0x1cac11086930e5a 0x264421041598dd6 0x1f74140867507c6) (w 0x120c2428487084e 0x1cb42878a1705b2 0x72c393872b0442 0x1bfc10f81590382)))))) (q (q (q (w 0x56611e86d50dd6 0x7e448a81ad01b9 0x99c13f85230a7a 0x15b448787e70432) (w 0x27e430440dd8ab2 0x41c05080dd04c6 0x23440a886b10e42 0x144c00e85590af2)) (q (w 0x37619b82210e3e 0x148c2c384430345 0x21340e581c304f6 0x234426a80dd121a) (w 0x15e42fa855d098e 0x15643c287e7116a 0x1cac50b8221121e 0x1b5437586b10e42))) (w 0x740ac86ff047a 0x376396871f0a26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(14,1835103),(18,12215181455),(19,13960298631),(22,896312544523829383),(23,7932847631706153353351),(24,125359426871505),(27,15302664408),(35,1139542662825017516),(37,8117486221324723585168),(38,111611974123661),(47,963870386016215063),(56,163421989087055435124835434502),(58,13959831691),(59,87421241925767),(61,96217938968721),(73,47525417897482564647427517263256887310),(74,1026944424863834257),(81,15200693644017212915800),(82,121508115734677),(89,14765605011),(94,6678496061240477114512),(98,132506252443864),(108,316946806048821131826755272721),(110,9298167937126372917334),(112,716158662683549838),(115,100615985512601),(122,963870386419859607),(124,14020088512500718198876),(127,120956816351315),(128,788221204657979531),(132,123615100178952994481725446),(133,120959836577949),(141,87421711753363),(145,64684431138816591129526358),(162,8633913992245169840270),(172,9298122885736667791446),(174,139102986641621),(180,8412728725185793540124),(195,80273610948643),(199,788210208669253766),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,95117554827398),(205,99515601338502),(209,194620672491619),(217,50180425894264476946815888659252052002),(220,100067639132214),(221,126456052433063),(222,579425458483194356600140841094),(226,2170465435547780508135207559380998),(230,4722789854223926640666),(232,10994736874783114616842),(237,8707921672960638042284),(238,1053944579064430763),(239,1053937981860438154),(240,16980287642),(241,14362787943),(260,12550750367),(268,11585118260682304167978),(277,102266796671155),(278,100067639189650),(279,102266796662930),(286,963872587053916246),(288,1067478470241165512),(295,102266595106962),(296,130304678748333),(323,181424519471114),(326,14794739153262386675778),(335,1468220762355195910),(336,15101247693),(339,132504641192071),(343,1035947225669828810),(348,139104395952333),(350,125357882818702),(352,1135039612953632910),(358,15906717905),(360,13724936103172250435636),(363,139103993348301),(366,1058472370631721099),(369,9335110972568891982024),(373,1139540462862500020),(374,1026940026280878283),(375,1026942225639669902),(377,11543978038),(382,1612347497450889254),(398,125358554357905),(406,1026944424327389329),(407,1085492869623087313),(413,1522263958689046546),(421,117659891580952),(425,16443400372),(437,16980386000),(438,10671538222),(451,896316391606640786),(468,1026940026482163865),(474,9335137998014879834326),(475,7489860032965430820878),(477,94905289007684416478355482),(480,16979501149),(501,125359158263965),(503,1139536065151606984),(509,1139536064882999453),(510,2029367053930761338894),(511,117661972979891),(515,13577380161131920498705),(516,132506453704913),(517,116012033982615),(525,1360143716006092814),(533,1917155),(534,1859799),(535,10551929453568162258970),(548,1612416766616059942),(551,1884387),(559,13208413748962376736809),(562,2271889873848535090615370251567138),(564,16108036326),(565,15638249672),(566,16108036305),(589,16980517089),(591,1693419988130340967),(595,1080994218401956012),(596,76171219020335037466517712),(597,9298240006267967209642),(609,4280113056093288677446),(618,1693419988130209817),(620,16913440980),(621,16443605172),(622,16443408564),(633,16980541613),(635,1360174509176774694),(639,114852675792881974466011165),(646,28455207006),(653,14351864145614343323654),(654,1035945575596540038),(655,14499438098204019736582),(656,14647012050793696149510),(657,14315123789751604543522),(658,14942159955973048975366),(659,15089733908562725388294),(660,15089887040847405711394),(661,2535581007247903430780451551420442),(662,10671562887),(663,125359426871496),(664,3514655),(665,3547451),(666,13872528070710125060121),(668,9298167905236373741599),(669,3547409),(672,3187027),(674,3318043),(675,1302667),(676,2580767),(678,11179150264627227738126),(679,96217939001494),(680,10671497355),(681,14499591230488700059682),(682,14647165183078376472610),(683,30226318708690562383929350),(684,28992077918),(685,229255959691314),(686,916151799293568578047799943223),(687,2068969203979630533421375311396870),(689,117656402239574),(690,14020088508102268911676),(693,20335034462),(694,3547439),(695,16980344941),(697,1026944424662982859),(699,157783609884694),(700,3547447),(701,13872528072909483859993),(702,117570471175457090184601610),(704,15772287174),(705,139104060407925),(706,80273610948709),(707,3187043),(708,15772360917),(709,990911225570467980),(710,3318099),(711,14942313105852063088706),(712,15052993570294320398402),(713,711649014735487006),(716,3187019),(719,120960574505107),(721,1035908187906162790),(723,3383639),(724,3449175),(725,3514711),(727,1080944184179867760),(729,309517654397566396361548759069),(730,2596388618048186536256528225402902),(731,10671538321),(732,4722762847470307696671),(733,1085492869623161041),(734,702641815480746012),(737,299615645461936823979594932271),(738,139104597278829),(739,3449191),(740,16108036313),(742,15772385434),(743,139102986346675),(744,1657393389933256784),(745,35062833747485956266975279),(746,125359426797777),(748,80273610948728),(750,37783212016548400826384464),(752,3481969),(753,3481963),(754,70126220951332925597925510),(755,127008023068814),(756,1026944424931434696),(757,129207717478605),(761,1053922586415644778),(763,3121529),(764,972895727079022663),(765,1026942225639629000),(767,6715331001493094449206),(768,2535600816102142132265419658395682),(769,13959258183),(770,623994626214575619725585899720),(772,563016480183779388),(773,4722929496601989464156),(776,10671538311),(777,24764219486),(778,576527279736995928),(779,15200693646216236204092),(780,28186771550),(781,623994626214575619725585907912),(782,100063947694134),(783,125356406628524),(788,14056963983500848717912),(789,123615100291544634567647238),(805,684627416971264024),(806,129205167055002),(821,1053937981860438171),(822,1666400589724794962),(836,14161502355),(837,12550750365),(840,1139536064479871115),(850,111063963394187),(851,1396180211485564950),(853,102816283967647),(855,132505581207753),(857,6862904952982655254586),(859,14094540954),(861,114362766442567),(862,125903880405126),(863,4722929494952654913616),(865,316949224343168704206558650393),(867,126458938441933),(868,8486322025257252274310),(870,8892393619499203035336),(871,129207381991638),(872,102815008792718),(876,15101296785),(878,127008626122806),(879,819735406262214710),(880,517287686348098951613963343134660257087568),(881,55011991501157942717718582),(882,1008923974476701785),(944,196819561537571),(945,125359158403281),(946,13557637262),(947,1360112928807968785),(948,36574286196931022469922886),(949,3383583),(950,31131869222130632009891854),(951,14429708435),(952,1035951069798907993),(953,1040456872476901575),(954,3449209),(955,3088753),(956,3481903),(957,3383599),(958,316949224343182218854402818080),(959,316949224343182218854134317088),(960,13872496542763753201752),(961,2596388618048186500197491214073878),(962,27717009502),(963,4722789854223926706218),(964,576527280542302296),(965,5829873742162616893457),(966,4722803383716452892704),(967,3383611),(968,1103507267595632840),(969,8855473062466563088465),(970,8855148803293056737310),(971,3481959),(972,4722848424660931493926),(973,25301090398),(974,15772385490),(975,1026944424662982860),(976,1026940026280788110),(977,1634877041063854184),(978,576522881690484816),(979,12550660238),(980,1085497268072218825),(981,3547423),(982,1058448728514674830),(984,28723642462),(985,1139536064144801946),(986,15772303514),(987,1666395640378646583),(988,1360145915297783822),(989,91280762353413126405472270),(990,123708346867854),(991,12215230616),(992,139100301926571),(993,9039990092836063969492),(994,132506990739681),(995,554661819743394718282082918417),(996,1139543212648317130),(997,972895731307823254),(998,123709018415257),(999,16175079640),(1000,118208171557017),(1001,118208171548814),(1002,132504708784326),(1003,716157013415608374),(1004,11745353882),(1005,963850593868234838),(1007,3514721),(1008,132506252411081),(1009,3449143),(1010,120960373448851),(1011,3416379),(1012,86322065752122),(1013,1134987379708313724),(1014,1008886590141939808),(1015,837749804301860922),(1016,2028448957264014187371642338213922),(1017,1026944424931434711),(1018,139103523578072),(1019,127008023118026),(1020,111063963394207),(1021,139103523578009),(1022,16980345005),(1023,16980222106),(1024,265742617403408406),(1025,125359426863316),(1026,87421711687819),(1027,15101264077),(1028,125359426732185),(1029,1135024764445753439),(1030,7822338331537795268742),(1031,3416427),(1032,3383607),(1033,16980418780),(1034,2810143),(1035,232759326963731764560974307354),(1036,76473450457222095885148360),(1037,134702389682322),(1038,819735405792378934),(1039,4722789854223926706202),(1040,576512432504356878),(1041,139103523545288),(1042,1396148323769171990),(1043,1008923976489705526),(1044,3416445),(1045,12550660250),(1046,10671571083),(1047,123157382692910),(1048,117659825176662),(1049,14315123807345938333762),(1050,139100771680409),(1051,2072805),(1052,138550546104444),(1053,102815881175164),(1054,120956950569102),(1055,1914089222441812010),(1056,102815008759955),(1057,1139531666366816402),(1058,1914091971288039519),(1059,5132043911673302753455253155807404),(1060,842269348257251467),(1061,87421577486478),(1062,1414163272303042586),(1063,15101296841),(1064,12282224787),(1065,139103322128538),(1066,16913268865),(1067,123155906568222),(1068,16107962497),(1069,123157517180982),(1070,963865988372881454),(1071,12550750259),(1072,125908443971679),(1073,10670530583),(1074,117658348355679),(1075,67707778714526292569571424),(1076,1053929181136314398),(1077,127007553306825),(1078,1008908577555275827),(1079,98416425255046),(1080,120960843423946),(1081,126458870636646),(1082,8486340030308973068315),(1083,4722789838828884639758),(1084,8633918500243850543278),(1085,1026935627563204762),(1086,411077715929231053555740716837871848407046),(1087,119311374639250),(1088,129207784038539),(1089,170428262178854),(1090,15385278170646830268458),(1091,16443162776),(1092,106389641527148872540094481),(1093,3383659),(1094,37783396483988588098945098),(1095,12550815903),(1096,1008893738108371040),(1097,127007552815239),(1098,3449203),(1099,1711436585998450748),(1100,10671538315),(1101,9335079440223668093070),(1102,16980541665),(1103,13288718417),(1104,138549069258782),(1105,13208332681418425950255),(1106,10671472667),(1107,118211057139847),(1108,1026944424931369117),(1109,12550840474),(1110,2028404384168011861222355525255174),(1111,837748149664858128),(1112,123709555384477),(1113,6715398548333900587023),(1114,3416435),(1115,118210050646163),(1116,522471436536135702),(1117,12282224775),(1118,15772434602),(1119,11142315338119445266446),(1120,10551929440923711389721),(1121,100615985512595),(1122,2213875031463086571546),(1123,16980344949),(1124,1873523286328262670),(1125,123709823754385),(1126,576529479901102168),(1127,10671595662),(1128,1396146124410445865),(1129,8633913992245169733770),(1130,1666400589724663858),(1131,2213875028714106208270),(1132,4722803383716721393696),(1133,13356005721448725102666),(1134,8670987639222433071242),(1135,170428262178838),(1136,1026944424662892697),(1137,837765196256469035),(1138,7932816107608877383704),(1139,13758939278),(1140,134702725243050),(1141,203423811911730),(1142,114852675792886373586575389),(1143,86441664356061815668711446),(1144,5756068777307792465944),(1145,576512432504389670),(1146,166035852746794),(1147,7896143297492131299414),(1148,102816552485034),(1149,1666385743700254775),(1150,1859767),(1151,1427417850506677007530128195947216313386287135),(1152,13060772240176380764199),(1153,1139536064144818376),(1154,118211057508499),(1155,16443449524),(1156,1657391190909968464),(1157,12550750355),(1158,4722789853673566847002),(1159,27918336094),(1160,38690238350587407785787421),(1161,2596448045819939095722619451408464),(1162,576512433041326102),(1163,4722789869067065245721),(1164,13577744960948678787176),(1165,132506252296327),(1166,1950088878576943126),(1167,8855139785649448001595),(1168,4464634545523806421080),(1169,139101778206877),(1170,130307229155533),(1171,13208413754460270772294),(1172,7896116293487090090123),(1173,1396163716932059167),(1174,117661301424274),(1175,15101239504),(1176,129207717503186),(1177,9298244509318241714380),(1178,886441239347352598665327599714),(1179,9530122311),(1180,123708816728209),(1181,1053937981860438159),(1182,8486511180284925698087),(1183,102814606041212),(1184,14765211731),(1185,14764630043),(1186,103371274567829975963230230),(1187,67705712652168439335567456),(1188,4722789838828884672534),(1189,9298240006267967611082),(1190,1135039063265132748),(1191,127007552954503),(1192,120959836577951),(1193,15772205198),(1194,139102986543277),(1195,38689094607384752834158606),(1196,13355929156956256165935),(1197,1657391190909780009),(1198,125359158403214),(1199,1666395640982986802),(1200,13652112894997371207764),(1201,139104396075228),(1202,125356406595726),(1203,12617969311018801094687),(1204,120960642089162),(1205,129207717511373),(1206,1026944424864219289),(1207,1085492869623152852),(1208,8855274911783164182555),(1209,1085492869623152855),(1210,76171219020334487710736585),(1212,4722803383716721328160),(1213,10671595670),(1214,72846451646456524242059469),(1215,16980467885),(1216,15101263953),(1217,16980386008),(1218,576524530555273298),(1219,8412728728488557330644),(1220,871548477895258300936769241117),(1221,139104597450925),(1222,10671571089),(1223,1135039063265132758),(1225,125356406595719),(1226,102266662387770),(1227,96217938993287),(1228,16443597013),(1229,14765703373),(1230,10551929453568162258958),(1231,1026931779137937562),(1232,129207784571019),(1233,10671562899),(1234,139104597450987),(1235,4722911480553876996184),(1236,9298244509318241714379),(1237,6899902037667010003090),(1238,842269349062525062),(1239,98967590518814),(1240,16443482292),(1241,7969898747490334834823),(1242,16980476084),(1243,6288294709540321106910483858055195),(1244,13557522579),(1245,12550840490),(1246,6641602573092923793466),(1247,702645111263797276),(1248,91819892392071),(1249,118208171581587),(1250,123708816728212),(1251,1134986279055695888),(1252,12550660235),(1253,1035927977034801206),(1254,1139544862251368620),(1255,1139542659670909103),(1256,6899847980176219652230),(1257,8633787863964255625246),(1258,15101296729),(1259,15100256345),(1260,139104060473544),(1261,80274080784414),(1262,13577380165530571079783),(1263,231453774987314),(1264,120960373448861),(1265,13355929156955920621615),(1266,15772287118),(1267,9335151509361906786461),(1268,837753099548024890),(1269,819738701038542902),(1270,716156463526002742),(1271,123159664853081),(1272,87421443252359),(1273,5829855740962542395422),(1274,8634085116382599127127),(1275,1085492869622997145),(1277,100067638911030),(1278,1026944424864325847),(1279,1026944424528707788),(1280,9335156008563756302517),(1281,68727597678680),(1282,1080994218401956011),(1283,837756402579759239),(1284,129207918346382),(1285,120959836307539),(1286,100615985537171),(1287,14094123083),(1288,1135033558256984169),(1289,12081004664),(1290,12282331256),(1291,1135024761962668118),(1292,1085496717980868810),(1293,102816283811987),(1294,139104395952301),(1295,16913309813),(1296,138550546104437),(1297,15235186860),(1298,1026923531660058796),(1299,1135039055613829232),(1300,13872528070710125273191),(1301,12550848682),(1302,139104328958124),(1303,139104328958132),(1304,1135039063265132714),(1305,10335526995),(1306,1013431426220228632),(1307,14497218655),(1308,98967590469656),(1309,128654941454442),(1310,1026919682631098506),(1311,289708195511483171289151627270),(1312,1139536065151566024),(1313,963853886832238615),(1314,8633913996085943459883),(1315,4464548966684787605536),(1316,123157383315552),(1317,47153494062834282639663137),(1318,68915413320605305875996705),(1319,684626314707345437),(1320,1008885483583037465),(1321,68915413320599808318160912),(1322,126455918198886),(1323,1630433370859986986),(1324,233104854622302),(1325,1396163716931960863),(1326,87421510344839),(1327,1896047882407297046),(1328,8634112112688173015079),(1329,91282533493058972573622286),(1330,109412398870107956040917039),(1331,8302030247994227081244),(1332,1103501220080320664),(1333,86441664302018620140240913),(1334,7895918079570966880271),(1335,122408351372412926619615298),(1336,64683398121143515860746326),(1337,129207381745821),(1338,15772385427),(1339,623986461795802070436767531094),(1340,15772287111),(1341,64683988425961073888280662),(1343,132506923573383),(1344,4612194984015730294826),(1345,132506923409578),(1346,15101264017),(1347,8412728726288996737169),(1348,1026944424595398801),(1349,117659489476694),(1350,1026944424662933657),(1351,117659758092374),(1352,95118293155988),(1353,38689094490306007540129814),(1354,1026944424864317652),(1355,16980353119),(1356,8265105198913611047028),(1357,1026944424863801489),(1358,4722789854223926747162),(1360,960671695881713977011655163933),(1361,16980345013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f20adc1cb0f0d 0xff210fc16d00c6 0x98c130816d00c6 0x31c4bd43fd820e) (w 0x110e2b487e30496 0x1f8c42688630499 0x14f62b385690fce 0x8844628107043d)) (q (w 0x1c8c0878168843f 0x68c45c4169820e 0x7240b485250b7e 0x5ac03180c711ae) (w 0x1ac4388810702da 0xe2c27641698442 0x225c1e884210acf 0x15fc3c787750c0e))) (q (q (w 0x143c0b4884d0aff 0x72c2bf826682d3 0x87a2bfc50f0442 0x5a210fc2210a7a) (w 0x78c2bf821f035a 0x1cac50b872d0dd6 0x6bc22184f682d3 0x118c197872883c7)) (q (w 0x1084212852907e2 0x72c0d1838b0b82 0x9b42ae84ed09d6 0x20443f388b50bea) (w 0x1c8444183fd0ae2 0x9fc11086b10e46 0xa0433a81e304f6 0x87e396850f142e)))) (q (q (q (w 0x1ee440080631149 0x15d40d187790396 0x25ec06382491172 0x87c0d385290b82) (w 0x9fc13d867503c6 0x1cac50b81690502 0x88439686b10e42 0x1bfc0ac80dd0dd6)) (q (w 0xcea06ec23d0daa 0x131426484cf013e 0x5662c6890f116a 0x31c0ab81710d25) (w 0x91a0b4c063020e 0x78e2bc8221035e 0x1344262421f8ab2 0x9262df81970346))) (q (q (w 0x924292809b1229 0x7240e18883035a 0x21340ad826711a2 0x1f9c45a85790442) (w 0x1c4410f890f0ab2 0x1bac37f86b10e42 0x145c00e823d0daa 0x220a10fc71f0e56)) (q (w 0x1cac28b85590af2 0x1bac37f81af065f 0x1c7c00e823d0daa 0x74197871e87e3) (w 0x7ea197c6ff0dd6 0x24342ac856d02d2 0x243454985170442 0x14a20b4c5170442))))) (q (q (q (q (w 0x68c26385c109a2 0x22d41248159013e 0x9242928915121e 0x5a40e581c90386) (w 0xcbc0d681a70442 0x1cac28b890f116a 0x1bfc35887210e22 0x7411e86d50dd6)) (q (w 0x5661f8821f0e3e 0x1a4a0b4c3330845 0x844394421f80be 0xcbe39187fa847b) (w 0xcbc1f8c8871139 0xaf206ec15901ba 0x566242888100aa 0x99a0d9c1cb0365))) (q (q (w 0x10a4540432f8396 0x110e11f850287fb 0x1e9227bc3d111b1 0x203c23b452988ae) (w 0x108a29ec429121e 0x238420f455d87c6 0x95410788308ae3 0x150c08c457581ba)) (q (w 0xa241bb41198a42 0x22c1024543850a 0x163603488768aff 0x8b22e0c0690c45) (w 0x3443234787814e 0x28f23d2c36300be 0x4242c847af801a 0x1fee0d788208fbb)))) (q (q (q (w 0x1642400c19d0459 0x48a410c3d907aa 0x16c0a54123824e 0x240078a5280b7) (w 0x213611d861e824f 0x1d5a05fc0bf0291 0x14fc06f486391c6 0x7fe2b581fe81bf)) (q (w 0x41229fc601096d 0x16f21abc35706be 0x15ae0068009001e 0x34004800f0b5d) (w 0x1d1438c87f09103 0x181c44b47f18d8a 0x12242ee478f8f1e 0x221e0f587ae8bbb))) (q (q (w 0xbf2452c1770ce1 0x20dc30f48b9835e 0x235e1c98788918b 0x1d343aa8a290ead) (w 0x1c2c514870c91c7 0x5f431149778e0e 0x6744e6499182ee 0x1c2c0e5875493f3)) (q (w 0x294e0ce8214947b 0x1e2e4c8878b0c49 0x19da4c8c43d03b5 0x16343194a7d82ea) (w 0x2a4e1078a148b1b 0x5ec310820f1471 0x5dc3224a9f82fa 0x6043334aa582f6)))))) (q (q (q (q (q (w 0x2202552caa50c8e 0x6242af48818e8e 0x12de25b81fd08c6 0x24e3d5853b0125) (w 0x18ca29dc7af04e1 0x49a2afc655030a 0x6143114aa78c72 0x15aa527ca4f0c8a)) (q (w 0x18ba554ca390302 0x1a40b14aab80d2 0x83c1098880955b 0x2ab60678aac955f) (w 0x58446080690c41 0x18cc53586929183 0x5f40c2864694d7 0x18940bd86209563))) (q (q (w 0x280c5094ab19562 0x60433d4ab39072 0x30a554caa91472 0x30e0a3814b06be) (w 0x18644a485a91289 0xb6446e40cf819e 0x13dc0bd80ce86bf 0x76a067c39502f6)) (q (w 0x84422784f7892e 0x9543d7494589c2 0x20dc1088a2504e2 0x9cc0f083fe956b) (w 0xffe09583ed13c2 0x1c921dec2950779 0x1d6253bc72914ee 0x233255bc70f0396)))) (q (q (q (w 0x138c396872b13de 0x233606780fd080a 0x1d5c43183fd0eb5 0x1caa1fec75f0ea2) (w 0x21e255cc3a309c6 0x15bc2394225844a 0x72c21483d1101e 0x1bfc39388d9121e)) (q (w 0x8443928ab509ee 0x7d427184e111fa 0x2ae446680cf02f6 0x13cc4e64879819e) (w 0x1ca44d3872a919b 0x2ae427084e30e4a 0x1a8a067c0cf10f2 0x33c35083a31406))) (q (q (w 0x132c4c5869e90f3 0x18543c489af08ae 0xe8c270869b04aa 0x33e06788790d42) (w 0x5f431c8259024d 0x18e60f98214824f 0x12da29fc53f0969 0x115c20340198032)) (q (w 0x18fc24489dc896f 0x257a43cc6430c7a 0x28e24afc755144e 0x624c5c2550422) (w 0x5840fe81150226 0x5f4034831710ee 0x262a00cc7b10a62 0x12dc00c498b819e))))) (q (q (q (q (w 0x1e142ac85db0ada 0x198c51c820f0c42 0x19444c5866104aa 0x90c12b86530c8e) (w 0xb7446e4019819e 0xb7627082d909c6 0x182a25bc0cf0cc5 0x95c25b498b8912)) (q (w 0x13342718a98896f 0x33c33284b7080a 0x2ad60c88484896f 0x15aa2a6c54d03f5) (w 0x95c25b456b8cf6 0x28e412889b4896f 0x33c25b825504ae 0xc5c34040198032))) (q (q (w 0x27d439340cf8c46 0x19441ca86fe84a3 0x190c06c875c896f 0x1e341ed80ce93eb) (w 0x28444fa40cf91b2 0x3c403b49f58eba 0x27bc06789f49573 0x16ba067ca4f080a)) (q (w 0x27d62d185d9134e 0x2aee2ec8a030fd5 0x4740b680490185 0x1e22061ca0d1576) (w 0x28e45098a210746 0x47612b82550422 0x33c06180f112f5 0x138427189ef023a)))) (q (q (q (w 0x95c12a8019080a 0x27bc1078ab28187 0x95c20282550186 0x3a447240c389c6) (w 0x47612187a4819f 0x25f23d2c29312e9 0x2b450d48e5852e 0x2f60ce80bc92eb)) (q (w 0x2772476c51311d9 0x100c40b497d8a2a 0x1dfe28b877e902f 0x1f0a200c4010f05) (w 0x146406c4783887e 0x24e0bc809281b3 0x14fa370c5170dc1 0xa4c4fb453f8a1e))) (q (q (w 0x1afe28886be8f87 0x6424eec0531251 0x1d3a076c0f101da 0x14d2078c75b12be) (w 0x19843ad8729144e 0x277407689d092bf 0x5b40b588c30046 0x231413840ed826a)) (q (w 0x8944da81f303be 0x7be0f787ae9187 0x25fc29dc61f0a75 0x20dc4e488c304aa) (w 0x230e061801903ea 0x2802462ca53145d 0x68441185050572 0x235c26589cc9393))))))) (q (q (q (q (q (q (w 0x23142ba820f1426 0x230c06181f504aa 0x94c2db8792918b 0x27d2129c78d09c2) (w 0x85455c880509c2 0x115c1298aa9141a 0x220450989ef0c2a 0x23144bf825504ae)) (q (w 0x30c00c840503ea 0x121c4ac85a28033 0x1404007800d0012 0x203c1e884e11026) (w 0x235c48788d90996 0x265450988311476 0x251412b89ef04aa 0x30c461801903ea))) (q (q (w 0x121c4ac4253880a 0x138428182130c76 0x94c265880f030a 0x28ec51c88d7121e) (w 0x8444ca8a131062 0x644a2825504ae 0x6646180c303ea 0x77a061c7b90e4d)) (q (w 0x138c00c425383d6 0x140624487348033 0x1992246c48d032d 0x271c266806912ae) (w 0x2ab434f47939142 0x255a461c6610c7e 0x138434d48c580d2 0x18ec462865c91af)))) (q (q (q (w 0x198c462872a928b 0x235a462c6a10c82 0x13a44618457128a 0x15643c985f50f56) (w 0x138453b88c50f0a 0x9dc4f448c3918a 0x704083810d042e 0xd9c0fd88c1098e)) (q (w 0x21dc3bc87ab112a 0x1a428685590c32 0x191c3328621099a 0x29aa263c3970c8a) (w 0x1eac06583130fba 0x1a42ac858d0126 0x18cc394839d074a 0x1c8438886750d26))) (q (q (w 0x230c26386550d62 0x184c4be4093918a 0x138439940cb8912 0x1cec2668a988627) (w 0xe9612b80190e72 0x131e212892f0771 0x1c9439480cb0e4d 0x275c50140cb8e5a)) (q (w 0x1e6c4af458d8c12 0x28441cb86148c27 0x26042e846218cca 0x17841c583970cbe) (w 0x18842668a590f12 0x7d430983fd0196 0xff64f486fe8197 0xe9412b898f0195))))) (q (q (q (q (w 0x32e270844f01da 0x284c41883970f11 0xf22076ca391442 0xe96099816d00a6) (w 0x95c12a821101d9 0x5e446240cb8196 0x3b632086630d42 0x14fa1e4c1790c45)) (q (w 0x194c3248613861e 0xe5c1c7827b084a 0x280c2c6838b13d2 0x188e47886468c43) (w 0x191635181730d09 0xe5c34981730ce9 0x24c31186451406 0x8540f582750256))) (q (q (w 0x24e06580ed03ea 0x1c8634f81730d01 0x2acc51c83971061 0x1f7612a820f0f37) (w 0x24e12b80931526 0x27bc26689210625 0x6439c873b0e6e 0xe7413d86128627)) (q (w 0x1ac438886ff084a 0x280c310838b0caa 0x1e4c29a458d8b1a 0x1cb4321866502f2) (w 0x176c4af858d0d46 0xc4c07687850bea 0x1f74049c0cb0126 0x1092049c0931526)))) (q (q (q (w 0xf7c19680cb91c2 0x24a076ca9b07ba 0x1e6c509409384ae 0x24e049821104aa) (w 0xc4e31181730791 0xf2621083b112dd 0x9c2049c2570125 0x28bc24e81ef144a)) (q (w 0x6ca24ec837136a 0x13443bc846308ae 0x2a6428686150e6a 0x29244f781e512fe) (w 0x1ad439787370e02 0x241c28241b38e72 0x6cc268c3e10842 0x1274121801904ae))) (q (q (w 0x29220d9c09304aa 0x954108801909a2 0x1c4200cc0930366 0x1ddc3c040938a86) (w 0xe4c38041b392fa 0x1334332449d8dfe 0x18d453e869489a3 0x83400045358f16)) (q (w 0x163639086608a87 0x155a309c3e30841 0x19da00dc4470036 0x4d4415444782e6) (w 0x13ac22b8a548aaf 0xa7a310c8811442 0x43413445978b2e 0x95451747218502)))))) (q (q (q (q (q (w 0x427180188eef 0x199c0bf86248033 0x99a189c3130c46 0xe5c4d342678382) (w 0x20c44408a1314aa 0x95412b82071472 0xe4c52446238032 0x1cda3c5c8311426)) (q (w 0x1e4e3ad87290726 0x132c28384870365 0x127624e870c8f37 0x234a311c4e30c45) (w 0x7d42a147dd834a 0x141a00cc6230032 0xb361fb8423059a 0x222200cc4e10031))) (q (q (w 0x101c43c454382fa 0x644255440788ae 0xb6c09983cc8957 0x1aee18786ba8c47) (w 0xf3419b83d10b69 0xfb41e545b5879e 0x21e640285d89057 0xa5418d88190535)) (q (w 0x15c027851c8637 0x1d619480749033 0x1c9a460c0370039 0x1602461c69d0806) (w 0x1e8a462c2d910f6 0x1e8e2858a650912 0x1e6c28248d79016 0x2a5c2b7897c8f37)))) (q (q (q (w 0x14ac3bd872d0bb6 0x1ca446180690186 0x25f2061c693021a 0xf2c52983530b8a) (w 0x222c54b85db0db2 0xb3c44684770d46 0x2194430801d057a 0x1a7c270869b0852)) (q (w 0xb3446b43539176 0x1a7c22b8353140e 0x10a442e868f0396 0xb7446184e10d36) (w 0x100c323839711fa 0x7415088611012 0x131a1a9c8bb10ca 0x14ae00e8325054e))) (q (q (w 0x171636c895d1509 0x1e8c33a82cd0e59 0x171431980c3059b 0x1bfc394842908ae) (w 0x202429583530e4a 0x2174270886510c2 0xa8447e82dd1186 0x1e6a16ec8bb003a)) (q (w 0x115c3d186a3152e 0x246a1a9c68f0d3e 0xe5c1a983b7876e 0x1a6c32381cb0852) (w 0x138443284030d1e 0x202416e806310ba 0x22ec00e82a110c2 0x30c22b82cc86a7))))) (q (q (q (q (w 0xedc461801d0e52 0x1bfc31984290396 0x7446183530e4a 0x18c42e84e110ca) (w 0xd7c16e88bb00f2 0xda061c8fd000a 0x234c4f285d50b12 0x7406181b50116)) (q (w 0x30e45d8861000a 0xb361b283690985 0x122442285fd09d2 0x21a43bb880b1142) (w 0x1a6c22b88c30a16 0x100c34f886509c2 0x6ce16681b285bb 0x13aa16ec8bb05b9))) (q (q (w 0x12241a9c8450bfa 0x115c3bb880b142e 0x142c16e87250e52 0x22ec27088c310ca) (w 0x894108800885bb 0x22ec061886105ba 0x186c4e48008844b 0x74c16e8325054e)) (q (w 0x8940da808b0afe 0x218400e84e10d8e 0x2532061c0c31176 0x17544cc88fd113a) (w 0xb6448d80270632 0x7445d88610186 0x67c4c840c389c6 0x151c35e41b58872)))) (q (q (q (w 0x63e046818e844b 0xa9e3ed84030b25 0xb7639284030d35 0xd9639484030d3d) (w 0x100c43488a10365 0x285c1a941b388ae 0x1ddc40584890366 0x219422b88c30a16)) (q (w 0x2ca0d9c2dd06ca 0x6cc16c898f152e 0x6ce22780c3054e 0xa9e00581391251) (w 0xf3c1e683dd0685 0xb6c40c82dd803a 0x138c06181b30016 0xabc2f089188367))) (q (q (w 0x22343c082cf0bfa 0x115c244850b0716 0x2234301876886a7 0xda63a18a1f0852) (w 0x1d2c50f84891225 0xede22b850b0e86 0x100e0ce89071139 0x141c20186cf094d)) (q (w 0x100e00e82a107c2 0x741f088131182 0x14ae097859e8987 0x25a2261c4e30985) (w 0xd4a178c29505e2 0x17642f985a3099a 0x30c42887eb0b5e 0x188c22784c3131e)))))))) (q (q (q (q (q (q (q (w 0xd4e00e84210366 0x115c21482cd0c51 0x168c266848909f2 0x16bc3ed85d90be6) (w 0x6ca166c50b0fd6 0xb6c16e459f90a2 0x30c2cf82cd0266 0x113c261898f0366)) (q (w 0x30e271835307a2 0x6ce061849b0039 0xb36302843b1351 0xb76499843b0c35) (w 0xb6416682cb1351 0xabe1928425055e 0x138c0d980c3003a 0x10ec21e84be8187))) (q (q (w 0xd4e211801c8367 0x141a21dc3410fc9 0x1084261c79f05ee 0x20341a183a48b3f) (w 0x30e27080c2874b 0x17aa2e2c0c711bd 0x1d1a1bcc79f06f2 0x1d221dbc73f076e)) (q (w 0x1cfc3a3874b06d2 0x137c00e838b0ae6 0x253426f83b686d3 0xe2c3cf84390e92) (w 0xc9418c8421003a 0xede00e8353061e 0xedc2cfc8130b3d 0x13b21dbc01d06a6)))) (q (q (q (w 0x177e28585df0eea 0x202a2f5c5d106c9 0x177c2f545fd899a 0xc94187838b10ca) (w 0x17f4405801d06a6 0x177e1db88c310ca 0x10822f5c2db054d 0x10822efc01d0bbe)) (q (w 0xd4c43085d50b12 0x177e2ef83b7003a 0x218419284030fe9 0x742ef8353076e) (w 0xede16a879e86a7 0x1fdc36684990f3d 0xede06283ab076e 0x1fca10fc11d043d))) (q (q (w 0xda418244038366 0x137c227894d06fa 0x741ef83e10806 0xda600e842506a6) (w 0x1d0c31085f701f1 0x67c3a3874b0e92 0x115c2ee437d8342 0x1d2450f873f0e86)) (q (w 0x253401887470e96 0xf44192842d09be 0xd4c00e83df07c2 0x159a1b4c369061e) (w 0x18343ba80370a16 0x1e941b2848909f2 0x17f415285811186 0x30c285886509ca))))) (q (q (q (q (w 0xc41f0880b07a2 0xf741ef88610536 0xde1b4801d06a6 0x1eba1a9c201011d) (w 0xd4c24243658422 0xefc18343539342 0x1de079807686d3 0x142c16e837d0bd1)) (q (w 0x741ef83e107a2 0x2374100848486fb 0x4d409983c306fa 0x137c1bf816f02d6) (w 0x12aa1bec037085a 0x17a4211437f8332 0x108a24cca37003a 0xdf600e8a3706fa))) (q (q (w 0x892255c52f0845 0xa641dc89a30a5a 0xdf401b8a370932 0x8941d58a36844b) (w 0x6541bf437d803a 0x25c0f8806086ff 0x25e2ab803680c3 0x10ac272802508a5)) (q (w 0xb2c15f87a10b02 0xa4c14880c3146e 0xc1a112c37d044a 0xeec373437d8786) (w 0x10821ddc6f50cde 0x108400e4499875a 0x89418785c28acf 0x25e04b87048b87)))) (q (q (q (w 0x7418c879f1181 0x3cc0de45dd844a 0x2340b6816f026a 0x1cfc21485c30db6) (w 0x1bc43a1874709be 0x7419285dd0e92 0x6f611280370186 0x25a2e1c7470535)) (q (w 0x25e244850b09fe 0x174227fc08d0f4d 0x19ec04b860f0bc2 0x170c01887430e96) (w 0xf741f18325063e 0x741e882f507c2 0x114a04bc225061e 0x5bc2e480f70052))) (q (q (w 0x14ac1e3830105fe 0x159c27283b9069e 0x25c0de80370186 0x89400e831f064a) (w 0xec41d240298856 0x6f42b389a30a5a 0x89418f8319012e 0xa6014801d006e)) (q (w 0x5c204bc94111a9 0xab44a940c38112 0x2cc1bf808902e3 0x10e4227852f0c46) (w 0xa401b82d9129a 0x7418f83250632 0xbdc23f4037844a 0x17542c48566837b)))))) (q (q (q (q (q (w 0xa401b83e11026 0x1e1400ec01d044a 0x1454287875c8053 0x143c288875a806f) (w 0x195c5288694844b 0x3cc43742ff9562 0x740d781fe8603 0xbd417d86cc83ff)) (q (w 0x2b6056824e874b 0x1d7a127c9d30d3d 0x140439b4037806e 0xcc619884248763) (w 0xf1e00e857702bd 0xf763ab85150ea9 0x140652485171425 0x142e35085150d3d))) (q (q (w 0x72c43185170e69 0x97600e825d0002 0xda295c3ab07dd 0x6bc3164037844a) (w 0xec439d42258c76 0x159e1cc87f08763 0x15de41b849713b1 0x1df22e1c78f04d1)) (q (w 0x740af45c9803a 0x58e00e816282bf 0x10621b8c01d06e1 0x7420a4419803a) (w 0x58600e8160882b 0x105a0b2c01d02c9 0x742094417803a 0xdd600e83748827)))) (q (q (q (w 0xdca1bbc01d06ed 0x7443b4373803a 0x177600e88d88ba3 0x280a2efc01d1111) (w 0x7447745e9803a 0x17f600e89148bef 0x1e22301c01d122d 0x742ac4605803a)) (q (w 0x183600e86188ab3 0x1ec2307c01d121d 0x742864619803a 0x186e00e86c28a1b) (w 0x2522310c01d1219 0x742d94623803a 0x600e80008b67 0x1e62314c01d0f19))) (q (q (w 0x744c246c3803a 0x1b3e00e877e8d9b 0x248236dc01d12f1 0x7430546ff803a) (w 0x182600e86088c17 0x207a06cc01d01b1 0x745234725803a 0x1d2e00e8a808e7f)) (q (w 0x1afa0adc01d02b5 0x7447f46bf803a 0x1b8600e86e08ed3 0x23ca29ec01d0a79) (w 0x743fd4777803a 0x73600e81cc8ef7 0x15323bec01d1539 0x744d3454d803a))))) (q (q (q (q (w 0x1e1600e898a8eff 0x18523c4c01d1311 0x744884615803a 0x24e00e80928f1b) (w 0x14a200cc01d0031 0x742da4529803a 0x7600e85428b6b 0x17e02f821f0d19)) (q (w 0x18ca10fc81506ed 0xb4c3fb454394da 0xe6c1d085908f1f 0xe8608681608737) (w 0x104a064c0c90a4d 0x145c1c986190fbe 0x5943d585588f33 0x2561fb80948f37))) (q (q (w 0x16023d0c1cb0c41 0xdca162c2c5057e 0x16415347a3902a 0xfcc15c42a783be) (w 0xcb619684228f4f 0x29023d7c3f70841 0xf8440947b18fc2 0x2c02c89aa8fc3)) (q (w 0x77615381dc80b3 0x1b9a153c06902c1 0x1fc653187070ef6 0xdda3fac0290bb5) (w 0x156c30743778b56 0x1fee0968a7a8ab7 0x150e349854302c1 0x15d21a5c17f0695)))) (q (q (q (w 0x17a4396480b8aae 0x1c8c54480950716 0x1a4c0b986750e56 0x25612c86551016) (w 0x19d4349811f1155 0x25438f818102f6 0x20c42ba82590caa 0x3845384095841e)) (q (w 0x60c33a817d0d26 0x25438f855f0c66 0x39c4d580dc81c3 0x3843ed804f00a2) (w 0x5f4349811b04b2 0x157c31981830cea 0x372070c0950e3e 0x3940b5811f04ae))) (q (q (w 0x5f433a869301c2 0x18cc38f81830abe 0xbe42c540e1812a 0x1c8c4708a670846) (w 0x384309813d01c2 0x39e09a80dc81c3 0x1a4c072816b04ae 0x18cc070867502ea)) (q (w 0x297436840e1812a 0x145411e4257823e 0x95439580191062 0x1a4c12b80dd047b) (w 0x19540bf867502f2 0x38604a863301c2 0x21043ed81311355 0x26aa098c0dd01c2))))))) (q (q (q (q (q (q (w 0x48c1378a91014e 0x4c434981750cea 0x1c8c12d8831110e 0x37407080950c66) (w 0x2f407b4131847a 0x5e4091869302d6 0x9641a586550cea 0x38404a86330262)) (q (w 0x26aa04ac23d01ba 0x178c28640bd84b2 0x1444014861681c3 0x141c39641238912) (w 0xc2c16987728263 0x105a11ec31d0612 0xecc1984257862e 0x105e54d83ef0697))) (q (q (w 0x28aa2afc2ad0fb5 0x96441d85758f82 0x13944dc855e8b17 0x17ac0ee82d912a6) (w 0x14542e880dd00c6 0x28ac04a872b0f7e 0x162c0a8805f01ba 0x22aa2afc0dd09e2)) (q (w 0x1c8c5158887026a 0x157e06e855f0d26 0x1c8c12c88871455 0x260429f45eb81ba) (w 0x1b941ce825b0462 0x1c4435885e90716 0x14342f085eb0caa 0x1cac2af872d0a22)))) (q (q (q (w 0x157e0db857e873b 0x2a2c02f811f02d5 0x5aa2f0c0c701ba 0x17ae424816f0ff6) (w 0x1cac17b85e90261 0x1084211838b11c2 0x3e439541318e46 0x81c4e780468c2f)) (q (w 0x185c1e881308cab 0x1c9c25686550e5a 0x1f1c10586328263 0x74c41a4617812a) (w 0x4c430b872d04e2 0x178433a85eb00be 0x91c1258217018e 0x1f8c1ce86eb01ba))) (q (q (w 0x4c601486070c1a 0x4c4123c5150e55 0x76454782708263 0x4c606e839d0262) (w 0x242c027857f0fb5 0xe740ec87ad0c9a 0x4c609881a501ba 0x91c3118a8b00bd)) (q (w 0x41c1ce80950d26 0x8ec02340e781ce 0x17860e98047939a 0x23542f5c3d11415) (w 0x11d4167872b01f2 0x22542f0872d0912 0x143430686070bc6 0x85c0e082470052))))) (q (q (q (q (w 0x12b4073827304ea 0x4c439380dd073a 0x4c622189b481cf 0x91e073820d0e51) (w 0x1ca421584970261 0x113425f413181ce 0xe7622780e70e52 0x374215847b1455)) (q (w 0x9644f786ce889b 0x150a2f0c0950e3e 0xc942f04617820e 0xe74395830f142e) (w 0x4c40738729089a 0x23e40ea88308263 0x4c606e842b0262 0x21ea0eac8f901b9))) (q (q (w 0x1c8c04a89510c2e 0x41c09a8542873b 0x7b40ea444d812a 0x19d40a6804d033a) (w 0xf2c396835507b6 0xf441ce844d03c2 0x3742ac86db0f56 0xc3c12386d5012a)) (q (w 0xca419087230812 0x39c39483250e3e 0x5361f58a72809b 0x24ec13a890b11ed) (w 0x3744d48309004e 0x1ca425f81f3048e 0x9e237804d01ce 0x9622980250615)))) (q (q (q (w 0x139401282a51391 0x12fc0f981311062 0x13401380e70e52 0x4b41a98308804f) (w 0x89c485827308fa 0x139401282ad0fb6 0x1c9c10988311342 0x7cc09880dd004e)) (q (w 0x1340738729097e 0x13601485f4804f 0xa42fa84eb0e55 0x132c2818a16825b) (w 0x1cac22a84b9025a 0x9e0738729004e 0x19aa096c07d0615 0x110c4dd88ab092e))) (q (q (w 0x1cb410882470263 0x39c39480dd0ac6 0x1ca41088831004e 0x19ac138402781ce) (w 0xd3c21040dd84e6 0x756297842081cf 0x22b20f6c2e1050d 0x9ac01f8013038e)) (q (w 0x1864298862302c2 0x1642123c60f0fce 0x1b6a135c38d0722 0x20721a7c51307b6) (w 0xa043044353825e 0x182a1c8c6fb071b 0xafc2fd439d899a 0xc241858423084a)))))) (q (q (q (q (q (w 0x11f6214874e889b 0x11da25fc2551101 0x24742ac40e181c2 0x158e10888588a87) (w 0x17a42fe836711a9 0x22d426684c486cf 0x158c4da860f0e76 0x67413882170e72)) (q (w 0x278c10883b08bc3 0x136c3078503101e 0x1784380819d0ac6 0xec639a81f303d6) (w 0x178627084290e65 0x1c7c28183670e75 0x137c110873909b6 0x10a447c87330e02))) (q (q (w 0x22d42f086ed033a 0xec40f581f30c1e 0x81c2b187350dae 0x7ce110862083d7) (w 0x5621b3c5490e41 0xb643b2415985b2 0x9d445588868763 0x1a42a6411f823e)) (q (w 0x152611b888689b7 0x153606d821f1339 0x16a42ee8a3306e5 0x93c25945638c1a) (w 0x2552259c69f0d46 0x76424043f387e6 0x97428b87008903 0xadc258425d90c6)))) (q (q (q (w 0x212c3ec42b38566 0xd9c2fb45e1811a 0x220428a8a1286cf 0x182e1f087fc8bf7) (w 0x1ff401b83e110b1 0x185e28a8a15006e 0xdc30b860b097d 0x20e225fc01910b2)) (q (w 0x215230bca130a1e 0x138c2708019055e 0x145c32042af897e 0x95428044e38c6a) (w 0x43426d42558422 0x12fc12a801889b7 0x6625f82af0936 0xdc212ac3250365))) (q (q (w 0xfa44cd42af866e 0x18ce2e7822c897f 0x129c326c19d11f1 0x20040ef4655940a) (w 0x22c15588e68cd7 0x1ac61c984148ceb 0x1b3e148833d0f65 0xdac1ac84c3130d)) (q (w 0x10f40f743598842 0x10f61e8841483df 0x1e22368c29511c9 0xfa415c46d58a26) (w 0x95e28c82568dcb 0x15ea178c2fb05e1 0xa6436742fb8a1e 0x12a60d984a88a33))))) (q (q (q (q (w 0x17221dbc325076d 0xa3c1d2457b8a2e 0x15e02b8058874b 0x1e1202cc19d0261) (w 0x144c3c641318a22 0x14a628a85288b93 0x1dfa203c517080d 0xa5c1d246cf8a2a)) (q (w 0xe76287839c874b 0x130a375c3dd11c5 0x6742ba441d883a 0x15d612c80088987) (w 0x221a21ec5b10879 0x904184471f84b2 0x145431f42418eca 0x143c38747218c82))) (q (q (w 0x20dc29d472b8e1a 0x1a0c28a86808a77 0x1c2c28a870c8ee7 0x1e1631487008eff) (w 0x111e55284470cad 0x17f22e7c5cf0c3d 0x1bb434a8657019a 0x1eb612c82fe8f13)) (q (w 0x7be23f81ef0909 0x3b23e0c019004d 0x133409147c78d32 0x9bc11c81468247) (w 0x9be1a584aa828f 0xfdc3d7884f0f21 0x27fc3cf8a868f23 0x1a6429747af9272)))) (q (q (q (w 0x1f9e26e85028fb7 0x1c8610782110e41 0x1e7a3fdc01904b5 0x6c22246d18da2) (w 0x204435383728037 0xba423846a78b4e 0x10a438342e185c2 0x272c37a48018e12)) (q (w 0x20461c986289017 0xb162c482c50535 0x16260908a5d119d 0x11a423582cb0f9d) (w 0x18fc034869e88d3 0x20562d5837288d7 0x2ae05780ab0f69 0x75240cc5170ead))) (q (q (w 0x12bc1ce41d58696 0x207e01485b10826 0x68a41dc5e90d05 0x183444a89610d7e) (w 0x150401485f51452 0x103453788330b7e 0xf5c41d8393073e 0x1454339867907a6)) (q (w 0x103633b8683099a 0x118c30082330491 0x133428a84eb1452 0x2254249858f092a) (w 0x19e43068609073a 0x4c428a86730cd2 0xa42fa8249899a 0x1a0c28a8399073e))))))))) (q (q (q (q (q (q (q (q (w 0x28a249c40d0cee 0x10342498029103e 0x1a0c26685150cee 0x133428a84ec8147) (w 0x1363418515009a 0x103628a846109d5 0x148c2c38a290345 0x19e4212830f12b6)) (q (w 0x1b3411985150cd2 0x103412483470ab6 0xe742ed85f5092a 0x1341c580290c12) (w 0x1a0c26685150262 0xe2c2f4404d8146 0x28c1e884210347 0x1082026c683009a))) (q (q (w 0x42051c423151a 0x3bc07980cf030a 0x8ce0e0826c819f 0x27fa124c0850bb1) (w 0x14fa1a3c9730b76 0x11e4229440d8fea 0x119c15287a9060a 0x28c223cca830536)) (q (w 0xe4c36a449383b2 0x14fe287878c892b 0xf222a0c12b04e5 0xd7a1e4c7c30a5e) (w 0xf8436c458782b2 0x19a60ec88e88b1f 0x1132339c2ef0849 0x3241cd444d864a)))) (q (q (q (w 0xaac045830c8193 0xa943ea439b85b2 0xdd449b84188cf3 0x152c3b585a90b62) (w 0x50409f889686eb 0xb8c26886fe8283 0x1fdc32e86630cb6 0x1e7c1d5838b05aa)) (q (w 0xaca268c3a70cb6 0x6c49383ef0ade 0x133c2ed87970cca 0x1bfc014850d099a) (w 0xd8c32c851508ae 0x1e7c16f83ab0716 0x1992159c6630cb6 0x198c32d831b0bd2))) (q (q (w 0xb7c159866085bf 0xeac1c5865d0852 0x1e3c32f865b0f3e 0x196c3cf83a70baa) (w 0xb7e1d283b68567 0x1fdc16f84d10cc1 0x1e7c2ea82b305aa 0xae2159c3a70cb6)) (q (w 0xae63cf83ab07de 0xb5628882810e49 0x10941598a350841 0x270c32542b38566) (w 0x52a16fc80500ee 0x72c3b4431b87da 0x156a267c221076f 0x134611081f31286))))) (q (q (q (q (w 0xfb4282823f153d 0xe6430086e08a23 0x17a42758411081e 0x181c2fa85b1099a) (w 0x194c32485130052 0x144410986610cca 0xb7c32386630cae 0xb7e00c825b0462)) (q (w 0xf3c19b88d50cc5 0x19443068221112a 0xc6c33282750a26 0x192c028804900a6) (w 0x16243b788cf0242 0x193c32b82df05fe 0x1dbc32542df8032 0x2a94527855100ee))) (q (q (w 0x14ea16fc65705be 0x193218dc20d139e 0xc6e00c831b03a6 0x1ce21ccc0190985) (w 0x103e350864102fa 0x144600c8a5304b5 0x1ed2289c01909c9 0x30c0ef8193016a)) (q (w 0x4d444782091132 0x16d416c81dc8187 0xe6418d81350412 0x1be428b802713d6) (w 0x173c06e41dd8032 0x105437b83d112c6 0x58c3b585b10bbe 0x6140ee868d1166)))) (q (q (q (w 0xe6418d88370c5a 0x145c327802713d6 0x372104c0190df2 0xdd40af4047808e) (w 0x16d44dc81070dbe 0x774346804705b2 0x1be428b802713d6 0xc6c1cc82090426)) (q (w 0x47c337415f8032 0x57c0bd81810d1a 0x47e00c864f106e 0x1bb418d849b0a21) (w 0x1bb42c78019023e 0x17a08fc019023e 0xe6408f80c70186 0x1062061c0190636))) (q (q (w 0x10f4282411f8a2e 0x1ce20afc4cb0d4e 0x16c422a841509de 0x1dac0d284530eea) (w 0x10bc1e3829d0a96 0x15ea0eec447102e 0x1a54333818102be 0x17c0ee86470d42)) (q (w 0x144c01383ff111e 0x11ec08382370186 0x26ec455805504a6 0x8fc28283d10886) (w 0x96c02c885913de 0xfc202cc31b0032 0xe6441a80590032 0x17440868aaa80b3)))))) (q (q (q (q (q (w 0x30e2e885c10c46 0x1cd20afc2b90f61 0x143c55b88190936 0x7763aa81f510c6) (w 0x1cd43a1815f00b1 0x1d5a0afc7551032 0x7740af87590a1e 0x57c25683dc82bf)) (q (w 0x7760fa825c82bf 0x57c0e5849b0efd 0x8260e080191456 0x185a129c1a10c2d) (w 0x8244dd80370422 0x72c104872b0382 0x26ec29d415f82be 0x77442c821110aa))) (q (q (w 0x198a0afc1c102be 0x1cd20eec6650a1e 0x8dc28042099032 0x18c185425d8422) (w 0xc6e21f884c8573 0x84418d889d04b9 0x84411b861684bb 0x1bec28786f886eb)) (q (w 0x97612e83748733 0x5aa1bac0cd0565 0x64056822f0162 0xf1e12e8036815b) (w 0x1c843b9817509b5 0x2c405385fb1522 0x1dfc285822f046e 0x29e12e815f0032)))) (q (q (q (w 0x6412d860b1069 0x29c466823b045f 0x2b2053c3c704ba 0xf1c0538237045e) (w 0xe62053c25d10b2 0x145c38640ad8032 0x26dc136422f8e02 0x9762b685790a66)) (q (w 0x9b63a9850f0ea1 0x108a1ccc3250611 0x215419284690952 0x1e9419284aa878f) (w 0x21541088253078e 0x14121e3c49b04a7 0x1284280829b09ae 0x921eec8130946))) (q (q (w 0xf7423382a50856 0x3721f8c0190a0e 0xfc443943ff943a 0xf7426583210ba6) (w 0x8242838505090e 0xf1c129801910b6 0x84412c85008643 0xffc190822e87bb)) (q (w 0x94c1e380a703ea 0x221403188c88643 0x6bc21483c30616 0xa6c43986af0546) (w 0x1b9441b84df0812 0xc84104815f07ca 0x94c1e3885b0442 0x6427283f18032))))) (q (q (q (q (w 0x119c15285e487ff 0x20dc204829b129e 0xfc41ff83e5097e 0xc840fa80190856) (w 0x1efc06e43f184a6 0x641ee83f1045e 0xf761e380a703ea 0x1db4034821309c5)) (q (w 0xfc600c885b0442 0x102423382a50049 0x20dc00c83e51046 0xadc1728a3e804b) (w 0x11dc26284c9086a 0x17bc45c844b08e6 0x36c06b85cb0bae 0x6bc21483f104ba))) (q (q (w 0x216c110802510e6 0x84406e40258032 0x10ac012822f04bb 0x824053815f03ea) (w 0x94c1ee88570642 0xc6442c4025878e 0x1ff42108423108e 0x216401b8813109e)) (q (w 0xdc42c83e1004a 0x8fc2fd4025804a 0x6840cf85fa814f 0x9e410e826882bf) (w 0x1f8c12580ac8413 0x25cc1d28346845f 0x34401384df006e 0x68400c8569045e)))) (q (q (q (w 0x11320eec0ad03ba 0x6840ee81fd00c6 0xf844b141dd806e 0x94e0ee822f804a) (w 0x29a218cc3e103b9 0x232c42785050f3e 0x294c0d083190842 0x7760ee81f504a6)) (q (w 0x12ec21282bf098d 0x11e2129c45309be 0x12ec01281a1125e 0x69425c825308f6) (w 0x2b40d7826d004a 0x131a129c22f03ba 0x9b423384df097a 0x94c3e280ad035e))) (q (q (w 0x162056c1dd045e 0x29c44e41dd89be 0x2b60568037033a 0x7d4511853b09ed) (w 0x2b412d422f804a 0x25fc10a40ad8032 0x2b40af841703ea 0x185a0afc025006e)) (q (w 0x964117421584b2 0x2b40af8211042a 0x942bb8858815b 0x1e0a0afc0ad10aa) (w 0x26941ae815f08ce 0x9442a84970a0e 0x9ca0afc0ad10b2 0x84418d81db0786))))))) (q (q (q (q (q (q (w 0x125c0fa8507134a 0x2b442a88590f92 0x960af844f004a 0x94000820d10b1) (w 0x83410380a6815b 0x2b444e80250002 0x2b61ba8a42814f 0x4053820d006d)) (q (w 0x26ec4c94025804a 0x18c36440378e92 0x157c09c85d8814f 0x57c01b86c882bf) (w 0x9d409b80190406 0x15fc1248204806f 0xde13a8137006e 0x18620afc127135d))) (q (q (w 0x23d40b641db804a 0x8840fb85428407 0x177210ac02503e6 0x941d186050782) (w 0x9264f986a0845f 0x13b2129c0250831 0x94274425b804a 0xc6601284ea84db)) (q (w 0x12c218dc0250969 0x9427c4321804a 0xdd601284fa868f 0x13f21d2c0250825) (w 0x942e843c1804a 0xf7601285dc878f 0x180a1f8c0250bf9 0x942dc43ff804a)))) (q (q (q (w 0xa601280288827 0x156220ac0250c09 0x943064419804a 0x10f6012860e886b) (w 0x186a21fc0250a19 0x943104443804a 0x119e0128622889b 0x1b0a234c0250c51)) (q (w 0x943664479804a 0x125e01286da88f7 0x1c92200c0250801 0x940ad44a1804a) (w 0x128e012853c82b7 0x1dea258c0250eed 0x940e644b5804a 0x12f60128976839b))) (q (q (w 0x185226bc0250ef9 0x940ff44db804a 0x138e01287f083ff 0x91a0f9c02503e5) (w 0x940704247804a 0x13a601286b081c3 0x1e6a275c0250ac5 0x9425944ed804a)) (q (w 0x13be01287848967 0x1e8227bc0250ab5 0x943c444f9804a 0x1036012840c89f7) (w 0xeda27ec0251021 0x9426743b7804a 0x134601284d0899f 0x10d2012c0250185))))) (q (q (q (q (w 0x8344e740c38fc6 0x30e061824c8a03 0xfc2285ca5f0869 0x10a441f450d8442) (w 0x11e4383450f887e 0x115c17e45158e12 0x14f6031889e8a2f 0x1c2438388b90dcd)) (q (w 0x15661e883dc8a87 0x6e433784a513cd 0x158e11084f88ab7 0xdac376817707b9) (w 0x1bb22b4c66f0d1a 0x59c177456f87c2 0x1bc415f882285df 0xdf404483528aef))) (q (q (w 0x1bc43b182ef1132 0x1d8c1c585690aee 0x1b9c1c686fb0de2 0xbbe1e886f90cde) (w 0x60434687d70c9d 0x14ac37683dd02ee 0x1be4177838d0df6 0xd8c1c583d10de2)) (q (w 0x1562177c6e70cde 0x1bc429586ed0716 0x193c49f862c86a7 0x1bb41a981810306) (w 0xd4e37884f10a56 0x1bea1bec1810b91 0x1be41a9852b8bd2 0x1bca1a9c66f0716)))) (q (q (q (w 0x1bd4287855989be 0x121c47486690382 0x14ac2828507120e 0x15a637c83530716) (w 0xb8c1f987a7008d 0x1bfc4b786f6808f 0xe9c02386fb0c3a 0xe2c378879f0756)) (q (w 0x1bcc37c856906a6 0x84c316404789be 0x1bfc0c186f705c7 0x19bc1c5861d0a7e) (w 0x8fc48343f38df2 0x1bb41f986fb0a0a 0xd4c26f86f3008e 0x1be2177c2ef008f))) (q (q (w 0x107437d43538346 0x1bc4177842306a6 0x10760e080e087e7 0x7b21dec28f0779) (w 0x202c2878471039e 0x166421f85e30de6 0x11bc37486ef1066 0xac41c5846909be)) (q (w 0x7b42c086f483db 0xe2c234830f057e 0x7b40ae829a83db 0xf542838487077a) (w 0xf7437d83d107b2 0x1b9c1c586f106fa 0x1bb40c080fd008e 0xe3207ec66f07e6)))))) (q (q (q (q (q (w 0x83c179415d87b6 0xbca15fc62d03db 0x1bec1778507094a 0x193c1d486f902ba) (w 0x1b9c1f986ed01fa 0x11e33786f1008e 0x3f610784a70a0d 0x177c316899b058a)) (q (w 0xe2c1e886f1095a 0x834000415d808e 0xb3c23a8a4505df 0x25a21bec4870dea) (w 0x10fc2f1837d10e2 0xed4283804700b2 0x1014023815d0dee 0xa42d8404787a2))) (q (q (w 0x154440e4047808e 0x18b40aec9f11346 0x6040c1868d0c9e 0x19bc023837d82ee) (w 0xe2c1be83dc808f 0x1412023c0470cde 0xf841dac6f106b2 0x11e02386ed077b)) (q (w 0xf5614085570dcd 0x11c37d85e90df1 0xfdc1da43d98716 0xed61ec83530df6) (w 0x52e14d82f90295 0x108c0a5835b0291 0x52e09083e3109e 0xf641a983ed0df5)))) (q (q (q (w 0xd4e463841485f3 0x1be41c5852b0716 0x60437642f985f2 0x1bc41fd83ef0cde) (w 0xfce26f802687df 0xfee1e8830f0f32 0x1bcc1fd82a50259 0x1bdc37c83a30d9e)) (q (w 0x614346862d0426 0xcc2096c3ef02f6 0x19bc0bf862d008e 0xfbc09686ed07ee) (w 0x60c2b7412d8c9e 0xfbe09681ed0c5a 0x1e642948559004d 0x1be410886f7062e))) (q (q (w 0x1bb409683d105e6 0xafc1f7866f07ee 0x2a8c4fd412d825a 0x1e4428242bf825a) (w 0x8fc08187fa87df 0x40e2108505138a 0x193c12c84dd0ab5 0x4f614a828f027a)) (q (w 0x4f40c281030dd9 0x40e15f862d025a 0x61432787fd05e5 0x1bc408183ef0dda) (w 0x40e15f862d025a 0x60c37680470841 0xafc31681030cde 0xed44034047825a))))) (q (q (q (q (w 0x4b61be86ec8207 0x1032081c66f0206 0xc3c37c89fb0462 0x5a421183450dee) (w 0x193c0c086ed065a 0x1bc437486a902ba 0x4f633780470df6 0x60c327896d0dd9)) (q (w 0x1bc409e862d02fe 0x18b2081c1030cde 0x5d432786ed1536 0x40c346817302ee) (w 0x19ba081c66f0de2 0xf54304412d825a 0xf4402386fb0df2 0x75209ec66f0206))) (q (q (w 0x5d431686f10ec6 0x40c13781730c9e 0x193c0ba862d0de2 0x1a34337812d02e6) (w 0xed42104103827a 0xbcc0f8814e825b 0x8440dc413d8206 0x20c4f6415d84b2)) (q (w 0xb243468105119e 0x40c376833502fa 0x1bc43b1815d05ea 0x40c37888a90c5a) (w 0x32a041c13d03da 0x20b440e415d87ea 0x46c0b4c52d0bfe 0x574376817d0d1a)))) (q (q (q (w 0x18b4378813d0106 0x200a041c10303da 0x40c04180c10de2 0x30437885d502ba) (w 0x1a3208dc1030106 0x46c376817d02d2 0x7b431680830172 0x184c08140838206)) (q (w 0xe8c2f44103876a 0x1be408186ed0237 0x20c32780470df6 0x40e1f1812c8107) (w 0x4b61f189fd0841 0xd5a02fc4df00bd 0x7a423240398072 0xaec1a383c10c02))) (q (q (w 0x5dc33d413d89ce 0x320aec7310d32 0x5dc2de416984b2 0x5f400841b98fda) (w 0xe4c36740118fda 0x7a610a84ec83ab 0xfb40a883e1088d 0x7c6077886683db)) (q (w 0x11a11fcaa50d29 0x19c4110801907e2 0x11c04a805901a2 0x16f2137c1810032) (w 0x154413780770ede 0x7b41f683e1047e 0x1434380426f8302 0x25402c80d1051f)))))))) (q (q (q (q (q (q (q (w 0xf841378019008e 0x15443b787ec8577 0x9bc15d82bf80ee 0x7b41f683e1047e) (w 0xfc406385b684df 0xb7c02c86510442 0x8fc00c804704de 0x7b60f683ed07c2)) (q (w 0x18d432b817f0ced 0xfb41f081ed149e 0x5b4029894683db 0x9be4d1892d02d6) (w 0x25fc2ba42bb820e 0x265c36b85630e6a 0x1c04398826f1122 0x11c0f682bb00b2))) (q (q (w 0x162c380426f8032 0x1cd215dc01909e2 0x2924417897f0ac6 0x5ac08382bb04b2) (w 0x11c0f6826f01d2 0x60c2b5426f8032 0x6b40e242bb954e 0x88c3818709034e)) (q (w 0x92c04981fb0436 0x3a403183f111be 0x15b40b5816d018e 0x76c2d584190af2) (w 0x19c40c1862e8127 0x19fc0c1863c838b 0x41c0e2822109f2 0x25fc26180010126)))) (q (q (q (w 0x9bc12c82bb040e 0x7b429a8019008e 0x13c449f404787c2 0x148c0d381fc8127) (w 0x13120c1c1550afa 0x16fc11a88831202 0x70c0e485250306 0x54c27c84d703e6)) (q (w 0x225428680d701a6 0x106421a856d0af2 0x1e8c0b141538442 0x52411c878682c7) (w 0x1334221418384e6 0x1c0406888de8387 0x225421a41c98dda 0x7f61bb81da83f7))) (q (q (w 0x4f211cc12f0d65 0x26bc52d8319037e 0x67c0d0838f0aae 0x1d2438a86b90862) (w 0x11042f480190de2 0xa0c382801909ca 0xd8c1f1867b071a 0x15e41e887490c12)) (q (w 0x20a421a87750832 0x67c41c8a21087a 0x127c3a4413d8342 0x95612a8746837f) (w 0x288421a8775037e 0x4f439184df14aa 0x19ea09ec1a1033e 0x88414084f701fe))))) (q (q (q (q (w 0x157c47c880d0e0a 0x48c24484750382 0x10e44c7874305b6 0x12b441c82970526) (w 0x68421e880f0486 0xa644b482cf033e 0x684510813d0e92 0x90c1b184e5033e)) (q (w 0x13440e5874281ff 0x6d60008705036a 0x67c0d081df11f1 0x25a40da8057129a) (w 0x12b414c82970872 0xd8c07f81a10486 0x67c0d08a21027a 0x29544ea86fe80af))) (q (q (w 0x288402b872309be 0x4f43a4819f0342 0x15c00c86f080af 0x3fe27f800080af) (w 0x15e3f0805704a9 0x127a09ec4890a1d 0x20dc51084350eea 0x1d1c3a481a1033e)) (q (w 0x67c52a830f0366 0x1e2c20a41b38342 0x6cc0dac4df1442 0x6840cf883700ae) (w 0x13f441841b38e92 0x1cc40cf81a109be 0x7ba0dfc74900ae 0x2584214874305b2)))) (q (q (q (w 0x22541cf828d0b42 0x13f423483d307ae 0x10e4510873f086a 0x1cc43a487150862) (w 0x295441b883900ae 0x6840cf81b3037e 0x20dc02b81b48367 0x6d63a481a1033e)) (q (w 0x127c55741bf8a26 0x6d452a81270342 0x10d43ba84d50cb6 0x288402b87310e92) (w 0x6cc0cf81a1106e 0x1624027880c836b 0x1a644e187d30fa2 0xa6414b8293036a))) (q (q (w 0x10d43ba84d50cb6 0x288402b87310e92 0x6fc0cf81a1106e 0x1cc4de86bc836b) (w 0x1f4c074816b13e2 0x57415d83db071a 0x135432d81b50cf6 0x6fc51084350eea)) (q (w 0x20e402b87310e92 0x6cc0d0819f106e 0x1ce1e880f880af 0xc4a0aec057082d) (w 0x107a065c0570196 0xb4c2b8419f86d2 0x68602b8307077e 0x3d40d080310145)))))) (q (q (q (q (q (w 0x2bc07d80230056 0x9ca0d0c0570032 0x15d410382750cd6 0x237c24e8057000a) (w 0x16ac2bc8373104e 0xcdc06381db0832 0x6844a980f5004e 0x8c015830d078a)) (q (w 0x8e00c80af01f6 0x52207ac1490a69 0x442c940fb86a2 0x1a3c0bd86508023) (w 0x8e1c280228343 0x277a0d9c3d1092d 0x1fbc21484350442 0x190a0dac5f30b46))) (q (q (w 0x18dc313863d099e 0x67a0dfc62f0c62 0x77e02b833d0baa 0x28c21283510ba9) (w 0xd4407341ef80ae 0x12aa073c0570baa 0x15c05780f70f9a 0x39c1bd842484ab)) (q (w 0xac43f819e84df 0x2bc13782550112 0x2822073c0e70046 0x64073419f80ae) (w 0x9561e2816c81cf 0x6405780f70112 0x9cc0da40f78046 0xf1426f8301103a)))) (q (q (q (w 0x64057833705b6 0xb6407b802301e6 0x31c3c584ea81ef 0x66407387ed078a) (w 0x2bc07282db0336 0x8c07b80e9004e 0x6d620580f78032 0x17ca137c29d03f9)) (q (w 0x2bc40e82390ac6 0x4cc3fc8001020e 0x59c07b8953026a 0x3de00c8023036a) (w 0x76c2d589ef06e5 0x3dc07980e5004e 0x640738337018e 0x7f401340f78046))) (q (q (w 0x31c07b829d0706 0x3ea07bc019066e 0x33c526834306aa 0x3dc011807d02ce) (w 0x66c0cc80e70fda 0x1fba067c057015e 0x21bc06386ab0a16 0x3dc04181af0322)) (q (w 0x2bc0c780010032 0x9bc18640e78046 0x31c067816d078a 0x168c26f8027066e) (w 0x64057802301ce 0xac12a830c819f 0x33e01180cf0112 0x8e06785470045))))) (q (q (q (q (w 0x168c2f981af08f1 0x1c7c05e40cf903a 0x4a41e740bd80ae 0x1eba073c02305b6) (w 0x15c14d40f780ae 0x59e02b82ec81f7 0x208a0ccc0570751 0x15c44d419b80ae)) (q (w 0x95602b8690836b 0x1e7a137c0570ba9 0x15c470428380ae 0x3e02b800e851b) (w 0x22006c0570019 0x15c4b9400980ae 0xa5e02b87628527 0x21ea14cc05707d5))) (q (q (w 0x15c15e429b80ae 0xaf602b861e8577 0x1eca164c0571205 0x15c01842ed80ae) (w 0xbce02b84088063 0x202217ac05712c9 0x15c4cf432d80ae 0xd0e02b8378866b)) (q (w 0x15ca1a2c0571189 0x15c297434780ae 0xd5602b836486a3 0x221a0a6c0570299) (w 0x15c18e435780ae 0xd9602b85ba863b 0x1c7a0acc05702b1 0x15c1ac436980ae)))) (q (q (q (w 0x90602b824086b3 0x1b421b9c0570ae9 0x15c11e437780ae 0xde602b8672847b) (w 0x28a1bdc0571529 0x15c1e440a380ae 0xe0e02b858686fb 0xb121c2c0570a91)) (q (w 0x15c07642c580ae 0x52e02b814a81db 0x5a2096c0570259 0x15c3f9416980ae) (w 0x146c13c8aa080af 0x884088810f02b6 0x43e0d381ad0ac6 0x9a1c7c0d10495))) (q (q (w 0x268c3b786570392 0x1f8c04080870fda 0x17140b74081886a 0x1f8c38080190dda) (w 0x6409a8081086a 0x140443640818fb2 0x1dc2043c0190dda 0x17a4013849f09be)) (q (w 0x21c39d82fb099a 0x195c21a84fb0eea 0x6439b808104b2 0x81c52440818e72) (w 0x26ba040c20d0102 0x726103808784b2 0xea6144828b0cd9 0x5221e0c435112a))))))) (q (q (q (q (q (w 0x23ea1e4c299024a 0xf4e0fd82890516 0xf561e981dd0df9 0xdc41c9837d0e25) (w 0x70c2f686530b56 0x1c441ea871d0752 0xa2414284df0e36 0xa261e986fc8387)) (q (w 0xa6c24281070465 0x1e5c21f423385b2 0x1b4c0d7844b0537 0x1c5c1458285041a) (w 0xa6c49341c38386 0xa140ee871b0e2e 0x70e0e187190516 0x70c38e83c10e35))) (q (q (w 0x7ec26441c38512 0x70c00c86e8850b 0x3161a880c48387 0xa2622285f90991) (w 0x253416c81bd14f1 0xc341c081b4837b 0x2cc09d41b585b2 0xcf4164413b879a)) (q (w 0x1dc43c428b81f6 0x104c01343719386 0xa0a1c0c29d0552 0x3dc32143a99196) (w 0x19140bd81790e76 0xad413643c18d46 0xdaa15ac45d088a 0x47a1b5c3e10b3e)))) (q (q (q (w 0x14c40ed411f8726 0xe561ca825287a7 0xf5648584290839 0xf441f084e90e6d) (w 0x1cdc0ae863e87af 0x1a7c2c6817702ea 0x6437b415d8d02 0x148c0d5888287d7)) (q (w 0xe8406b803f0a36 0x9e43ae815d08ce 0x14c43f1827d0502 0x76c21a84a103e6) (w 0x1d1436280990442 0x1c2c097869f020e 0x1d3c0928681026e 0x2660e180190dee))) (q (q (w 0x5d439b80ed0c7d 0x1a0434f858d02ee 0x36c26f872882bb 0x41c00c86f708ce) (w 0x4940ae80990d3e 0x20ac3ae4099825e 0x6411b822a84f3 0xcb43c9825a8457)) (q (w 0x1d6c51383ff0cc2 0x137c39480290bea 0x1d5437b83d50e9e 0x195428180990f6a) (w 0xb3c11486b7042e 0x2643da822b079e 0x36c1e34229816a 0xf562a0815c84fb))))) (q (q (q (q (w 0x259c1c5837b0f25 0x1ca419b833f077e 0x8a411389b086f7 0x26434487e504e6) (w 0xf5c09f8680844f 0x56c3ad84d907da 0x8843da87550ac6 0x5ac047422986ba)) (q (w 0x1c15285810646 0x99a1aec0990016 0x17bc24182810a66 0x132434082f10eba) (w 0x109c19a80fb0336 0x1c2c005835f06ba 0xaec19f80af066e 0x1ee2133c099077e))) (q (q (w 0x99c3aa843f0ef2 0x2641df82bb00c6 0xcd6000870b0442 0x11541f1879304d9) (w 0x140c2298681144e 0x1d6c0d2810f090e 0x28f411488bf08ea 0x1b1437b82270e16)) (q (w 0xb3c00087df0e8a 0x10ac26f87290eaa 0x178c3bc80290bea 0xc0c03187b5087e) (w 0x13840e18099079e 0xa6448f875c8453 0x1e6439b426d85da 0xc2c3ad830f04de)))) (w 0x8a41368291054a 0x1c2c04c83cb07a2 0x8a626f872903b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,12081004679),(6,12081004683),(7,12081004691),(8,67705675727151245697269793),(12,183),(13,7261360160768999016161786257309768),(14,12987016787981636984849),(17,1728663),(18,56220806644775441016283158),(19,14362787926),(20,413),(22,896312544523829383),(23,7932847631706153353351),(24,15101305041),(27,102816082641016),(28,66801010747487710352638086),(35,1139532212229767201),(37,8117486221324723585168),(38,85770296500252),(43,123709890961623),(44,16980295867),(45,990887036314665105),(47,1040431580085157911),(48,62871669594184056575180936),(56,163421989087055435124835434502),(57,14020520860264505942123),(58,16174424203),(59,118208171483271),(61,96217938968721),(64,15033819232),(65,12214255649),(67,94568604442654),(73,139100771524753),(74,14362001441),(75,13651581491133874642994),(76,131951798411376),(81,15101296793),(82,121508115734677),(83,8486322025257252208655),(85,15771820179),(86,1013393482733314071),(89,14765605011),(94,842273196212428946),(95,990891434361176217),(97,30239925518358),(98,132506252411080),(100,136129065463146919049809389030130734678022),(101,68009752117678750123032609),(103,579425458335458254081504100399),(108,4169432588351824986129),(110,1053945129088696492),(111,118477903405421912725274630),(112,58830449360938),(115,10537328779),(118,15100747921),(120,111834936554358917139660850),(122,67707963177465079439425569),(123,123709487816849),(124,14020088512500718198876),(125,14228750536),(126,9335133493865228107921),(127,12550660142),(128,788221204657979531),(129,123707273224246),(132,123615100178952994481725446),(133,120959836577949),(135,2170465435548038798583235468345373),(140,163425615864559321056148537350),(141,68727597703193),(142,711652309847171095),(143,12987052816778589241376),(145,563016481458970684),(147,6346369091270420471839),(150,15101255837),(152,563013732679901276),(157,8117477221822117413002),(158,563012083009773610),(160,14020088512495348850715),(162,8633913992245169840270),(163,6899897528568952078476),(165,123709622050973),(166,129206039568541),(169,247607957310063220879245189151),(172,15772434571),(173,481918149437308975),(174,1080950782457413665),(175,54408008274272532376068129),(176,1288047087694594062),(177,26599578134303431016497166),(178,1288046537603203086),(179,119311240405195),(180,11543978123),(184,129208119574663),(193,990894734573805722),(195,80273610948643),(199,788217355763269766),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,119311441690777),(205,16980353224),(207,15771844750),(208,6862900447730471485473),(209,14563647609),(217,121502545084448),(218,139103993258126),(220,67705601940171652054917151),(221,126456052433063),(222,1135039063265132679),(223,623992508823116458361897607184),(225,67),(226,6862891436133170233377),(228,96217871884318),(230,32989308600346),(232,10994736874783114616842),(234,544997684231807063),(237,428),(238,16980435131),(239,8302007728900471832718),(240,16980287642),(241,1950115267460128815),(244,2176963524517836308502),(245,128657894252640),(246,139103053217825),(247,123709555368089),(248,8265109706363072757856),(249,32439284351002),(253,371),(254,47834259308566),(255,463901001343385614),(257,1360174508975448106),(260,1414162722144362522),(266,2176963524517500731407),(268,11585118260682304167978),(271,1292580927314640918),(274,8486322008206566809616),(275,131953945895024),(276,594281042071535552942499037245),(277,1523891),(278,100067639189650),(279,1139477232688037913),(281,94909347827391461876785202),(284,837756952268292154),(286,127007821275278),(287,8264852999535111446558),(288,130306356625550),(291,1193225992035504769351963476334033625973735442),(292,711652310518538270),(295,8855491084563197567006),(296,8634085150470546735193),(297,1585320401054597152),(298,139102650482827),(299,12987016787981905428497),(301,206716307144792),(302,1085496165607555246),(307,326710123002260959454822891627178024108082),(309,123314123386405015691821122),(311,15101231313),(316,8855382997624331141232),(318,391843406298734606),(321,123709622509772),(322,6577340466),(323,181424519471114),(324,7505377983709173423876106913333298),(325,1139528916916584648),(326,123709622419609),(327,1008908577555275798),(329,132506252443863),(331,14832836817),(332,14832697501),(333,359),(335,1468220762355195910),(336,15101247693),(339,10551749296938616569873),(343,1540347076943732806),(345,123709487775768),(346,113652235457531251960594505),(348,13960265743),(349,13557252238),(350,12081062060),(351,1008924524702474336),(352,1135039612953632910),(354,15772360908),(356,139102315430088),(358,76171219020333936612565192),(360,13724936103172250435636),(362,4612194957624229470234),(363,139103993348301),(366,76171219020333936612573384),(367,1008924524231794712),(368,1630361895557537869),(369,132503365402640),(373,1139540462862500020),(374,139102315413658),(375,1974318),(376,15906554061),(377,16174973137),(378,12081029262),(380,14564114486),(381,1693422187488927769),(382,1612347497450889254),(383,1008893188151312417),(384,968372336846889098),(393,711654513233231905),(396,206716307144808),(397,202317723697232),(398,14228791441),(400,1657386792527921232),(406,15101165721),(407,11585037196439035723823),(408,123709555286161),(410,39881525657400102403833372093216325687),(413,1522263958689046546),(417,129207717535959),(418,129206039658650),(419,123709622509771),(421,123708548259985),(423,563003285104230429),(424,15101305032),(425,139102985855064),(426,16174710955),(427,1474731),(428,139104664428764),(431,1058470169729679498),(434,132506252452049),(435,37781108803955435071840278),(436,1400985),(437,16980386007),(438,10671538222),(440,968361341596344440),(441,11543978119),(442,1711436585663037500),(443,8892389116998886039767),(444,123709890887822),(445,6937178360353045057215223774502943),(446,16175079577),(447,9298240006262598221958),(448,8523292078441123733535),(449,129207784390830),(450,1466539),(451,896316391606640786),(454,563016480049291293),(455,1396163716931960857),(456,76169041795550604689850397),(458,12986944724889504055321),(460,132506252296334),(461,129207046103175),(462,68727597793372),(464,10551803340134145040398),(466,1585320401323098192),(468,1013430877001801873),(472,15772229774),(474,123709622239286),(475,20771357899574858552920570202153041951),(477,6369256027706776000641441565368346),(478,139103321899062),(480,9298127373939239034905),(483,17594266599438),(484,109961700081811),(489,287),(490,8855279426378042048545),(491,871586261070430856250487660576),(492,119309226704950),(494,53332488683552),(501,16107044918),(504,3691397142),(505,15503638614),(510,963872585039945786),(511,47832447205401),(512,29319845686869884500394006),(513,8892344074954761494736),(515,7464550728467797449360258563367009),(519,1008893187614244897),(521,396364600662482975),(522,8121122904),(524,432),(525,1360143716006092814),(533,1917155),(534,1859799),(535,10551929453568162258970),(538,420),(541,120960708993171),(542,416),(543,424),(547,8264852999535111446559),(548,1612416766616059942),(550,32438948806682),(551,1884387),(559,13208413748962376736809),(563,17594266632214),(564,53332220182560),(565,8855148803294063091727),(566,16108036305),(572,58830784872486),(573,7785431122),(574,1080990361923182691),(576,1062978719843836079),(582,1000289707918863523600560095266),(585,9298240006267967332527),(586,106390084357094681826557981),(587,53332488618016),(588,123709823836313),(589,16980517089),(590,1008923976758140986),(591,1693419988130340967),(593,58830784905258),(595,1080994218401956012),(596,9298244509318241820880),(600,3154460710),(601,111230473644551597720403998),(602,56628540203022),(603,7896044216647773003834),(606,13873032533796472127546),(607,16980295885),(611,1013427577862815896),(618,1693419988130209817),(619,32989308706842),(621,8121024600),(622,16443408564),(625,91282533493061179851268110),(628,12987052816778924843040),(629,5682034072250747191318),(630,17044175241230),(631,8264979062936450842656),(633,16980541613),(635,7785300018),(637,8264961087025680482354),(638,544988887064903712),(639,12550791327),(646,3959873558),(647,59380809392170),(648,131953073520784),(649,1884374),(650,8634112156669644849190),(651,13208413754460539248678),(652,139102651064474),(653,14351864145614343323654),(654,1035945575596540038),(655,14499438098204019736582),(656,14647012050793696149510),(657,14315123789751604543522),(658,14942159955973048975366),(659,15089733908562725388294),(660,66528037625936),(662,10671562887),(664,3514655),(665,3547451),(666,1008893188419747873),(668,9298167905236373741599),(669,139100771745964),(670,13288218639),(672,12550815901),(673,886435798775119776134115835951),(674,3318043),(678,26297162157928485549760526),(679,96217939001494),(680,10671497355),(681,14499591230488700059682),(682,14647165183078376472610),(686,15101198493),(687,127005338452103),(689,481917599413035034),(690,14020088508102268911676),(691,39879294322437406574149104038595362856),(694,3547439),(700,3547447),(701,4464634536726975152160),(702,117570471175457090184601610),(704,15772287174),(705,139104060407925),(706,80273610948709),(708,10671595655),(712,15052993570294320398402),(715,1837515931799576582),(721,1035908187906162790),(723,3383639),(724,3449175),(725,3514711),(727,1080944184179867760),(729,37782916796570231252451357),(731,10671538321),(734,702641815480746012),(737,37783396389387154447810586),(738,170434436227127),(739,3449191),(740,563003285641101341),(742,15772385434),(748,80273610948728),(752,11745353875),(753,3481963),(755,127008023068814),(756,8389599320),(757,111061009932371),(761,1053922586415644778),(763,10551803340134145040406),(776,10671538311),(777,15101264029),(782,100063947694134),(789,123615100291544634567647238),(793,1139531664219070610),(796,131957301559440),(806,102816552427690),(810,8855504637148823773366),(826,118211258736775),(828,132506654949577),(836,14161502355),(837,12550750365),(850,111063963394187),(853,102816283967647),(855,132505581207753),(861,111060204527687),(863,68727060914256),(867,126458938441933),(868,8486322025257252274310),(871,66528037625944),(874,12987070831177165439005),(876,15101296785),(878,127008626122806),(881,55011991501157942717718582),(882,16980517069),(885,13873032535998448173162),(933,563012083009732650),(944,196819561537571),(946,13557637262),(947,1360112928807968785),(949,3383583),(951,14429708435),(956,3481903),(960,13872496542763753201752),(969,1080987070233444441),(970,8855148803293056737310),(971,3481959),(974,15772385490),(978,9298244509318174744777),(981,3547423),(982,1008905832937685025),(986,15772303514),(987,1666395640378646583),(988,1360145915297783822),(989,91280762353413126405472270),(990,123708346867854),(992,1753174),(995,1013396787845799966),(997,972895731307823254),(999,16175079640),(1000,118208171557017),(1001,118208171548814),(1004,11745353882),(1005,1013431425616298014),(1006,8633913992243559088167),(1007,3514721),(1009,3449143),(1011,139104060342452),(1012,86322065752122),(1013,1134987379708313724),(1014,1008886590141939808),(1015,837749804301860922),(1020,111063963394207),(1021,1474712),(1022,16980345005),(1023,16980222106),(1024,1053968769124950074),(1026,87421711687819),(1029,1053968768856514614),(1031,3416427),(1034,1932092624492707862),(1037,134702389682322),(1038,819735405792378934),(1040,123314123386407213708361757),(1042,1396148323769171990),(1043,1008923976489705526),(1045,139102315061402),(1047,123157382692910),(1049,14315123807345938333762),(1054,120956950569102),(1057,1139531666366816402),(1063,15101296841),(1065,139103322128538),(1071,12550750259),(1076,1053929181136314398),(1077,127007553306825),(1082,8486340030308973068315),(1086,411077715929231053555740716837871848407046),(1089,170428262178854),(1096,1008893738108371040),(1097,127007552815239),(1098,3449203),(1103,13288718417),(1104,138549069258782),(1105,13208332681418425950255),(1106,6862891410292029530143),(1107,118211057139847),(1109,12550840474),(1111,837748149664858128),(1112,123709555384477),(1113,6715398548333900587023),(1114,3416435),(1115,118210050646163),(1116,13208350699117684908079),(1118,15772434602),(1119,11142315338119445266446),(1127,10671595662),(1128,1396146124410445865),(1129,8633913992245169733770),(1130,1666400589724663858),(1133,13356005721448725102666),(1135,170428262178838),(1141,203423811911730),(1142,14020088509751603503133),(1148,102816552485034),(1154,118211057508499),(1156,1657391190909968464),(1157,12550750355),(1169,139101778206877),(1170,130307229155533),(1171,13208413754460270772294),(1173,1396163716932059167),(1174,117661301424274),(1176,129207717503186),(1178,886441239347352598665327599714),(1182,8486511180284925698087),(1189,9298240006267967611082),(1190,1135039063265132748),(1191,127007552954503),(1193,15772205198),(1203,12617969311018801094687),(1205,129207717511373),(1208,8855274911783164182555),(1210,12550594707),(1213,10671595670),(1215,16980467885),(1217,16980386008),(1222,10671571089),(1226,102266662387770),(1227,96217938993287),(1229,14765703373),(1230,10551929453568162258958),(1233,10671562899),(1236,9298244509318241714379),(1237,6899902037667010003090),(1238,842269349062525062),(1239,98967590518814),(1241,7969898747490334834823),(1243,6288294709540321106910483858055195),(1245,12550840490),(1247,702645111263797276),(1248,91819892392071),(1249,118208171581587),(1251,1134986279055695888),(1254,1139544862251368620),(1261,80274080784414),(1264,120960373448861),(1265,13355929156955920621615),(1266,15772287118),(1272,87421443252359),(1276,1139544862251368629),(1287,14094123083),(1292,1085496717980868810),(1299,1135039055613829232),(1302,139104328958124),(1304,1135039063265132714),(1309,128654941454442),(1310,8855491099955487432747),(1314,8633913996085943459883),(1316,123157383315552),(1317,47153494062834282639663137),(1322,126455918198886),(1323,1630433370859986986),(1328,8634112112688173015079),(1329,91282533493058972573622286),(1335,122408351372412926619615298),(1338,15772385427),(1340,15772287111),(1343,132506923573383),(1352,95118293155988),(1361,16980345013),(1370,8670987639219748421766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c27a85090eb9 0xf3426582cf08ea 0x8a419b833509ee 0x56c26f843f0bc6) (w 0x88404c8755147a 0x99a114c0010e16 0x8a453a87b509be 0x8a638582210132)) (q (w 0xaea133c4530e9d 0xb1c133426d877e 0x9341858429034a 0x22d43f1829d0992) (w 0x36c21e843503fa 0x1a7c1a08729066e 0x10ac3aa80af0a9e 0xa120fec099033e))) (q (q (w 0x1bdc270874f0852 0x67c3aa833703fa 0xcfc16980fb0132 0x3d43c9825283fb) (w 0xc3c13785b10e6e 0xa941bd830b0b4e 0x704251874f047a 0x1bdc110870b04ee)) (q (w 0xb4c07d81fd0032 0x2a419f8341059e 0x2bc2a7869f016a 0x18c0cf875504da) (w 0x18c13683cd0132 0x143438540a98132 0x6437b80db01eb 0x2bc04c854f0d3e)))) (q (q (q (w 0x1e4a0fec3410e52 0x16a41bd830504de 0x15340b1854b053a 0x36c0fe83d5133a) (w 0x1a7c05480190dee 0x2bc19b80990a9e 0xd0439480b5067e 0xd7c114844e8153)) (q (w 0x2be34480a90016 0x884114847d0991 0x10f445a80190dee 0x1c2c05483370eaa) (w 0x2bc1f540a98d12 0xedc13c40a98152 0x1d14362869f12e2 0x80a057c1c30e16))) (q (q (w 0x404c843f0ef2 0x1bdc1108563015e 0x1d540008a3d0032 0x1c2c04c80a90f6a) (w 0x234c0d280c2815f 0x2c2a7808d018e 0x2bc04c80a90f6a 0x3d205ac70b0442)) (q (w 0x2dc05c8661019a 0x1a7c04c80a90456 0xf8c05140b7816a 0x3d6063850c8187) (w 0xe8205bc70b016e 0x113429881c1014e 0xf5c3ad40a783b6 0x1dac3ae85b10796))))) (q (q (q (q (w 0x1ca406d842f06ce 0x88412180a709be 0x5744b886810e16 0x1c05a869f016e) (w 0xfac05780990152 0x10a43aa4007844e 0x29e0d7838e8133 0xa054c1c30a41)) (q (w 0x70c29240038386 0x2d60e18526815f 0x164205bc1c31065 0x70c28d41638386) (w 0x80e0e1851e83fb 0x422113c1c30c55 0x70c53741098386 0x8ae0e1887c8453))) (q (q (w 0x2082121c1c30af9 0x70c08c42538386 0x91e0e182468233 0x1c2133c1c304d5) (w 0x70c06440718386 0x9ae0e183b68193 0x43a0a9c1c302a5 0x2142d7410f8386)) (q (w 0x8fc0a884468387 0x9b62568406847f 0x9de16d800b1259 0x179c00c80550d91) (w 0xaec042800505b6 0xaea13cc08505b6 0x147435284510202 0xb6c002808504f2)))) (q (q (q (w 0x36c10f842e810b 0x1bb412b862c8203 0x6fc312421f8dee 0x9e616d82ba837f) (w 0xa1620c856d09c5 0x9d426f844f0706 0x14403180850002 0x9de00c827704f2)) (q (w 0xf8c01883df0195 0x9e622781588197 0x1a54333834f0d45 0x89423c863a8523) (w 0x14c414882a70c7a 0xbcc19e82c903b6 0xc2428e829d061e 0xc341cc85350eca))) (q (q (w 0x6416d800500ea 0x4cc0278129020e 0x214000827904ee 0x18f42b1862e800b) (w 0x14c40b082a71166 0xa1a112c00103b6 0x278c070859d0916 0x1bdc52286e7016a)) (q (w 0x354354880b0dea 0xb1e21e880f01b6 0x41c1dd82550df5 0x1064299804f0252) (w 0x9e400c82770272 0x11e212ac0850002 0x6bc05a84590b2e 0x1c2c38386ad0a86)))))) (q (q (q (q (q (w 0x234411543038ac6 0x6bc11084d70412 0x1d043a687090cfe 0x95406983030d82) (w 0x58400982c7004e 0x15b42bc85330b8e 0x106421a84670a62 0x4a4083803b03b6)) (q (w 0x9e400280850002 0x82600c82770272 0x1a74115c5630d1d 0x3b438042558d1a) (w 0x5cc0bb862f0ca2 0x7a4276867100d2 0x824041802701b6 0x214000810704aa))) (q (q (w 0x9e409481330032 0x932163c2770272 0x1b40d783030446 0x7a427687070e12) (w 0x10d42e384190af2 0x1b40aa84e280db 0x10642b682c706c6 0x1412a82090106)) (q (w 0x400c803b04f2 0x4cc09c8107010a 0xc9c380400584ee 0x1a4338862f02ee) (w 0x14d2036c4ed042a 0x4a416d80750732 0x1d613b8133009e 0xc2409c810700d9)))) (q (q (q (w 0x36c04280010252 0x142f380270106 0x6413b804f05b6 0x109c47582c880db) (w 0xb5444a81590d46 0x158c11084350d3a 0x57403686670d1e 0x214000808300ea)) (q (w 0x4cc09c8129020e 0x9dc02782db0eca 0x16cc34a406d8032 0xcdc16489310d46) (w 0x121c12081fb0992 0x1a740ac8483084e 0x21400085630442 0xc3c3b28055020e))) (q (q (w 0x64346806d0612 0x4a4333804f05b6 0x9dc09c81330d1e 0xb240cd884280eb) (w 0x142f387650016 0x2e13b804f05b6 0x1b9c37d82810399 0x4ce0008a450cde)) (q (w 0x2c09980db08cd 0x4e40948107010a 0x179c013807500da 0x9dc02782db000a) (w 0x8841b3400b8032 0x100433b87010e76 0xb243ce893107a2 0x41c06d8101066e))))) (q (q (q (q (w 0xa743b281390252 0x1b4184830f061a 0x642f3802700ea 0x2c02a84830482) (w 0x1413b804f05b6 0x22cc1e981608017 0x13f437c4055864e 0x1d400580550dda)) (q (w 0xc24013830f00da 0x41c02780050bce 0xb6c00c808504ee 0x1453a8ab4800b) (w 0x2e0598005032a 0x1560ba86130d09 0x190c0ba88b10d09 0x1b614686a301da))) (q (q (w 0xa3435180550c85 0x15603680fb0696 0x10d42d484c112cd 0x1cb41cb841507fe) (w 0xf0400c86fb0ebe 0x15635180550cca 0x1092036c29b05f9 0x205203ac4210062)) (q (w 0x10541f881db0982 0x7f4291408581a2 0x29e416c800a81a3 0x4ce4e0818e8203) (w 0xbfc108825902bd 0x5f434f4155880a 0x80c06f41598c7e 0x57e1ab88f881bf)))) (q (q (q (w 0x82c10381270391 0x736452868e824f 0x7a6331817b0d41 0x17a41e081ed06a5) (w 0x5ee0bd81e90492 0x7a60f68aa30ff5 0x19044e383a30829 0xdc408d87ea83f7)) (q (w 0x7a40fd8077100a 0x46e0bd81851386 0x1a1426581ed0a09 0x26fc34185e9082a) (w 0x1ed208dc1810236 0xb7a0bdc341024a 0x195a08dc4050236 0xa3c04141818566))) (q (q (w 0x4840b580c70032 0x51c4d541e98236 0x7c4028804903d2 0x270c090816b02da) (w 0x18d2024c11b0032 0x12433b817f057e 0x1062024c11b0302 0x8e426f85a303c6)) (q (w 0x1dc00c80830ede 0x3bc28687ee80a3 0x20c028816b018e 0x5aa028c0770032) (w 0x64409a86ab0602 0x15440288077116e 0x18bc0bf867080a3 0x1f3c201829281df))))))) (q (q (q (q (q (q (w 0x5fc3404121864a 0x7d428841478c7e 0x51a0f1c051095a 0x46c0c081e30242) (w 0x184a028c0510092 0x124028814b8296 0x190c0bf868480a3 0x1a0c0bf864083c7)) (q (w 0x51c1c6804c83d3 0x7b40f181e9041a 0x427f814b01de 0xf4408d818100a2) (w 0x108a0f6c0490842 0x15e02481ed00ae 0x13fc07780f502dd 0x20c08d81810296))) (q (q (w 0x12402880010032 0x3d62c1841481df 0x3d20b7c5c502d5 0x5fc33f40f58716) (w 0x80435f84830c7a 0x51c07780f503c6 0xcac14b816705ee 0xa0c0f48057061e)) (q (w 0x6040a581ed074e 0x14400080490236 0x12602880010416 0x642a0821709f5) (w 0x1a54066828f01ee 0x60400c808301ee 0xcc2028c0490236 0xea421040578756)))) (q (q (q (w 0x14411f805706a2 0x80c2ca40518092 0xc4c09682fe80af 0x184a024c04900a2) (w 0x1343404051875a 0x9640af404d8d0a 0x190c1c6862f01df 0x3d600c81750c82)) (q (w 0x1a8c1c680ef0d1d 0xf4402680f50d42 0x1441d6842107c2 0x1092028c0190092) (w 0xeb4210805106ca 0x14602480ed0092 0x83c12c82bd0a81 0x54c04140ed8092))) (q (q (w 0x61c2c289950032 0x26bc004800f001a 0x83c02480ed04b2 0x6e2076c20b0002) (w 0x5a41b989af001e 0x14402480ed041e 0x3be1ed839c81db 0x3b6024825901d9)) (q (w 0x4207ac2590091 0x14d402480e301ce 0x42071c05101da 0x39e29a8129024a) (w 0xd401087cb01f5 0xdcc02e8199020a 0x5240a780e701d6 0x14407685350092))))) (q (q (q (q (w 0xebc07589b28043 0x445488168806b 0x41416183890682 0xebc01a80e301ce) (w 0x3b429a80490532 0x2922010c02100a2 0x4201ac21102aa 0xd2004c009001a)) (q (w 0x3602880ed01ea 0x1cec321817d0d45 0x17611481968023 0x104429486bf0e99) (w 0x10b41b485e91462 0x103c006815909be 0x144076804909e2 0x7ac1b48a3081c7))) (q (q (w 0x2e400480e3085a 0x14d400684f101ea 0x124010805101da 0x2f405287fc8013) (w 0x29605c80190a76 0x1c0439786b502a5 0x2400880a50d2a 0x12429a80f50042)) (q (w 0x14407680190106 0x29602880f5105e 0x3d431c83ed05d5 0x49c00680210182) (w 0x240088535014a 0x26024805101da 0x3626f84b50b45 0x13c031852d0002)))) (q (q (q (w 0x4600787d10fa6 0x18e43f340218ffa 0x44023821107f2 0x96400c80830042) (w 0x2242008c0490012 0x3c4bd8a4b06d6 0x3a40088207132e 0x9643e887d3009e)) (q (w 0x32008c0490012 0x1dc1078001001e 0x20c12c801100f6 0x13c03180e90032) (w 0x12400487d10fa6 0x28c41428000801b 0x641ab8211040e 0x463b78008801f))) (q (q (w 0xf441ed84990fd9 0x8e411082810b86 0x25ec08385bd026a 0x20c00685d90fd6) (w 0x1f4c02780110032 0x12400480e90fa2 0x137c216800e8023 0x1f4409a837300c6)) (q (w 0x3407a80110fa6 0x2004c0490012 0x85c1f8400d80fe 0x9641078a3a801f) (w 0x1bd404287568023 0x4432f82510032 0x460048095080a 0x1422010c4d300b9)))))) (q (q (q (q (q (w 0x843ac82070c72 0x118423183a507a2 0x8442658755062e 0xe4c12d84db03ca) (w 0x17d412c87571476 0x76c014865f0fbe 0x1b04008863d030a 0x4600480950e82)) (q (w 0x14b44d180050be5 0x1bac1088a3a8043 0x1d642668259008f 0x12601485f50eae) (w 0x11c51d84cb09e5 0x12401485f504b2 0x44233404789be 0x1a74023872701b6))) (q (q (w 0x12600c86f50042 0x52428280c109b9 0x1434384404f817e 0x1a7400c86f501b6) (w 0x8602387270042 0x1c9c008839307b9 0x19fa028c757008e 0x1441e883db0306)) (q (w 0x1643ac8049020e 0x8602380190042 0x15e403187dd0499 0x1bd2023c419078e) (w 0x1502024c0190a1a 0x1bd40248709001e 0x1a72007c67f0032 0x3c06380cd12f6)))) (q (q (q (w 0x197c00c86f50cfe 0x8bc3ac400f8042 0x1d5c1d180110b92 0x3e010865f001e) (w 0x5600a801708f1 0x5e021804501c1 0x2010c2070001 0xfb433b404383a6)) (q (w 0x12618a8468808b 0x70a028c4df0939 0x2bc2b0405d8116 0x19e4062407b83a2) (w 0xd44018886a814b 0xa941918304817f 0x119c08384ea818b 0x39e132824c81c7))) (q (q (w 0x1412074c0db01c5 0xa2a075c3e106b2 0xaba076c2cf0d5e 0xb2414e87c10f26) (w 0x16bc1d88953114e 0xb64002800700ba 0x3de083819e81eb 0x27942d685330465)) (q (w 0x1c02e80f50762 0x5ec1cd87ee800f 0x1244239405d800a 0x122c19040f5838e) (w 0x98404b410585c2 0x13341ce837507a2 0xbcc1854097820e 0x214c41586768237))))) (q (q (q (q (w 0x1161f08044824b 0x47c1e8830f0201 0xb341cc412789d2 0x67a094c3250582) (w 0x18c0b2414780c6 0x52e14e836f0616 0xf320a7c2e71211 0x1d2c36541539296)) (q (w 0x5560c5818d0d82 0x38a0acc0810001 0x137c3e0415f8726 0x14f4234416581b6) (w 0xc41bc4167878e 0x6941c786510146 0x20402388d30442 0x1f8c0318107033e))) (q (q (w 0x1421a83c708ce 0xe040b341698f82 0x11c110805102cf 0x119c0318107033e) (w 0x5a42028005078e 0x5a60b284df0032 0x19dc1f380c10291 0x884086823d09f6)) (q (w 0x54400c87010c6a 0xe2c03a40c1820e 0xcdc42981be82f7 0x5ec1c089670f7a) (w 0x1a4083819f0182 0xf1c23385ab00c6 0x1f040a8801903b6 0x5a4000816509be)))) (q (q (q (w 0x101446f849c8183 0x6421a87e302ce 0x306060816509be 0x2ec1b084cb04b5) (w 0xb4c15280fb067e 0x224c184830b103a 0x1400c82f900c6 0x2e41e440bb861e)) (q (w 0x224c185881d054a 0x1bda0b2c0050032 0x1fc106862d003a 0x19bc0b287b90002) (w 0x1bd41e880bb0742 0x13f409384e9061e 0x17c03a86ed104e 0xa42fa85b102a2))) (q (q (w 0x15b40ed85310dce 0xbe426f87c10832 0x7606080190df2 0x40c376882701c5) (w 0x1b9c00e85f70cde 0x137c3e081db0a62 0xd4200ec0190182 0x2fc3ce40bb8766)) (q (w 0x1f8c06d88de817f 0x2404a80c1886a 0x6400e80e38106 0x5a62f4870e82cb) (w 0x5ee0b2870d00a2 0x18ba071c01901c5 0x7340be83ed01fa 0x5ec25f80e30e02)))))))) (q (q (q (q (q (q (q (w 0x3f600e800902a2 0x1c3438781a300e9 0x3f607e80eb02ca 0x254c1a280790fd1) (w 0x5f43178381018a 0x5440288701039a 0x1d2028c2d90106 0x1e6004896b058a)) (q (w 0x2404a80c100a1 0x7400c80790106 0x82c317405181fa 0x3ac1c581688183) (w 0xde2062c70d00ea 0x1fc07ec6d9064e 0x1944061867082f7 0x5d6317817902ea))) (q (q (w 0x19420bfc4cb09ed 0x84c3174181810a 0x1440c6c17d030b 0x66600e81650e02) (w 0x18bc33883330ab9 0xdf4328817902e6 0x740b280510332 0x460088734803b)) (q (w 0x14610782591329 0x1bdc522874b0df5 0x1cd20b2c80b0dea 0x9ac3a9400f801e) (w 0x26dc0c481af0e7a 0x72c0b282210ac6 0x10642b684350fc6 0x5e61f6850682cb)))) (q (q (q (w 0xc7403082c3060d 0xf940cd83e900c6 0x5e4337813b0742 0x1d9c24382cf0c5a) (w 0x1bcc405850f08ee 0x15b40ed85310396 0x59421e880f0832 0x140a88019003a)) (q (w 0x18ec02d84a68277 0x19f43b383ed02f2 0x41c08681af0ffe 0x4ec1108563136e) (w 0x15b421a87e30396 0x6400e81650832 0xf3202dc0e3001e 0x4ee1f6817914ae))) (q (q (w 0x159202dc05b0001 0x98c16784c90bd6 0x202c09e88db04ca 0x1bdc00781070de6) (w 0x10d444a80290c0e 0x1bec00e843d101e 0xb436441658032 0x236c0e082cf061a)) (q (w 0x16c007880b027a 0x203c00c86f70de6 0x584031801d087a 0x76c29886fb02ca) (w 0x9940bf402d8032 0x20ac09d8505066e 0x434337816587da 0x6421e880f020e))))) (q (q (q (q (w 0xf4413383dc82f3 0xb940208507016a 0x66628784a3090e 0xdbc11a892705a1) (w 0x9a426484c50672 0x99c06c80708337 0x874291845b020a 0x7f405a85f10336)) (q (w 0x3540cc81cf038e 0x22542e380290bb6 0x203c20c8533086a 0x58400984f1087a) (w 0x35623381db0a62 0x37c1e880c907b9 0xb9404e80410a0e 0x143c2268477090e))) (q (q (w 0x203c00c86a90dde 0x14c40b08013087a 0x342064c46703b6 0xa2404f823508b6) (w 0x171c13484c9098a 0x10642998435112a 0x69410240d1818e 0x97c123845b00da)) (q (w 0x71c068809d043a 0x1f0406481c1039e 0x7d440582f901aa 0x1aa4377801d0de6) (w 0x58400980630032 0x5e423381db0a62 0x16c040800f005a 0x1d42016c0190dee)))) (q (q (q (w 0x743a98489012e 0x10d444a80290c0e 0x13141a4833a80db 0x1b421480978992) (w 0x36c06b82270b4a 0x8840898435112a 0x10d43f188df02aa 0x10d444a822101e2)) (q (w 0x1b6016800f003a 0x1d4426684630631 0x1cf43a9827b0a46 0x168404b84290e9e) (w 0x62c0e781fd0006 0x135c11081f303ce 0x10d444a80290bea 0x10bc23380d301ae))) (q (q (w 0x76c298800f00da 0x1412036c01d005a 0x21d2064c33702fe 0x10f4407815102ca) (w 0x6a068c107003a 0x125c17484af1256 0xac416783d108e2 0xd2417683cf0796)) (q (w 0x13242628337086e 0x171c3f182210852 0x10f44078435112a 0x5944b8401b820e) (w 0x203c0a880d10036 0x295200dc107087a 0x10a432e8259040e 0x73c00185a1012e)))))) (q (q (q (q (q (w 0x225411081f30316 0x34c06b80cd086a 0x1b400d842f08ce 0x7401681db0a62) (w 0x38c02d8081001e 0xb617282868037 0x113c02dc2d902a5 0x324415406d820e)) (q (w 0x41c110806d07da 0x64379815110ea 0x16a040c01b003a 0x74036405b820e) (w 0xfb4027406d8036 0x125a027c6830cc6 0x2dc068c311029e 0x10cc24f86cf069a))) (q (q (w 0x90c11385a5012e 0x33402784570ec2 0x454086810701ae 0xa42fa85db0226) (w 0x88421a88950b8e 0x13c0a383c6809f 0x3ec1588007020e 0x41c04087c10a32)) (q (w 0x74227806d05ae 0x88449582210036 0x1732003c4350fc6 0x64003866f07da) (w 0x6c036810d020e 0x1140648124800f 0x41c227822100b6 0x1c00c810d0dda)))) (q (q (q (w 0x1ea003c01b003a 0x34c0c5803f03ce 0xfe00984d703e6 0x6437c861d093d) (w 0x1bcc01485f50df6 0x14c40b0803f0dee 0x1c00e846703b6 0x6400d846f03ea)) (q (w 0x1160da87c0807f 0x116022836309c9 0x14c40b08063007e 0x6c00e801903b6) (w 0xe0c00d4007800e 0x1e00e844f000e 0xe0a00dc39f0091 0xf4410f403f889e))) (q (q (w 0x6bc07381fe8093 0x1e0718006809f 0xb6287802d01c1 0x1d4a02dc20d000d) (w 0x1cf443a826b0276 0x41c4db8189035e 0x72c0a885630442 0x10642b684350fc6)) (q (w 0x400e843d101e 0x87413d815a80db 0x22fc10988b280f7 0xa1a040c0010032) (w 0x1aa408a82270b3a 0x72c379850f05ca 0x892064c01d0032 0x2040d880c90426))))) (q (q (q (q (w 0x202c20c80e10ada 0x1b437980010396 0x3c02d8019003a 0x16c01f4007800e) (w 0x1e071801d000e 0x145417e82b7053d 0x25a01fc7090e0e 0x16842ca803f048a)) (q (w 0x35c06980030406 0x171c37386ad01b6 0x200400b8435112a 0xadc12940038e12) (w 0x46428a82fd04ae 0x88c0d28071016a 0x1c0c002804711a6 0x171c01485b10d5a))) (q (q (w 0x200400b81f5086a 0x1c241e3801500c6 0x1c0437380030e0e 0x1c385801d0032) (w 0x5628b870c8007 0x123201fc7090e0e 0xec118850f015e 0x81446982f50382)) (q (w 0x1c0c01f81a50356 0x171c38487070d5a 0x34c06b870b086a 0x58403186e708ce) (w 0x1c0ed85310006 0xa7a001c01d0032 0x36c06b80d300ae 0x171c00a87088077)))) (q (q (q (w 0x6437381af086a 0xc000801d0e0e 0x1c32001c0070e16 0xc004809503aa) (w 0x1c38087070e16 0x5c1124003803a 0x1c2435682130076 0x145415b81f51002)) (q (w 0x150c38386e7035e 0x7400c84350b8e 0xc17780070006 0xbbc0348184802b) (w 0xc0038015078e 0x1c3808003031a 0xc0fa83828007 0x19c200ac01d089e))) (q (q (w 0x176c068401780ba 0x42400b403f8052 0x19406040178d5a 0x58c121801702c2) (w 0x1b3c1a6803f016e 0x1c0c38684bd0036 0x1c2c38087070d5a 0x76c29880290bea)) (q (w 0x36c3e080d7003a 0x1b9c00180150002 0xa00ac019000e 0xf1c0318107033e) (w 0x68200ac01508ce 0x540be862f00a2 0x83400381510e02 0x7422780030706))))))) (q (q (q (q (q (q (w 0x1e15580388007 0x2b43e083ad00e9 0x253200ac00301b6 0xb6423f8983124a) (w 0x5c1a184e4802f 0x7422780030032 0x9bc00383888037 0x109421081ef063e)) (q (w 0x2b43e0817b075a 0x1e063800301b6 0xcc401cc20d011d 0x4041ef8351058a) (w 0xc940028a7f13ca 0x544001801b007f 0x119c08381488037 0x694125405186b6))) (q (q (w 0x1c1e3806311a6 0x1b9c20c8579000a 0x11a02bc01b0032 0x1400d80070442) (w 0xc00c8075076a 0xd6c025400780ae 0x108c189826f040e 0x1d436380cb051a)) (q (w 0x1c004815102f6 0xee2003c01d0006 0x4b400a884f00a2 0x40c1f180c30c26) (w 0x3f200dc0190006 0xc1e3802500c6 0x9400a83b4804b 0x6c00c800300ea)))) (q (q (q (w 0x5d200ac0070002 0x194200dc00301c6 0x18c43a804f014e 0xc9c3de855d0296) (w 0x104c4b3829d0036 0x1b1c06d838b051a 0x2404a808300ea 0x16ac2988151002a)) (q (w 0xc20c857903b6 0x1c000801d0032 0x131c16584a88007 0x48403a849b0846) (w 0x14da003c32506fa 0x56009806f0406 0xc34788af02d9 0x132421383828037))) (q (q (w 0x1ed40cf833700fe 0x6c21a88950442 0x5200ec1070122 0x209400ac03d0136) (w 0x40e581af03fe 0x1a1c048801b0416 0x2634001869b0d3a 0x7420c8579020e)) (q (w 0x15b400a87ba804b 0xc34380910832 0x10642b687ba802b 0x14dc03740478006) (w 0x9fc0d381ad0aa6 0x8642bc832f049a 0x884025c5330396 0x4ec3518047007a))))) (q (q (q (q (w 0x1a5c21e880f0832 0x72c001898d0d0e 0x244083801b0002 0x15b408788be807b) (w 0xc34386970832 0x78435140478002 0x88434386970096 0x4440238063047a)) (q (w 0x400a803d0cce 0x24400d84190416 0x41c4c680030d3a 0x29d200ac01d004a) (w 0x16044ed830f0366 0x49c350401b92a6 0x1a6c154801d8f82 0x41c184271146))) (q (q (w 0x10d42e381db0fbe 0x6c105829d0006 0xdfa00dc0030d2a 0x254c16483290056) (w 0x8c05589e50762 0xb6400d85b700fa 0xc115401b800a 0x82c000800f002a)) (q (w 0x266c03040238036 0x13bc1ee830f07a2 0x39403b801f096e 0x1f400287010472) (w 0x82c000800f0ac6 0x263403e88cf0b6e 0x5600d80150046 0xc3c3ca8a790071)))) (q (q (q (w 0x67c1e683d1092e 0x6e16c8003000a 0x121422784df0039 0x76c3ef81f30382) (w 0x6c08382d90d1e 0x8343ca401b8006 0xcdc1e583d1092e 0x7621a88950992)) (q (w 0x26bc1ff82590c8d 0x1a6c26f87c1003f 0x4103801d10d2 0x76001868f0442) (w 0x4ec333810f03f1 0x10642b6801d0396 0x1a1c34b843d101e 0x76001868f020e))) (q (q (w 0x228426a81c90c8d 0xa42fa80010d42 0x1eea011c0030d2a 0x2842a2811700ce) (w 0x1a8446888d5032e 0x10d444a85790ada 0x1ec0fa86870d2e 0x884197827f0502)) (q (w 0x1a8c34784190a66 0x1a5400e80230006 0x6c00780030c4a 0x7600a80030d2a) (w 0x26bc23482590491 0x410682070f2a 0x6c007801d0ac6 0x54001868f0d2a)))))) (q (q (q (q (q (w 0xe1c072818e802b 0x41b685e10ff2 0x4bc055816a8037 0x2241c38952803b) (w 0x740ca852d0c22 0xb6400d81f50706 0x51200dc0050032 0x1f6404685e10266)) (q (w 0x1f0444f8394803b 0x22401580f30ca2 0x8e11c852d0c22 0x1dbc25b84eb0f81) (w 0x31c04487ef1346 0x1f7c011816b02da 0x5ba011c00503b6 0x1c02012c563020e))) (q (q (w 0x10642bc80250046 0x6c00e8001001e 0x12c200ac015000a 0x263402440238396) (w 0xe600c812f0166 0xc1c3e0830f0729 0x22401580f30c9e 0xe440e852d0c22)) (q (w 0x64001868d0dda 0x202c070402b800a 0x76c3ef802b059e 0x740008a45001e) (w 0xc346801b000a 0x20f440e402b8032 0xf4418786e3129e 0xac36e83dd08d2)))) (q (q (q (w 0x14001868d0dda 0x11da015c0190dee 0x202c37284e501da 0x1400e8001148a) (w 0x1a3400d843d101e 0x298a01cc0190006 0x123c2cd82870082 0x143c07a84770aaa)) (q (w 0x1aa4377880b00f6 0x10f440784190ada 0xe437d80190de6 0x8c52286f30352) (w 0x1b9c002801d0002 0x64001868d0036 0x5ac06384ea8047 0xc3c4a7881d025e))) (q (q (w 0x137c3e08827023e 0xac3ef80230df2 0x1400d800f03b6 0x54001868d0dda) (w 0x283c07040158032 0x10d444a84c9066e 0xae1cb80848047 0x15e40128a611105)) (q (w 0x115c2a140398832 0xe438587070e1a 0xe621a85c70032 0x5a01ec0eb0029) (w 0x113c45087810716 0x1a6c01485f50d42 0xf400d80030d3e 0x115c3304017802a))))) (q (q (q (q (w 0x22843db4041814e 0x11e347869b10d2 0x11c00e80390001 0xe621a88950006) (w 0xe2023c0bb0145 0x5e01e8017000a 0x6c00b803f0029 0x5e00b8015000e)) (q (w 0x1d426f82a10589 0x1d40d186a28073 0xc350800301d6 0xff40c0870c807b) (w 0x7d40dd403f8f82 0x12e0ec80008093 0x2027c08b0001 0x8140004051836e))) (q (q (w 0x16e0eb800080af 0x202ec6c90001 0x157c00040618902 0x19e33a800080cb) (w 0x972036c4930001 0xdc000406f83ea 0x1c60fa80dc806f 0x203bc9ad0001)) (q (w 0x2404a4001803a 0x1ee0048512803b 0x21a03ec0050001 0x741f8811d0042) (w 0x54001868f0442 0x8203fc01b0043 0x7a010c07f00fa 0x88400a801d12fe)))) (q (q (q (w 0x17a200fc0030d1e 0x7c351801d0726 0xc34a80150d42 0x1f62f486a2803f) (w 0x10f440781cb0276 0x4fc33381070d42 0x3c110856302b6 0x7434a86a10726)) (q (w 0xc00f80210d1e 0x6e00d8003802a 0x1fba00fc9f10fdd 0x248c467858900a6) (w 0x7142a8801e80a7 0xfc0b489a300a6 0x9424e87010e1a 0xc00484190af2))) (q (q (w 0x54010801b001e 0xc04180148007 0x5601c80038032 0xa00dc0eb0005) (w 0x17a43ab401f807a 0x863ac80750716 0x1d402384df007d 0x10642bc8021004a)) (q (w 0x6c00a801f0002 0x1ec00b8003000a 0x3140014015802a 0x40128020802f) (w 0xc20c8579000a 0x5c00a801b003e 0xe4400c83bc8003 0x10841e8866f0dce))))))))) (q (q (q (q (q (q (q (w 0x64000810307b2 0x400c86f90006 0x6f44a5800a8003 0x2e227800385b2) (w 0x25ac16c82c50149 0x2643a7401589be 0xa7422489a8802f 0x6e179811b0612)) (q (w 0x113c000804b1179 0x2c41e18632803f 0x1214000827504e2 0x40218a2c804b) (w 0x242c40d89cc8073 0x401c864d04e2 0x19541e185068073 0xaac0278067061a))) (q (q (w 0x402d81370322 0xe600f8038807b 0x11d41e882cf0215 0x1d443a98489073a) (w 0x85c07880230852 0x10fc2f1812b0a82 0x8e0008435112a 0xc34482804f0321)) (q (w 0x38449382cf053a 0x70421f87970852 0x3ba01fc00100b6 0xfe01f87530912) (w 0x10e3a8813d0ebd 0xe4c37d80e90d45 0x10c01f8027092a 0xfe0e080290b62)))) (q (q (q (w 0x123c24882b50acd 0x289c36a845f0436 0x1d7400b80f10a1e 0xfc37b874f0eb6) (w 0x3c0ac8023009a 0x1e5c01485f50b62 0x70421a8895087e 0x8e00484e4802f)) (q (w 0x341364017802e 0x3628b81a500ae 0x1334476868b0099 0xdc00687530912) (w 0x217c078400d8002 0xa430385db001a 0x10d444a843f0f2e 0x1a2c000400d8002))) (q (q (w 0x3c0068158807f 0x3600f8039002e 0x200bc13d0d45 0x4e4000401f8096) (w 0x10e09b80008073 0x2025c12b0001 0x9c40004053826a 0x19e139800080b7)) (q (w 0x203dc2750001 0x22ac000407f93c2 0x2164dd80008103 0x2043c8f90001) (w 0x1840004089829a 0x22e4ba800080c3 0x2046c6550001 0x1b4000408f8876))))) (q (q (q (q (w 0x2462a0800080db 0x202cc0590001 0xdc000406f80de 0x1c60388000806f) (w 0x203bc0770001 0x60c0004095817a 0x24e0498000812f 0x204cc0ff0001)) (q (w 0x2414000409b83ba 0x27c40584c88003 0x19ba04ec0d3013a 0x27e37c86fb092a) (w 0x3617780190019 0x286379813d0df5 0xe22006c0990019 0xd1c1a882a30116))) (q (q (w 0x341a08001011e 0x603d807709ca 0xc2c0ef80310795 0x139415d83470556) (w 0x60068001009e 0x5e34d80170d39 0x141c01e82f10119 0x1bda018c01f07c2)) (q (w 0xe2201ec6f50142 0x9c1d682ab03be 0x119c063842f015a 0x1a7a045c1db0a62) (w 0xc401e808b002e 0x340218077009e 0x7c0e08001020e 0x13c155830a802f)))) (q (q (q (w 0x1de02180768063 0x5c19284e50062 0x9200bc001001a 0xddc20f4025889e) (w 0x1b425c84bb09ca 0x121403083c3004a 0x16a012c44f001a 0x10c00683e10c66)) (q (w 0x1bda018c001002e 0x69437986f50a2e 0x18c02e80570116 0x1e5c0ed853102c2) (w 0x115c2594057887e 0x176c02b869b0d3e 0x3401b82ef0052 0x400b8025020e))) (q (q (w 0x6404c80230062 0x58400984668003 0x168a006c1db0a62 0x114a009c0430072) (w 0xab4027830b08da 0xe14033401780a2 0x27c376402380f6 0x400b8076804b)) (q (w 0xbbc00f842b0046 0xe40c9805a802f 0x5c00080650086 0xd5c04340018046) (w 0x7e0fb824c802f 0x27e200bc081002d 0xc60ce80710476 0x12c201bc5170cc5)))))) (q (q (q (q (q (w 0x286453c404f835e 0x5c227801305b2 0x13c0e0808480a3 0xb8a027c0510002) (w 0x1a340ed8531054e 0x5c0838001009e 0x13c1aa8086809f 0x6d4013400b8016)) (q (w 0x584031846701b6 0x5c08381db0a62 0x18c022404f8016 0x10fc3bc841b008b) (w 0x2c000804f0d36 0x14c40228160809f 0x2c346810703b6 0xba005c04f002e))) (q (q (w 0x4c017c0330092 0x31c153863b0cba 0x5840318467019a 0x76c298842f004e) (w 0xea009c1070002 0x11e4313864108ba 0xb7400783291172 0xa5416081af0252)) (q (w 0x6bc21f87970036 0xbc330401b8002 0xea019c5af0c7e 0x189c45c847908b2) (w 0xea022c1af0c7a 0x33c45c82b7030e 0xee21f87970be6 0x22c0178037001d)))) (q (q (q (w 0xe401980450076 0xa9c21f87970086 0x18c23380cd018e 0x10bc013816100d6) (w 0x6bc08381db0a62 0x18c23382a70036 0x76c298816100d6 0x5c0058013020e)) (q (w 0x1fc14840138002 0xc3c19283c3078a 0x12d403182b9061a 0x6bc34e8479053a) (w 0x6bc28b86a08037 0x10fc3cb869d0d3e 0x4009869b0016 0x1a6c00580170036))) (q (q (w 0x1972009c0010026 0x8b200dc63b0126 0xbe03780b1046e 0xc404381c10961) (w 0x6c019c1af005e 0x41c23382a7019a 0x6e00084190f56 0x4c00d80330d35)) (q (w 0x4e0058001002e 0xc404381c10059 0x1bd4379880b005e 0x119c04e80a90b36) (w 0x5840358435112a 0x3435484190f56 0x41c00080130d1a 0x112a006c00b002e))))) (q (q (q (q (w 0x7dc18d82cf0d76 0x1bdc01e848911b6 0x10d42e380290bb6 0x1bcc405843d101e) (w 0x6e37d80630dea 0x3400d83291269 0xa9c0b0862d00c6 0x4c405868d0de6)) (q (w 0x106421a87ab0b8e 0x400b800b020e 0x1eac21783f28017 0x26c005400d8832) (w 0x137c13e80268027 0x1f1c17d86468037 0x52405c8094805b 0xc60258096805f))) (q (q (w 0x6c03180f70019 0xa54196873a8067 0xac332823d02be 0x18c03486430ebe) (w 0x137c01380db133a 0xde00081db0a62 0x3a019c0330015 0x11d2007c63d01fa)) (q (w 0x19c1678217003e 0x15e403180010576 0x122421e880f0832 0x55c034800f020e) (w 0x6c0198063001a 0x40058013006e 0x1cdc3c98166801f 0x55c007846b01fa)))) (q (q (q (w 0x6c03184df001a 0x18d2006c00b0002 0x1a4109864102be 0x9c06d8007078e) (w 0x4005803309be 0x2fc34a4007801a 0x1a8423d8127066e 0xb6400184271142)) (q (w 0x137c34981db0fbe 0x36003800b0026 0xe4c33383db0af5 0x1a5445086a10112) (w 0x137c00a86790d26 0x2c00986a305b2 0x28a006c00d000e 0xc4333400f8fb6))) (q (q (w 0x191a00ac69511da 0xf4400a802b0146 0x181c45086a10262 0x1a7c12786a30052) (w 0x1a7400584df0d26 0x4c00386a3001a 0x6e1c98414802b 0x6c34a87a5001d)) (q (w 0x2284350802b0c8e 0x3426f8693002a 0x1e009800b000e 0x12c02f83d1005d) (w 0x1be4012815f09d2 0x9c0ed87df0d1a 0x4c03a86ed09be 0x6400382f90016))))))) (q (q (q (q (w 0x67c021837e800f 0xe1401f4005800a 0x1eb401a400b8122 0x5c4002400d8426) (w 0x48c0a180f8800b 0x13b403180050022 0xa439c86070282 0x574026853902ee)) (q (w 0x20c06d800900b2 0x2c003801d0032 0x1540398662800b 0xc4c30381730db2) (w 0xa4010815d009a 0xa8403a800b008e 0x2402c800500f2 0x145c3994005800e))) (q (q (w 0x1340bb893d0e72 0x2402c80190022 0x22e2005c4350b8e 0x5cc32e86630082) (w 0x1d4010804d008e 0x10d42bc85c70016 0xc025815d0832 0x20c002844f002e)) (q (w 0x24000801900b2 0x108a000c007003a 0x3419282130196 0x1f2000c0070002) (w 0x1a841c9800900b2 0x28a001c695003a 0x17d4323802d0196 0x20c00e80290056)))) (w 0x2402c86a30032 0x435080070006 0x402980228003 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h80 h94 h95 h96 h97 h103 h109 h111 h119 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u88 Z1158 88),(R u63 Z2392 63),Z3864⟩,⟨Z340,Z1510,(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨(R Z590 u28 28),(R u103 Z1988 103),(R (R Z3224 u125 125) u128 128),Z4056⟩,⟨Z790,(R u123 Z2210 123),Z3594,Z790⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3895⟩,⟨(R u1 Z424 1),(R Z1769 u39 39),Z2793,(R Z3979 u124 124)⟩,⟨(R u109 Z648 109),(R u103 Z2043 103),Z3321,Z4116⟩,⟨(R u82 Z914 82),Z2241,Z3703,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1334 82),Z2594,(R Z3916 u124 124)⟩,⟨Z498,(R u98 Z1828 98),(R u57 Z2922 57),Z4007⟩,⟨Z675,(R u109 Z2103 109),Z3432,Z4143⟩,⟨Z1023,(R u109 Z2309 109),Z3774,Z1023⟩⟩,⟨⟨(R Z298 u66 66),Z1453,Z2664,Z3936⟩,⟨Z539,(R u34 Z1906 34),(R u127 (R u123 Z3062 123) 127),Z4030⟩,⟨(R Z748 u31 31),Z2166,Z3524,(R Z748 u31 31)⟩,⟨Z1074,(R u109 Z2358 109),Z3829,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u88 Z1212 88),Z2437,Z3874⟩,⟨(R u103 Z344 103),(R u34 (R u1 Z1668 1) 34),Z2755,Z3962⟩,⟨Z619,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R Z3229 u94 94) u128 128),Z4060⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2218 u111 111),Z3632,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1273,(R u57 Z2499 57),Z3899⟩,⟨(R u65 Z441 65),(R u103 Z1789 103),Z2804,Z3983⟩,⟨(R u109 Z653 109),(R u103 Z2047 103),Z3328,Z4120⟩,⟨Z924,Z2253,Z3719,Z924⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3920⟩,⟨Z513,(R u98 Z1838 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4014 u124 124)⟩,⟨(R (R Z720 u80 80) u94 94),(R u34 Z2125 34),Z3462,(R Z4150 u124 124)⟩,⟨Z1037,(R (R u109 Z2324 109) u111 111),Z3789,Z1037⟩⟩,⟨⟨Z308,(R (R Z1470 u31 31) u61 61),(R (R Z2695 u84 84) u124 124),Z3941⟩,⟨Z545,(R u34 Z1917 34),(R Z3092 u59 59),Z4036⟩,⟨(R (R Z772 u80 80) u111 111),Z2175,Z3539,(R (R Z772 u80 80) u111 111)⟩,⟨(R u18 Z1094 18),(R u109 Z2363 109),Z3835,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 (R u88 Z1223 88) 96),Z2453,Z3879⟩,⟨Z353,(R u98 Z1736 98),Z2762,Z3967⟩,⟨Z626,Z2025,(R u63 Z3266 63),Z4081⟩,⟨(R u82 (R u65 Z862 65) 82),Z2228,Z3641,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z141,Z1288,Z2541,Z3904⟩,⟨(R u65 Z449 65),Z1799,(R Z2880 u55 55),Z3995⟩,⟨Z658,Z2055,Z3337,Z4134⟩,⟨Z936,Z2262,Z3758,Z936⟩⟩,⟨⟨(R u65 Z232 65),(R u123 (R u92 Z1371 92) 123),(R u123 Z2640 123),Z3924⟩,⟨Z522,(R (R Z1874 u39 39) u45 45),(R u57 Z2969 57),Z4018⟩,⟨Z724,(R u98 Z2148 98),Z3467,(R Z4156 u124 124)⟩,⟨Z1046,Z2329,Z3803,Z1046⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨Z555,(R u98 Z1937 98),Z3177,Z4043⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2191 u59 59),Z3574,(R (R Z776 u95 95) u111 111)⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2368,Z3842,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1236,Z2460,Z3883⟩,⟨Z406,(R u98 Z1742 98),Z2782,Z3974⟩,⟨(R Z643 u45 45),(R u103 Z2039 103),(R u63 Z3272 63),Z4095⟩,⟨(R u82 Z902 82),Z2235,Z3661,(R u82 Z902 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z486,(R u34 Z1811 34),(R u88 Z2898 88),Z4002⟩,⟨(R u109 Z664 109),(R u57 Z2067 57),Z3385,(R Z4139 u124 124)⟩,⟨(R Z964 u84 84),(R Z2273 u124 124),Z3763,(R Z964 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u92 Z1432 92) 96),Z2653,Z3932⟩,⟨Z530,(R u109 (R u103 Z1892 103) 109),(R (R Z3012 u121 121) u124 124),Z4026⟩,⟨Z739,(R u98 Z2157 98),Z3495,Z4161⟩,⟨Z1064,Z2344,Z3823,Z1064⟩⟩,⟨⟨(R u103 Z333 103),Z1506,Z2732,Z3953⟩,⟨Z563,(R u98 Z1944 98),(R Z3198 u61 61),(R Z4048 u124 124)⟩,⟨Z782,(R u123 Z2199 123),Z3579,Z782⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2374,Z3860,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u88 Z1161 88),(R u63 Z2401 63),Z3866⟩,⟨(R u103 Z341 103),Z1519,(R (R Z2750 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u92 Z607 92),(R u103 Z1997 103),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4057⟩,⟨Z792,Z2211,Z3596,Z792⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3896⟩,⟨(R u1 Z426 1),(R u103 Z1777 103),Z2794,Z3980⟩,⟨Z650,(R u103 Z2044 103),Z3323,Z4117⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2242,Z3704,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,Z2598,Z3917⟩,⟨(R Z509 u66 66),(R u98 Z1829 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4008⟩,⟨Z687,(R (R Z2114 u97 97) u121 121),Z3445,Z4144⟩,⟨Z1025,(R u109 Z2311 109),Z3784,Z1025⟩⟩,⟨⟨Z300,Z1455,Z2665,(R Z3938 u124 124)⟩,⟨Z542,(R u34 Z1910 34),(R u127 (R u123 Z3063 123) 127),(R Z4032 u124 124)⟩,⟨(R Z749 u31 31),Z2170,Z3525,(R Z749 u31 31)⟩,⟨Z1075,(R u109 Z2359 109),Z3830,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 (R u88 Z1216 88) 96),Z2439,Z3875⟩,⟨(R u103 Z345 103),(R u34 (R u1 Z1669 1) 34),Z2756,Z3963⟩,⟨Z620,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u63 Z3235 63),Z4061⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z3633,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1283 u121 121),Z2511,Z3900⟩,⟨(R u65 Z443 65),(R u103 Z1790 103),Z2805,Z3984⟩,⟨(R u109 Z654 109),Z2051,Z3331,(R Z4122 u124 124)⟩,⟨Z926,Z2254,Z3722,Z926⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨Z517,(R u98 Z1839 98),Z2965,Z4015⟩,⟨(R (R Z721 u80 80) u94 94),(R u34 Z2128 34),Z3463,Z4152⟩,⟨Z1038,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3792,Z1038⟩⟩,⟨⟨Z314,(R (R Z1471 u31 31) u61 61),(R (R Z2697 u84 84) u124 124),Z3942⟩,⟨Z547,(R u34 Z1922 34),(R (R Z3093 u28 28) u59 59),Z4039⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2177,Z3540,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u109 Z2364 109),Z3837,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 (R u88 Z1228 88) 96),Z2456,Z3880⟩,⟨(R Z378 u24 24),(R u98 Z1737 98),Z2767,Z3970⟩,⟨Z630,Z2027,(R u63 Z3267 63),Z4085⟩,⟨(R u82 (R u65 Z864 65) 82),Z2229,Z3642,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z172,(R u18 Z1293 18),(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨(R u65 Z450 65),(R u34 Z1800 34),(R (R Z2881 u24 24) u55 55),Z3996⟩,⟨(R u109 Z659 109),Z2057,Z3339,Z4135⟩,⟨Z941,Z2267,Z3759,Z941⟩⟩,⟨⟨(R u65 Z233 65),(R u123 (R u92 Z1377 92) 123),(R Z2643 u119 119),Z3926⟩,⟨Z524,(R u109 (R u103 Z1880 103) 109),Z2978,Z4020⟩,⟨Z725,(R u98 Z2151 98),Z3488,Z4157⟩,⟨Z1051,Z2341,Z3805,Z1051⟩⟩,⟨⟨Z328,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3947⟩,⟨Z556,(R u98 Z1938 98),Z3194,Z4044⟩,⟨Z778,(R Z2193 u59 59),Z3575,Z778⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2369,Z3854,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z1239 57),Z2461,Z3884⟩,⟨(R u1 Z417 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2787,Z3975⟩,⟨Z645,(R u103 Z2040 103),Z3317,(R Z4099 u124 124)⟩,⟨(R u82 Z903 82),Z2236,Z3665,(R u82 Z903 82)⟩⟩,⟨⟨Z194,(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z489,(R u34 Z1813 34),(R u88 Z2901 88),Z4003⟩,⟨Z665,(R Z2086 u45 45),Z3399,Z4140⟩,⟨(R Z965 u84 84),(R Z2274 u124 124),Z3764,(R Z965 u84 84)⟩⟩,⟨⟨Z287,(R (R u92 (R Z1444 u84 84) 92) u124 124),Z2654,Z3933⟩,⟨Z531,(R u109 (R u103 Z1893 103) 109),(R (R Z3013 u121 121) u124 124),Z4027⟩,⟨Z742,(R u98 Z2158 98),Z3496,(R Z4163 u124 124)⟩,⟨Z1070,Z2345,Z3826,Z1070⟩⟩,⟨⟨Z334,Z1507,Z2733,Z3954⟩,⟨Z564,(R u98 Z1948 98),(R Z3199 u61 61),Z4049⟩,⟨Z784,Z2200,Z3589,Z784⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2375,Z3861,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),Z2435,Z3868⟩,⟨(R u103 Z342 103),(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨(R Z613 u80 80),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4058⟩,⟨Z795,(R u123 Z2212 123),Z3613,Z795⟩⟩,⟨⟨(R u65 Z126 65),Z1262,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3897⟩,⟨(R u65 Z437 65),(R u103 Z1778 103),Z2799,Z3981⟩,⟨(R u109 Z651 109),(R u103 Z2045 103),Z3325,Z4118⟩,⟨Z917,Z2243,Z3706,Z917⟩⟩,⟨⟨(R u1 Z212 1),Z1355,(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4009⟩,⟨Z704,Z2117,Z3447,Z4145⟩,⟨Z1027,(R u109 Z2320 109),Z3786,Z1027⟩⟩,⟨⟨Z302,Z1464,Z2670,Z3939⟩,⟨Z543,(R u34 Z1911 34),(R (R u123 (R Z3068 u121 121) 123) u124 124),Z4033⟩,⟨(R Z750 u31 31),Z2171,Z3536,(R Z750 u31 31)⟩,⟨Z1076,(R u109 Z2361 109),Z3831,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u88 Z1217 88) 96),Z2446,Z3876⟩,⟨(R u103 Z346 103),(R u34 (R Z1729 u2 2) 34),Z2757,Z3964⟩,⟨Z621,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4063 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2224,Z3637,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1285 u121 121),(R (R Z2538 u97 97) u121 121),Z3901⟩,⟨(R u65 Z446 65),(R u103 Z1791 103),Z2859,Z3985⟩,⟨Z656,Z2052,Z3333,Z4123⟩,⟨Z934,Z2256,Z3724,Z934⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),(R u123 Z2622 123),Z3922⟩,⟨Z518,Z1850,(R u57 Z2966 57),Z4016⟩,⟨(R Z722 u94 94),(R u34 Z2131 34),Z3464,Z4153⟩,⟨Z1039,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3794,Z1039⟩⟩,⟨⟨Z317,(R (R Z1473 u31 31) u61 61),(R (R Z2699 u84 84) u124 124),Z3943⟩,⟨Z550,(R u98 Z1932 98),(R (R Z3094 u28 28) u59 59),Z4041⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2183,Z3543,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1108 82),(R u109 Z2365 109),Z3840,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 (R Z1231 u84 84) 88),Z2458,Z3881⟩,⟨(R u88 Z395 88),(R u98 Z1739 98),Z2768,Z3972⟩,⟨Z632,Z2028,(R u63 Z3269 63),Z4088⟩,⟨(R u82 (R u65 Z866 65) 82),Z2230,Z3644,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z176,(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨(R u65 Z452 65),(R u34 Z1801 34),(R (R Z2883 u24 24) u55 55),Z3999⟩,⟨(R u109 Z660 109),Z2063,Z3341,Z4136⟩,⟨Z960,(R Z2270 u124 124),Z3760,Z960⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u92 Z1421 92) 96),Z2647,Z3929⟩,⟨Z525,(R u103 Z1881 103),Z2991,Z4023⟩,⟨Z729,(R u98 Z2152 98),Z3489,Z4158⟩,⟨Z1058,Z2342,Z3806,Z1058⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨Z561,(R u98 Z1942 98),Z3195,Z4045⟩,⟨Z779,(R Z2195 u59 59),Z3577,Z779⟩,⟨Z1129,Z2370,Z3858,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u57 Z1242 57),Z2472,Z3885⟩,⟨(R u1 Z420 1),Z1746,Z2788,Z3976⟩,⟨Z646,(R u103 Z2041 103),Z3318,Z4101⟩,⟨(R u82 Z910 82),Z2239,Z3670,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u92 (R u82 Z1328 82) 92),(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨Z491,(R u98 Z1826 98),(R u88 Z2904 88),Z4004⟩,⟨Z671,(R u109 Z2091 109),Z3422,Z4141⟩,⟨(R Z967 u84 84),(R Z2275 u124 124),Z3765,(R Z967 u84 84)⟩⟩,⟨⟨Z293,Z1447,Z2655,Z3934⟩,⟨Z534,(R u103 Z1894 103),(R (R Z3015 u121 121) u124 124),Z4028⟩,⟨(R Z745 u31 31),(R u98 Z2160 98),Z3498,Z4164⟩,⟨Z1071,(R u109 Z2356 109),Z3827,Z1071⟩⟩,⟨⟨(R u103 Z335 103),Z1508,Z2736,Z3955⟩,⟨Z565,(R u98 Z1949 98),(R Z3200 u61 61),Z4051⟩,⟨Z786,(R u123 Z2204 123),Z3591,Z786⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z2381,Z3862,(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u88 Z1210 88) 96),Z2436,Z3873⟩,⟨Z343,(R u34 (R u1 Z1666 1) 34),Z2753,Z3961⟩,⟨Z618,(R (R u103 Z2006 103) u111 111),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4059⟩,⟨Z830,(R u123 Z2216 123),Z3620,Z830⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z2488,Z3898⟩,⟨(R u65 Z440 65),(R u103 Z1779 103),Z2802,Z3982⟩,⟨Z652,(R u103 Z2046 103),Z3327,Z4119⟩,⟨Z922,Z2250,Z3716,Z922⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3919⟩,⟨Z512,(R u98 Z1837 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4010⟩,⟨(R (R Z718 u80 80) u94 94),(R u34 Z2119 34),Z3460,Z4146⟩,⟨Z1032,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3787,Z1032⟩⟩,⟨⟨Z303,(R (R Z1469 u31 31) u61 61),Z2679,Z3940⟩,⟨Z544,(R u34 Z1916 34),Z3085,Z4034⟩,⟨Z761,Z2174,Z3538,Z761⟩,⟨(R u18 Z1081 18),(R u109 Z2362 109),Z3833,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u88 Z1222 88) 96),Z2448,Z3877⟩,⟨Z347,(R u98 Z1735 98),Z2761,Z3965⟩,⟨Z624,Z2011,(R u63 Z3265 63),Z4064⟩,⟨(R u82 (R u65 Z859 65) 82),Z2226,Z3639,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z139,(R Z1287 u121 121),(R (R Z2539 u97 97) u121 121),Z3902⟩,⟨(R u65 Z447 65),(R Z1796 u97 97),Z2871,Z3986⟩,⟨(R u109 Z657 109),Z2054,Z3335,Z4133⟩,⟨Z935,Z2258,Z3756,Z935⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1370 92),(R u123 Z2634 123),Z3923⟩,⟨Z519,Z1852,(R u57 Z2968 57),Z4017⟩,⟨(R (R Z723 u80 80) u94 94),(R u98 Z2145 98),Z3465,Z4154⟩,⟨Z1043,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3801,Z1043⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z1494 u94 94) u95 95),Z2700,Z3944⟩,⟨Z551,(R u98 Z1936 98),(R (R Z3096 u28 28) u59 59),Z4042⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2185,Z3572,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2367,Z3841,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2459,Z3882⟩,⟨(R Z401 u80 80),(R u98 Z1740 98),Z2781,Z3973⟩,⟨(R Z640 u45 45),Z2031,(R u63 Z3270 63),Z4091⟩,⟨(R u18 (R Z900 u2 2) 18),Z2233,Z3651,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u92 (R u82 Z1316 82) 92),(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨Z455,(R u34 Z1802 34),(R (R Z2884 u24 24) u55 55),Z4000⟩,⟨(R u109 Z663 109),Z2064,Z3384,Z4137⟩,⟨Z962,(R Z2272 u124 124),Z3762,Z962⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u92 Z1426 92) 96),Z2652,Z3931⟩,⟨Z529,(R u109 Z1886 109),Z3010,Z4025⟩,⟨Z735,(R u98 Z2154 98),Z3491,(R Z4160 u124 124)⟩,⟨Z1063,Z2343,Z3809,Z1063⟩⟩,⟨⟨Z331,(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z562,(R u98 Z1943 98),Z3197,Z4046⟩,⟨Z781,(R Z2196 u59 59),Z3578,Z781⟩,⟨Z1141,Z2371,Z3859,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1247,(R (R Z2482 u111 111) u128 128),Z3886⟩,⟨(R u1 Z421 1),(R Z1768 u39 39),Z2789,Z3977⟩,⟨Z647,(R u103 Z2042 103),Z3319,Z4115⟩,⟨(R u82 Z912 82),Z2240,Z3697,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u92 (R u82 Z1329 82) 92),(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨Z497,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z4006⟩,⟨Z674,(R u109 Z2097 109),Z3424,Z4142⟩,⟨(R u18 Z974 18),(R u109 Z2307 109),Z3773,(R u18 Z974 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1452,Z2656,Z3935⟩,⟨Z536,Z1905,(R u127 (R u123 Z3061 123) 127),Z4029⟩,⟨(R Z747 u31 31),(R u98 Z2161 98),Z3500,(R Z4167 u124 124)⟩,⟨Z1072,(R u109 Z2357 109),Z3828,Z1072⟩⟩,⟨⟨(R u103 Z336 103),Z1509,(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨Z574,(R u103 Z1985 103),(R Z3201 u61 61),Z4054⟩,⟨Z788,(R u123 Z2206 123),Z3593,Z788⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2388 63),Z3863,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
