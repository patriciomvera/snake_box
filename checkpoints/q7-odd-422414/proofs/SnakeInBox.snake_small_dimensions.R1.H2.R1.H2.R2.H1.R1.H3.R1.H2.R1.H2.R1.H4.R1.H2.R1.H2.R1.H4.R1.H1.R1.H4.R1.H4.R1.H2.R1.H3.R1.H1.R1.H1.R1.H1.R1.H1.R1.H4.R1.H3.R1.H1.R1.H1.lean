import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2541437 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094009387) (lf 1744981) (lf 3408207)) (node (lf 43432789794823) (lf 1089973376620331187) (lf 6375989279) (lf 123154966773776)) (node (lf 10268893331) (lf 12550824091) (lf 132507057873069) (lf 136353267253326)) (node (lf 1843357) (lf 7315497035) (lf 8658034785) (lf 1843357))) (node (node (lf 11208351879) (lf 1360113478899417126) (lf 14497235142) (lf 3539297)) (node (lf 7600842263877932630150) (lf 9002857885867424759956) (lf 16242229475) (lf 133051108442136)) (node (lf 12416393353) (lf 1515697) (lf 132506722107568) (lf 136355548954736)) (node (lf 30239724199943) (lf 12322848423588720590862) (lf 3457297) (lf 30239724199943))) (node (node (lf 10403029131) (lf 62125695688721) (lf 16711950553) (lf 3285391)) (node (lf 5570207763) (lf 1515577) (lf 66528037642343) (lf 123155906297886)) (node (lf 102815008776331) (lf 13490512007) (lf 1099011914909499570) (lf 102815008776331)) (node (lf 1035927981128999046) (lf 62127843434513) (lf 3326245) (lf 1035927981128999046))) (node (node (lf 112711552966797) (lf 1466419) (lf 6510321693) (lf 3187075)) (node (lf 46731190542357) (lf 16711622837) (lf 1117020816129196200) (lf 128655075131446)) (node (lf 17044242358287) (lf 14027399305) (lf 13872528070709319761976) (lf 17044242358287)) (node (lf 10994520702001000833034) (lf 132505178546321) (lf 3391803) (lf 10994520702001000833034)))) (node (node (node (lf 1204363) (lf 11879686315) (lf 14564368595) (lf 3162451)) (node (lf 113809185431691) (lf 3825639475) (lf 12987084341976450695248) (lf 133050571571216)) (node (lf 12282159251) (lf 33539064438813) (lf 130307833036972) (lf 131956428636256)) (node (lf 1843345) (lf 14832771277) (lf 3195139) (lf 1843345))) (node (node (lf 13356032135) (lf 97318524510375) (lf 1777753) (lf 3424615)) (node (lf 44533509398543) (lf 1396146674501828646) (lf 1612345848116297766) (lf 102265050841116)) (node (lf 17044376608787) (lf 1745097) (lf 1666395641519816786) (lf 17044376608787)) (node (lf 10847144907794660253702) (lf 114912858267791) (lf 3424537) (lf 10847144907794660253702))) (node (node (lf 11476885643) (lf 132503030849705) (lf 136903762026649) (lf 3506545)) (node (lf 82814444134824463330082835) (lf 66524279136297) (lf 57731273269289) (lf 133051511095326)) (node (lf 837755303000948874) (lf 1035941177416278150) (lf 1675405039931916340) (lf 837755303000948874)) (node (lf 11879653543) (lf 62128917192721) (lf 3408175) (lf 11879653543))) (node (node (lf 1171471) (lf 63225878470707) (lf 53332555702301) (lf 3383707)) (node (lf 810733705035423890) (lf 16711622809) (lf 1630362445917470762) (lf 1490998)) (node (lf 1288081172555022350) (lf 1663051) (lf 136904835801273) (lf 1288081172555022350)) (node (lf 96218878664843) (lf 8855446076609906966672) (lf 3178813) (lf 96218878664843)))) (node (node (node (lf 1543626759) (lf 11879686285) (lf 16443449557) (lf 3490139)) (node (lf 113810124955787) (lf 12416622771) (lf 15101272273) (lf 86871619387416)) (node (lf 12282159239) (lf 12685107357) (lf 13577380161131920359472) (lf 128658296356966)) (node (lf 1417385) (lf 14832738445) (lf 3350935) (lf 1417385))) (node (node (lf 900812294115631238) (lf 792729753094504590) (lf 66526963769417) (lf 3211625)) (node (lf 10035389090457605750796) (lf 101717107957927) (lf 128108608643239) (lf 128653330300956)) (node (lf 1946378259) (lf 56630151028807) (lf 16443662563) (lf 1946378259)) (node (lf 100616656707719) (lf 114363102445710) (lf 3408159) (lf 100616656707719))) (node (node (lf 1155085) (lf 11879686289) (lf 6241738779) (lf 3473779)) (node (lf 12013723795) (lf 12416639157) (lf 132506789404873) (lf 123156980039726)) (node (lf 10478020865789331144716) (lf 5973352521) (lf 136355885498548) (lf 10478020865789331144716)) (node (lf 15637815465) (lf 123709085573321) (lf 3522863) (lf 15637815465))) (node (node (lf 25839664226311) (lf 102816619602099) (lf 123160135106716) (lf 3506559)) (node (lf 1237015) (lf 1414163272303001626) (lf 15906726059) (lf 131953878499386)) (node (lf 10671546511) (lf 7181262859) (lf 1121530463204868280) (lf 10671546511)) (node (lf 129205167055019) (lf 7718215763) (lf 3195205) (lf 129205167055019)))) (node (node (node (lf 4765048839) (lf 15906218125) (lf 9003002018649834406036) (lf 3440993)) (node (lf 113811198697607) (lf 12685090997) (lf 194620672491619) (lf 123155503644696)) (node (lf 10330573028832560988180) (lf 12684992669) (lf 132506990739664) (lf 1884262)) (node (lf 1368103) (lf 44535523139599) (lf 3547567) (lf 1368103))) (node (node (lf 5033287691) (lf 96218677297294) (lf 15101272277) (lf 3391851)) (node (lf 14026940559) (lf 101167352135846) (lf 127558852821158) (lf 1277980)) (node (lf 3959676955) (lf 1468229558448218118) (lf 134706483585203) (lf 3959676955)) (node (lf 127005338427527) (lf 53331750412361) (lf 3522847) (lf 127005338427527))) (node (node (lf 95117487743115) (lf 16174686377) (lf 1558297153620230170) (lf 3252619)) (node (lf 14161436819) (lf 16711622839) (lf 136905372803273) (lf 102266795671606)) (node (lf 14832345237) (lf 14564270279) (lf 70926621122649) (lf 14832345237)) (node (lf 58827026571307) (lf 132505178595473) (lf 3424567) (lf 58827026571307))) (node (node (lf 43433863553039) (lf 102816619585683) (lf 6510338127) (lf 86871082516496)) (node (lf 30238650343447) (lf 12685107379) (lf 1062978719843958954) (lf 126457662455886)) (node (lf 1302673) (lf 129206509461643) (lf 1925307) (lf 1302673)) (node (lf 1053937981860438154) (lf 14295916691) (lf 3211591) (lf 1053937981860438154))))) (node (node (node (node (lf 141838208024582) (lf 3020251149) (lf 5973385299) (lf 3457359)) (node (lf 43433863667727) (lf 1089971177462849682) (lf 1843297) (lf 126453501706256)) (node (lf 12282175639) (lf 12550758555) (lf 132507057627309) (lf 1687630)) (node (lf 1253521) (lf 14027432139) (lf 8657969249) (lf 1253521))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 14497235094) (lf 3162467)) (node (lf 7600842271574581174410) (lf 1499191) (lf 16242262243) (lf 1245208)) (node (lf 14564139161) (lf 12617973936) (lf 1085497268139327664) (lf 1966192)) (node (lf 56628540203047) (lf 12322848423038629232654) (lf 3490065) (lf 56628540203047))) (node (node (lf 10403045515) (lf 11879702701) (lf 16711885001) (lf 3375473)) (node (lf 1812127763) (lf 31339772813337) (lf 62129454243913) (lf 126454441230366)) (node (lf 711654513434574986) (lf 15503843527) (lf 2007157) (lf 711654513434574986)) (node (lf 3288670247) (lf 62128917192781) (lf 3211559) (lf 3288670247))) (node (node (lf 774704907479523466) (lf 32439284441139) (lf 6241820701) (lf 3219847)) (node (lf 99516339626131) (lf 136901614280857) (lf 1117024664621220008) (lf 131953610063926)) (node (lf 10551960965571011592206) (lf 15638143177) (lf 136905641238745) (lf 10551960965571011592206)) (node (lf 10994736874783114616842) (lf 132506252353681) (lf 3473723) (lf 10994736874783114616842)))) (node (node (node (lf 9799024774) (lf 12684992683) (lf 14832804051) (lf 3277139)) (node (lf 113809185431687) (lf 4094074931) (lf 12987084341976450662480) (lf 136349106503696)) (node (lf 100615985488007) (lf 1423171020843745308) (lf 1974385) (lf 133055940280416)) (node (lf 1008893188419813520) (lf 15906513101) (lf 3227907) (lf 1008893188419813520))) (node (node (lf 13745036271623) (lf 97318524510351) (lf 66526963769429) (lf 3457383)) (node (lf 44531361882121) (lf 1396146674501828630) (lf 1612345848116068390) (lf 113260167282716)) (node (lf 17044376608779) (lf 1745101) (lf 1666395641519816754) (lf 17044376608779)) (node (lf 10847144912192706764806) (lf 114363102478534) (lf 3391773) (lf 10847144912192706764806))) (node (node (lf 13624369291) (lf 11879702673) (lf 136904298930377) (lf 3539313)) (node (lf 12013707411) (lf 66524279136281) (lf 66528037642281) (lf 136350046027806)) (node (lf 837756402512576650) (lf 5436416071) (lf 136905641320661) (lf 837756402512576650)) (node (lf 12416524455) (lf 123709085573325) (lf 3440943) (lf 12416524455))) (node (node (lf 17043571204107) (lf 63225610002451) (lf 123709890928797) (lf 3408255)) (node (lf 954848893111279762) (lf 9150418326558640242840) (lf 1630362445917274154) (lf 113262180548666)) (node (lf 10551960965571011592206) (lf 5302231115) (lf 136905574121688) (lf 10551960965571011592206)) (node (lf 129204361732267) (lf 8855446076609906933904) (lf 3350935) (lf 129204361732267)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 14564368533) (lf 3539291)) (node (lf 113811198697611) (lf 12685058227) (lf 123709823844560) (lf 100065759117336)) (node (lf 6715326495144419672198) (lf 103916399665309) (lf 132507057856721) (lf 131956831289446)) (node (lf 1482921) (lf 15906480269) (lf 3449251) (lf 1482921))) (node (node (lf 900812294652502150) (lf 96768768688294) (lf 53332287234073) (lf 3309929)) (node (lf 10035389090457605750792) (lf 101717107957911) (lf 128108608413863) (lf 131951865233436)) (node (lf 3959660571) (lf 43435608825863) (lf 16443662547) (lf 3959660571)) (node (lf 127005875314855) (lf 113813011087502) (lf 3440927) (lf 127005875314855))) (node (node (lf 15944059559947) (lf 16174686381) (lf 1558297154291384394) (lf 3539315)) (node (lf 14161207443) (lf 136901614297269) (lf 132506789404841) (lf 131953073193006)) (node (lf 10478164998020038606868) (lf 5973286921) (lf 134706416484532) (lf 10478164998020038606868)) (node (lf 15637881001) (lf 132505178595529) (lf 3162419) (lf 15637881001))) (node (node (lf 43431850270727) (lf 100617462112403) (lf 123160135041180) (lf 3539327)) (node (lf 17044108140563) (lf 1414163272302936090) (lf 15772442827) (lf 136351925076026)) (node (lf 87421510402190) (lf 129206509478091) (lf 136904768684216) (lf 87421510402190)) (node (lf 129204361715851) (lf 7718199315) (lf 3260741) (lf 129204361715851)))) (node (node (node (lf 79187223900077411688054791) (lf 8707709976289488486540) (lf 14564352151) (lf 3473761)) (node (lf 113811198828687) (lf 12416622741) (lf 194621209362531) (lf 126454038577176)) (node (lf 10330573028832560988168) (lf 851282596235411612) (lf 132506990739632) (lf 131957099724906)) (node (lf 30239724216359) (lf 43435743043599) (lf 3383707) (lf 30239724216359))) (node (node (lf 2885902347) (lf 1450033) (lf 16711885013) (lf 3457387)) (node (lf 14027202705) (lf 101167352135830) (lf 127558852591782) (lf 100066161770526)) (node (lf 102814874558611) (lf 13893181639) (lf 16309313747) (lf 102814874558611)) (node (lf 127005875298439) (lf 44535523123217) (lf 3178789) (lf 127005875298439))) (node (node (lf 112709673787531) (lf 132503030800529) (lf 1810525) (lf 3375481)) (node (lf 1220629) (lf 136901614297257) (lf 136905372803241) (lf 113261912113206)) (node (lf 12684861581) (lf 15638012103) (lf 70926621024345) (lf 12684861581)) (node (lf 32438747488267) (lf 132506252353741) (lf 3473719) (lf 32438747488267))) (node (node (lf 25840603750411) (lf 133603213631667) (lf 6510338079) (lf 100065222246416)) (node (lf 30238247673863) (lf 12685107371) (lf 1941613) (lf 128656685744206)) (node (lf 1843359) (lf 113263389532298) (lf 16242262202) (lf 1843359)) (node (lf 1053944578930204810) (lf 133604958691475) (lf 3342663) (lf 1053944578930204810))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 7852433491) (lf 3490127)) (node (lf 81605370723237347941498886) (lf 1089973376486105234) (lf 12986944728738600517712) (lf 128652524994576)) (node (lf 100615985488019) (lf 846779546229620890) (lf 131957302051020) (lf 126458870415456)) (node (lf 15100747921) (lf 14832738507) (lf 3162371) (lf 15100747921))) (node (node (lf 11208417415) (lf 1360113478899384334) (lf 14497136790) (lf 3309923)) (node (lf 7600842271574581174406) (lf 31339772796967) (lf 1892455) (lf 86871887822876)) (node (lf 7969822186296669536392) (lf 178126521466952) (lf 1990771) (lf 1982578)) (node (lf 56628003266567) (lf 114912858300615) (lf 3424531) (lf 56628003266567))) (node (node (lf 11476787339) (lf 132503030849709) (lf 16711884953) (lf 3457393)) (node (lf 3422740499) (lf 66524279136309) (lf 66527500755017) (lf 128653464518686)) (node (lf 837756402579759250) (lf 13893165191) (lf 66528306159669) (lf 837756402579759250)) (node (lf 7046832169) (lf 62127843418129) (lf 3309867) (lf 7046832169))) (node (node (lf 918820095555379338) (lf 63225610018867) (lf 6241755165) (lf 3416479)) (node (lf 99516339658901) (lf 12416524441) (lf 1925227) (lf 133053121708086)) (node (lf 1288081172555055126) (lf 14564270217) (lf 136905641238713) (lf 1288081172555055126)) (node (lf 10994736881380184383498) (lf 8265082710607389065360) (lf 3506491) (lf 10994736881380184383498)))) (node (node (node (lf 2617319431) (lf 15906218155) (lf 16443416787) (lf 3359067)) (node (lf 113811198713999) (lf 4094107701) (lf 15101305049) (lf 1179664)) (node (lf 10671546503) (lf 12685107381) (lf 70926084186161) (lf 136354475212896)) (node (lf 434217) (lf 14027432077) (lf 3293443) (lf 434217))) (node (node (lf 22541666230281) (lf 97318524477583) (lf 53332287332377) (lf 3539303)) (node (lf 44533509398537) (lf 1396146674501730326) (lf 1612345298024710182) (lf 123155772080156)) (node (lf 32437673631771) (lf 14228750536) (lf 1666395641519685682) (lf 32437673631771)) (node (lf 100617059377319) (lf 936862535504150670) (lf 3490077) (lf 100617059377319))) (node (node (lf 13624500363) (lf 16174686383) (lf 136903761928345) (lf 3391859)) (node (lf 14161191059) (lf 66524279119897) (lf 13282196226605859799080) (lf 1294366)) (node (lf 1286173) (lf 7047028807) (lf 136905641320629) (lf 1286173)) (node (lf 15637749927) (lf 132505178595533) (lf 3457327) (lf 15637749927))) (node (node (lf 25839664226315) (lf 63225878437907) (lf 123709890863261) (lf 3441023)) (node (lf 954862087250813074) (lf 1531963) (lf 1630361895557480490) (lf 123157785346106)) (node (lf 10671579287) (lf 7181295691) (lf 136905574121656) (lf 10671579287)) (node (lf 129204227498123) (lf 8855446076609772716176) (lf 3547567) (lf 129204227498123)))) (node (node (node (lf 4764852231) (lf 12684992653) (lf 16443482325) (lf 3318163)) (node (lf 96217938911367) (lf 12148170901) (lf 1859683) (lf 102264782405656)) (node (lf 1253401) (lf 103916399599773) (lf 132507057856689) (lf 133056342933606)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3482023) (lf 1482925))) (node (node (lf 1138699) (lf 96768768688270) (lf 66526963769369) (lf 3342697)) (node (lf 114908697059465) (lf 101717107859607) (lf 127008828350631) (lf 133051376877596)) (node (lf 2080595987) (lf 56630151012359) (lf 16443662515) (lf 2080595987)) (node (lf 100617059360903) (lf 1712209) (lf 3473695) (lf 100617059360903))) (node (node (lf 24740957921293) (lf 132503030833297) (lf 1558297154291384346) (lf 3309941)) (node (lf 12013756563) (lf 12416639145) (lf 136904835915977) (lf 133052584837166)) (node (lf 10478164998020038606860) (lf 99135754527527676485877768) (lf 136355885252788) (lf 10478164998020038606860)) (node (lf 1400875) (lf 114912858284177) (lf 3309875) (lf 1400875))) (node (node (lf 25840603766799) (lf 133602945179827) (lf 121510263619740) (lf 83572547584016)) (node (lf 30238247673875) (lf 1414162721943142426) (lf 15772442795) (lf 1523770)) (node (lf 1302685) (lf 113813212455051) (lf 1990891) (lf 1302685)) (node (lf 837765199746654346) (lf 1522279351851835410) (lf 3293509) (lf 837765199746654346)))) (node (node (node (lf 9597689991) (lf 1433647) (lf 14564253847) (lf 3490145)) (node (lf 6420178585566483398790) (lf 16443187381) (lf 133606435250403) (lf 128653061865496)) (node (lf 14563877015) (lf 1548473) (lf 1085497268139327664) (lf 136355146301546)) (node (lf 56628003282983) (lf 12322848423588720623686) (lf 3424519) (lf 56628003282983))) (node (node (lf 5033385995) (lf 26941189365777) (lf 14564368537) (lf 3539307)) (node (lf 7674638247921714299016) (lf 101167352037526) (lf 127008761233574) (lf 102265185058846)) (node (lf 102814874558603) (lf 127007486189767) (lf 16309313715) (lf 102814874558603)) (node (lf 819750800968704134) (lf 62128917192783) (lf 3195173) (lf 819750800968704134))) (node (node (lf 95118293049483) (lf 16174686353) (lf 6510321749) (lf 3424633)) (node (lf 15944596496403) (lf 136901614297241) (lf 136904835670185) (lf 123157516910646)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 70926621024313) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 132505178579089) (lf 3506487) (lf 58827831894059))) (node (node (lf 43432789794827) (lf 133602945163411) (lf 778319) (lf 102264245534736)) (node (lf 30238650327059) (lf 102816351084699) (lf 1639371844329504812) (lf 131955220676686)) (node (lf 1286297) (lf 128656552321162) (lf 25636634718) (lf 1286297)) (node (lf 1417261) (lf 16309182611) (lf 3539273) (lf 1417261))))) (node (node (node (node (lf 1204359) (lf 4094042157) (lf 7852499029) (lf 3539279)) (node (lf 96216999387275) (lf 1482805) (lf 12987084341976450695256) (lf 131951059927056)) (node (lf 10671546515) (lf 1548349) (lf 131957302050988) (lf 128657893703776)) (node (lf 1843353) (lf 15906480331) (lf 3187075) (lf 1843353))) (node (node (lf 13355901063) (lf 1360112928808026126) (lf 14094483606) (lf 3408231)) (node (lf 1187857) (lf 30239992635415) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 1269787) (lf 1679561) (lf 63228563054643) (lf 2031736)) (node (lf 56628540137479) (lf 114912858300559) (lf 3375385) (lf 56628540137479))) (node (node (lf 13624270987) (lf 11879702697) (lf 136904298930389) (lf 3482023)) (node (lf 5570224147) (lf 31339772715033) (lf 66527500754985) (lf 131951999451166)) (node (lf 837756402579759242) (lf 15503777927) (lf 1675403390463148084) (lf 837756402579759242)) (node (lf 7046897705) (lf 62128917192777) (lf 3359023) (lf 7046897705))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 53332555767837) (lf 3359103)) (node (lf 117110136348821) (lf 16711622825) (lf 1630362445917470794) (lf 136351656640566)) (node (lf 1288081172555055118) (lf 8560262142083443769480) (lf 136905641107641) (lf 1288081172555055118)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 3522875) (lf 102816082665643)))) (node (node (node (lf 4764803079) (lf 12685025453) (lf 14832836821) (lf 3391835)) (node (lf 96217938911371) (lf 7852204085) (lf 15101305041) (lf 85772107743256)) (node (lf 12282224791) (lf 12685107373) (lf 62129454063665) (lf 1835104)) (node (lf 160532187676712) (lf 15906611405) (lf 3326211) (lf 160532187676712))) (node (node (lf 40133852274697) (lf 96218744414351) (lf 66526426865689) (lf 3178857)) (node (lf 10035244958226898321416) (lf 1396146124410372118) (lf 128108608643271) (lf 126454307012636)) (node (lf 2080612379) (lf 1630279) (lf 1666395090623021106) (lf 2080612379)) (node (lf 127005338443943) (lf 114363102478478) (lf 3359007) (lf 127005338443943))) (node (node (lf 7453250302387237781643) (lf 132503030849681) (lf 9150593986187708924056) (lf 3424627)) (node (lf 10403111059) (lf 66524279021593) (lf 136905372803303) (lf 100067235512366)) (node (lf 51131384569869) (lf 4899528713) (lf 136905641074869) (lf 51131384569869)) (node (lf 12416589993) (lf 114912858316945) (lf 3506479) (lf 12416589993))) (node (node (lf 17043571204103) (lf 11289920813158069854226) (lf 123160135106764) (lf 3473791)) (node (lf 954862087519248530) (lf 1414163272303001642) (lf 15906726115) (lf 128655343566906)) (node (lf 10671579279) (lf 5302214667) (lf 136905573990584) (lf 10671579279)) (node (lf 102816082649227) (lf 1728595) (lf 3178821) (lf 102816082649227)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 16443416725) (lf 3375457)) (node (lf 113810124955783) (lf 16443154611) (lf 63229100089443) (lf 113259898847256)) (node (lf 10330573011789929414664) (lf 12685058205) (lf 132506789224625) (lf 136354877866086)) (node (lf 12081004712) (lf 1695823) (lf 3514795) (lf 12081004712))) (node (node (lf 2885804043) (lf 96768768655502) (lf 66526426767385) (lf 3359083)) (node (lf 11879456911) (lf 100617327796375) (lf 127558852821190) (lf 136349911810076)) (node (lf 2080595979) (lf 1468216364308684806) (lf 134706483716307) (lf 2080595979)) (node (lf 127005875364007) (lf 53331750412365) (lf 3490079) (lf 127005875364007))) (node (node (lf 42333143965709) (lf 11879653521) (lf 1558297154291318810) (lf 3342709)) (node (lf 14161240211) (lf 12416639129) (lf 136904835915945) (lf 1425454)) (node (lf 12684861595) (lf 14027399367) (lf 2039929) (lf 12684861595)) (node (lf 32438747504683) (lf 132506252353743) (lf 3408183) (lf 32438747504683))) (node (node (lf 43432789811215) (lf 102816485367955) (lf 794719) (lf 85771570872336)) (node (lf 17044108140551) (lf 103916399648939) (lf 15772246187) (lf 123159127523406)) (node (lf 1302681) (lf 129206375243915) (lf 1990843) (lf 1302681)) (node (lf 1053944579064430763) (lf 16309199059) (lf 3342661) (lf 1053944579064430763)))) (node (node (node (lf 10134610055) (lf 25841409253391) (lf 14161600663) (lf 3514795)) (node (lf 7600770206283894702214) (lf 16443220149) (lf 15705358563) (lf 131951596797976)) (node (lf 14563877013) (lf 1548465) (lf 132506990543024) (lf 1917034)) (node (lf 56628540153895) (lf 12322848423588720623630) (lf 3244303) (lf 56628540153895))) (node (node (lf 9597722763) (lf 26941189333009) (lf 15101272265) (lf 3342701)) (node (lf 1204243) (lf 100617260679318) (lf 1908841) (lf 113260301500446)) (node (lf 102815008776339) (lf 15503794375) (lf 16309182643) (lf 102815008776339)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 3309861) (lf 1035923583082487942))) (node (node (lf 112710479093899) (lf 8855234388183685070992) (lf 6510321741) (lf 3449251)) (node (lf 29139004497941) (lf 12416622745) (lf 1080992019110232232) (lf 126456051843126)) (node (lf 1302559) (lf 15638077641) (lf 13872528070710125199448) (lf 1302559)) (node (lf 58827026554891) (lf 132506252353737) (lf 3522871) (lf 58827026554891))) (node (node (lf 25840603750407) (lf 837769598330101906) (lf 778271) (lf 113259361976336)) (node (lf 30238650327047) (lf 12550824107) (lf 132507057873101) (lf 133054732320846)) (node (lf 1286289) (lf 5436448843) (lf 8658034801) (lf 1286289)) (node (lf 3288703019) (lf 133055135768722) (lf 3359055) (lf 3288703019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b4634082410da1 0xeba394c35d0659 0x16ba395c3b306ae 0x197c2e545af8cd2) (w 0x1c32397c6290e5b 0x1a6a398c7050982 0x10d434f4733886a 0x1c12390c7210e12)) (q (w 0x1972399c7170e66 0x4e437647358cbe 0x1ce61ae844e8e6f 0x18622e3c6690b8d) (w 0x157a30cc65d0cbe 0x16bc30b465d8982 0x15f239ec1690e77 0x199a2cdc59b0cce))) (q (q (w 0x15f430b873f8cd2 0x1a0a3a1c48b0e83 0x16fa3a2c7130792 0xc940c785f50c2a) (w 0x1d262ca862a8e8f 0x72c15d474b895a 0x15f439f865a8e9b 0x1d3e0e684e28e7f)) (q (w 0x1ca23a8c01f0761 0x1d561d887538706 0xf561e783d50659 0x168a2dcc5990b71) (w 0x68c11045a38c3e 0x1d6623086b28eaf 0x165c3adc6710af9 0x191c2da475d8b6e)))) (q (q (q (w 0x3c415d475f8b9a 0x1d8e1e4848a8ec3 0xeca3b2c13902cd 0x77411147558eaa) (w 0x16ec33085d28ecf 0x5ca2e9c18f04de 0x12cc2704769821e 0xa742aa476b86b6)) (q (w 0x14841c5851a8aab 0xd5c1ae84248edb 0x1dc61e6832c8edf 0x59a3b9c3570692) (w 0x3e40b447758ebe 0x1de6148827e8eef 0x15ca3bdc4cf0a35 0x187c30e477d888a))) (q (q (w 0x180e32386028eff 0x1762302c61f0c09 0x19a430647818b26 0x17923c1c6170c1b) (w 0x19942f047858b2e 0x18423c4c5b10f0f 0xd0c1d547858f0a 0x19b6336857c8f17)) (q (w 0x16542e645938b26 0x2c04886f68f1b 0x51c00481448f1f 0x51e1e5832c828b) (w 0x17721e5c4770e1d 0x1e462db82ad0b2e 0x19ba3c9c7810b65 0x17362be85cd0c8e))))) (q (q (q (q (w 0x16642e84795844a 0x1e5e0f482348ba3 0x16da3ccc1b7057d 0x11142b745978b2e) (w 0x1e760e681968f37 0x1b5c3cfc243032d 0x1e8e04d82348f43 0x1e863d082470dad)) (q (w 0x17023d2c5ef0649 0x1e722c8c18f0b22 0x17062b785730a9a 0x5ca3cec1ef0015) (w 0x5ca3d3c141011e 0x93419147a98136 0x1eb63c385d68f57 0x185c2ffc6690bfd))) (q (q (w 0x1ec6332860e8f5f 0x1ece38c84cf0e45 0x16d23dac3430761 0x1ee61d087b78c06) (w 0x15ca396c72d0bb1 0x11c04e47bb8882 0x13a3dec3b10756 0x12ea3dfc385028a)) (q (w 0x6dc11c47c1836e 0x147c10682328f87 0x1b123e2c3d7048a 0x125c38347c7892e) (w 0x3be14a80ee8f93 0x8d2356c12f0d59 0x1f3604987cb83de 0x1f3e112875f02d1)))) (q (q (q (w 0x14761e685030a39 0xcb43b985030a31 0x1f4e1fc84228fa3 0xd7c270443d887a) (w 0xa123eac51f0a36 0x8da3ebc2970a6a 0x19c23ecc1ad048e 0x5a22dbc5b70c3e)) (q (w 0x9e415d46718eba 0xd741b185208fb7 0xd741c183ec8fbb 0x19123efc3b10766) (w 0x13441b346458b2a 0xcac1f6436787a6 0x19a431b47e18652 0x6440ca82ea8c6f))) (q (q (w 0x193e32f864e8fc7 0x14223f2c4fb0a35 0x1f9e290851b0716 0x196c2b047e983a6) (w 0x89c39682a88fd7 0x1cb639682268fdb 0x16ec3f7c6610b09 0x77c3f8c18f0006)) (q (w 0x199432647f383b2 0x193433286268feb 0x161c2c280028c4f 0x161e01383b08b0b) (w 0x17223fbc20903f5 0x17862f087f98cca 0x9643fdc31b0645 0x1ffe0c881930ffb)))))) (q (q (q (q (q (w 0x179a400c3d30659 0x3c40b945998b32 0x200e0d184ac8bcf 0x2a2cac5950bb5) (w 0x18642b04805821a 0xf2412085108c33 0x19363fc864c900f 0x8d231dc6470c75)) (q (w 0x8d23fcc20b041e 0x165431548098392 0x18ae13482f08b2b 0x18e2405c1dd09d5) (w 0x20362eb86398cca 0xaa2407c2d50645 0x198430448118346 0xf5c24946098bde))) (q (q (w 0x205613082ba9027 0x108c19d84390659 0xcec2124817884e 0xe942124819887e) (w 0xcb4204840b0926 0x18a240cc819102e 0x1d340df46298cbe 0x206e1a183b28e9b)) (q (w 0x20760128029084d 0x109240fc33b0755 0x208e01288218052 0x146428f81d109c1) (w 0x209e06b8426904b 0x20a621c843f0659 0xcb2415c345084d 0x102c196482d8896)))) (q (q (q (w 0x15cc14e8552905f 0xe9421048318ad6 0x12ac2ca82ac9067 0x15bc0e984de8b2b) (w 0x7cc11c48358ad6 0x51e1e88146906f 0xeaa41cc09b0765 0x1d3415f483b87ae)) (q (w 0xc3f785ee907b 0xbc01585ef864a 0x46408d80e101ba 0x98c13387f081c3) (w 0x20fe1ef832c8fdf 0x15b2420c27b057d 0xcac2394843897e 0x12c1d9447188e2))) (q (q (w 0x192630f864888e7 0x1b3e36780750cf5 0xaea422c4b50941 0x19942d8484784e6) (w 0x212e3a084869093 0x46a426c7b10cd5 0x17ba167c02d059e 0x108a1b7c36b06de)) (q (w 0x1e4c0b4484f8882 0xe3c28447938556 0x107c20e841890a3 0x215612c851a90a7) (w 0x59242bc4cf0a41 0x212430748598272 0x4e422b88590c1f 0x216e25f85209093))))) (q (q (q (q (w 0x20fa416c4471059 0x4bc22b483f87b6 0x84c428485d86da 0x13e242fc5210a32) (w 0xd743a9832d0716 0x218e2ba83fe90c3 0x592432c73b0915 0xd0c2134867825a)) (q (w 0x2026404823890d3 0x21ae1d880210f79 0x21b60258043075d 0x1e0e22a8783090d) (w 0x16de2be85b702cd 0x176230ec6490c39 0x5922c9c2ab0b26 0x21940b245d98eba))) (q (q (w 0x21961dc848a8c93 0x6fa437c435090d 0x19ac2be48718392 0x17de2fb83248cd7) (w 0xeca439c09102e5 0x144c2b548758122 0x21e62cc867290ef 0x177a43dc57d05ea)) (q (w 0x9c21145df8bda 0x8c1d545ed8842 0x177c157487d875e 0x17b41a4842090ff) (w 0x220e16d85729103 0x1972442c4410925 0x940df465d8e7e 0x124a39fc2b90576)))) (q (q (q (w 0x129a443c38f0716 0xb5415c48898982 0x12dc3a784bc9117 0x2236267856a8e9f) (w 0xbd2447c6170911 0x19a444748918272 0x137a333c57d0cce 0x4e422b4669839a)) (q (w 0x109c081844e911f 0x17d419248938842 0x225622088808beb 0x1842304c6090649) (w 0x21e42be46118c3e 0x225e21c888090f3 0x21d243cc87905e1 0xc1c191487586f2))) (q (q (w 0x15f442684549133 0x226e0e98322909b 0x146244ec3430841 0x1dc0b3489f899e) (w 0x228e19783a09143 0x1ee603b87b902cd 0x3ba452c2d90add 0x11ec3bb40ef8196)) (q (w 0x406080843c8eef 0x21621b3c33d06cd 0x23c41b443d88fe 0x1d8e2c1876290b3) (w 0x19223dfc46d0f7d 0x11dc3c1447b88f6 0x1e0e24087b88c93 0xa2c6c58d0005))))))) (q (q (q (q (q (q (w 0x1624001458f8b1e 0xe2c580028b13 0x32200dc59d0035 0x16ec0c740c98b4a) (w 0x16762de818e8b17 0xc920c7c5bf031d 0x17cc19245a58be2 0xd562fe8354864b)) (q (w 0x15f22ddc6730af9 0x19942d5457d8cde 0x16a632f85a88b57 0x32200dc65f0035) (w 0x191c2d040c98cbe 0x16b630f85ac8b43 0x16222dec6610c45 0x198c2ce45898cc6))) (q (q (w 0x169633185a48b3b 0xc92001c6590005 0x18542c643258c82 0x16fe30a85f48b1b) (w 0x1daa2c7c5eb0b1d 0x11fc42445eb839a 0xe461c887be8be3 0x14822f9c7b10c01)) (q (w 0x1424109819109c2 0x10f22fec8250beb 0x108a300c64b0b72 0x1ec4335461581a2) (w 0x188e1c7851e8c3f 0x190626284c70e8d 0x191e00380d31079 0x59a32cc41b0575)))) (q (q (q (w 0x19861d1865f8f6e 0xeac331c04706f9 0x84c28446658762 0x2232109c5190a42) (w 0x197c1cf466f8a96 0x19ce00381488cbf 0x197e03b83c10cbd 0x1dae13e81050575)) (q (w 0x22623dcc4cf10bd 0x44400547bf8582 0xae244cc1091093 0xd1c21348a78392) (w 0x1cc19a83a09153 0x22ae1f9836e80e7 0x1092456c2c10645 0x8400548af81e2))) (q (q (w 0x1d8613087609163 0x108a319c5bf0c65 0x140428d48b387de 0x22de16c8572916b) (w 0x109a323c0d90c8d 0x8c21348b9865e 0xcbc1f784209177 0x182630483f4917b)) (q (w 0xffa31fc5910c7d 0x22fe212842101a6 0x134425b48c1867e 0xcfc25b48c3867e) (w 0x147c1af851a918b 0x232612e8520918f 0x157c2b0828f0a8d 0x151e1de848a851f))))) (q (q (q (q (w 0x4922afc1111151 0xd6c25c40ef81de 0xd1c21248a9897a 0x233614982829197) (w 0x126a467c0d50575 0xca4460449b8b7a 0x234607888b29183 0xae2469c18108e9)) (q (w 0x1edc1cf48d584f6 0x236616c832291af 0x6f246dc1070015 0x237625c84b70052) (w 0xafc15e82910509 0x208641082be91bf 0x238619f84430849 0xcb2471c4090ea5))) (q (q (w 0x10ec19648e589b2 0x135425b48e78886 0x231626a88c491d3 0xcb2475c1111195) (w 0x20c2224c44d0892 0x133c446844d882a 0x103c1c4872891db 0xca426c88308e53)) (q (w 0x23c62a9856e91df 0xaf2479c2e90ae5 0xd7c41848f58966 0xef424448f78652) (w 0x23ee25f84aa91f3 0xb4c2b748fd8ad6 0x240614f855291ff 0x2212481c2e70ae5)))) (q (q (q (w 0x154a482c383070a 0x22aa483c4df0326 0x23d421348ab87e2 0x24261da852091eb) (w 0x59247fc54d11fd 0xc3c191490b81f2 0x243e13d873e921b 0xcb2488c49d1189)) (q (w 0xd0c25b491389fe 0x245e2a7856e922b 0x1d461a287510849 0x246626d84cf037d) (w 0x22fa48dc3c90911 0x21a248ec3290676 0x16942fc491f8212 0x131c0cf84a88b4b))) (q (q (w 0x248619784a6898f 0xeba491c0210379 0x424211492586f2 0x1d34420492787fa) (w 0xe1c28c474d84f6 0xf34267878b1083 0x20061e688009253 0xcb41e984d90425)) (q (w 0x207e1e9881e9257 0xec2496c3fd0845 0x198e1a1878b0cc6 0x17d2497c33b0cc9) (w 0xa4c13f45f5870e 0x210642082129263 0x84a2fac5f51049 0xc9c2ba866506b6)))))) (q (q (q (q (q (w 0x183c0b5493387a6 0x20ba49ac13908ae 0x16fc32a482f870a 0x24de20483fe8cab) (w 0x227249cc43b07fd 0x24ee1a1842501a6 0x24f606b80cf10d1 0x24fe25b83630e9d)) (q (w 0x6f2474c33d11d1 0x187428849418392 0x1e163c282f28c3b 0x1e4a4a1c17b10d5) (w 0x1664179479381f2 0x251e26784b6928b 0x154a4a4c23b0645 0x25362b6894b8822))) (q (q (w 0x11524a7c29f0ad9 0xbe415c49518266 0x94069800a92a7 0x1b9c21a869292ab) (w 0x17fc451842492af 0x109420487549147 0xcb24acc82b068a 0x2502235c46d08d6)) (q (w 0x20a2236c021045a 0x145c11b4941870e 0x2576122823492b7 0x202640481c10471) (w 0x1fde11b87f70471 0x12e24afc1fb0465 0x13c428f4961835e 0x259627f882892c7)))) (q (q (q (w 0xdf24b3c09b0761 0x1ebc1cf49698706 0xa3e32a828e8f5f 0x8ca32ac1cd0381) (w 0x133c25d496b835e 0x25be23f816692db 0x2741d74971825e 0x25d60cc822492e7)) (q (w 0x15aa4bbc6290951 0x241c41a444d889a 0x189c29449079062 0x15c62a1857092f3) (w 0x10924bac5d112e9 0x1f524aac42112aa 0x8d24bdc191048a 0xb9c0cb497d8a2e))) (q (q (w 0xeac40f877092ff 0x207e473856a8ee3 0x10924c0c38307c9 0xd144158983926e) (w 0x261e068800a930b 0x20e44b4c9690761 0x262610681969073 0x238e1d888e30849)) (q (w 0x108c4c5c3590691 0x239c2b7498d884e 0x26460db82bc931f 0x12dc25e81cd0379) (w 0x1cc63988708837b 0xd1441584090849 0x26562f082ee9327 0x12f24cbc3630975))))) (q (q (q (q (w 0xd0c0de49998686 0x72c14282ba9337 0x267646f81bf0326 0x1fc24cfc983084d) (w 0xeb20cec1a5033a 0x10ec3aa41a586d2 0x15d425084f8875b 0x16962d283369343)) (q (w 0x8824d1c7f50a59 0x9a415449a58ba2 0x26a629d889c934f 0xd0c40d88e310d1) (w 0x26ae129890c91c7 0x26b61b1835b0849 0x13a4d7c31d0add 0x262a4d8c20d0432))) (q (q (w 0x262e21384230046 0x26ce4ce802111bd 0x12f24cac995044d 0x2824dac0210046) (w 0x36421149b782f2 0x26ee0ba84709373 0x24ba4dec44f0845 0x13e24dfc3270ede)) (q (w 0x42c4c349c183aa 0x1c124e1c2bd0572 0xd6c1d849c58346 0x12e21e9c3d30426) (w 0x7243fd49c7899e 0x42c0df81930322 0x216a3fdc2bb0572 0xcf44cb485b876a)))) (q (q (q (w 0x244e3ee8912867b 0x6aa4cbc21b032d 0x1fc24e4c5890b86 0x54a029c05300aa) (w 0x19e202ac13101ba 0x19fa098c0790106 0x272e09886bf00ea 0x89a4e6c3c10a21)) (q (w 0xbdc19145cd8b9a 0x273e041867085ef 0x1b723cac1a30f29 0x160c2a349c5938a) (w 0x1afc09686aa8a8f 0xef41cf49d18dd6 0x27562c685c493a7 0x91c3cf41e183c2))) (q (q (w 0x275e10581fa8f3f 0x22c24ecc5f3073d 0x22c611a82330086 0xa0a451c8a30c2d) (w 0x8ca4edc3050aee 0x25400549dd85f6 0x914119823703d2 0x127624e84bc93bf)) (q (w 0x27860e781cb0465 0x278e1df83c90df9 0x2a4f2c4610d71 0x1f524f3c141027e) (w 0xf3c47349e98a02 0x1adc21a868e93d7 0x27be4d684e093db 0x7024f8c83f0a41)))))))) (q (q (q (q (q (q (q (w 0x8d411980950396 0xe761b6839c93e7 0x27d640e80291305 0xafa4fbc7e509d1) (w 0xb844bf49f9836a 0x24ec2b4891492ff 0x27f6238839493f7 0x27fe086802302e5)) (q (w 0xc9c19583ff1379 0x267e2bb899e937b 0x276a500c57903f1 0x1b7a501c30501a2) (w 0xc0c11c4a05892e 0xc9c1948474940f 0x282e4f2870e9413 0x283621185ed0225))) (q (q (w 0x283e4da81b9046d 0x15e42bb84a30971 0x7c01282369423 0x28561b186689427) (w 0x15ca50bc56d0ade 0x154c20883290cd2 0xc9c1f54a19942e 0xcac1f243e987d2)) (q (w 0x8dc02281fa87d7 0x73c0e5819113c2 0x73e170856e8397 0x124a4f0c4db1205) (w 0xed43a14a1b907e 0x287e1b68456943b 0x261a510c3e10659 0xae415e80930132)))) (q (q (q (w 0x10340a34a23846e 0x25e64bc84a6944b 0xffc45f80070691 0x74c1b184e2944f) (w 0x7742744a298ad2 0x28b626b84b89457 0x1d1a025c04b0295 0x2432017c02f005a)) (q (w 0x1604393474785b2 0xb6415c4a2f8e1e 0x125c3a5857c9463 0x28ce1af84e28e97) (w 0xa1251ac2170fa9 0x14e614b853901b2 0x25f61af897d09bd 0x28de194832b07cd))) (q (q (w 0x108a51cc36d0e3d 0xb6445282bb0a72 0x28f614b82b89477 0x2a51fc5390575) (w 0xd6c4404a418212 0x1141194a438842 0xae40688284948b 0xea41a44a47857a)) (q (w 0x291652282369493 0x964525c253032d 0xf5c1f189ca949b 0x15b42088912949f) (w 0x291a489c5730fce 0x73411b495392a6 0x279c3b44a5183a2 0xf4e19383d293cf))))) (q (q (q (q (w 0x1cae193837d0e55 0x15ca529c4db0fcd 0x1f6a52ac42106b6 0x23c3e547db820a) (w 0x295e0bd83ca8f97 0x223a52cc4151201 0x4444fc488f88fe 0x217623e885c93f3)) (q (w 0x1d92450c4811141 0x160c47c476588fe 0x29562218a5491f3 0x294a4f4c19113d1) (w 0x15fc32e4a538322 0x197e240865e8cbb 0x2922a3c4790a8d 0x2472051c0a3000a))) (q (q (w 0x11e44e940a58886 0x23e623c88f8923b 0x20e249ac47f1269 0x167c04248398136) (w 0x7c45d40038006 0x167e2b4851a810b 0x179a45dc9d70461 0x125c25449d380d2)) (q (w 0x19ce002867293af 0x195252dc7e30645 0x1a3252ec0290966 0x7ea52fc703077e) (w 0x8cc5228a61841a 0x2996168832294c7 0x286a533c82d1149 0xc9c2844a699412)))) (q (q (q (w 0x211e082884694d7 0x29b61428007037d 0x128a537c29312a6 0xd242124a718a7a) (w 0x29d63b783e494e7 0x1f5253bc53d1369 0xaf253cc1b7035a 0x13c45314a7b803e)) (q (w 0x29ac2704a7d8466 0x29fe0db8a1694d7 0xaf2540c27d057d 0x1244584a8394fe) (w 0x2a1e27a84a2950b 0x138e25c88a909c5 0x1f0625f832f0f81 0x1c9a544c0d9084d))) (q (q (w 0x124a545c7190982 0xca4195840b07ce 0x2a3e04683b0951b 0x126e2c5849b09d1) (w 0x15b2548c4a3096d 0x6d40054a93899e 0x42c00549c39386 0xf0437b4a95820a)) (q (w 0x24c0054a978d02 0x161e04c85869533 0x2a6e2b682970575 0x2a543d48105119d) (w 0x43c4c841059386 0x2a761b684ec919f 0x235a54fc9dd0f55 0x290a46bc16306da)))))) (q (q (q (q (q (w 0x10ec4524a43881a 0x27760e689dc9543 0x2a8e1ec83d70315 0x65a552c1cd0fcd) (w 0x2aa61878aa7861a 0x154a555c2530e8d 0xc12556c4110aee 0x280600480cf1402)) (q (w 0xaea407c259101d 0x72446a4aaf8206 0x19410d490f921e 0x6dc2714ab18a0a) (w 0x2ad613881969567 0x154a55bc2431219 0x6b45544ab9881a 0xb9c12383229577))) (q (q (w 0x2afe52e8954957b 0x14a560c0290761 0x5540a980dd01be 0x4ac094858e80a7) (w 0x2b0e07b858e82a7 0x2b1618982710609 0x2b1e12882571569 0x2b26188813b0609)) (q (w 0xaea565c1090575 0x2b3601281b1156a 0x2902567c41d0979 0x8453d49f993f2) (w 0x9ec138855294f7 0x2b4e0da823895a3 0x2b1256ac5030a3d 0xffc52a4ac5827a)))) (q (q (q (w 0x254c46c4ad7920e 0x2b6e13c8aca95b3 0x9e418280cf0575 0x2b7e120867895bb) (w 0xae2535ca6b0fcd 0x1341d74ae1836e 0x6cc55a4ae3808a 0x22da572c2bb057a)) (q (w 0x2ba626d8ae7929a 0x15ca575c24712d5 0x135c576c56d1296 0xb9c2b64aef85ce) (w 0x2bce13482aa95e3 0x15b457882e1032d 0x2bd63ae876495e3 0x68c36d4af780ee))) (q (q (w 0x1ebc2424af98df2 0x2372242c07906da 0x193411047af899e 0x1184242464d8a56) (w 0x1aa4376867d0dd6 0x1bda242c3cb0dde 0x203415446ef86da 0x9a424b81a31456)) (q (w 0xe042028632901b 0x14ac1a681c5099a 0x12a425684ed0a5e 0x125c0ee880d0442) (w 0x176c31d87490f1a 0x9a415485d70fea 0x70452246338346 0x68c2ca480d8016))))) (q (q (q (q (w 0x2bee2c086668b2b 0x1a542c084351095 0x1d0a1e5c3cb0dda 0x7ec11a4afd8b02) (w 0x1a9257fc0050042 0x1aa2352c1330272 0x3e434d4b01825e 0x1d7c3b24b038346)) (q (w 0x2c1e03a8b058446 0x16ea584c10f0575 0x68c38b49a5934a 0xefc24246e78dce) (w 0x121633e84830dd6 0x1482585c1dd160d 0x20c39e4b0d87b2 0x12043304b0f91f2))) (q (q (w 0x2c46096890a8cc3 0x1f3a481c4d71205 0x4b443c4b138106 0xd8405a8030962b) (w 0x11401f8996816b 0x1b840d18710808b 0x270a1b0c2250ece 0x115a3edc7cb0fb6)) (q (w 0x16bc2d347858f0a 0x219621888648b4f 0x138a00bc0170351 0x13a20d4c4b914a2) (w 0x1f041d049978c76 0x6be0d78a2c8f83 0x270e3bd820d0fcd 0x12a24a2c9450b75)))) (q (q (q (w 0x12fc3f246418c82 0x28b61eb88568fcb 0x5ae179878902d5 0x16120e7c54d039d) (w 0xa443d54b1781fe 0x183c42e4b198526 0x2c6e010865490bb 0x152258ec46112a1)) (q (w 0x13644f84405880a 0x2c7e3ae88a08a93 0x1332590c5b91141 0x133625484ad069a) (w 0x147c3ee838f0659 0x2c3612e8b0c9647 0xb26164819b0551 0x14ba58bc0fd162d))) (q (q (w 0x195c24c852b080a 0x10162c585910b7a 0x63c24c85450a55 0x8ec11244998c4a) (w 0x1fc03d858c8a8b 0x18962078b228b7b 0x88a32bc3d70a41 0x140c4724b238ebe)) (q (w 0x2882472c51f0a42 0xbba510c8e507ba 0x284c4c34b2583ba 0x6dc4c882b9148a) (w 0x285c14b8a18964f 0x257e522895e9653 0x13f2595c079073d 0xf8429044fd8c7e))))))) (q (q (q (q (q (q (w 0x18d426643e189a2 0xa4c14c82b88c7f 0x2cbe0418764965b 0x291a405c36d1015) (w 0x244c28d4b31835a 0x133c126873e9227 0x1cf42454b3385b2 0x5a43af8226966b)) (q (w 0x2cde04c82368ebf 0x1c8a59cc2370dad 0x83c3bd4b3b8792 0xef4343420f842e) (w 0x2ad24f1c9e30cfe 0x2b4259ecaab09b6 0x29642b74b3f882a 0x136c12d852094b3))) (q (q (w 0x1044568425b87b2 0x2d062678a930ae6 0x23e25a1c08302d1 0xf9230ec3bd0c3a) (w 0x4bc3594b458712 0x2bee1df8afa968f 0x2176230885d12e1 0x119e23484670bed)) (q (w 0x1762234c9750579 0x3c423449758272 0x291a234c6710b76 0x133c2b94b498366) (w 0x2d362cb89709697 0x199c3d8837f08ad 0x1cfa1bfc45f0cd6 0x1c0a14b4f956a)))) (q (q (q (w 0x1c0a54143800a 0x4e436c414b800a 0x2d4e0e68a4696a3 0x15ba396c72d055d) (w 0x9a443c4b5595a2 0x115c455845496af 0x146c10b87e696b3 0x2d762a68a9296b7)) (q (w 0x223a5afc54d0ad9 0x7744484b618be6 0x17862f082269123 0x11625b1c2170a35) (w 0x65a5b2c13706e2 0x68c4eb4b678412 0x2dae2cc82f496d3 0x2db61b6812f0cbd))) (q (q (w 0x2dbe33e81dd0d09 0x1c8a56fcadf0d8d 0x1d9c37d4b718b06 0x1d943664b738dd6) (w 0x3bc5574b758dea 0x65412f40ef8206 0x20c35e4b778326 0x7744ca4b798dd6)) (q (w 0x1bf4120867e932b 0x2dee09688a08cff 0x1aa25bec29f0f35 0x2dfe3b286a992e2) (w 0x2e062e7859716e9 0x1a5c34a8b2f0d21 0x1a5c21a87008d23 0x2e0e597867c8d2f))))) (q (q (q (q (w 0x144411284cb1391 0x2cbc37844cb8482 0x2e1621a86f29393 0x1a4634b8691165e) (w 0xefc34584350ce9 0x2e1e24384890d2e 0x1c9a5c4c32f0975 0x2e363518b8b886a)) (q (w 0x1aa25c7c741170d 0x212a354c6bd16f2 0x2de624186bd9416 0x122a5c2cb850d29) (w 0x2cbc3814b9194be 0x2e425c9c6210b72 0x2a8c28f4b95971a 0x74446a8ae6972f))) (q (q (w 0x235616a81930392 0x1ae4381808312e1 0x1a5c1de87209733 0x2e6e24184870912) (w 0x2cb45234b9d8e82 0x59c3078a1e973f 0x272c4f18b349743 0x273c4e885d8966b)) (q (w 0xa3e203828e9747 0x2632203c4110845 0x2e9615e84270052 0xc6c19182570315) (w 0x137a5d3c1910326 0x22945d4c56d0886 0x8440ae4bab85b2 0x62c5d6c3190646)))) (q (q (q (w 0x2e0c12089c8975f 0x2e0e30b8b949393 0x5fc4e581670b5e 0x1aa25d8c15d024e) (w 0x2ece2dc8b939726 0x2ed65058b9b0c42 0x2e425dbc3690be1 0x5725c8c5af0c2e)) (q (w 0x21bc3934bb988de 0x120c50585af0c2e 0x1aa409c86489777 0x120c5058bbb0d22) (w 0xe8433f4649822a 0x272c39e8b948d23 0x3c45dfc17f177b 0x1a441124bc18576))) (q (q (w 0x2dd2348c9cb13c6 0x272c5ca86210b72 0x19644524bc3822a 0x15025e2c5330a7e) (w 0x25225e3c56d0962 0x272c0c587cf0632 0x10842b184b69793 0x107425988b69797)) (q (w 0x28c45e385311796 0x2b3a5e3cbc50576 0x12cc2134acf856e 0x15b456788f49797) (w 0x2f1c29e8535114a 0x20c5bf48f5978a 0x4545e08bbb0e06 0x20c5dd8168959f)))))) (q (q (q (q (q (w 0x2f065de870302fe 0xc8a5e3c11501e2 0x2ec25b1c25316c6 0x2e6a5d8c31900ba) (w 0x2f365058bbb1726 0x103c0cb8b631762 0xcfc259844f0826 0xaf421384230016)) (q (w 0x9f429f855f178e 0x120c47a8acf04ea 0x107c25e4acf822a 0x12cc3b64bc7856a) (w 0x94c227832d084a 0x5fc3484bcf9186 0x1d3c2e885ff065e 0x2e6c19386210c2e))) (q (q (w 0x2f3c5d8845b08de 0xafc0cc81bb0016 0x19240cb80ed178e 0xfbc1fe83f70a76) (w 0xb6416881150906 0x4545e04691959e 0x2f1e20885409783 0x108c19f84b5089e)) (q (w 0x120c34882bf084e 0xb645e080f1022a 0x2e4c243433f959e 0x65c5d88a0b1776) (w 0x2c2148413081e 0x22a42af8423089e 0x9f429e853f0562 0xb645e080f1067e)))) (q (q (q (w 0x4542418acf05a2 0xc64510818a867f 0x2eac129843b0646 0x9d429a8197114a) (w 0x120c10e82d90e7e 0x2e922afc33f022a 0x1cfc29f8bc101e2 0x1a462af833f043a)) (q (w 0xfbc324817f1785 0x87415f883d103a 0x157c5e080f1067e 0x18840ae8bb28c93) (w 0x1f542458219042e 0x8662fe8253076a 0x8645e1817f1799 0xcac209840f032e))) (q (q (w 0xd04214814b089e 0x14fc2138423131a 0xb445e080f10c92 0x15d419f855f0d22) (w 0x2e9a0a5c1150906 0xaf407888f5177e 0x86616a84830366 0x2e940e685390ad9)) (q (w 0x294a19fc2bb057a 0x10a459a834184b2 0x2f1452a83490842 0xcfc07881110aea) (w 0xb542418ba702fe 0x5fc5d3433f8432 0x8944e4867e8abf 0x2e5431085d10b72))))) (q (q (q (q (w 0x14fc5d246499396 0x157c5de80f10576 0x52c16a8219067e 0x1a320a5c1150906) (w 0xcfe24582199676 0x1d433e88910d09 0x16e42cc81690d23 0x1bd2454c33f0c42)) (q (w 0x85c5cb49c98272 0x2eac12988d90632 0x1cfc13a81970a6a 0x22a247ac21d11ea) (w 0x27b2567c115171a 0x2eec4258b8510ce 0x2e4e0bf8b3b9416 0x14c440080e70541))) (q (q (w 0xc5c1918517122a 0xc8c18c81969763 0x19f25d8cbb11496 0x1a403a83b3176e) (w 0x120c5058bbb02d2 0x245439c89a89767 0x2ecc5d88a330fc2 0x1cfc15c834310d6)) (q (w 0x52c08a8483043a 0x24cc2708b629353 0x14f40cb8999159e 0x26a41308275056e) (w 0x4540a588f50aea 0xe1c28f49a981e2 0x974567c6630f16 0xc5c0cb4bb187b2)))) (q (q (q (w 0x23d45c989a8976f 0x3c40a581150906 0x26a603a868c91eb 0xd0c25d8a330f79) (w 0x2e4e29f88689467 0x2e4c0df853f1055 0x10925ddc2bb057a 0x23d45dd4bbd927e)) (q (w 0x57247ac14b043a 0x17423d8bbb824e 0x104c20783b50632 0x2ec422787bd1766) (w 0x22742148a29067a 0x12ec29d800b032e 0x120c10e83431332 0xad416c82d1022a))) (q (q (w 0x3c4084811111ea 0x200219ec14b0aea 0x104444944bb87ee 0x1ef425d85410842) (w 0x2e3423d48938906 0x94c3ea89b1024e 0xea41d281970016 0x15541958213076a)) (q (w 0x2c34449841f0a82 0xb4408a893309c2 0x127c084811101e2 0x224e16c82b30aea) (w 0x12e02583831771 0x10c0ae838908dd 0x2c02e804b0766 0x1f840cb80ed0632))))))))) (q (q (q (q (q (q (q (q (w 0x120c10e87bd1766 0x120c59d404b822a 0x1740ae4a29822a 0x65c005886d0632) (w 0x155420b84150fc2 0x120c025841f0a82 0x224c514817f01e2 0x444084833d093e)) (q (w 0xb4410e80f10566 0x52c2ba88f505b2 0x12ec43582be8097 0x21a45c983431762) (w 0x12ec435433d8aea 0xafc41e882b068a 0x166434881668977 0x26c431081270b72))) (q (q (w 0xea41d287d50916 0x65c1098253076a 0x10a4005844f0656 0x14fc21384231056) (w 0x2c3425d826104fa 0x874499833d13de 0x52c2ba81150906 0x23d416882d90096)) (q (w 0x26fc29d874e867b 0x12ee2ba88690686 0x1d042aacb8b067d 0x208c395844e8d23) (w 0x20f400289930116 0x5fc35e408b857e 0x14fc21184290d7b 0x12ec348808b0906)))) (q (q (q (w 0x8742ba804b067a 0xb640a581150906 0x1a439e404b91ea 0x107452987df067e) (w 0x222c0e485c10852 0x15d416a81910906 0x14d4452408b81e2 0x9841a088a90852)) (q (w 0x22e07885750116 0x16e419ec9a902d1 0x1084214848b0c42 0xe962fa83b5074a) (w 0x1e1c38f8b250de9 0x13c03481690b62 0x222c130853f074a 0x56c0ab81cd09a6))) (q (q (w 0x24cc19187e7060e 0xb542af8ba704b2 0x6442ba81f70906 0x4e433e4157843a) (w 0x56e0b4816500ea 0x55c2aa86210b72 0x444084808b0016 0xb542af814b01e2)) (q (w 0x22e24181150096 0x15d41a08535142d 0x52c3f386908297 0xaf40d981cd0392) (w 0x15d42af808b0576 0xb540c881150906 0x1c0a025c5770096 0xa7c46c823b1626))))) (q (q (q (q (w 0xb642678a9315ce 0x52e18b8a648117 0x55e0ca825f0316 0x2e8c0bf8bc9032e) (w 0x454241821d0116 0x22e0cc82d90096 0x133c49488e7116d 0x3b41c48bac874b)) (q (w 0xfb43f0818b032e 0x206c044804302ae 0xe9400583790f16 0x120c565808b014a) (w 0x1cfc518804b022a 0x22da045c2d9043a 0xe962678947083a 0x28c4012808b0af5))) (q (q (w 0x27f2045c0f10096 0x55c02d80bb02fe 0x2c47384f309de 0x229416c84bd1526) (w 0x272c5c8816880b7 0x2eac12e85170f7a 0x874088841d00b6 0xb642b680f10906)) (q (w 0x2dba02dc8a50852 0x2dcc111848b077e 0x16d42d7878d0c2e 0x145c3de89cb02d2) (w 0x107425e8bab04ba 0x10a402d84a30222 0x2364452856d0476 0xadc1428293052e)))) (q (q (q (w 0x87416c808b01a2 0x16e078804b022a 0x214c27087d1032d 0xed422d87bd0676) (w 0x464245848701b6 0x16cc2d785a90c2e 0x1d740ad408b81e2 0x12ee24186bc8677)) (q (w 0xcec25d89751709 0x16e02d80f1022a 0xc8c5cb8319176d 0x24543de85170a26) (w 0x128c08a821d0686 0x266219dc0250096 0x133c57345558946 0x16be16c829314de))) (q (q (w 0xa443589391749 0x2294549899d0a2e 0x65c14b82731536 0x16bc46c825304ba) (w 0xb6415d82bd043a 0xa142598a888b5f 0x218c21345c195ce 0x2a6c45284b30876)) (q (w 0xaec15e829704e6 0x16bc59485c105b2 0x16be16c82bb057a 0x170616c8a9b15cd) (w 0x260a2d7c5af0af5 0xaec13988690686 0xa1406c88688beb 0x20022fac2bb0bea)))))) (q (q (q (q (q (w 0x6fc014886b1326 0x16bc10e8bc30bea 0x17d602d82bd0096 0x2d8c06c85eb084d) (w 0xc8c1498197050a 0x12c2d785f504ba 0x17d602d82bb057a 0x2dfc354816105e9)) (q (w 0x18840ea85b90b32 0xdec245817f09f2 0xed41f284af1782 0x1f5428f851b10d2) (w 0xcac0cb82530a02 0x108c1ac8429089e 0x2406c8261084e 0xb4424188df057e))) (q (q (w 0x12c02d85af0bea 0xe341f24691822a 0x754463851f0436 0x89c12985010632) (w 0x17442dc8b7f032e 0x120c5ca89cb0c42 0x109420488008d53 0x1cae434834310d6)) (q (w 0x1c40e899307fd 0x874354872b037e 0xc7410d46a98332 0x65c02c81ed0a02) (w 0xfe4213405984ba 0x146c1ee85eb065a 0x2c0cb85010a3e 0xb440dd83e100b2)))) (q (q (q (w 0x14040cb405984ba 0x97402c87d507c3 0x16c2d786910d52 0x17d416881150096) (w 0x2ed202cc04b0af6 0x1d9437845f582fe 0x122c34683c900ea 0x5fc348c75d0e82)) (q (w 0x364211842916f2 0x12c02d88df057e 0x17d432446a980b2 0x16bc02c81990906) (w 0x17d608a804b00b6 0x102427987390f15 0x21a41a18425127e 0x16c2d784830bea))) (q (q (w 0x1aa402c81150096 0x19261de87028beb 0x20c381448b8916 0x122e24587228e7b) (w 0x2074212840910c5 0x17d40df80070052 0x17d602d821d0d52 0x16bc3a08b8b0915)) (q (w 0x1aa602c804b00b6 0x1aa43aec3431779 0x16bc02c85f50946 0x1a32354c04b00b6) (w 0x1c8c3a187d18792 0x1cd45458560903b 0x77438f47358cda 0x8ec4d2882b8dea))))) (q (q (q (q (w 0x1c14282930646 0xaec15e8199037e 0x1cd43914853843a 0x2e34449c7271117) (w 0x17d435488530582 0x45402d85af00b2 0x23043a740598096 0x267202dc343127e)) (q (w 0x16be46f89b31582 0x14822fac1931691 0x64c52381cd143a 0x16416a82590096) (w 0x120c2af86908d53 0x16416a86a9022a 0x267432384228d23 0x1a2c03a867101e2))) (q (q (w 0x291c0d881cd116e 0xb542fa8193043a 0x10d416a855f0852 0x45424180590d22) (w 0xe9415d40598096 0x2e520d8c2d91682 0x6c435e855f8e82 0x16402585790946)) (q (w 0xcea323c483022a 0x12c2bc8555056a 0x1cac4cc433b80b2 0x8743238bb10676) (w 0x16402585790946 0xb645558b4e8aab 0x1cfc4d58ab48c8f 0x3c44e787028d23)))) (q (q (q (w 0x1c9c4848afc8d53 0xb440cb89ef04a6 0x155432386a90d22 0xcf2354c21d00b2) (w 0x3c425d81110116 0x22e0258551043a 0x22c4f782530a41 0xed416082d1032e)) (q (w 0x191c35487430d22 0x22e02c821d0aaa 0xcf655a8ac70e8d 0x594041812f0d55) (w 0x121c31085b902d2 0x3c459a817f1416 0x9e44cf44bb8906 0x170415d82bd0966))) (q (q (w 0xe345dd455585b2 0xc4423d80ed0712 0x62c1da87e107da 0x55e241815710d6) (w 0xcb444e840d0add 0x1a41d883cf11ce 0x121c31085b902d2 0x4240ab817f1416)) (q (w 0x12ec47483431332 0x15e4251855501e2 0x55e241821d05b2 0xf3e55a8ac71219) (w 0xfb604587410915 0x122e2bc84a300b5 0x12ee2bc84a30eb9 0x4540ab848b07d9))))))) (q (q (q (q (q (q (w 0x55e04580590096 0x137c194836311e1 0xb6439f827115ce 0xf3e1e7873e87db) (w 0xfb41e782c11125 0x8743ad877f067e 0x164025808b02ae 0xb540c98ae88117)) (q (w 0x235450c8ad882af 0x282a19fc2d50326 0x1a3412b83230622 0x120c078867100ea) (w 0xc8a1e7c84b05aa 0xaec0e4848b85f2 0x22c16a83cf057a 0x5fc2af408b80b2))) (q (q (w 0x1a5c041885d13da 0x10d42bc871d022a 0x2ec419d8424879f 0x128c0d883cf0686) (w 0x22c21480590af2 0x191c5c641b18096 0x16408a821d0362 0x12cc45f41b18116)) (q (w 0x2ad40cb8a310a9e 0xcee16c856f116e 0x105c0c5813d02b9 0x154c1288211082a) (w 0xcec0ca830f0e8e 0x120c47581090016 0x84616c84290ade 0x2cfc5688417175d)))) (q (q (q (w 0xaec572833d0602 0x120c16c856f0422 0x12c08a8b8d0852 0x22fa108c08b00b2) (w 0xcee1a1889d081a 0x2e3219ec3430849 0x8740d8821107da 0x22c02c804b022a)) (q (w 0x4540ab8b8c8363 0x8460d8808b0096 0xf3e21489031719 0x8441e7833f1719) (w 0x12c02c808b0362 0x166c3f5404b822a 0x109c1ac844e80b3 0x130402c408b8846))) (q (q (w 0x1cfc0e483228363 0xd0c3aa42118572 0x14e455083fe867f 0x1a4338435981b2) (w 0x12e02586cc879f 0x64412c84d30fcd 0xf0c1e3828e89a7 0x2bf4425865d0cb6)) (q (w 0x191a147c4c10b36 0x12c35143c382ae 0x22dc20e85c08097 0x16da2aac947099e) (w 0x1ae4346812d00ea 0x133c45b45b78dea 0x2ddc14f88d88cbb 0x74418d88d88d23))))) (q (q (q (q (w 0x286452346978322 0x1af626088068d53 0x291a395c029037d 0x12a3a0c73f14da) (w 0x12c0c185b702fa 0x103444e45b78d9a 0x1d7603a84688e9f 0x66419189cb0a89)) (q (w 0xaf417c81830686 0x10a40818aaf084a 0x282c2dd884b0ba2 0x12c16b817d0906) (w 0x74425c45458b6e 0x21c419147e18366 0x109415e82f90052 0x212c2148103155e))) (q (q (w 0x5f4241821d1416 0x15142db804b05ae 0x15163ba82228097 0x1d0c34683c90eb1) (w 0x9d40cb45b79096 0x1fae08782bb0eeb 0xaf45b1853f1795 0x134c08787eb0576)) (q (w 0x1da23f5c5750096 0x201e0028a7b0292 0x1dac08782bd037e 0x12c3f58175043a) (w 0x1ff60c887fc8ed7 0x5d43fd82750ed6 0x1dae025821d0fd6 0x1fae267810f0b81)))) (q (q (q (w 0x109420480d910c5 0x2e3c429c34310d2 0x5d4505810f0576 0x120c025876b0fd6) (w 0x155625185548fd7 0x1fae3b587eb0af5 0x1d040df8847100d 0x5d43ff810f057a)) (q (w 0x1fac3b5804b043a 0x1fae0ba804a8ed7 0x20ac39182411349 0x43c15e81990d1a) (w 0x201e2ba804b0ed6 0xaf42e083591795 0x201c025810f0576 0xaec429855e86b3))) (q (q (w 0xd661ac804b021e 0x1fec5bb82930645 0x1af433a47fb8d52 0x1ccc3908645086a) (w 0x16dc21ac57d0e4e 0x120c10e83590ff6 0x1fac403876b0096 0x2b9c348856c86b3)) (q (w 0x201c1ac857a8b6f 0xd640bc804a86b3 0x12a1acc04b02ee 0x12d45e346bd821e) (w 0x249c15f84270116 0x120c005827d07fa 0x1af41ac82d905ae 0xafc13e800a896b)))))) (q (q (q (q (q (w 0xb5410e84b5037e 0x1c0a25ac6bd06b2 0x185c31b871f1016 0x12c41958bce8c6f) (w 0x147c463851b07ca 0x238a3b5c63709f6 0xcac04547fb8122 0x147c463853f07ca)) (q (w 0x18dc3b584fb057e 0x15d419082d905ae 0x15d424384850117 0x65c3f584831416) (w 0xd643fd82d105aa 0x121602586bd096a 0x12145ca808b1709 0x12c24181970ff6))) (q (q (w 0xb5c16a82d905a2 0x22e25a86bd06b2 0x148c3b987390849 0x2e5431b83f709f6) (w 0x121624189ef131a 0x1c7c31081dd16d5 0x1da41da81270912 0xb5c24280910a42)) (q (w 0x27bc02585750642 0x87441e826105aa 0x12d40458a0b0d7a 0x1fac241835905b2) (w 0x22c1e586f28117 0x1fac16c84831416 0x2072045c35905ae 0xb5c16c808b171a)))) (q (q (q (w 0x14fc15f408b86b2 0x27fc0b984270042 0x14003810b0292 0x5e43f5804b0116) (w 0x1864393408b8096 0x2e342418a0b0912 0x147c28d83b5097e 0xb042bd81970a02)) (q (w 0xb5416c82d705a2 0x22c0ba83590642 0x18345c1410b8096 0x10941f789510686) (w 0x10a44f68b850846 0x42c0878a0b103a 0xb6402581750906 0x15ea085c35905ae))) (q (q (w 0xb443ea83e10116 0xb64085832105aa 0x10d440e408b86b2 0xb5c241810b0116) (w 0x12c0bc835905b2 0xf0c2bc85548117 0x10941a1855e8217 0x282c087884b0852)) (q (w 0x15dc0bb810b02ea 0x874241808b0096 0x7600e80b48293 0x2c7205ac47d0739) (w 0x11fc5b2439d88ee 0xf861698a9a8797 0x2bba21ac0d11401 0x120458944778326))))) (q (q (q (q (w 0x12d623c8864890b 0x2a32291c4db1665 0xca42a445558812 0x11e623c8b0e8a93) (w 0x2b9a2afc481139d 0x644406460d85b2 0x12062408b1e8c33 0x287a25ac5810969)) (q (w 0xd7447b462188fa 0x18762c1861c86bb 0x2d6231bc2551441 0x11f457b46bd88fa) (w 0x12c0bc814888fb 0x1ce61df839e8293 0x6fa1f5c32907d5 0x5cc1918a7b04b2))) (q (q (w 0xaf415d830105f2 0x27bc48486668ed7 0x1dac50582d50642 0x42c0a48175021e) (w 0x120c025808b0aee 0x244005410b843a 0xcbc1d087028293 0x1bf428884bf096e)) (q (w 0x8ec0e483a1037e 0xbe44cf8323065e 0x185c30d85ff0c8a 0x2444f180690946) (w 0xaec13c8a7b0016 0x5e43b4810f057a 0x29ec0058091172a 0x9e40bb81790ed2)))) (q (q (q (w 0x279a25bc10f0576 0x186e087816f13ea 0x9e430d8579096d 0x12de08782bd0576) (w 0x16dc50c84b3133d 0xaf41388279096e 0x12de0bc810f0576 0x14144ff80450015)) (q (w 0x43c24189bd133e 0x12ec41e45058ed2 0x1c00482790142 0x43c3b48505043a) (w 0x28616c82d105aa 0xafc17e8ab1032d 0x50409f861b137a 0x5d408784830142))) (q (q (w 0xb4416a817702f2 0x15e418e82d90642 0x22c025821d096e 0x8c4c1404b8216) (w 0x15dc0254085810a 0x118433b404b8116 0x28610481f88117 0x27bc0c982d516a5)) (q (w 0xbf609986b88217 0x25c225bc2791591 0x1b3434686b900ea 0x64c0e8860c8977) (w 0x16de13c800a8a0b 0x23c0b78095060a 0xc1230dc1e7046a 0x8cc11a82b102de)))))))) (q (q (q (q (q (q (q (w 0xb443ea8197041a 0x5be40787ab049a 0xb5c322c7ab0dad 0x1dce53587d48ed7) (w 0x2a8c41d85eb0a41 0xc14021809f06fa 0x29e40da82b10a06 0x79c11982350af2)) (q (w 0x203c3d58a65032e 0x6240bd81870302 0xa3c38747eb849a 0x1ffc51a8772851f) (w 0x257a3fdc24d0f56 0x201e3f38773039a 0x202e54a8a8113bd 0x8dc5098a77057d))) (q (q (w 0x201a406c24d036e 0x9343d587fb0632 0x1fee2ba85770dae 0x624346875d0d99) (w 0x1d76025870f02f6 0x1a3240ec6d10e11 0x624391883b8482 0x1d763ae804b0e1e)) (q (w 0x222425480190b49 0x10bc28889cd078a 0x2a2c3468497086e 0x1c9438f87190d46) (w 0x19b4314859b0c86 0x62444587231076 0x1c9c160804b0e1e 0xf162bc86d70eba)))) (q (q (q (w 0x10be38982410d05 0x65a1e2c5770789 0xaf41388437835a 0x65a2d2cab70576) (w 0xb54190831d0c36 0xf1408785a505a2 0x20ee09788d68c37 0x1f363e680990015)) (q (w 0x2c0f783cf0461 0x9c43cf80f10222 0x66415c82bd04f2 0x2a2c36684970952) (w 0x1c94391871f0e32 0x186c1e2866d0c52 0x5a419788ae879f 0x1b340348497094e))) (q (q (w 0x1c8c38f87191516 0x79c12182350e4a 0xf144458429032e 0x18a42dd85b90c36) (w 0xb5416882c10cda 0x15e42bb8727079e 0xb5c3ae86d6878b 0x2adc21b43cf878a)) (q (w 0x40c15e8271079e 0xf161e282d7155e 0xf3e52381c90e81 0x12aa21bc3c50af5) (w 0x66415b80d91172 0xa161498a47050a 0x3c436688670d71 0x66415e817b0302))))) (q (q (q (q (w 0x8862dc85d10442 0x90430dc1890d19 0x1bd4415870f0442 0x1b32110c5bb0096) (w 0xaec078810f087a 0x1d7637a879f04ea 0x5dc1308b150d99 0x2e34147483d955e)) (q (w 0x2054178428f8e1e 0x1b34433812d01e2 0x16e441e828f02f6 0xa3a40ac5bb0b32) (w 0x205435c817d0302 0x1bd43ae8323060e 0x1b5c2dd85b90a4a 0x1c6421b83c50442))) (q (q (w 0x1d76190828f8e46 0x3c44ac87970015 0x1dc21e86d70e06 0x1b3434684bb00d2) (w 0x5ec0c4818116ea 0x2e34493870f0dea 0x16ec0d885b90852 0xb0421b83c5032e)) (q (w 0xa3c16a82d705a2 0x1c9c39187190eba 0xa3e2af86c08363 0xc6a1e7cb77079d) (w 0xa1439f81930322 0x1c3a142c3cf0646 0x1b5c142804b0312 0xa1638c866d0c52)))) (q (q (q (w 0xf3e3878a0b1235 0x21e417a830903c5 0x163415d85c504c2 0x1ac03780f101e6) (w 0x1b345ba86a310ce 0x16e41e7817b030e 0x1ae409985bb0b32 0x282c437406f8dea)) (q (w 0x60c0c486a30e1e 0xa1410e806f0d1a 0x1c8c2cd861709ca 0xf143918a8b0aea) (w 0x7ac11a406f8362 0x1a403a82858dae 0x1b34346812d02ce 0x1c3c190817b0312))) (q (q (w 0x1cd42dd8b8d0b72 0x1c8c37a86b9032e 0xb4416081b1078a 0x1be03782d505ae) (w 0xc8a0b3c1931661 0x14421e7c3190486 0xc8c11d84378fa2 0x59c1e78197062e)) (q (w 0x1c3c26083590dae 0x166c321818102fe 0x1c3a1acc7190e46 0xb5c2b08b8d0302) (w 0x166c32d83590582 0x1bc1e287231516 0x1be39381b10aea 0x4c4346824108d1)))))) (q (q (q (q (q (w 0x1c3c0bd81890d9a 0x16c38186d70096 0x6c603785790946 0x3cc07b812b0995) (w 0x12041e085d10c86 0x1a342dd859b0ce2 0x5ec0c481310d9a 0x1c3c35c87030d46)) (q (w 0x6c416b86d70096 0x128c02d84a50546 0x228207bc06f0af2 0x16ec2dc812b968e) (w 0x5ec0c486c70d0e 0x1bf4369804b0e12 0x15e4251805b01ee 0x1f8459340f780de))) (q (q (w 0x128c07b8ab305aa 0x89207bc06f0af2 0x16ec33885d115be 0x28cc212819901e2) (w 0xeac0348a7b0922 0xd0c02d84f31036 0x1bd457a86cc8263 0x62409881b19396)) (q (w 0x17d4110870f02f6 0x3dc36b804b00de 0x1a3409684808263 0x1bd435c87030d9a) (w 0x192110c4a300b6 0x206c1d58045071a 0x13cc27781970436 0x6c41a1805b09ea)))) (q (q (q (w 0x1c3c0bd81890442 0xb4416a8321063a 0x1bc36b804b0262 0xb542fa404581ee) (w 0x6c633886cc8263 0x6c2110c78905e1 0x233c4c881b181e2 0x1f0c11980690642)) (q (w 0x6dc55984a309ea 0x1bc07b8131008a 0x1d42a240458e46 0x4b40c4868d0482) (w 0x20ac387817b0d9a 0x12c39186f50d72 0x1142bb85750dae 0x14f412384e281ef))) (q (q (w 0x4c60db82b9164e 0x291429e8899057d 0x4c416a83211566 0x1bc02280f7036e) (w 0x1b5c025870e808b 0x1141acc18101ef 0xb541238b26878b 0x19e457d86be88d3)) (q (w 0x17fc3e044818d82 0x278c38186170c3a 0x11f437b44cb972a 0x11f626586ed0d02) (w 0x1c844f1813908f5 0x120423e86f10e12 0x10c01f815d08b6 0x3c444c82950126))))) (q (q (q (q (w 0x5f44c882b9148e 0xc7c125818102ea 0x8cc034823b0642 0x128c27a85790f86) (w 0x6dc2348ab3008a 0x2262022c3c500de 0x4c415f8321148a 0x11a455980450a7a)) (q (w 0x1c9c03783c5036e 0x1be21488b2808b 0x1dcc281892f09c1 0x4c65518b970a42) (w 0x1b5c3ad85970975 0xafe1ac80f702f6 0x3de15f818901ed 0x1a452787b51395))) (q (q (w 0x64c16a87fc857f 0x170c00081aa86b3 0xa2c0e1859d0ba6 0x22441798227040e) (w 0x1e1c3c681dd0ece 0x609c85b10b6a 0x1f6c16a8aa902dd 0x4bc35c416f849a)) (q (w 0x1dac17c82ba8357 0x1f62081c10305ae 0x15e41268131011a 0x1884381413182de) (w 0x1c7c3ad86110387 0x6ac081818b0262 0x15e410e8a0b0d9a 0x40e02280f702de)))) (q (q (q (w 0x2aa417c81ad0571 0x4f41824131863a 0x6d415887cd013e 0x5fc1198235096e) (w 0x29943ea81031312 0x4c440787ab0fd6 0x11407b816f049a 0x1242788a608207)) (q (w 0xf943d4809b046a 0x42c290876d0ede 0x934087817b02f2 0x1a40d882ba8217) (w 0x65c11a8b1905a2 0x42c2bd89e909e2 0x3dc12683590faa 0x59a085c103008a))) (q (q (w 0x52c0cb413185aa 0x1f54085857b0a02 0x3dc12681030262 0x101c2a04103808a) (w 0x14843b7832d07ee 0x298c15a82b113de 0x201c16a897b0a06 0x15d42bb87fb093e)) (q (w 0x3dc126821d0206 0xff448f4103808a 0x2034405800b013e 0x7ac28f80b90af6) (w 0xb440cb898903ce 0x8dc5228469164e 0x93408181b70466 0x1cfa022c04501ee))))))) (q (q (q (q (q (q (w 0x9c43cf40f7914e 0x40e0db82b9164e 0x2a085c4c1086d 0x105c0ae414b8282) (w 0xca42048a7282cf 0x20920b7c98d07fe 0x19941d58327070e 0x9240d682328363)) (q (w 0xad625184bc8563 0xb5e52b847f0d99 0x2121e2c0071309 0x1e5c0cb4085800e) (w 0xd741f344078f3e 0x28c459e87d687cf 0xb740774417914a 0xb76048892481df))) (q (q (w 0x44a21bc93b0015 0x125c4bc447b830e 0x11fe1b9882888fb 0x11fc3c589651049) (w 0x108221fc813087e 0xde421b447f881a 0x198a21bc7510f16 0x7d2240c78b070a)) (q (w 0xe3c2bc84f915c6 0x154c1968195070a 0x41c4964385882a 0x46c06f802e871f) (w 0x24044d7402f8232 0x12de0e48a5281bf 0x132e3d784cf0972 0x110433783f71129)))) (q (q (q (w 0x158613287f08abf 0x174e20584150a81 0xeca2fac1ef1011 0x25c0b9465b86fa) (w 0xb5c2cd4663821a 0x15fe2bf87228b37 0x18820e1c1c30e3d 0x221c412461f8c3e)) (q (w 0x102c29d8475097a 0x1512310ca090842 0x272c36681391056 0xb5c2ba85770dae) (w 0x147c37a823b04ba 0x12bc2e98475110e 0x282401389870692 0x123c42f8abf0c42))) (q (q (w 0x12be2ba857702f6 0x221c41288cb0015 0x108c1fe840b08ea 0x298c28f45d39412) (w 0x12bc3fb809f016e 0x5ec31085d3004e 0x15d442f8abf0aee 0xc842b744af891e)) (q (w 0x220444385330a3e 0x12bc2af87b908ea 0x12be2478a090aea 0xbf4346836d0cbd) (w 0x1b3438f87030e46 0x12bc0bd85750312 0x7da257c5770dea 0xe4428f8209049a))))) (q (q (q (q (w 0x28342058475110e 0x15d4004848f030e 0x297452241f78aee 0x44c0518425049a) (w 0x2400281870312 0x123c2ba885f03ee 0x28320fbc4af02f6 0x614351439187de)) (q (w 0x2db42f8868d01f2 0x1c0c35c872306da 0x116c36686e90e3e 0x15dc0fb86f50aea) (w 0x14fc410418582f6 0x249c42484230016 0x14fc3cc834883ef 0x2e6421184250dae))) (q (q (w 0x184c2f885b901e2 0x1c0c17e81c306da 0x7dc00286cd0e3e 0x28240bd857508b6) (w 0x6042bb86f5030a 0x7de16b8974830b 0x12be16b813908a9 0x26ea2e9c0770d19)) (q (w 0xb5c3ad45f1830a 0x1dc5b087388c43 0x1c7c381868d06da 0x15d422d870f0d9a) (w 0x5fc16b85f1030a 0x15dc37a818508e2 0x26ec2f8c48d030b 0x1a0459086128cbf)))) (q (q (q (w 0x1b040bf888f0272 0x11c437b87070dde 0x197c2ba845b0be2 0x197e24189ba8be3) (w 0x19e616b8b711095 0xd8232fc65f0be1 0x56415082751702 0x113c3dc85690ac6)) (q (w 0x272c526831702fa 0x189411d824d0dae 0x15dc2ba817f10be 0x11bc1c4832708e2) (w 0x61420785f10906 0x116c33c41598cbe 0x6142f881590852 0x5642bb86f482b3))) (q (q (w 0x11616b804482b3 0x616193832908dd 0x1c0c52f8b2b0d19 0x68c2e6436185ae) (w 0xe24311444f85ae 0x1bdc30f87068713 0x136c441446f85ae 0x173607c86a68907)) (q (w 0x1c9a2f8c2d70ccd 0xb5c425461f8afe 0xb5c3c881648c47 0x197e3c482f48c4b) (w 0x156e2ae855b01c1 0x121a2aec6a505e1 0x1734347448785ae 0x199e20588968b9b)))))) (q (q (q (q (q (w 0x191a2e6c9710b99 0x283233cc8b709b6 0xb5c5d046158c2a 0xd1c0dc84bc8d1f) (w 0x4f409d800a868f 0x102c20788808277 0x68c58186c28d4b 0x1c4c0d186e28da7)) (q (w 0x1d6e31186f68e6b 0x20d23aecb710e1d 0x3c4451476b882a 0xb5c1de847911f2) (w 0x11e616b866c877b 0x3e416b87911685 0x1db616b8b9c8cdb 0x1c4434e81a30cd9))) (q (q (w 0xb5c426469d8d8a 0xdb44ec84528d8b 0x1a94513445385ae 0x592352c1591102) (w 0xb5c0b4416585ae 0x58e16b816282d3 0x115a3b1c2d70ec5 0xb5c22a445785ae)) (q (w 0x122616b848888ab 0xe7a22cc2d708b1 0xb5c1d0439f85ae 0xe8e16b83a28743) (w 0x1f3a338c2d70ce1 0xb5c433476f85ae 0x164e16b85928f23 0x19aa2ddc2d70b75)))) (q (q (q (w 0xb5c2be466b85ae 0x1e5e16b887a8afb 0x1ca2ecc2d70bb1 0xb5c3a1407385ae) (w 0x1e6616b89508e87 0x242a3a5c2d70e95 0xb5c3c247c185ae 0x1f0e16b8b108f0b)) (q (w 0x26920b5c2d702d5 0xb5c3ca47cd85ae 0xdfe16b837e8f2b 0x2e1a3e7c2d71289) (w 0xb5c5cd47d185ae 0x1e4e16b87928fb7 0x15123f0c2d716ad 0xb5c025454585ae))) (q (q (w 0x1fae16b888a8097 0x1d7a3f8c2d71075 0xb5c39c475f85ae 0x56e16b815a8e73) (w 0x1623fdc2d71729 0xb5c5a1405985ae 0x1ff600f8ad285af 0x1dba403cb4d0c41)) (q (w 0x16e40b2480b8346 0x206422b80f10c26 0x1b5a309c369120a 0xb840d181970f8a) (w 0x1054533856f0dca 0x12ac0cc84db065a 0x1a44b885b30c52 0xcbc22684bf075e))))) (q (q (q (q (w 0x1ad409786130756 0x116c0bd86c908d6 0x2036476871507ae 0x68c00484170dc9) (w 0xe2412686d5013a 0x18a42558199101a 0xcbc03489710b66 0x1d4430983ab075e)) (q (w 0x5ec25f86c9025e 0x23b422687150312 0x11ac35a845b07ae 0x5ec36443ab8882) (w 0xf5c1d58884882f 0xeac22588ee8757 0x23bc47686a48757 0x11361d58441110a))) (q (q (w 0x245a235c2350dad 0x290c2b7461385c2 0xeac28d831d088e 0x184c0cb820f042e) (w 0x113441f844713c2 0x2784309819704a6 0x1ad6226883f088e 0x10941fc8a130225)) (q (w 0x1c540d186d7112a 0x25b419786e5088e 0xab41d08199065e 0x16cc2da87810c06) (w 0x1b9436480f902d2 0xc8c46c82c102f6 0x2784309819704a6 0x111c0c386a107be)))) (q (q (q (w 0xeac37f83b5107e 0x105a1efc44d0d6a 0xf8c34483df00ee 0xeae1d586ff089a) (w 0x136c173894d13c1 0x21fc31643df8326 0x113632c8540882f 0x1cb232cc24d0dad)) (q (w 0x20fc44246898346 0x111c409855e8d43 0x157e1d586a10652 0x65a350c1330f09) (w 0x1ad61d581cf13c2 0x1ad4129838911a5 0xeac2af856f0a96 0x127c30a85408d6b))) (q (q (w 0x11d43dc854b0816 0x15d40bd8181091e 0xe2435a82d905d2 0x65c2af83ab04a6) (w 0x11041d581cf13c2 0x191c537873e8757 0x1856220856e8abf 0x16d457c8603073d)) (q (w 0x702323c1690ebe 0xa5c3a046b58042 0xb6432e88a50e7e 0x1b560048a0c8d93) (w 0x8d40bd81b9013e 0x23cc4c4840d0466 0xf8c4168613111a 0x28b4290838b13e2)))))))))) (q (w 0x1b9626784770ef6 0x1eaa37fc1e70af5 0x2bfc4bf87159552 0x70401082350dfe) (w 0x1c52396ca530dca 0x1bfc0cb81fb05c2 0x294c3968a450466 0xdff)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515554599973274509326),(1,23575750664013640577925126),(11,10847144907794660253719),(13,127242025229758921382625287),(14,114910240563337),(23,46524764912514075155380629188968103953),(34,16644497536),(37,100613904670767),(41,5760432126539666074735619711574022),(42,10478164998020038598675),(44,576527279736946744),(45,9150675063626660593871),(55,10067058771),(57,12322888955985366491143),(66,133050974462087),(69,702640713217318928),(80,1053939631262097546),(81,927837191354318991),(82,136905439699145),(90,1504261104783188038),(100,127242468005662085500534803),(111,1121529362619465917),(112,5679292589441038684265956960772106),(119,75263602219314245438480520),(123,8486331036855090684078),(128,14295441555),(129,1040434330609311919),(130,7637780809464249835658),(133,911167394966457489529921871920),(149,86447051242224486399074321),(152,1089973376687399081),(157,102814874558598),(161,86871888846983),(162,102265185861787),(163,123709286916303),(164,932332543839166598),(165,842260551895761030),(169,1841989291971141638),(171,1121529364296949929),(172,16309264590),(173,10552375358860546007062),(177,1288046537603203086),(178,157232243359766),(179,74054823978158554413744268),(180,157232243326990),(181,18136064199188363872485390),(183,8929260072849483382918),(194,15034196169),(199,222104838832168),(206,31131758528153741401669642),(210,936862535235256395),(212,74962256293718159898493070),(213,10469236763),(215,1121523315976298665),(216,74962293200719307437891782),(222,8523413684433464967302),(225,1558374127755821082),(229,1053944579802652841),(231,136905506881717),(240,17531121683048928624328710),(251,70372703854614),(263,1121528813870096557),(264,8486349051803691532462),(265,1085496168627699916),(268,131951059804241),(272,1292566082363998234),(301,1121528812259319953),(322,1058442681066307630),(327,67705675646060060165398550),(344,1085468127255675049),(346,1089999768187879590),(351,72846304040940248829911055),(356,11437526291494759424041),(359,84629271881429188815798289),(363,1288072927291629590),(366,1058460275534192779),(379,842274297401966763),(382,10469466139),(402,220457719136328),(413,1103514965116649679),(414,127008090218646),(415,1040450825162973326),(416,136905372811433),(419,127008761045127),(426,130567825837508035028238344),(428,1085469777059979420),(430,136905439715529),(432,12323352861932566167599),(435,8892371093803075444872),(439,3099408829990284967942),(447,70375254368282),(450,4969789586906404204010789223858350),(452,132505983885488),(455,133605159592083),(456,7969813181846328066131),(462,1558298802887548957),(463,1504246261309063182),(464,1504246261309030414),(465,1504245711217672206),(466,9187564043226314104983),(469,136905372737650),(470,1121515618120024206),(478,534824252704771116929841881102),(481,75264561580636308132782254),(482,133054799724679),(485,1558304300445458443),(487,101166815223965),(489,1085496166949920910),(490,116562259992721),(495,136905439977641),(496,1121523862846480534),(499,75264561576121164908560528),(500,1080987069898670224),(501,1008923428546789520),(502,616567288431679148076333121704),(514,7504788693721075031186426613301288),(515,810744151469572235),(523,1616822506151526422),(535,8855473062466562695215),(538,6936818040514165268627),(539,1058472920522293455),(542,157234122448918),(543,74962293205220159091507407),(548,136903761952921),(550,73753441132045027646038194),(551,4722830383870988599310),(553,3948017608024908226574),(554,190221686292506),(555,190221686226970),(556,190221015138330),(563,1837521980522823709),(564,127005875364009),(565,96768432914478),(566,100067437764751),(567,70730425516612727025139738),(568,15034196124),(569,932353984919879819),(571,136905439895721),(572,3440768),(573,8301854575173032886406),(574,35063092001903540909523014),(575,134704671662278),(576,1053969321230467279),(577,1121528812863414441),(578,2914801762269296582678),(579,1585337444088905816),(580,1585337444088905808),(581,102816686694576),(588,8195009592078595304595239553302568),(589,7342514559495806952394095774220328),(590,1094503917571063974),(599,1558296054108479519),(602,1585333595798102089),(603,1121528814071259303),(605,1288116365316718639),(611,13208413748962376736809),(613,75264524655623515695136942),(614,891425031574052344718489354278),(617,132506856513705),(625,9150666051479267508390),(638,4132561606655254822952),(642,1121529360404586665),(654,8892375592454766067885),(657,9187564044322940010673),(668,134704335896755),(674,1771099123350428139534),(675,1585329197751664719),(676,1121528813467541680),(682,8855450582408893153424),(685,46525596582924153230980564185069527050),(686,11585266932796656934962),(687,5050919227134547044952727841259688),(688,284742833647423240271369945094),(696,1121523865061097589),(702,3473536),(703,16107184249),(706,213856219643910),(707,936862533691826311),(708,216055242899462),(709,213308745809960),(710,222652312666118),(711,224851335921670),(712,224853617901608),(713,576491542320398358),(714,31435871654542306642878486),(715,3514655),(716,3547451),(717,3383424),(718,216057524879400),(719,9187564045974489211056),(720,3481873),(721,3514641),(722,842274297670394006),(723,2351385),(724,3449113),(725,3416349),(726,3514653),(727,4908912639373555927299068930474130),(731,842273747645841542),(732,3547423),(733,3539072),(734,1823983689688825871),(735,222656742391880),(736,1121529363692970134),(739,3383599),(742,86444911419933923102351374),(744,3547439),(745,79170139054095),(748,70370824765462),(751,3547447),(752,1418659723963842574),(755,87421510336535),(757,136355079839911),(758,14497235079),(759,3099395317538511470598),(760,70375254491216),(761,2842959),(762,69520134529876093897367686),(763,224306009833544),(766,74962293200719307437867208),(767,3383631),(768,202863855001622),(769,3481935),(770,3514703),(772,4206235996809310306322),(774,1121529363692970164),(775,2842911),(776,3514715),(777,136903694917813),(778,136905574064312),(780,69519950035413761118060678),(781,1843216),(782,4169432588352093806640),(783,16644964481),(784,3506304),(785,70375254491224),(786,2066283055127776673814),(787,3039591),(788,3449191),(789,11585073225236054728730),(793,2434173912501107104681488659439663),(795,1121528812594897041),(796,3416427),(797,3481963),(799,1010267275345448851108805279782),(800,7261402250730260869058943500255270),(802,132503769120814),(803,38219483505829039136692313946924957710),(804,113257281757265),(806,287236849347309189185243791398),(807,3449203),(810,1049465169229701254),(811,1085495068646301872),(812,16174686254),(813,8634008583782410600586),(814,1121528813870317751),(815,1292565532004139034),(816,2914918868503522131982),(817,113810125045895),(818,1053956675907190982),(819,8486515705332882849992),(820,1080992019110232231),(821,3408000),(822,23878351220449002249248793),(823,9187573055923462799573),(824,70370824732686),(825,102265051635847),(828,75264524637600868231209134),(831,8855364976073895190575),(836,31131869222130632009891854),(839,3948017606372352016398),(840,75264672256571311836741776),(843,75264229291519162862346396),(846,4746653347430740316531365471772719),(848,3394534208924291514397),(850,1035949424827285704),(852,616567288431679147526644490420),(854,1008892084880662555),(858,1035927981128999055),(862,104576326562176978068389894),(866,70374918864922),(868,616567288468509585279213224104),(871,6715398548333900587023),(872,8264925050529462878257),(873,69519064483545852848431127),(874,7969939295830436675723),(882,616567288468577160714033430703),(883,9150620988537844391975),(887,1008919573410086987),(895,616567288468590671512915542191),(906,1085470326882951336),(912,9150666047626010296409),(916,14832836817),(917,1035937327380496551),(919,2941231),(920,9150666050929376960608),(921,9150621011629736509529),(922,8855473083357954695207),(923,1008908577555079195),(924,12322861933837510909966),(925,2892063),(926,113252852031503),(927,8486331036855090659496),(929,70375254458448),(930,8855473062466563088465),(931,1121499123834814637),(932,3481959),(933,4722884455657577693222),(934,73450729886136376067539078),(935,1103508916796039375),(936,118761216139399),(937,119311240405195),(938,977397681265098894),(939,11142297321521979711530),(940,1080949679992873053),(941,8265069156920036360270),(942,16107962497),(943,1734183115005848895502),(944,101167351095319),(945,1585329197751664657),(946,157234122448910),(947,11142315338119512449038),(948,100615985512590),(949,75264487744115471537578184),(950,74962256181087484129321052),(951,1771099121151404851214),(952,1085484072322023622),(953,74962293200719305290121384),(954,1094475326778867880),(955,10551974489564368805902),(956,837771247731761298),(957,1121528814205984944),(958,136904768422041),(959,3514721),(960,3449143),(961,2951834874649078087697),(963,3416379),(964,2580767),(965,127007553347786),(966,3481903),(967,67705712620638843091812430),(968,1288061931101593622),(969,2066283061724846432270),(970,4722830383871055749134),(971,576493191252230170),(972,1558296054108479517),(973,136905573728409),(974,842269349062525062),(975,12081045679),(976,12081045550),(977,932341891634380959),(978,213310893555784),(979,842269348257251467),(980,932341340804694166),(981,132503769120943),(982,2580791),(983,75264524642109965081100456),(984,3416411),(985,136904834941030),(986,127007553347726),(987,2744607),(989,136904768757944),(990,62871780463815627174445190),(991,11811659833),(992,1288059732078313497),(993,10551803352778528759833),(994,8892344067255361183910),(995,8633787858466026315806),(996,8634085096041432768608),(997,842269899086880907),(998,576487143736950822),(999,576493741612023834),(1000,871584748658467005222938746972),(1001,118761551216787),(1002,9150670557827942449320),(1003,134702658117778),(1004,100617059377294),(1005,871584749913088801013112774748),(1006,132505715417264),(1007,72543814295617704243101838),(1008,4722884429816101527578),(1009,1116994424628682904),(1010,132502963200105),(1011,1085496168627437740),(1012,8892384587557446713513),(1013,74962256289160680576843832),(1014,16926990841658739207225358),(1015,17833685210871661313736710),(1016,32341717509544538890485774),(1017,32340684347767820887670790),(1018,3416435),(1019,8633913992245169733770),(1020,103915594293390),(1021,106394622638973023098503265),(1022,824254950485975175),(1023,1085469777127088284),(1024,132505379938511),(1025,13208332681418425950255),(1026,87421309042826),(1027,70370824790030),(1028,8486322025257252274310),(1029,31131869213123432016953358),(1031,132503769112745),(1032,11437445227251558137903),(1033,1085491220020134095),(1035,1013425378772484246),(1037,127007486197902),(1038,8855446057364291846193),(1039,136905574121676),(1041,14496882823),(1043,108862054252691),(1044,15101272268),(1045,128655343083563),(1046,136904298930380),(1047,121510196502728),(1048,1121529363693240532),(1049,972892982260392139),(1050,9187577558973267247304),(1051,1058442130840731787),(1052,8634008580482332352650),(1055,132506252378321),(1056,1085496168627699915),(1057,136905573728361),(1058,133056142303399),(1063,136904298872982),(1064,130307833176236),(1066,132506990739625),(1067,1121528813870252208),(1068,1058442130840871051),(1069,132502963167313),(1072,8670987647470515396778),(1076,127007687565462),(1077,62871780463815627778539664),(1078,114363102093451),(1081,932332544376094859),(1082,1058459725174399115),(1083,9187577559523492823249),(1086,114363102478471),(1088,1035946675645563080),(1089,1121523865061089449),(1090,136904298954960),(1091,130307229155533),(1092,13208413754460270772294),(1094,1121530463808970968),(1095,1558296053571608607),(1098,9187514500330804592840),(1101,128105722544297),(1102,127008090243279),(1103,1121528814205984976),(1104,1288072926217846801),(1106,136905573990583),(1109,4243124979158011674630),(1110,12617908281),(1112,792729753094414482),(1113,14496743507),(1114,1085496718383251629),(1115,136904768684215),(1117,579413066993516285054074077322),(1118,14496194631),(1119,133055404212422),(1121,132506655146185),(1122,136904701657289),(1123,132506990485680),(1124,132506722107537),(1125,127008089751687),(1126,1089975025887764626),(1128,14496194583),(1132,136901815623856),(1133,87421308977286),(1134,8560329705972183711912),(1135,8929061901822569136274),(1136,136904701452438),(1137,127007485771918),(1138,9187564032779745624237),(1139,16711885004),(1140,1121523315976560841),(1141,127008090022023),(1142,9187568552323835470040),(1143,1121529364297220297),(1145,136904768684185),(1148,1585329197751697487),(1149,1612416766616059942),(1150,108208048433055081739894822),(1151,1121529912375042229),(1152,134706416484541),(1153,136904701575337),(1154,136904298832075),(1155,75264561576132710451806408),(1158,102816686669997),(1159,73450729886136926427553966),(1160,1121529913650503881),(1161,9187564043773251289260),(1162,127558852821199),(1164,9187564044322335940742),(1166,12322934001327489499150),(1168,1612398074985767010),(1169,819750800968704143),(1172,1121528813870244045),(1173,9187564044874642219212),(1176,851282596369686674),(1177,133606837706953),(1178,3394534208372656488462),(1179,133055471313042),(1182,127007485812883),(1184,130307229163723),(1185,68009752131211540445847696),(1188,12617973809),(1189,134706416525492),(1191,1121523863249158325),(1193,8929075413172348158118),(1194,118760544723082),(1195,9150404799261513031734),(1196,113809520967815),(1197,8892380097151891718286),(1198,1085463729074946190),(1199,8633913992795529773222),(1200,1044962122311000233),(1201,1085496716772638891),(1203,936862535235526815),(1204,8634008583232654786698),(1205,1040428282691272873),(1207,157232243359758),(1208,157232243384334),(1209,515045625707151570402731442310),(1211,1896072624640639014),(1214,70428415436174596618125454),(1215,16711622828),(1216,8265082710607321956496),(1219,98416425255046),(1220,130304208887976),(1221,1035943376841785487),(1222,1035943376841785478),(1223,136905573892280),(1224,1040432681274695830),(1226,32340979549720044529565710),(1227,1914089222441812010),(1228,127008761307302),(1229,8523413689381267292294),(1231,108864201736338),(1232,1062978720112394410),(1233,1878064824006098994),(1235,11437499272096421175334),(1236,79167991570447),(1237,132503702012077),(1238,15638012054),(1239,136905573990589),(1242,127008760782983),(1243,7600842272124269838470),(1244,118759269515411),(1248,1062978719843958827),(1249,75264524655624065786445995),(1250,8486511180284925698087),(1251,1121528813870399654),(1252,12482502683),(1253,927828394320977935),(1254,111225898279992691517685777),(1256,7600896314770914394139),(1257,87421509361679),(1258,164378196393990),(1259,13208386729564038815782),(1261,56826413423925238221193362),(1262,8597034021494373867689),(1263,8892118868581690892434),(1264,136905372663977),(1265,1080977169931051089),(1266,10469777501),(1268,9150670557278186635437),(1269,1121515618254315665),(1273,69520060742900351029821599),(1275,109416679050699346069438506),(1276,824256600088961162),(1277,9187519004479986278547),(1281,56826413423925238221193367),(1282,8486321992267675230262),(1283,842269348727054478),(1284,14832705692),(1285,15033663581),(1286,7969939295830436675730),(1287,1040455770549117063),(1288,127558852501670),(1289,96768768532615),(1290,1080992019110371495),(1291,9187577558973266985127),(1292,75264561576132708304060583),(1293,1085491220020134100),(1297,7637780809464317075622),(1298,1103505617925578959),(1299,73148498561853053369696456),(1301,13355929156955920621615),(1303,16644833409),(1304,136901480038566),(1307,1080981022584717456),(1308,15704121419),(1309,1121515066954801302),(1310,1103483076057931942),(1311,9039854957905986379926),(1312,100615448510598),(1314,96768768655499),(1315,8929061902373466046630),(1316,8486443636193032790150),(1317,132503232192680),(1318,16174710961),(1320,128104850071694),(1321,1121528814071316649),(1322,136903292166328),(1324,9187568541327712297144),(1325,9150431837357253959832),(1326,128106460790951),(1327,113259362132049),(1330,103366375415984),(1331,1121530462735007927),(1332,8892344072205646766236),(1336,15705333939),(1338,8265082710607388655760),(1340,74962293209700666021634215),(1341,101167351849095),(1342,1067455378080784550),(1343,75264635363083714307678375),(1345,75264635363083714307678358),(1346,792729752087707787),(1347,16242204843),(1349,136354877808745),(1351,936862535235526801),(1352,1089999768255258822),(1353,1121530463808970936),(1355,8265069165717538734161),(1356,932341339932188806),(1358,1630361895557521450),(1359,8892172917825204510886),(1361,8892272009660182266008),(1362,8892384582609375928487),(1363,103916399591592),(1364,12685107368),(1365,1121528810917257389),(1366,134704738558132),(1371,102816686661805),(1372,134706416476340),(1373,851283146192576679),(1374,136901815558313),(1377,15089576277628300705802),(1378,6899906541816393212043),(1379,842273747646161041),(1381,101167352135827),(1382,6899911046515666509959),(1383,8892384612848361922736),(1384,1103498469489172659),(1386,1085481873164337325),(1387,616567288431679164021197963410),(1389,102816686727315),(1390,6936818046012461760659),(1392,1040432681274720431),(1393,114363102224523),(1394,8523238036351483216022),(1397,127005338452137),(1398,1121529363692978356),(1400,136905574121644),(1401,11437499272096421175318),(1404,8486430115490425069607),(1408,837755296490446875),(1410,2176931999321182953486),(1411,2176931999321182953489),(1412,101167352135839),(1413,3947868970543292342289),(1414,132506722099345),(1419,1751930493697449994),(1420,132503299317935),(1421,1049465169229701263),(1425,1292559484488859662),(1426,11585037196439035723823),(1427,1040432681274704047),(1428,75264561576132708304052391),(1430,103916131229862),(1431,1288072928097067039),(1435,932341891634348167),(1436,96768164479022),(1439,1103503417291497651),(1442,8265136755452319170704),(1443,1080949679992332315),(1445,1121528813870317752),(1448,837769589873172507),(1450,75263602219316446341030067),(1453,1085496168627544240),(1454,9187573055923462537397),(1455,1121529913448792245),(1457,132506721910957),(1459,98967926169768),(1460,108203104088588605979025455),(1462,4169446089251277217809),(1466,157242646315022),(1467,1080963428250927248),(1469,10551893426970099425297),(1470,1121500223413592217),(1476,127558852329543),(1478,136349643186265),(1483,72846488427326089177825432),(1487,8929075414271926919334),(1492,75264635363109005356892328),(1494,8117396149881932038292),(1509,1049465720864563350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541437,get4 s2541437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c4b184910add 0x7c43d581810636 0x1cb61d585250dfe 0x8d401083df0381) (w 0x1b944bf872d0466 0x8d2396c3ab0a4a 0x146c3a0c2331636 0x1bfc396850103d6)) (q (w 0x1b961d585250dca 0x61c0bd811302dd 0xf6c1bd80050012 0x147c3bd89a107ae) (w 0x1cb61d585250a02 0x194004804113b5 0x15ec0ca830f0436 0x60428f83e307b6))) (q (q (w 0x1061d585250e5a 0x21dc418840d1129 0x14941eb85130922 0x199c45f40658756) (w 0x86e2928349110a 0xf6e1d786d506f9 0x205c04e80431405 0x24ac2bd840b07b6)) (q (w 0xeac292821b1026 0x276c2bd4043830e 0x15a402180070286 0x5ec0c480650a42) (w 0x10428182170646 0x60439684a30f5e 0xeac29281950322 0x124a020c6e50a92)))) (q (q (q (w 0x10f4580406594b2 0x28fc452414382ca 0x1eac4b9421b85b2 0x1c00486a5105e) (w 0xffc41f8a1b01be 0x15cc2b784cf081a 0x1104477818902f6 0x286c1c4847481bf)) (q (w 0x89c1d08af887b7 0x12ea23ac78d0c06 0x272c0ea84750b6a 0x1b944bf86d70082) (w 0x102c4428813076a 0xc8455c888d07b6 0xcbc10d80df05c2 0x5ec22084250846))) (q (q (w 0xeac29281890302 0x1e0457986e88a27 0x1b5c37a84bb0b66 0x15bc28b82c10dca) (w 0x103444288a50ad6 0x106c06983ff0816 0x14940c4818102f6 0x102e28980f10756)) (q (w 0x65c19084f50081 0x1ebc2b9829d0946 0xd24267865d111a 0x17b421083df11de) (w 0x87422083ab0a4a 0xd242208420853b 0xb6446c8b9f036e 0x93450985490dca))))) (q (q (q (q (w 0xeac292829d0dae 0x229214ec40b0a26 0x93437283db082a 0x258c02043db9026) (w 0x184c2b781970642 0x24141be832d070a 0x44c004809d075e 0x17b41ef83db0d92)) (q (w 0x144c0c4818702f6 0x12840c08a090816 0xa741eb881311da 0xa7622083ab0a4a) (w 0xc8425186ff0995 0x110426785730af2 0x108c21a8a0c870b 0x5ec06f89ab00ca))) (q (q (w 0x10a032c441030e 0xc745cb83891312 0x15e403282e10642 0xf5c3a883db1026) (w 0x6240c3818102f6 0xe1422088ef07be 0x10e1d58525053a 0x2be41b6869d0dc1)) (q (w 0x1732032c75f0c8e 0x109419784750b6a 0x754366806501e2 0x1b5c4e5897f0082) (w 0xc841da86e50af2 0x1a9406f88850582 0x5ec1c28043112a 0xa740c481870302)))) (q (q (q (w 0x11041d5852511de 0x197438a86788083 0x11041ef804105b2 0x10614e83ab0a4a) (w 0x212021c07702d1 0x184c2034065803e 0x37e39d8488810b 0xa7621684330bed)) (q (w 0x133c2bc84b71421 0xe840cc8b88870b 0x19e43644389844a 0x2c9c36b43ab8906) (w 0x15ba1edc23b0482 0x2b2a205c2d3147a 0x4243e9441584e6 0x10ce04183a0885b))) (q (q (w 0xede1db845f0911 0xaec21182971571 0x11d63db83a0886b 0x25ba241c9ad09bd) (w 0x3cc2c744b7825a 0x152659181688a27 0x14043bd456b80ea 0x17b62dc85ba8b9b)) (q (w 0x2a12323c8b70089 0xd9401946678012 0xd960ee87968067 0xeca2f9c5f3073d) (w 0x281c0b9467992d2 0x1b261b484588d3b 0x116236ac4970e39 0x11d4021460f8c1e)))))) (q (q (q (q (q (w 0x2c2c360447580ee 0x1932372c6810e0e 0x193624b81a304d2 0x1bfe1cf87b71141) (w 0x1d9238ac4d90a41 0xe7a307c1390c1e 0x116c3018493076a 0xdb44b7868f0b6a)) (q (w 0x1cee03a896e8e5b 0x1762179c78905e5 0x196a3a8c5f10d5a 0x196e48c8029000a) (w 0x19aa225c44b09bd 0x291404f466b9346 0x1f023c2c7d9035a 0xf6428f4789825e))) (q (q (w 0x1ee614c894e8f6f 0x15f23e0c2e116bd 0x1ad411947d38c76 0x36414146b5846a) (w 0xf261e484888fb3 0x8da406c32f0e95 0x204e04d88390bd6 0x2056549894b1695)) (q (w 0x54a236c46d0761 0x54e4b7816901fe 0x1eaa40bc80111c9 0xdb422c481985be) (w 0x19ec5bd86a69043 0x5ec0c481810d76 0x100c01c85ee904b 0xdfc3cc888f018e)))) (q (q (q (w 0x165c4b780110c22 0xd4409685d90c42 0x1bfa01cc5f10c46 0x169c08c435180ee) (w 0xfd406380c102ca 0x6642ad84aa87eb 0x100e15d82b901e2 0x282444284410d49)) (q (w 0x22cc22a455b910a 0x278c1b683508b4f 0x1a96343871b0dfa 0x13f237fc61f0089) (w 0x1f4c27643818702 0x1f4e09c86f089fb 0x1a2a3cbc2690f2d 0x25aa33ac6750596))) (q (q (w 0x1244be482f8492 0x4143b4809b10da 0x1260c9809b05a6 0x14571865512b5) (w 0x41c34e41058136 0x145c1d784f703f6 0x26c32a800b046e 0x1a740fd4831820a)) (q (w 0x259c2c384f714ba 0xdf22c3c09b075e 0x8dc52e83b309ee 0x20c42c383cd0a2e) (w 0x259a082c09b020a 0x41411c897d14ba 0x64c04d84cf0092 0xd8c26f4105832a))))) (q (q (q (q (w 0x13de354856d0326 0xe8a2c3c0750a89 0x1d43b743a38106 0x20e64bb84789063) (w 0x16e43c887690d99 0x1c9424b84a90c5a 0x7cc38f849f089a 0x1bd435c8a410cce)) (q (w 0x12fc0788aa9062e 0xa7c3dc82bb0ade 0x6b40cb82990526 0x8dc10587190332) (w 0xacc0e8848a83e7 0x22741f64299916e 0x26ac56380a31572 0xa640cb890d156e))) (q (q (w 0xacc138827b114a 0x107415a83ec8533 0x65c55b89ab0af2 0xacc15b827104f6) (w 0x141424542998532 0xa6613d82990566 0x137c194836316a9 0xd8e138827b15da)) (q (w 0xac41198245032d 0x1f2438243ed84e2 0x1e7c17b82308917 0x16de08885b685ef) (w 0x2b421f6c1ef07d9 0xf0a0b3cb3f02ce 0xfb4138827b102a 0xf0e15b85b70566)))) (q (q (q (w 0xfb61d884910fbd 0xacc15b827105ed 0xffa17bc10f0532 0xbdc36b43ff881a) (w 0x1b1c347871a8ccf 0x1b0434787068ed3 0x1b023b4c7690c3a 0x1da404186c70c3a)) (q (w 0x15bc21486228ed3 0x10a43ad875d051e 0x116c59f828f8ade 0xacc333810f01e2) (w 0x3b23adc3c30eba 0x5742b7811f0826 0x3b6138827902ce 0x239c196847f0add))) (q (q (w 0x1d6c09e80ed00be 0x1426e84d70692 0x9c413d8aed0b6e 0x252c210411f8566) (w 0x1d74505828f1572 0x135c26e8349023e 0x43c2db800501e2 0xacc57683c30cce)) (q (w 0x1ab208fc27b04e2 0x1da20b3cb47077a 0x1c0c04181671292 0x12fc20e8a0b0d9a) (w 0x59e2518aed097a 0x59c09e805d01d9 0x1d6c08f819706c6 0x16dc15b827104f6))))))) (q (q (q (q (q (q (w 0x199c159810f0786 0xf9c442405d8af2 0x2cfc1e18323158e 0x11042b78ad10656) (w 0x176159827b00ba 0x3b649b83ff0add 0x1c2202ec2f900b9 0x128a08fc9e3152e)) (q (w 0xd8c4cc881b06f2 0x2bb417c832303a2 0xa6402e83c304f6 0xacc15b85b7021e) (w 0x136c576405d84e2 0x2b94594413d85b6 0x65c16d813d057a 0x4f602e827104f6))) (q (q (w 0x1a44f180df02d1 0x1b3206fc8370126 0x59e37a86b9096e 0x20c213dc5ed0ec9) (w 0x1dba147c6810da2 0x44b742999396 0xb4c5ae40018272 0x153422688fe8567)) (q (w 0x1132169c2d304ea 0x25fc19142db8ac6 0xde611a8aa903ce 0xfb21dec1750ce5) (w 0x29448343c3883a 0x6dc116824b0786 0x14d459443e7808a 0xaf415d8a831322)))) (q (q (q (w 0x257a209c04505b2 0x2a23fc197035a 0x11416c84d79596 0x1fe41198093056e) (w 0x127c169847f0416 0xc8c5098b270aea 0x1aa2169c04505b2 0xb4c5cf8a7f053e)) (q (w 0x11416c8b270646 0x1aa42a783e685a7 0x11416c81b714fe 0x16de1a183ec89bb) (w 0x13dc2db801f1531 0x291c068840b052e 0x11416c84dd1462 0x15343cf44dd8496))) (q (q (w 0x13743ba8a3114fe 0x1c0c16982470486 0xb4e02282d90826 0xecc25983c30c8d) (w 0x94005832d06ea 0xecc1c183b08787 0x23a408483c28827 0xf0e022854b0a62)) (q (w 0x22942b684b10899 0xadc02282d90786 0x15b425983ec8787 0xfb602282d9114a) (w 0xcb219fc411067d 0x135425984130e9e 0xfb419f86470823 0x3dc0e4819704a2))))) (q (q (q (q (w 0x113615b804505b2 0x11432384111149 0xfb41e185528823 0x1142088189088e) (w 0xa3c4f580bc8787 0x66402583c30d82 0x4740198323042a 0x113407881970822)) (q (w 0x940d9804505b2 0xcfc1f640338dae 0x1c8c208803302f2 0x1c2436886e48067) (w 0x5d40c085750dda 0x73418d8aed02fe 0xc8c019873f0322 0x12c02282d9089a))) (q (q (w 0xfb2019c2b70dae 0xeb205ec0450d22 0xb64452856d0966 0x153c1ea87b4842b) (w 0x6fc05e8045042a 0xce01280330326 0x1c24147810f0d81 0xc6c0c080f10dae)) (q (w 0xb64108873f0322 0xadc0cc86d70096 0x1b443b786c0817b 0x289444e41bf8e12) (w 0x6fc22086150f16 0xb640b8809d008e 0x1a4012819901e2 0x285c14f80bc813b)))) (q (q (q (w 0x12c16c809d0422 0x290205ec2b70dae 0xcc05e8089004a 0x12c3874033808a) (w 0x2f603a86708113 0x20ac346856b0d99 0xa3e3eb8614842b 0x28c406882d90112)) (q (w 0xce36b8033008a 0x34402282d9051d 0x1142208a3a851f 0x1b5c0448033067f) (w 0x6642ba8a468067 0x7743c686fb044a 0x272c25b85450b6a 0x5ec35586bf13a2))) (q (q (w 0x1bac02282d90302 0xcc33f804b0dee 0x12da1d6c2d30dae 0x1afc4e889cb0442) (w 0x6040bd83070d56 0x88637582d90646 0x9841108b770759 0xcc02586f7008a)) (q (w 0x1afa110c2d30dae 0x3c40cc817b0532 0x19fc11082bb1462 0xcc37b804505b2) (w 0x62416986d70096 0x1b5c02580330dee 0x6243ae403385a6 0x60418d42218066)))))) (q (q (q (q (q (w 0x6440c981c90646 0x14d42b641c985aa 0x60418d88d903a2 0x28c40c98a470322) (w 0xb54019875d0392 0xca0e4c0330c3e 0x14d426b42998c3e 0x285c0da809305a7)) (q (w 0x1e841918a230ff2 0x87416c81970d52 0x1f0450a8a30875b 0x20b21e1c275039e) (w 0x12fc38f88b706e6 0x18a425684ab092e 0x1b3419787910b66 0x8b40bd83b1075e))) (q (q (w 0xaec46c814701e2 0x285c594829f0a9e 0x1ae438c82d90332 0xfb61e187250302) (w 0x28c4205829709ed 0xb641d683c307da 0x102a1d6c75d0dea 0x6dc59387a10882)) (q (w 0x1d7416c821d075a 0x291c5bb88d8875b 0x1e341128199173e 0x59c41585b50aea) (w 0x1b3409680750a8a 0x9040c0817b0d72 0x1bd434683ad0dae 0xb64391875d0e06)))) (q (q (q (w 0xcc11081c90532 0x5c420e83b08067 0x1ec41f986c88393 0x27242d8819d1342) (w 0x1dbc0ea81d703b6 0x85403a856b16ea 0x1a3438c87250d9a 0x145428b81c90dea)) (q (w 0x9d446c823b04ba 0x2a4c0788287165a 0x3443eb856d114a 0xcc16c8a31057a) (w 0x85c0878b968443 0xc8c08e82998632 0x2294110819704a6 0x28c415e80d10fae))) (q (q (w 0x195a110c03305b2 0x411d84a509c2 0x1a3438f80751616 0x149449985750dea) (w 0x2992000c6cd145e 0x147c2808197165a 0xfcc0ce8718875b 0x116c24684af086e)) (q (w 0x75c0ed8287087e 0xc845828225148e 0x1bd41eb83ad0476 0x1e342d887b10e4a) (w 0x1a3403a81670b6a 0x6760bd81810312 0x125c1b4878b0e31 0x147c27d8a2b09d6))))) (q (q (q (q (w 0x1c7c41587670476 0x16d431c878d033a 0x1c9403a81670b62 0x1b3400086f50d1a) (w 0xa8c0c4818102f6 0xcc1108a2f07ae 0x94c14c88d8833b 0x1f5c452811d032e)) (q (w 0x1b02110c04501a2 0x7241478681017a 0x2cb446c825d0a2e 0x1f5c452856d0442) (w 0x28c415e80d101e2 0x674022804b05b2 0x145c2d740bd8066 0x9d414b83e11526))) (q (q (w 0x67616c82b704e6 0x2004087841d0f79 0x9432e8a930a9e 0x9740ce82bb01ee) (w 0x2a4c39f419d85b2 0x67446c8293053e 0x83c0cb419d85b2 0x15d41e6865a8393)) (q (w 0x24642af851f14f6 0x65c5b1820f042e 0x67452582d911b2 0x17ac48a872a833b) (w 0x5ec000886b108a 0xf5c36b82a304ba 0x60ce8045145e 0x195c2f581891285)))) (q (q (q (w 0x11451783d70002 0xcc36b80bd033a 0x2f651780448003 0x2f41ef857514a5) (w 0x41ac82590302 0x4b42c340018066 0x88602b85be833b 0x6c2000c0010e05)) (q (w 0x147c2f581b70a02 0xb641eb86570f8a 0x93416882d5032e 0x9ce16c8045145e) (w 0x10745518a8f0315 0xaec02488a5023a 0x2c643dc829f062e 0x9341398b270f56))) (q (q (w 0x152c4004049817a 0x268422488a50af6 0x147c5cb83cd074e 0x82c3fc82170f46) (w 0x2f40248197079e 0x9341398b270f56 0x11fc2ba89528093 0x1240c98191035a)) (q (w 0x12612682730f56 0x138419487dd14d1 0x147c32b84ff14ce 0xb6c2bd427587ae) (w 0x9d424f8773114a 0xd640cb8b19053e 0x195c0c0851f042e 0x1eac593804907ae)))))))) (q (q (q (q (q (q (q (w 0x4126870304e6 0x14141b140018066 0xb6446c8211121e 0xae40e6860c8067) (w 0xc3c17c830d032e 0x1262bb80bd05b2 0x97c05b80bb0f69 0x12cc239800a84bf)) (q (w 0x183404e8add060a 0x97c0ca82510412 0xb6415c82bb0376 0x27646c85050066) (w 0x170415e80ed1795 0xcc04e805d04f2 0x12c37b85770092 0x2f416c875d0dae))) (q (q (w 0xf9c381409d8002 0xc3453283c30a9e 0x6b453f81b7032e 0x2adc2d2813d0572) (w 0x2f43ae82d9013a 0x110456b409d8002 0xf0c2a7822915ba 0x6dc0cb830d14ca)) (q (w 0x17415c81ad14fe 0x6ee16c8ab70b4a 0xae4104c4b30cd1 0x10d42108a5500ba) (w 0x11040768573114a 0x27437f82d915b6 0x17415e409d8002 0x97e16c805d9462)))) (q (q (q (w 0x27600085770139 0xe92139c5770001 0x15e43d580f70946 0x55c0cb830d14ca) (w 0x2aac09e82bb04e6 0x9ce04e800105b2 0xafc3b74275817a 0xaec108819901e2)) (q (w 0xc8c138823b0572 0x1b344d58aa9032e 0x96455289528423 0x15e41088193101e) (w 0x9d40bd81890dae 0x9c604e80011356 0x1eac55482fb0561 0x9c604e800104e2))) (q (q (w 0x19941ad8acf09c1 0x195c5cb85030a02 0xc840c0818707ae 0xb54168819702f6) (w 0x27413a82710e06 0x6000857704e6 0xf2204ec4db0a41 0x111407742718b06)) (q (w 0x9ce32e83aa81df 0x42a0abc1570abd 0x15fc3f5410b8b02 0x146c25884f884eb) (w 0x14044ae80471342 0x11e12281eb0466 0x26e213cc97f0c3d 0x91c3c2428f81a2))))) (q (q (q (q (w 0x55e16c81568533 0x244a13ac55704e9 0x200429042b1899e 0xb5629b8420857f) (w 0xb6e28f85031051 0x1b320b3c18102cd 0xe9605e836382f6 0x1dc396849105b5)) (q (w 0x1ae4346871f025e 0x2f40c481810002 0x11430f8253074a 0x1a4041828485b7) (w 0x1a342ac802e850b 0x3c439386a30d72 0x14a452388df0582 0x16a427c84950962))) (q (q (w 0x16cc1b4836b0fea 0x1bd4597860f0b62 0x11c0f683ef0dae 0x10b4074800b0832) (w 0xa14475883f0802 0x147c2bc8491091e 0x27a428d87250aa2 0x94c16d85750a02)) (q (w 0x61c000819503fa 0xe9405e81890302 0x16fa017c0450c3e 0x882074c46508c6) (w 0x3a422a815507e2 0x1634015801b0666 0x76c2ae818f04da 0x1a344e486f5047e)))) (q (q (q (w 0x1d7c0ff86a30d72 0x1e1c2d585b30ede 0x6e0b485b10f62 0x149c02b82030c81) (w 0x55622a815507e2 0xcc419a836f073d 0x118c2498403076a 0x9b40aa845b08ca)) (q (w 0x1bd438c816b0aba 0x1a8c35c868d1392 0x27c01a88290e4e 0x2c9c27f84f1046a) (w 0x180c00d86d714f2 0x1e1c3d885a90c52 0x16c42d985b50b56 0x664078811102d2))) (q (q (w 0xc1c1498b2d0576 0x61c000839714ca 0xa1c1d2818902f6 0x6041ac819705a2) (w 0x11430f802f017a 0xb4074818e8037 0x53c05880af0776 0xeec00686bc829f)) (q (w 0x13c02880b1015e 0x2c0a7845706d2 0xaf413081110aba 0x1e3411281990572) (w 0x75c3c387b10b42 0x15142d885b503aa 0x1a344e486f502ce 0xe940c386a30d72)))))) (q (q (q (q (q (w 0xb4420a8287028a 0xbc0c08359032e 0x93405186d70476 0xe5c0c480450c3e) (w 0x3605e817b0002 0x1494006801b0af5 0x40c10886d6801b 0xb0419a871909a6)) (q (w 0x2c01a80e10b0a 0x109c07881110212 0x11643d283ef07e6 0x1ec42d483bb065e) (w 0x198423284630852 0x1cb42d885b306a2 0x4bc4b8836d0d1e 0x1a8c35c868d0e3e))) (q (q (w 0x61c000800d0af2 0x2f40c4818102f6 0x36022861f074a 0x5442bb83090de9) (w 0x45c16680ab031e 0x3cc06083f5059e 0xc9407486090c16 0x1ec42d483bb08b2)) (q (w 0x119423184290b56 0x1cb42d885b306a2 0x4bc4b8836d0d1e 0x1a8c35c868d0e3e) (w 0x3439285750e4e 0x6240c081870002 0x1a3403b83a5017a 0xe9405e81890002)))) (q (q (q (w 0x1b5c120876e801b 0x17cc22b401b81e2 0x6ec00d8424805f 0xb6402e81990882) (w 0xd6c104401b801a 0xd400d86cc806b 0x29c0c584410ae6 0x6e00682d900ba)) (q (w 0x6e00d861b0eb9 0x1d7201ac1870eb9 0x6e01a801b02f6 0xd60e684411105) (w 0x22fa022c5331201 0x8ec11287a111fe 0xae40cc80450646 0xcbc21085550a72))) (q (q (w 0x16d445287830f1a 0x59c220812d0782 0x624366868d0dea 0xe5c00d875d02f6) (w 0x53400682d90002 0x6242e986cc8037 0x160c000870f02f6 0x4ac343401b8036)) (q (w 0x5ec36380010312 0x13e220800c808b 0x1ae200dc01b0e45 0x6e3ae801b0302) (w 0x241c26f83c30d2d 0x41cb8a3706be 0x14600682d90ae6 0x13c02883970ab5))))) (q (q (q (q (w 0x400681890302 0x16e402186cc809f 0x3c425f89cd0c96 0x110419f857307b6) (w 0x6c00682d90002 0x13e391804f02f6 0x1ff425e84f50fed 0x624027868c80a3)) (q (w 0x22dc3488aac809f 0xb6402e81b70ada 0x273402240a3801a 0x173c2e385970c86) (w 0x6640c0801b044a 0x272c05184bf0c36 0x13c02e81b70dae 0x5ec0c4800d05b2))) (q (q (w 0x2362022c001072e 0x28e0068747154e 0x6cc051823b0089 0x3416c804f00ba) (w 0x340dd8032808b 0x28a022c045009e 0x174022831f006a 0xd600682d9009e)) (q (w 0x6c022c0890dad 0x9c028404f806a 0x264412f898714f6 0x3416c81b715c2) (w 0x1f5c27b840a804f 0x9c2ba8a130f3e 0xaf4068825f009e 0x14600682d91462)))) (q (q (q (w 0x4c414b8ba90815 0x13c01382d90d52 0x226006825f1462 0x1443cf88bb11b1) (w 0xf0c12f82d914f6 0x3402780270112 0x28c415e80d10016 0x2862028c00d05b2)) (q (w 0x8b446c829f05a6 0xb640288a17036a 0x226006804f004e 0x65c12187f911b1) (w 0x1440d6800d0786 0x226044804f004e 0xb640448b2909ad 0x1440da800d004e))) (q (q (w 0x14e450b4027809e 0x43c15d82bd131a 0x3416c8001072e 0xf82028c027000a) (w 0x64c33880f10906 0x6c00682d90d52 0x1bbc09c83508113 0x2242ba8707072e)) (q (w 0x1bb454b86c100ee 0xe5c01a87090d02 0x2632055c0510002 0x151c07884290436) (w 0x17fc2dc86170086 0x3400083970c0e 0x2bc51c891c815f 0x9c00280890aea))))))) (q (q (q (q (q (q (w 0x2be00080770156 0x2243e985750d49 0x403b80ab072e 0x144366868d015e) (w 0x6fc078874c80a3 0x1a4402589cb1432 0x6c00083970dae 0x6640138005006a)) (q (w 0xb64028805d142e 0x1874387404b801a 0x282c08e8573097e 0x28c562823b0316) (w 0x169455b81ad032e 0x9c02581ef0e46 0x14402e80350002 0x28a025c00d05b2))) (q (q (w 0xbdc0d68305063e 0xb6402e87a703de 0x2260138141001a 0x22434885771431) (w 0x14402e8a170096 0xca025c00d05b2 0xce00680350092 0xcc0d6824b0145)) (q (w 0x12c00682d900ba 0x6b414f84068067 0x23640138087142e 0x12c00682d90496) (w 0x8c40f4831a8093 0x23640bf8049165a 0x9c006824b010e 0x6c02280330096)))) (q (q (q (w 0x18044e64033806a 0x1c2437686810d82 0x187406f86c68093 0xfc1ca845b0092) (w 0x13cc42c883711ce 0x12fc25e84a309de 0xfa4205856d083a 0x92c3cf87d70eea)) (q (w 0x2c9c234823b0486 0x97c15e80f1009e 0xb6400083971462 0x2401a801b001a) (w 0x112013c033004e 0xd40198027036e 0x8ec3f3401b8036 0x2aec3d54027890a))) (q (q (w 0x3416c805d0036 0x1b5c01386cc8067 0x3c40198919021e 0x15e40cc813d0576) (w 0x402e8aab159a 0x9e00d800d05b2 0x1b34019c1790d19 0x2c2201ac08300f2)) (q (w 0x55a01fc00d05b2 0xc6c38f820f0aea 0xfc1308293132a 0x2364183821d02ea) (w 0x6c01a80270dea 0xac201fc001001a 0x15d40ab8045841e 0x3446c801b05b2))))) (q (q (q (q (w 0x26543b0875e8093 0x1b34024871f1056 0x9c37a8035007e 0x23641838001043a) (w 0xfe0cc800d05b2 0x1974159841d1521 0xb6415d80f70a46 0x94c12c8197001a)) (q (w 0x275c3d9404b8036 0x1dd41f08725097e 0x142c38f804b056e 0x8942e58629043a) (w 0x94c12c8197006a 0x66411d800d0036 0xe7435c404b8002 0x1c945ba88ab02ea))) (q (q (w 0x3c1a7804b0aea 0x181405987390742 0x173c3d885a30b2e 0x1a3452f82250b92) (w 0x97438786f5006a 0xe5c0cc803f0476 0x3e00080270036 0x261c1bb89c1160d)) (q (w 0x43c08888e70d9a 0x15b434684a10a2a 0x9cc11d825d1526 0x8742ba80490fae) (w 0x28c416c82bd01a2 0x6c01386f5001e 0x43c10a403f801a 0x2e7c191823b04ba)))) (q (q (q (w 0x6c16c82bd01e2 0x9643ba4049801a 0x1b32025c01b04a6 0x17942cb82d7021e) (w 0x12c46c8307164a 0x1bd401f871f0092 0x28c41308001004e 0xb6400782bd01e2)) (q (w 0xf744c0400f801a 0x11c28f84f906f6 0x65c26c850103d6 0xf7c000839715da) (w 0x93459385750942 0xb6400786d70036 0x9f42bd403f801a 0x3bc0c540478016))) (q (q (w 0x147c05c801d07d6 0x6441e787f9042e 0x9343d58001072e 0x3416c800f0dae) (w 0x27e436b401d8036 0x3416c82bb001e 0x229408e818b010e 0xc6c58c829f0576)) (q (w 0x9c00786d70f56 0x7400d800d05b2 0xc5c14c81968093 0xe5c53d804902fe) (w 0x3c36b87ab0002 0x7400682d90036 0x8d40da81f28003 0x2c9c3d58001046e)))))) (q (q (q (q (q (w 0x6c00786d7049a 0x2c22000c00d05b2 0x1eac3fc81971632 0x1b5c00081750ffe) (w 0x3416c8027001e 0xfc023401d8036 0x5c404782bb1632 0x1b5c000801d14f6)) (q (w 0x6c16c8027001e 0x1040064001801a 0x20e2000c01b0002 0x36382870b0916) (w 0xc2007ca5f0e85 0x25aa00dc1250306 0x208200ec96103a2 0x3e43af40278272))) (q (q (w 0x1c004809e8063 0x11e2f6896e807f 0x17c2024ca390e05 0x118401c404b877e) (w 0x13e171879a8073 0x23ca028c6490a21 0x103c3b5405d8892 0x226124809c810f)) (q (w 0x8e401f83ff1419 0xbe03c802e811f 0x1f3a04ec36d073d 0x1efc31540a383ba) (w 0x1e042d8878715e6 0x1dc3f840ab8b66 0x2f629288ee815f 0x3063bd838b10ad)))) (q (q (q (w 0x37e19688010e29 0x1b82070c4d31495 0x7743ab40e9940a 0x3de1b9877081df) (w 0x21ca081c22b12c5 0x17140f2410990da 0x446198836e821f 0x6c208bc4bf1241)) (q (w 0x24c2fa411d9002 0x19545224125800a 0x82c0fd8913000a 0x1eac1268a530d6a) (w 0xd5c16a88c28257 0xcb44888213065a 0x304473866f111a 0x145c2364131899e))) (q (q (w 0x4f61a189151332 0x266c491802512b1 0x104c19640259332 0xa44cf41458686) (w 0xef40b9414d8d3a 0x8bc33c414f821a 0x53a0a8c9990686 0xee42fb4097812e)) (q (w 0xa74311874308ba 0x556310877f076e 0x4d42ec80c708b1 0x8da0abc6210c22) (w 0x13433c4167849a 0x144c14e404d8766 0x6b626789c28327 0x6ce11b8a5d0761))))) (q (q (q (q (w 0x4e40b141b58a42 0x6de2ba872482c7 0x1c920ddc2330dad 0x296c3f341bf8aee) (w 0x796000824d16b6 0x15dc212880d0e49 0x117422f87a483db 0x19ec03b86da83e7)) (q (w 0x82617082a08407 0x22e3b1808b090d 0x68413582650fe5 0x84615682ab0336) (w 0xd4c01580570bdd 0x1ba2015c0b30162 0x8440df40578002 0x4a41c880c88163))) (q (q (w 0xa943f980bf01ba 0x6840cd80f90586 0x1dbc2d987810162 0x90407c807502d2) (w 0x439186cd0d46 0x2ce220868d00ae 0x202a109c0f90d45 0x1d439187190482)) (q (w 0x1c7c05986b8842b 0x5ec0c48181030e 0x2ce415861f0eba 0x1e0441580b10e3d) (w 0x2c603a81690b66 0x133210dc5771055 0x43738717092e 0x4a41f980c88443)))) (q (q (q (w 0x68415287f301ba 0x2aa4191823b0ede 0x86c392822109a6 0x142c51781810d6e) (w 0x1d40b485b30c52 0x2cc41582c10596 0x76416185910c6a 0x32605882c70e3e)) (q (w 0x68c38c84cf1421 0xc8c11d876f0332 0x324020818b0622 0x57c05980b10582) (w 0x45403a80a71056 0x18c4144859c814f 0x125c15781c7099a 0x132c38c81a316d2))) (q (q (w 0x439284a30422 0x142c38f81d9043a 0x1e042bb80b30aae 0x61c35140b18c52) (w 0x2c406eca2f0193 0x1d40b485b3014e 0x15dc25140a79056 0x4a651780010996)) (q (w 0x2c641580b1145d 0x133425684c9066d 0x132c38c8b69092e 0x1c94251862f0bf6) (w 0x15dc3a485850b1e 0xab44ed85db017e 0x4160831d05c2 0x1c7c0ef81d5043a))))))))) (q (q (q (q (q (q (q (q (w 0x2cc51785570a16 0x96c5538322817f 0x2fc4d5868d04ba 0x1c0c03f821f024e) (w 0x16cc16b816902ca 0x20ac0538a2f0162 0x29e053861b0166 0xcbc2bb847d0e49)) (q (w 0x108c212854307de 0x11143cd84bf0f66 0x142c35182e90efa 0x3c406480b1945e) (w 0x2cc02b80a701f2 0xd8c053c82b0e3e 0x5ca0d0ca2f017f 0x15a415f41c79316))) (q (q (w 0x280c21181c70876 0xbe419182e10fb2 0x86c25184cb0602 0x20ac0ea821d0002) (w 0x29c05981a10d9a 0x84605f870e838f 0x894110c9d3055d 0x2da431685d10bbe)) (q (w 0x65c14b856d097e 0x98411d832104a6 0x71c2bb87250602 0x68c05386cd1056) (w 0x2cc02b81a10e32 0x124017422d8e3e 0x2c1e2870314be 0x49c09f816d0282)))) (q (q (q (w 0x5e434683050aee 0x20ac0ea81751416 0x84405f80a70d9a 0x71c12c822c805f) (w 0x86c1ef40a78166 0x684059882b1552 0xbc09480a682db 0x2cc05f882b02da)) (q (w 0x1cbc5b4402f843a 0x2ce42180a78eae 0x12ac197853f084d 0x2cc39287c1097e) (w 0x1e0431482af01e2 0x15c3ab81a30b96 0xb8414b8a930e32 0x8ec1308a2f032e))) (q (q (w 0xbc38f825304b2 0x15ac07c86e88167 0x10406e86cd0d1a 0x2cc05fc00102f6) (w 0x2ce11d802f04ba 0x172c3c082130555 0x15aa094c0750446 0x624366868d0426)) (q (w 0x1d7402b818702f6 0x2ce059823b005e 0x1d412087930d3d 0x1e4c37441298252) (w 0x1b3434680dd00ea 0x5b60c4817b0002 0x15c36681290d19 0x5ec0c4816d0082))))) (q (q (q (q (w 0xcbc0d24129830e 0x13ec38c859509d6 0x1edc31d8857097e 0x1a342ed83d9161a) (w 0x20c03a82ab0e06 0x1d743c980f900d2 0x1de20d0c057145e 0xecc2bb837d0012)) (q (w 0x2da419787250826 0x1d2400084bf0956 0x9840d182a90bb6 0x152c40f41a58582) (w 0x13ec27484970e4a 0x69428e851b01be 0x68c15485db0c76 0xb9c0cb80570e32))) (q (q (w 0x1e4381875d0522 0x68436681790d1a 0x1c7c51782e90d46 0x2cc19182c10252) (w 0x37e034802f04c2 0x37c0d0ca710995 0x28bc3ae821d0002 0x2cc19182c10252)) (q (w 0x1c6206fc02f04c2 0x37c3f681a30342 0x4a43ae8a2f00ae 0x87400083230582) (w 0x2ce0598261005e 0x84c2a482410e45 0x15c0c381890d1a 0x36442740df8d9a)))) (q (q (q (w 0x187c17c893101a2 0x104068c0b30002 0xcbc29e81bc8343 0xed41eb87030866) (w 0x1b3430187d50a3e 0x1c177817b0bc6 0x85c49882810dea 0x8740008197061e)) (q (w 0xa4c1838261005e 0x6960d080d10166 0xb2c03a86e70ebd 0x37402b868d01f2) (w 0xd8c00081890252 0x6942698261005e 0xa4c52681a101a2 0x65a068c0d10166))) (q (q (w 0x97412d87b7042e 0x20c03a87030d1a 0xa4c0d0ca2f0d9a 0x1c620d2c0d10166) (w 0x265418d81a3041e 0x15c517830705da 0x3c407c80b0837b 0x134c38c8689038f)) (q (w 0x2cc130802f1552 0x84606880570e3e 0xc6438c84d3032d 0x1bd44ca81bd0346) (w 0x69402b86cd0422 0x2cc149830704c2 0x26520d2c0d10e3e 0x134c0e441bd8442)))))) (q (q (q (q (q (w 0x1eb40de41c9945e 0x24c437a80d505de 0x15c18382610002 0x2aa42bb83de81ab) (w 0x1c640d180d5037b 0x69451780570392 0xa4c068871f0eba 0x28ba059c02f0166)) (q (w 0x297c22940d18682 0x356381870f00f2 0x28bc03c88170e05 0x65c40b8880834b) (w 0x15342a585330ac6 0xd82108ca2f09b2 0x86e38780490c0a 0x239411388010b9e))) (q (q (w 0x1a34517802f034a 0x1a3406a871e8443 0x42400540d59416 0xff406a80971002) (w 0x150420d840907de 0x2cc5ad82110ade 0x2aa4252849f145e 0x5d418e831f01a2)) (q (w 0x12fc5ad40d582f2 0xbbc2f1874916d2 0xc7c06a872504d2 0x15c183871f005e) (w 0x3560688aa90dea 0x1c6426787b90391 0x128a06aca2f01aa 0x426784cb0f82)))) (q (q (q (w 0x153c3b880488393 0x18a4256832f0ada 0x13b41b481a30b96 0x1c7c3e08725092e) (w 0x1c643ab85c90c72 0xc8c11d821d0392 0x15c06a8a2f05c2 0x3340754211805e)) (q (w 0x73c10485410812 0x12fc05387250a9a 0x72424f87190422 0x5d4191823b02ee) (w 0x2cc017821d05c2 0x35402b8a2f0e3e 0x15041fb822081d7 0x1582108c2530166))) (q (q (w 0x1b6038806d01ea 0x177c11382ad0552 0x2da411f862d0ba2 0x1a8c1088725014e) (w 0x1a340bb82c10aca 0x7f412981790646 0x127c38c81970346 0xbc25f84cf09b6)) (q (w 0x35402b8a2f0e3e 0x27dc38f407181d6 0xaa411f806c814f 0x177c3ab8227055a) (w 0x1a8c053863d0ba2 0xc8c34681770582 0x94c0bc81a3092e 0x132c0cb871903fa))))) (q (q (q (q (w 0x429284a307be 0x15c38f802f043a 0x1c407580d5145e 0x3c4299842280db) (w 0x1e340d2822680e3 0x159c03882ad0bb6 0x1a3416082110a96 0x65c12981790646)) (q (w 0x12940d180d1093e 0x35402b8a2f005e 0x1c6036872501d6 0x1c438c80e10261) (w 0x3ac517806d0e4a 0xc144c487b680db 0x1c0c03a81270d1a 0x3e4336875f0c4a))) (q (q (w 0xba431986a30dea 0xbc19182c105c2 0x155c38f850b0166 0x15c0d1806d0d9a) (w 0x1c651783df0e4a 0x4b4346817f0d71 0x3e43af862500ea 0xc8c16082e90d46)) (q (w 0xbc37a8057145e 0x15c0d1806d0d9a 0x1dba038c0710aee 0x1d402b871f038e) (w 0x29e03686cd0d1a 0x34635180f90edd 0x150c2a6864d0e49 0x1ae406880e50412)))) (q (q (q (w 0x1d405386f5033a 0x974129868d032e 0x68c038823b04b2 0x28bc38f80b3005e) (w 0x1c603686cd00ae 0x72407081310945 0x1d7a053c0010996 0x1c6403881a30342)) (q (w 0x8740178a2f014e 0x1b3402b86a301f2 0xbcc3e140b380da 0xc5c37a86b9025a) (w 0x3461838057061a 0x1c6403886a30166 0x28bc03686cd014e 0x2df2059c21d005e))) (q (q (w 0x1c6403880b305d2 0x35610e8a2f014e 0x3c409680b10de9 0x1a343af873b0d72) (w 0x173c2cb818302fa 0x45406a81a1044e 0x1c640d180710166 0x15c03686cd014e)) (q (w 0xbc10e871f145e 0x68c03a803080db 0x5ec02b868d0d9a 0xbc018c04101ba) (w 0x134c38c407180da 0x10403640a79552 0x4b407c816a8163 0x5ec35c86cd00ea))))))) (q (q (q (q (q (q (w 0x1bd402b818101ba 0x1c405380b10d1a 0x624183806d005e 0xc438c407180da) (w 0x1b401784d30312 0x9a424d871e814f 0x2c602b802f0dea 0xcbc05684330e05)) (q (w 0x10a425e811b004a 0x2c42bb88870946 0x87400084fb0a12 0x66438c823f047a) (w 0x16c431c802f0ebe 0x16d430185b30b52 0x1d402b80f902d2 0x15dc15a40ad8d9a))) (q (q (w 0x2cc1c080b08167 0xed423a839f065e 0x2b45cb851f0e06 0x16c42da86390c06) (w 0x3e43af81690332 0x4a438c828700ea 0xbac366823d047e 0x1f8c346803100ae)) (q (w 0x3740bd80bf0582 0x61c0c081890082 0x142c01780010646 0xc6053807100da) (w 0xc411d825d017d 0x592018c02f00da 0xd6c08e406d8156 0x92038c4e10652)))) (q (q (q (w 0x61c1754025843a 0x1aea053c0010646 0x1d436640ad82f6 0x165c3e140b18d1a) (w 0x4b417a85e50d46 0x2fe096865e8167 0x5ec058802f01bd 0xbe018875d0312)) (q (w 0xc60cd82c70559 0x101206ac3c10e45 0x2bcc31582c30612 0x1c9437a812f04d2) (w 0x155c27285750af2 0xc407c86b9094a 0x16cc3c387f50f02 0x1b3407c81690b62))) (q (q (w 0x6040c4802f0162 0x852018c6a302f6 0x1a8c34686cd01f2 0x6240bd80410062) (w 0xc34191403180ae 0x9a42bc86f48163 0x5b40db8057005e 0x15c35182cb005e)) (q (w 0xc439340dd8062 0xb2c393403181ba 0x37e2bc87fe81bb 0xcb2018c1870061) (w 0x3860e7861311de 0x2202072c25d0f6d 0xc8c10589a11066 0x146c1968565081a))))) (q (q (q (q (w 0x1404463877b0a3e 0x2784070819704a6 0x22d2075c02f11ce 0x180c1c4411584a6) (w 0x14ac32986510ba2 0xbc43089a1092a 0x1c6208dc753076a 0x75454386890f5e)) (q (w 0x15e437a82690236 0x15cc1e6870300f2 0x15c10e80010a32 0x3ac27f832b0a86) (w 0x8ec2a68725005e 0xa7c191825d0d1a 0x12aa08ec19712fe 0x1bd41978269082e))) (q (q (w 0x1c640d18579117e 0x47425f8563099e 0x3ac1958057005e 0x4760cb854d0e4a) (w 0xfbc25586270a59 0x1c9445f8423065e 0x4a413486f48253 0x133c38c81a30af2)) (q (w 0x15c01784bf0ac6 0x1c94075832b0a86 0x14004816e8253 0x46c54381f50f5e) (w 0x1e42bc86f504d2 0x14642b983cd0e06 0x1a3408e80f10252 0x1c94191823b04ba)))) (q (q (q (w 0x25fc0cb854d053e 0x150c02b821d0002 0xbc07584ff0656 0x6542ba85528237) (w 0x136c42a411d8656 0x3ac27f811d0236 0x46e57880eb805e 0x1af208ec08302c5)) (q (w 0x5d435c8a0b0266 0xcd4198811d0d9a 0xabc2ee86110b2e 0xc402b81a304d2) (w 0x4a407b87028253 0x176c3a484ab065e 0x15e437a8269055e 0x15c54987190346))) (q (q (w 0x3ac4bf811b097e 0x239c21d81b7005e 0x1e401940f7805e 0x7542f082f08067) (w 0x147c1918861060e 0xfc40884079805e 0x18a43cc84570956 0x8942e485cb0f62)) (q (w 0x68c01980790476 0xce099805704d2 0xf3408480630729 0x5e4019870306e6) (w 0x11c450585790dea 0x3d436681750d72 0x1e6c35180f901f6 0x13fc2ba87250942)))))) (q (q (q (q (q (w 0x1c6402b802f0656 0x12fc075897f1526 0x3dc078811b0062 0x4b4055403391ce) (w 0x25fc019856e80c7 0x3ac4c7403381d6 0xc8c10589a10706 0xbc280851f0ef6)) (q (w 0x2a03cc03304a6 0x10f4366809710ea 0xbc212842101a6 0x5e41f540978dea) (w 0x1c0c08e86cd117e 0x109407880970062 0x1d242cb84ab065e 0x1c944d385db0bba))) (q (q (w 0x15a42bc85750dea 0x1c640d180790582 0x4543bd851f097e 0x15c01982530a02) (w 0x28bc018875d005e 0x18c3e1402f8062 0x72c57981b68063 0x1bd40c087ff0582)) (q (w 0x28bc0c380570426 0x1e0401786d70c3e 0xce51783630b66 0x187c0c3857903c9) (w 0x28bc019802f0dae 0x74c0e68a9e80c7 0x187c126803300c6 0x5a2019c02f0dae)))) (q (q (q (w 0x6cc36680690426 0x41eb865702f6 0x934517818700ae 0xcc01786d70c3e) (w 0x1b34109804280c7 0x15c0c4817b0d1a 0x1c0c0198a2f030e 0xf5c0da403380c6)) (q (w 0x403480770e06 0x1b5c30f824d145e 0x25043c54063805e 0xf5c01987dd09c2) (w 0x6043818b970cae 0x1b5c30f824d02be 0x214203bca2f005e 0x8cc03b84930206))) (q (q (w 0x16cc3c082ad0332 0x624346806302d2 0x6045cb80570426 0x41eb81b302be) (w 0x187c1268a2f0cae 0x374381802f0dae 0x1de02b86a3032a 0x1e60cb8217014d)) (q (w 0x9343818b9700ee 0xcc01786d70c3e 0x1de517818102be 0x187c1268079145d) (w 0x1e6019802f0dae 0x8cc0cc80dd0559 0x1b5c30f824d012f 0x16cc3c086a3005e))))) (q (q (q (q (w 0x624346806302d2 0x37602b8a2f0426 0x6040b5812d0d71 0x84c0c4868d00c6) (w 0x25a075c057145e 0xc3437a80eb03aa 0x1b5c30f824d060e 0x16cc3c086a3005e)) (q (w 0x624346806302d2 0x25e02b8a2f0426 0xb04156819914f9 0x1e0403c80970f56) (w 0x1a3403181690b66 0x15c51782130312 0xbc36b861f049a 0x13a424a834681eb))) (q (q (w 0x3d40f887730e3e 0x8dc52281d5013e 0xb0415681990466 0x1e40ca80970f56) (w 0x1b5c30f824d09f6 0x18e40af8033005e 0x5a42d987810b62 0x84c0c4868d00c6)) (q (w 0x1dc1cb8057145e 0x7c404e871e80f3 0x18c0b485b50c06 0x93403c851f076a) (w 0x1a3401786d70c3e 0x15c51782130312 0x12740fd409780ee 0x2bcc0cc8725148a)))) (q (q (q (w 0x1eac0ca82c1055a 0x1bd40758307014e 0x16cc3c081d5012e 0xcc3ea806302d2) (w 0x147c1da8475065e 0x1b5c30f824d00f2 0x84c0c4868d005e 0x37403b8057145e)) (q (w 0x28bc1b18a2f030e 0x92c06a868c8067 0x18e01786d7049a 0x93403bc3630eb9) (w 0x215a03cc02f0dae 0x25e01980c114ea 0x1ad44f980df14a5 0x5e40b887a3012e))) (q (q (w 0x8d402086cd02ea 0x1b5c000807900ee 0x244a03bc033005e 0x1d0435a819105ce) (w 0x1b5c12680330002 0x1141914079805e 0x16cc3c082ad0582 0x17435180f902d2)) (q (w 0xcc03c84cf0182 0x1a4119819900ee 0xbc36b824d046a 0xb9c35a405d80ae) (w 0xcc01786d70002 0x8432a87ba80f3 0x403c8233046a 0x1d74019802f0dae)))))))) (q (q (q (q (w 0x2974210402180ba 0x11044d785730a66 0x9a439280330002 0xb041918aa90dea) (w 0x16cc3c082ad055e 0x8d40cc806902d2 0x84c010896b0466 0x1dc01786d7030e)) (q (w 0x8602e80570eba 0x9e43ae87bb0065 0x1b5c010805d0486 0x11043ae4079805e) (w 0x276019805d012f 0x2740e78613117d 0x65c000807914ba 0x1b5c01082470486))) (q (q (w 0x23a04fc033005e 0x61c220856f0676 0x1d7403b815f0002 0x17412182790496) (w 0xcc01786d70042 0x11040e74077813e 0x65c3ae803300ee 0x1b5c01082470486)) (q (w 0x73a03bc05d005e 0x1d7401987c10896 0x91c02e8243032e 0x1dc01786d70042) (w 0xd6c194809d117e 0x1b5c010824709be 0x1e402e8077005e 0x1bd401887248043)))) (q (q (w 0x3e401980b1039e 0xbec18d403180ae 0x5ec35186cd0062 0xc7c0c381810d72) (w 0x1d74010820b04f2 0x9a405f87908063 0x2ba02ec02103aa 0x137c1a1870300c6)) (q (w 0x184c2b98a09117e 0x7c438f81890d1a 0x73c392805d0dea 0x84c55e832316ce) (w 0x60435c817b0d9a 0xc43ae8057030e 0xbc36b80210066 0xc7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(1,23575750664013640577925126),(6,599233709661082659456545456166),(7,927820696666251352),(11,10847144907794660253719),(13,534850550051423518200377278598),(14,1040455770481967273),(16,1392769),(18,8523413689381267243055),(19,12765628829252417183775),(21,370242004575354647058443463326575081144330),(23,1056815),(24,131955892396161),(25,2031745),(26,5301985295),(28,576514082577047581),(31,927828394523099279),(32,16712081633),(33,1288072926217814033),(34,9187564043223831085232),(35,70370824765454),(36,15705161803),(37,576514084792033297),(38,1053956125547126926),(39,136905573703833),(40,111228776039627134098743344),(41,5760432126539666074735619711574022),(42,10478164998020038598675),(43,54),(44,576527279736946744),(45,9150675063626660593871),(46,38992100699451360746381334),(49,1080985421100810369),(50,16241516679),(54,53196979079923253549154326),(55,10067058771),(56,74962293200720958181728424),(57,12322888955985366491143),(66,75263602223813447824556171),(67,9187559539076595622088),(68,1121528812326477993),(69,106391228158827087423873112),(75,136905305563265),(80,1053939631262097546),(81,4722848401019082498074),(82,136905439699145),(85,86746921329209985479163926),(86,123707272380446),(87,32341717509544538890485777),(89,45941358108882076480823325),(90,1504261104783188038),(94,1121528812863561843),(96,1121528813870227632),(100,1843224),(104,851279838194163737),(112,1121528812863586485),(114,132506990534801),(116,8634112154473641828406),(118,1121529362283692178),(119,91277847448039477437923375),(128,14295441555),(130,75264524651106718908276895),(133,111226488611836796655640624),(135,14905446625006609326090),(139,1612416773058781282),(143,1080987069696835665),(146,8486434621845811880075),(149,616566985978863314984836186287),(152,1121529914053157040),(157,102814874558598),(158,8892371099300633428145),(161,1288131758478581782),(162,1040448076048302222),(163,123709286916303),(164,932332543839166598),(165,842260551895761030),(166,56523739143564526183628935),(167,102265252855943),(168,70730683861145187517816970),(169,15090724712026491559950),(170,1837539023221547033),(171,70373710487571),(172,16309264590),(173,10552375358860546007062),(178,157232243359766),(179,132502896558222),(180,157232243326990),(194,15034196169),(199,222104838832168),(201,240187269024894923367306575878),(212,74962256293718159898493070),(213,10469236763),(214,9187564044875917033643),(215,1121523315976298665),(216,74962293200719307437891782),(218,72845455409661261185933454),(219,1925234),(221,96768433111086),(222,136905372442811),(223,1532018),(225,1558374127755821082),(231,136905506881717),(240,17531121683048928624328710),(242,9150670556728565031064),(246,65288894017083862837682214),(249,213311766110280),(251,70372703854614),(257,7600878292668978028559),(263,1121528813870096557),(265,83566574952471),(268,131951059804241),(269,15828360380714727899183),(301,1121528812259319953),(312,1585329197751697425),(314,1080990362527006776),(316,131953811882113),(317,70372703854606),(327,14496981139),(356,11437526291494759424041),(366,1058460275534192779),(382,10469466139),(414,127008090218646),(419,127008761045127),(426,130567825837508035028238344),(430,136905439715529),(434,4722848400468722704410),(435,8892371093803075444872),(439,3099408829990284967942),(444,9187320818606443659406),(447,70375254368282),(450,1121528813870080169),(455,133605159592083),(462,1558298802887548957),(463,1504246261309063182),(465,12322780866295170981919),(475,1585337444088799309),(482,133054799724679),(485,1558304300445458443),(489,1085496166949920910),(490,116562259992721),(495,136905439977641),(511,134706416476306),(535,8855473062466562695215),(551,4722830383870988599310),(555,190221686226970),(563,1837521980522823709),(565,96768432914478),(567,70730425516612727025139738),(568,15034196124),(571,136905439895721),(572,3440768),(573,8301854575173032886406),(576,1053969321230467279),(579,1585337444088905816),(580,1585337444088905808),(588,8195009592078595304595239553302568),(602,1585333595798102089),(605,1288116365316718639),(611,13208413748962376736809),(617,132506856513705),(625,9150666051479267508390),(638,576519582752784426),(696,1121523865061097589),(702,3473536),(706,213856219643910),(708,216055242899462),(709,213308745809960),(710,222652312666118),(711,224851335921670),(713,576491542320398358),(715,3514655),(716,3547451),(717,3383424),(719,9187564045974489211056),(720,3481873),(723,1558364228393074714),(724,3449113),(726,3514653),(732,3547423),(733,3539072),(734,1823983689688825871),(742,9187564045425672847533),(744,3547439),(748,70370824765462),(751,3547447),(755,87421510336535),(760,70375254491216),(763,224306009833544),(766,74962293200719307437867208),(769,3481935),(770,3514703),(776,3514715),(777,136903694917813),(780,69519950035413761118060678),(784,3506304),(785,70375254491224),(786,2066283055127776673814),(788,3449191),(789,11585073225236054728730),(795,1121528812594897041),(796,3416427),(797,3481963),(799,1010267275345448851108805279782),(802,132503769120814),(807,3449203),(810,1049465169229701254),(812,16174686254),(817,113810125045895),(818,1053956675907190982),(821,576524531696025650),(824,70370824732686),(826,9150269686871960772624),(828,1053956125546889354),(848,3394534208924291514397),(854,1008892084880662555),(858,8486322025807343861928),(866,70374918864922),(871,6715398548333900587023),(873,69519064483545852848431127),(874,9150638968851158327395),(912,9150666047626010296409),(916,14832836817),(920,9150666050929376960608),(921,9150621011629736509529),(922,8855473083357954695207),(923,1008908577555079195),(925,1288055334031802385),(926,113252852031503),(928,8597218666330316988586),(929,70375254458448),(930,8855473062466563088465),(932,3481959),(933,4722884455657577693222),(936,67705601859081566370914326),(938,977397681265098894),(939,11142297321521979711530),(940,1080949679992873053),(942,16107962497),(945,1585329197751664657),(950,74962256181087484129321052),(952,1085484072322023622),(953,74962293200719305290121384),(955,10551974489564368805902),(957,1121528814205984944),(959,3514721),(960,3449143),(963,3416379),(964,1288059732078338073),(965,127007553347786),(966,3481903),(967,67705712620638843091812430),(968,1288061931101593622),(970,4722830383871055749134),(971,4722884429266077171738),(972,1558296054108479517),(974,842269349062525062),(977,932341891634380959),(978,213310893555784),(980,932341340804694166),(981,132503769120943),(984,3416411),(995,8633787858466026315806),(997,842269899086880907),(998,576487143736950822),(999,576493741612023834),(1000,871584748658467005222938746972),(1002,9150670557827942449320),(1004,1089987120515678387),(1005,871584749913088801013112774748),(1007,72543814295617704243101838),(1008,4722884429816101527578),(1009,1116994424628682904),(1010,132502963200105),(1011,1085496168627437740),(1012,8892384587557446713513),(1015,17833685210871661313736710),(1018,3416435),(1021,106394622638973023098503265),(1023,1085469777127088284),(1024,132505379938511),(1025,13208332681418425950255),(1026,87421309042826),(1027,70370824790030),(1028,8486322025257252274310),(1032,11437445227251558137903),(1033,614088990243111152396971270282),(1036,1085470876437438617),(1038,8855446057364291846193),(1041,14496882823),(1042,10552551020138882097206),(1043,108862054252691),(1047,1085494515534741673),(1050,9187577558973267247304),(1056,1085496168627699915),(1063,136904298872982),(1064,130307833176236),(1069,132502963167313),(1076,127007687565462),(1086,114363102478471),(1088,1035946675645563080),(1092,13208413754460270772294),(1094,1121530463808970968),(1101,128105722544297),(1102,127008090243279),(1103,1121528814205984976),(1110,12617908281),(1112,792729753094414482),(1118,14496194631),(1119,133055404212422),(1122,136904701657289),(1123,132506990485680),(1124,132506722107537),(1125,127008089751687),(1126,1089975025887764626),(1128,14496194583),(1133,87421308977286),(1134,8560329705972183711912),(1136,136904701452438),(1137,127007485771918),(1138,9187564032779745624237),(1139,16711885004),(1148,1585329197751697487),(1149,1612416766616059942),(1150,108208048433055081739894822),(1152,134706416484541),(1153,136904701575337),(1155,75264561576132710451806408),(1158,102816686669997),(1161,9187564043773251289260),(1162,127558852821199),(1166,12322934001327489499150),(1172,1121528813870244045),(1178,3394534208372656488462),(1179,133055471313042),(1182,127007485812883),(1194,118760544723082),(1195,9150404799261513031734),(1196,113809520967815),(1207,157232243359758),(1208,157232243384334),(1215,16711622828),(1220,130304208887976),(1227,1914089222441812010),(1228,127008761307302),(1229,8523413689381267292294),(1235,11437499272096421175334),(1236,79167991570447),(1239,136905573990589),(1242,127008760782983),(1243,7600842272124269838470),(1250,8486511180284925698087),(1251,1121528813870399654),(1252,12482502683),(1254,111225898279992691517685777),(1258,164378196393990),(1259,13208386729564038815782),(1261,56826413423925238221193362),(1262,8597034021494373867689),(1263,8892118868581690892434),(1264,136905372663977),(1266,10469777501),(1277,9187519004479986278547),(1281,56826413423925238221193367),(1285,15033663581),(1287,1040455770549117063),(1289,96768768532615),(1299,73148498561853053369696456),(1308,15704121419),(1316,8486443636193032790150),(1320,128104850071694),(1321,1121528814071316649),(1349,136354877808745),(1358,1630361895557521450),(1364,12685107368),(1371,102816686661805),(1372,134706416476340),(1374,136901815558313),(1377,15089576277628300705802),(1386,1085481873164337325),(1393,114363102224523),(1397,127005338452137),(1398,1121529363692978356),(1401,11437499272096421175318),(1414,132506722099345),(1419,1751930493697449994),(1420,132503299317935),(1435,932341891634348167),(1436,96768164479022),(1442,8265136755452319170704),(1443,1080949679992332315),(1448,837769589873172507),(1453,1085496168627544240),(1459,98967926169768),(1460,108203104088588605979025455),(1462,4169446089251277217809),(1467,1080963428250927248),(1478,136349643186265),(1483,72846488427326089177825432),(1494,8117396149881932038292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x51c1da80af0e05 0x1c7c30980630926 0x1c9402e86f503e2 0x2af41918b67039e) (w 0x62434681810d72 0x840bd86cd0426 0xcc3ae8031030e 0xc602b802f0dae)) (q (w 0x4641b8850d0055 0x125406d84ed09d2 0x20d41fd84bd0832 0x2cdc200854b0016) (w 0x1c0c0a383d10752 0x1a3411b806916da 0x99c0f483210312 0x16cc2d486390166))) (q (q (w 0x18940cc85b50b42 0x1c8c02e87250582 0x84c35187910b62 0x1b340968057030e) (w 0x7540f5871f02f6 0x1d7401981810d72 0xc413c81e70dea 0xed401786d70042)) (q (w 0x1c92015c75d0926 0x84c015805d02b2 0x1ae40f386f500ae 0x1b3401882790302) (w 0x1d740c3802102f6 0x1fba02ec02f0dae 0x1c62031c19f034e 0x24d41b880630902)))) (q (q (q (w 0x123c02e823700d2 0x18940cc802b08b6 0x1bd438f812d0166 0xc840fe81e703d6) (w 0x84c01882c104f2 0x60435c817b0d9a 0x1b5c3ae8057030e 0xae01081d5005e)) (q (w 0x18c2a083ef0795 0x1ec439282f504c2 0x18942d880ab0f0e 0x1bd40fe81d502ca) (w 0x1594160871f03ce 0x1dec24f87190a36 0x3e40f5824d041a 0x82c3d582e90d46))) (q (q (w 0x15c01786d70042 0x1bd409c80330056 0x8401786d703ce 0x278414f81968063) (w 0xcc4bf83230ade 0xbc36b802b049a 0xca018c03100bb 0x82c02e4063837a)) (q (w 0x22f4297405d8042 0x175c3a487f5094e 0x9a428d84bf0bb6 0x125c02b81e70dea) (w 0xb844c4877b0e32 0x7ac38f824d157a 0x1b5c02e87ab12fe 0xcc0158021005e))))) (q (q (q (q (w 0x8dc0118a4880ef 0xaa40788199084a 0x15c134807715e6 0x1dec463851f0582) (w 0x26244bf81e70dea 0x9340108abd05c2 0x1b5c015805d0f56 0x1862011c033005e)) (q (w 0x1b341c789df1046 0x401187250062 0xb844c4877b12fe 0x8402e8abd0f56) (w 0xac01786d7049a 0x167c3d540238066 0xbc36b820b041a 0xae01180210066))) (q (q (w 0x4c42bb897f0255 0x1d742ba824d0056 0xbc36b80010882 0xd52018c0230066) (w 0x14c1b7802d0662 0xfc4381868d00e6 0x4140bc83b50266 0x147c02a86a10f32)) (q (w 0x13fc35c8a0b0d9a 0x1c64095831701a2 0x1143518197097e 0x111447383df1226) (w 0x166401184290002 0x18442d685e30c06 0x1c9413482ef0bca 0x840ea80570062)))) (q (q (q (w 0xc8c03186f5060e 0xbc36b802b12fe 0xcc04b80330082 0x93404b40218046) (w 0x1b5c01980230042 0x20c0234021805e 0x23ec2b940238042 0xb601a87028057)) (q (w 0x154a017c5410e49 0x149425140318a4a 0xd629d87248067 0x121a020c5250505) (w 0xfdc39240478042 0x156010848880a7 0x1c9202ec5250aa1 0x8433840638a96))) (q (q (w 0x1de010862280e7 0x22fa03cc0210b25 0x842cd408f8a4a 0x27601085ba812f) (w 0x188204fc02108f1 0x842be40a78042 0x2be01085d88157 0x292058c52506b9)) (q (w 0x843a140a58a4a 0x2fe29289068167 0x1d2a068c5251201 0x844e640d58042) (w 0x37601085f081b7 0x1f3206fc52508ed 0x843ca40eb8042 0x3de010837e81eb)))))) (q (q (q (q (q (w 0x1f4207dc0210f9d 0x843ed41038042 0x42601087e0820b 0x1fea02dc52500b5) (w 0x8402c41118042 0x45601081f680b3 0xf12032c52500c9 0x8422741198a4a)) (q (w 0x47629288cc8237 0x1c92094c0210d89 0x14941ef412b871e 0x4c601083b6825b) (w 0x1c92099c525144d 0x843a84147839e 0x58e2928ab882b3 0x201a0b5c0210f2d))) (q (q (w 0x8427e416d8042 0xe6010803882df 0x3b20cec52515d9 0x149449b40ed8a4a) (w 0x84292800c833f 0x3e010800e801b 0xffa0d0c0210cd5 0x843b641a58a4a)) (q (w 0x6ce0108364834f 0x1420dec02104f5 0x8405140518042 0x71e010846e8147) (w 0x552025c0210095 0x14943ec41558042 0x55e01081568393 0x22a0e5c02103d9)))) (q (q (q (w 0x1143d540218042 0x1c0a64045849a 0x2d6a045c095021a 0x15e41268aa913ba) (w 0x5360c887e8812b 0xde4058809b07c9 0x148428d81e50716 0x5340bb817902f6)) (q (w 0x15e412680950f56 0x25fc0f387408163 0x73e1268001099e 0x1c3a0e9cb8d0e1d) (w 0x204c04b86170206 0x6fc05881cf1416 0x5e40bb80950f56 0x1f2c2bc817502f6))) (q (q (w 0x69c3874095849a 0x1ea409288da8163 0x282c05841038116 0x5d404a80010206) (w 0x37438740b182ee 0x16c08f81a79416 0x5e40df80330162 0x5ec04a857902ea)) (q (w 0x47c0ba81a68163 0x73e04a817b02f2 0x2c0a287df0109 0x5e446280df0686) (w 0x40c0bd81070066 0x73c04d87a9037e 0x404580950162 0x22c0a540858af2))))) (q (q (q (q (w 0x265a042c085027e 0x2202045c0ab092e 0x13c438f40958266 0x38e071815c8163) (w 0x40e4e382290359 0x13aa073c0e702b9 0x13ec055863b0092 0x12627880b103aa)) (q (w 0x2c635789710d85 0x125c3e3816d0d61 0x16e43a480b1094e 0x2624071809d0156) (w 0xcbc1c988510112 0xbec181800b00d2 0x1f9c25f887d0136 0x6fc0fc83af0456))) (q (q (w 0x1dc41e68ae303f6 0x834284832b070e 0x1c2044c4f10092 0x7ec17d80891136) (w 0xe1c1d7822b0fce 0x14241e68ae303f2 0x54410684f10092 0x7ec0fc81bf0066)) (q (w 0x13c428483cd15c6 0x8342838049041a 0x61c109404989e2 0x22626089d680e3) (w 0x1ca058c2690365 0x16e404e40e380d2 0x52e03a80f48267 0x5460c881e70d69)))) (q (q (q (w 0xaa20c8c3b501b9 0x1aea00bc2ab002e 0x20120e7c6d9037a 0xed405941e9820e) (w 0x52e120814a83d7 0x7b603980690765 0x2ba071c0e30761 0x15e407881f59392)) (q (w 0x7c33c41f78d9a 0x7dc20f80d30016 0x1360268808803f 0xdf436680f103d9) (w 0x106c20f808f0656 0xed433241ed83ee 0x44c0be8a0b02b2 0x23c19581ed000a))) (q (q (w 0x106c00080d301e2 0x23e36681f7083e 0x3c40714159837e 0x56c02686d681c7) (w 0x29c039859700d2 0xd448a404d800a 0x134049814506be 0x56a01ac05307aa)) (q (w 0xf5401a86d70266 0x7dc078815901c6 0x107c04780530d9a 0x11ea01ac01f0002) (w 0x34c000801f000a 0x7e0bd8005806a 0x19ec353846104e1 0x1c3a01ac6dd0dc6))))))) (q (q (q (q (q (q (w 0x6441d8404d803e 0x282c20f800502e2 0x1400f804d02ea 0x6dc24f802e800b) (w 0xbe1298ad4803f 0x452981ad0381 0x23e0a68772809b 0x24e44e80050679)) (q (w 0x38e49480d391ce 0x93402285cd12fd 0x24c394878a808b 0x24c21c87548267) (w 0x4dc4b741598686 0x3cc561415b80fa 0x6fc2bc803281e7 0x6b6473857282e3))) (q (q (w 0x7ca0e0c2cb0d95 0xee40ad81ed962e 0x29c05980770b2e 0x7e60c1811e83ef) (w 0x7ee049844500b5 0x1c6a0fec0010dc5 0x1d640234209892e 0x82c037839c8417)) (q (w 0x185c30886b30e12 0x5ec0838097014e 0x1c4db406f82ea 0x41c09f81730012) (w 0x1e03786f1010a 0x1c4c39a81cb0e35 0x82c214833d0af2 0x25c30b800702ea)))) (q (q (q (w 0x1b5c08387090546 0x7f403786f1010a 0x2d1c057400782f6 0x1c400386c70302) (w 0x1be0fe80070d8e 0x21a20e5c0011049 0x1ffa0cfc093033e 0x2c433e414d829a)) (q (w 0x25bc39d86cf0d0a 0x7f636b80a70b2e 0x2562106c26b055d 0x8140f040998132) (w 0x8161b68a9d09ce 0x84606088e71119 0x1dfc0ad84b503d9 0x66415441ed8b2e))) (q (q (w 0x75419182330582 0x179431582f5060e 0x163a109c2690bba 0x441f985f706e2) (w 0x2bc09480f708ae 0x29c308812f02da 0x20409a858e82db 0x5540798073015e)) (q (w 0x3ce053859702b6 0x8563d2842b00ed 0x2c5c0fb842b0f49 0x886053859702b6) (w 0x1b5a116c5890bf1 0x18c00f422f8462 0x23436b401f80a6 0x18e12786d680a7))))) (q (q (q (q (w 0x4a605788d10251 0x166059885b00b1 0x1084160832f0055 0x160788005055a) (w 0x352015c135015d 0x5ba009c013002a 0x1b5a00ac03b007a 0x79c36b4231848a)) (q (w 0x16611d805883cf 0x2ca0a8c24502a1 0xe43534233878e 0xe6422b423d8db2) (w 0x8f436e423f81ba 0x1b6425a8220847b 0x29c3bf81310de6 0x1c9c0f686e88443))) (q (q (w 0x165c4b780af047e 0x88437641ed814e 0x9bc2de85d48443 0x90658b858a847f) (w 0x5a20f1c9d503c5 0x4e40f6416981fe 0xec20f6c0a70c22 0x26436b42459002)) (q (w 0x20604081688133 0x84447381630845 0x110c05e40c18182 0x6040388142817b) (w 0x1b620a1c0a70b2e 0x165c0a186db0396 0x9a0a1c001014e 0x29c308842307de)))) (q (q (q (w 0x1114351402781e2 0x5a4013870282d3 0x4540db80f90e3e 0x7b438740278dea) (w 0x50c38181cb8002 0x88437541ed804e 0x50c00081f503da 0x60c1014027804e)) (q (w 0x1b6407981bd0d26 0x9c079c6dd0db6 0x1a8a013c1430002 0x14b42a1856f05d2) (w 0x193c0b4842307de 0x9a407c80f1013e 0x7b6013811502d3 0x19f40aa81830d29))) (q (q (w 0x56c01580430b1e 0x3b2021c0a70b2e 0x108c465801b019a 0x10a447082e91206) (w 0x3c407c81f70d2a 0x1bb437580810086 0x29c2cb814303da 0x2c400b401b804e)) (q (w 0xc2c0c682c50932 0x72c38086f70072 0x16242c685e90b86 0x4241008037162e) (w 0x129409c81bd02d6 0x9a404f864f0f02 0x50c08a80ff01fa 0x85200bc01b004e)))))) (q (q (q (q (q (w 0x884015858503e6 0x12d4098808102b6 0x5c37986ed0dd6 0x29c30b85970036) (w 0x5e0a18001012e 0x50c00b800101e5 0x238c03481bc802f 0x7ac39b401b81e2)) (q (w 0xd0c0ac84290762 0x1cc05780690126 0x24c21d8144804f 0x5c00d80268057) (w 0x68c38c40178dea 0x64c0be86928037 0x5fc33d876300d6 0x45407b86170022))) (q (q (w 0x57c04b823d039e 0x45a886e30e1e 0xe40be86b8804f 0x2bc07c870f0d46) (w 0x78a013c0270272 0x5ac07e80370402 0x162a008c0110212 0xe418540438592)) (q (w 0x108c0b188348073 0x8ca035c3290c26 0x45a840b18862 0x208c2b487d4819b) (w 0xc1c32a8a510f56 0x75402480fb0a36 0x25bc0348235046e 0x93400080a70b2e)))) (q (q (q (w 0x3b60138139002e 0x2361ec808d0369 0x3ac2f482070071 0x98c153807b162e) (w 0x6cc05180af12de 0x77405385970272 0x39436d40398dae 0x13ec066802303fa)) (q (w 0x1b7c36b81dd0116 0x5e00080170072 0x25ba066c0390199 0x165c062828b047e) (w 0x29c0d980a3015e 0x1b5c01c8017019a 0x5e013871f01da 0x84c2cb801112dd))) (q (q (w 0x87400b84e500da 0x6dc09c8027049a 0x4600086e9002e 0xc8c12e80430d15) (w 0x87c4d382c1051a 0xc1c39d896f162e 0x165c3c081db03ae 0x29c04f816b0212)) (q (w 0x9c36b816904d2 0x4e405780110272 0x43748017036e 0xd3419b40118e1e) (w 0x4600886f4802f 0x3fc07e822d066d 0x7fc2c6810e804f 0x58408d80f50076))))) (q (q (q (q (w 0x247201cc0fd01fe 0xee03e896f007a 0x4201ec00500d5 0xb2c156401180e2) (w 0x400886e88087 0x2a408d401183ea 0x53a035c1dd01de 0x44366406580ca)) (q (w 0x86010820a80db 0x1f64f2821901b9 0x24e21480930e65 0x1b40ba817900f9) (w 0x282c023407d8e1e 0x2e34051c0a70efe 0x2a6036817502ee 0xb7417e81e90b4d))) (q (q (w 0x18444f280dd076a 0x28c37a8429014e 0x59a066c06d02ea 0x2bcc37a40e58136) (w 0x1034078856f0582 0x10a44408095084a 0x5e404e800f0bbe 0x2f403680650692)) (q (w 0x6dc066807d0152 0x13bc0c8889e801f 0x11406f88dd13ca 0x3c0db80a9099e) (w 0x1f4000806d02ea 0x11612687a2801f 0x4126809b0369 0x19d402c868a80cb)))) (q (q (q (w 0x2cc0ee806b0eae 0x138202cc09d0ba2 0x26c0f2814d07a6 0x2e3402c406b849a) (w 0x1bd403586d70e32 0xa421d842480b3 0x19402688011426 0xa612680e5008a)) (q (w 0x2da4045823b0fc9 0x1b5c38c81dd01de 0x1c7c37a80590052 0x5d40bc817700fa) (w 0x18a404e85d100da 0x1c7a014c00f013e 0x5e40bb807d00b2 0x3e007806d02ea))) (q (q (w 0x94c472827f003d 0x51c00081970256 0x3741da842913c2 0xa400789e500ee) (w 0x3e036817500fa 0x2794346804b0e05 0x1b40bc8175003f 0x24c051400f801e)) (q (w 0x5d40bb800f094a 0x3c03e80e300da 0x1b40ba8179003e 0x92c36b400f8e1e) (w 0x3c0bd806c803f 0x1160f886d68053 0x1b5a025c1b90dad 0x7bc36b404d8472)))))))) (q (q (q (q (q (q (q (w 0x19611586d680b3 0x1b5a035c2290dad 0x202436b406d8486 0x22e10e899a80fb) (w 0x1b5a04ac8b10dad 0x2c6436b409b956e 0x2a610e8b768147 0x1b5a059c1af0dad)) (q (w 0x206436b40bd868e 0x28610e80a0819b 0x1b5a06fc82f0dad 0x283c36b401d803a) (w 0x39609286d681c7 0x1b5a076c79d0dad 0x54436b40ef8352 0x3de08186d681e7))) (q (q (w 0x2072042c0850dad 0x2bac36b40fb843a 0x23604686d68207 0x2b2007c00f00ad) (w 0x4008800f0052 0x68425f8570801f 0x108c19783ef0956 0x177c15780f1084a)) (q (w 0x4604f8629013a 0x1c4a014c0630119 0x23ec42040578412 0x200412283af065e) (w 0x34c193802a80c7 0x23642083ae8057 0x3a056c32f0761 0x6fc00740d385da)))) (q (q (q (w 0xe6c0a984668213 0x222437486cd11f2 0x185c24b870302de 0x1d2404e85b9012e) (w 0x1c8c38c80b10156 0x14c11d810a8163 0x2240cc804d0376 0x30c00a81e080a7)) (q (w 0x8bc034896f00e6 0x66400c823b03fe 0x22444486cd00a2 0x25c32184970982) (w 0x2ac3a4809d0b72 0x1c8c058871901a6 0x6613b800e802b 0x3a058c30d001d))) (q (q (w 0x15e400740c38626 0x116022800e821f 0x3a08ac141001d 0x4fc00741258606) (w 0x4c6188800e8257 0x3a09cc305001d 0x79c007413f85f6 0x16602c800e8283)) (q (w 0x3a0a1c30f001d 0xc54007414585fe 0x536486800e828f 0x3a0a7ca03001d) (w 0x26c007415193b6 0x54e554800e8137 0x3a09dc13b001d 0x3940074155870a))))) (q (q (q (q (w 0x3b6076800e81cb 0x3a079c0f3001d 0x5c40074085810a 0x5660698204801f) (w 0x14ba01cc0d30071 0x3f406280c701d2 0x31e36a8716818b 0x74c16f82e5032d)) (q (w 0x34e39382c104ea 0x7c391810b0e31 0x1c9c06983230476 0x1c3c0a080970c86) (w 0x5fc08840d3827e 0x42e35c80e982fa 0x1c3c39180530e31 0x190c393810f0e3e))) (q (q (w 0x14e0558749012e 0x25c30b80150215 0x43c38f870f0e4e 0x5608480d300a6) (w 0x2c2228101017d 0x3c404c80538d46 0x2742dc80730eee 0xc228827081a7)) (q (w 0x1c7c24b801302de 0x1f40ea80970c2e 0x34c0348679068a 0x29408780e5072e) (w 0x1c643748137026a 0x3e402940038e46 0x59407886e90132 0x16e407280a50006)))) (q (q (q (w 0x42400a86cd013a 0x2040ab81588007 0x1c0c51c84970076 0x43c39187190e3e) (w 0x29c302809d0b72 0x1b3437480ab0c76 0xe38780030212 0x10c4215816d0d71)) (q (w 0x4c439389e500ee 0x196438f808f0c8a 0x43c00186cd01e6 0x25fc0a986448027) (w 0x42200ac65914a6 0x52009c70f0026 0x43c001801301e6 0x45c1d840038002))) (q (q (w 0xa009c497011a 0x1c43744003810a 0x60435c812f015e 0xc8a001c6cd0006) (w 0xee08e80410522 0xa020c0d70349 0x16c001c001010a 0x424029c10f0066)) (q (w 0x4140fc805480b7 0x1dfc38780e913ca 0xab202dc05b014e 0x3bc0cc806b115a) (w 0x2742ef807300d2 0x4fc36686e900e2 0xc087803300b6 0x740a9405b8212)))))) (q (q (q (q (q (w 0x16c09c800f00fb 0x2060a2805b8006 0x47c02a80e91415 0x1e240e040558e1e) (w 0x1ae406486e90552 0xec00f80550302 0x29c3bf859704c2 0x152046c09d0bbe)) (q (w 0x26c3f181870306 0x1dfc0468019032e 0x66402d8053014e 0x40c087803309c6) (w 0x16e08480810006 0xdf4033813301cd 0xa45cb83cd1002 0x1640a080450006))) (q (q (w 0x5fc0d340298092 0x572033c3b507c6 0x62c1f28b45071a 0x20424889548103) (w 0x19c01f8b390966 0x147c07180ed0052 0x334268829b0092 0x65c0a987e70646)) (q (w 0x16c00184d30cb2 0x11401980590282 0xc06f81528053 0x166014805b0272) (w 0xd9c400802f0659 0x48c238803f0832 0x4840c3817d0306 0x32c0cb805d05d6)))) (q (q (q (w 0x28c235832301b2 0x37c32c803b02a6 0x164014800300b6 0xbe09280298212) (w 0x15201dc0cf104d 0x1dfc00f820300e2 0x25bc034846b014e 0xbc0148127015e)) (q (w 0x1b3402980a70b2e 0xc49e809480a7 0x14c09e8029005e 0x15608780330006) (w 0xec25980b91191 0xc04a846b0376 0xa42358095007e 0x196402a8053005e))) (q (q (w 0xa6000810900a6 0x4fc017c2e10645 0x11401980b3032e 0xee01481410006) (w 0xa401d80650055 0x7c08f402b8006 0x14438d86fd016a 0x25c38786050c86)) (q (w 0xfe022823b014e 0x7c06487890ced 0x165c321870301b6 0x29c04b86cd0dd2) (w 0xfc03781810476 0x12f425f832f0056 0x3b401d806b0972 0x7e00180450066))))) (q (q (q (q (w 0x11401980bd0005 0x7ec089401f803e 0xc007802b833e 0xa44fd809a8077) (w 0x740cb80330006 0x7c001810f0066 0x2c409c403f8076 0x7c01d803f0032)) (q (w 0xfe09881508077 0x57422d80770e1d 0x11042148061008b 0x51c014842311ce) (w 0x4e40a781c90196 0x7401f8197028e 0x7c001810f0066 0x14635681c6807f))) (q (q (w 0x7242118429008e 0x1b340a98139029e 0xcc00e803f1416 0x29c3bf801f0006) (w 0x1f201fc03b021e 0x213a023c0030066 0x11c09c814f0392 0x43c00f8029007e)) (q (w 0x110402f8044807f 0x15bc214800b11ce 0xa5414b82910052 0xfc06181390032) (w 0x1dc0284019803e 0x10a42208a0b0d9a 0x4e414b82910ade 0xfc00c810f0162)))) (q (q (q (w 0x6600f80290076 0x43c019893d0055 0x11aa015c0190006 0x165c4b7806900da) (w 0x740cb86cd014e 0x49c001810f0066 0x70a00ec01f0032 0xee05386111416)) (q (w 0x213c3518041009d 0x2bc07880f90076 0x43c37486cd024e 0x64015801d0276) (w 0x3c4da40198052 0x7c00c804b009a 0x252007c1090006 0x8c4060814f019e))) (q (q (w 0x3dc0aa8197041e 0xc08781090066 0xc0ca80148007 0x4014800f021e) (w 0x26a41134003810a 0x1e3436686e90036 0x6ac094400f8156 0x1c3c50580770852)) (q (w 0x1b34007818902fe 0x2da2007c00303aa 0x1c8c38c871f1516 0x5605587490dd2) (w 0x1a8a00cc003021e 0x1ba436686b90f12 0xc8a00ec1310306 0x1c6200fc2e704ae))))))) (q (q (q (q (q (q (w 0x1e2014c6e91022 0x27c3c082a90da6 0x53416080288057 0x98400f819704a2) (w 0x29c2cb801d0272 0x12ea00ec09f0f02 0x7e05385970262 0xb9c19181d10339)) (q (w 0x1c640a5868c8053 0x15b201dc6e90d9a 0x61404384df0062 0x1b8a018cbad0302) (w 0xc4160802b0076 0xa40cb84bb02fa 0x4e40a882610196 0x29c2cb801d003e))) (q (q (w 0x3e001800f0032 0x165c039803912dd 0xb141544019814e 0x131c0c7401d84ca) (w 0x77c0ec84970b1a 0x46c00c80c501fe 0x193c055874900e6 0x27c3c081a3003a)) (q (w 0x17f41ec868c803b 0x1d2403183d30656 0x20c03a87030156 0xc0d1801d00d2) (w 0x77c2c7863e803b 0x46c06280ff038a 0x27c327807301ea 0x2ac3a481a30952)))) (q (q (q (w 0x1c04586868a803f 0x12fc00f808300ea 0x74063871d0952 0x2ac3a4850b0346) (w 0x2b200ec7190006 0x74366402987b2 0x3c08786e9003b 0xb0447380108057)) (q (w 0x27c3c081a30552 0x5c25440118006 0x23f200bc1a31006 0x108c2128163065e) (w 0xc0d180f111ce 0x12ac25f81ac8063 0x1a0a01cc0ab0e92 0x20c03a86f904b6))) (q (q (w 0x6424b801e8077 0x1a1401480388033 0x163c2fd8017092e 0x44156826b0582) (w 0x1d24031832b0062 0x68c04f87810156 0x1ec041807f00d2 0x20c381800300ea)) (q (w 0xc2ab850b0032 0x58c174856e8023 0x3e434d84450846 0x66008807301e2) (w 0x26240a8800906f9 0xebc28f832b042e 0x65c1ec82550c6e 0x1d401d86f90d06))))) (q (q (q (q (w 0x4400c80690106 0xac08786cd0006 0xb2007c6e9001e 0x68c07a80d5015a) (w 0x1c64058802f0476 0x2a405b80bb0e3e 0x560588015005e 0x1ba200cc34d004d)) (q (w 0x3c001810f002a 0x7e0d180ea802b 0xa6055878d0445 0xba015c0fd0419) (w 0x66c120402d8162 0x89403981d903be 0xa6055878d0052 0x1a0c017c25d0059))) (q (q (w 0xa1c001802900ea 0xb611d802c8053 0x54007801d0052 0xa608787110d86) (w 0x5c24b802f0d09 0x20c03a858f0bf6 0xdc0d1802b00fe 0x3c00f80f50d9a)) (q (w 0x27c3c080ab0e92 0x43c00e80030052 0x3c00e802d002a 0x3e374810f002a) (w 0x1cec34181830d35 0x29c2cb80af01f2 0x9a00ac1270006 0x2da406a868b098a)))) (q (q (q (w 0x68c2fe871f07b2 0x239c070401787a6 0x18c19580170022 0xc0d180ab0e92) (w 0x35426180268023 0x64254401796d2 0x2ac3a480571006 0x5c38f401d8346)) (q (w 0x1d24008801d0346 0x2bc39d80230156 0x165c4b7807b00d2 0x43c00a8127014e) (w 0x352008c003001e 0x4437d8b690032 0x2ac3a480150346 0x25bc03d80af0046))) (q (q (w 0x49c08780a70b2e 0x1ba43668003001e 0xd2c1168338801f 0x28e41d1839f02b6) (w 0x3f40018605094a 0x29c2cb807301fe 0xc007873d0e06 0x92008c6cd021e)) (q (w 0xcc4cc8915039a 0x3c0088003021e 0x462007c0010dd2 0x28428f4011821a) (w 0x50c0a840158092 0x29a00bc001032a 0x3c08781790436 0x45400540198006)))))) (q (q (q (q (w 0xf405f401d8256 0x8406e84290e8a 0x2742ef80a70efe 0x1c3c052809f0c52) (w 0x1dfc01a801b1416 0x1a2a00fc001014e 0x24c39082710112 0x1cc400640218042)) (q (w 0xd400d801f0042 0x18a4053877f1416 0x22c000871f013e 0x5dc00080030066) (w 0x198c0ba8179021e 0x382006c00f0032 0x2440cb83af06ea 0xed40058ae3002e))) (q (q (w 0x198c03b80dd0852 0x12005c12d001e 0x1c140b980630876 0x2c36e878f138a) (w 0x18a404e85df072e 0x22c0ba8a0b013e 0x43c00080030066 0x3400780190cc6)) (q (w 0xed40a48012800b 0x18a403b80dd0126 0x179c021400b813e 0x1e3c4e2870d0d32) (w 0x34002800b0dba 0x177c1cb81751416 0xcc045871f013a 0x5dc33180010006)))) (q (q (q (w 0x160078019021e 0x10bc06e850f16d1 0xd400d822501f6 0x1744053877f000e) (w 0x282c04f8629013a 0x4e406889ae800f 0x108c147801507f2 0x200c4ab40098012)) (q (w 0x24c0d88497065e 0x37421483b50012 0x1c7c04f862900ee 0x1a4003870f0002) (w 0x5d40838a0b02e6 0x1c7c0458179000a 0x5dc331810f0066 0x64000800f0006))) (q (w 0x4008801c8003 0x3a000c019001e 0x84800102f6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h62 h80 h95 h96 h107 h109 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u45 := (R (R (R Z4132 u62 62) u109 109) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2541437 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1081 18),Z2117,Z3682⟩,⟨Z318,(R Z1283 u81 81),(R u63 Z2402 63),Z3909⟩,⟨(R u107 Z542 107),(R u125 Z1492 125),Z2783,Z4112⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1911 34),(R u63 Z3270 63),(R u96 (R u80 Z819 80) 96)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3764⟩,⟨Z349,Z1337,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3937⟩,⟨(R u80 Z608 80),(R u96 (R u80 Z1649 80) 96),(R (R Z2910 u119 119) u128 128),Z4163⟩,⟨Z934,(R Z1983 u55 55),Z3395,Z934⟩⟩,⟨⟨(R u65 Z225 65),Z1192,(R u107 Z2255 107),Z3823⟩,⟨(R u1 Z415 1),Z1394,Z2652,Z3972⟩,⟨Z658,(R u107 Z1781 107),(R Z2962 u123 123),Z658⟩,⟨(R Z967 u81 81),Z2021,Z3496,(R Z967 u81 81)⟩⟩,⟨⟨Z293,Z1235,(R u45 Z2333 45),Z3866⟩,⟨Z472,(R u96 Z1433 96),(R Z2697 u114 114),Z4045⟩,⟨Z735,(R u98 Z1838 98),(R Z3096 u59 59),Z735⟩,⟨(R Z1044 u17 17),Z2056,Z3591,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),(R u98 Z2145 98),Z3697⟩,⟨Z330,(R u18 Z1290 18),(R Z2459 u16 16),Z3915⟩,⟨(R u107 Z554 107),Z1508,(R (R Z2804 u114 114) u126 126),Z4137⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z1942 98),Z3319,(R u96 (R u80 Z823 80) 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1156,Z2223,Z3787⟩,⟨Z363,(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3945⟩,⟨Z619,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z619⟩,⟨(R Z940 u17 17),Z1991,Z3434,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),Z1215,Z2265,Z3831⟩,⟨Z429,Z1403,Z2657,Z3978⟩,⟨(R Z669 u109 109),(R Z1795 u97 97),(R (R Z2991 u50 50) u62 62),(R Z669 u109 109)⟩,⟨(R u82 Z997 82),Z2031,Z3538,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1248,Z2344,Z3881⟩,⟨(R Z506 u66 66),(R u96 Z1439 96),(R (R Z2722 u55 55) u61 61),(R (R Z4049 u62 62) u126 126)⟩,⟨(R (R Z749 u16 16) u31 31),Z1852,Z3117,(R (R Z749 u16 16) u31 31)⟩,⟨Z1052,Z2061,Z3598,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),(R u98 Z2157 98),Z3739⟩,⟨Z341,(R u82 Z1316 82),(R u80 Z2479 80),Z3919⟩,⟨(R u107 Z558 107),(R u96 Z1529 96),(R Z2884 u55 55),Z4153⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),Z3328,(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1176 u95 95),Z2240,Z3794⟩,⟨(R Z377 u16 16),Z1369,Z2624,Z3956⟩,⟨(R u45 Z625 45),Z1752,(R u125 Z2943 125),(R u45 Z625 45)⟩,⟨Z951,(R (R Z2009 u111 111) u119 119),Z3462,Z951⟩⟩,⟨⟨Z247,(R u96 Z1222 96),(R u45 Z2285 45),Z3839⟩,⟨(R u65 Z446 65),(R u96 Z1421 96),Z2679,Z4025⟩,⟨(R Z692 u16 16),(R u34 Z1810 34),(R (R Z3013 u114 114) u126 126),(R Z692 u16 16)⟩,⟨(R u82 Z1009 82),Z2042,Z3543,(R u82 Z1009 82)⟩⟩,⟨⟨Z306,Z1262,(R (R Z2378 u109 109) u126 126),Z3885⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R u125 Z2735 125),Z4061⟩,⟨(R u80 Z755 80),(R u45 Z1872 45),(R Z3121 u123 123),(R u80 Z755 80)⟩,⟨Z1064,(R u45 Z2070 45),Z3633,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1121 82),Z2166,Z3760⟩,⟨Z345,(R u82 Z1325 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3931⟩,⟨(R Z588 u16 16),(R u96 Z1540 96),(R (R Z2906 u119 119) u128 128),(R (R Z4157 u62 62) u126 126)⟩,⟨Z917,Z1962,Z3339,Z917⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),(R u107 Z2250 107),Z3803⟩,⟨(R u80 Z388 80),(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u45 Z634 45),(R (R Z1770 u33 33) u43 43),Z2948,(R u45 Z634 45)⟩,⟨Z962,Z2016,Z3467,Z962⟩⟩,⟨⟨Z276,(R u96 Z1226 96),(R (R u45 Z2302 45) u61 61),Z3854⟩,⟨(R u65 Z452 65),(R u96 Z1427 96),Z2690,Z4034⟩,⟨(R u80 Z710 80),(R u98 Z1827 98),Z3083,(R u80 Z710 80)⟩,⟨Z1027,Z2047,Z3575,Z1027⟩⟩,⟨⟨Z310,Z1273,(R u63 Z2390 63),Z3897⟩,⟨Z518,(R u125 Z1480 125),(R Z2749 u119 119),Z4108⟩,⟨(R u96 (R u80 Z811 80) 96),Z1894,(R u127 (R u125 Z3165 125) 127),(R u96 (R u80 Z811 80) 96)⟩,⟨(R Z1072 u81 81),(R u107 Z2094 107),Z3644,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1082 18),(R u34 Z2119 34),Z3684⟩,⟨Z320,(R Z1285 u81 81),Z2435,Z3912⟩,⟨(R u107 Z548 107),(R u125 Z1493 125),Z2795,(R (R Z4113 u62 62) u126 126)⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1932 98),(R u63 Z3272 63),(R u96 (R u80 Z820 80) 96)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3765⟩,⟨Z350,Z1341,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3939 u62 62) u126 126)⟩,⟨(R u80 Z610 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2911 u128 128),(R (R Z4164 u62 62) u126 126)⟩,⟨Z935,(R Z1984 u55 55),Z3397,Z935⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1210 96),(R u107 Z2257 107),Z3826⟩,⟨(R u1 Z417 1),Z1397,Z2653,Z3975⟩,⟨(R Z666 u109 109),(R u107 Z1789 107),Z2965,(R Z666 u109 109)⟩,⟨(R u18 Z971 18),Z2025,Z3500,(R u18 Z971 18)⟩⟩,⟨⟨(R Z294 u66 66),Z1236,(R u45 Z2336 45),Z3868⟩,⟨Z491,Z1436,(R Z2699 u114 114),Z4046⟩,⟨(R Z746 u16 16),(R u98 Z1839 98),Z3111,(R Z746 u16 16)⟩,⟨(R Z1046 u17 17),Z2057,Z3594,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1107 82),(R u98 Z2148 98),Z3703⟩,⟨Z333,(R u18 Z1293 18),(R Z2460 u16 16),Z3916⟩,⟨Z555,(R (R Z1526 u32 32) u62 62),Z2859,Z4138⟩,⟨(R u80 Z825 80),(R u98 Z1943 98),Z3321,(R u80 Z825 80)⟩⟩,⟨⟨Z146,Z1158,Z2235,Z3789⟩,⟨Z366,(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3949⟩,⟨Z620,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z620⟩,⟨(R Z941 u17 17),(R (R Z2005 u111 111) u119 119),Z3452,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1216 96),Z2266,Z3832⟩,⟨(R u65 Z440 65),Z1404,Z2665,Z3979⟩,⟨(R Z670 u109 109),(R u34 Z1800 34),Z2994,(R Z670 u109 109)⟩,⟨(R u82 Z998 82),Z2039,Z3539,(R u82 Z998 82)⟩⟩,⟨⟨Z302,Z1251,Z2368,Z3882⟩,⟨(R Z507 u66 66),Z1444,(R (R Z2724 u55 55) u61 61),Z4053⟩,⟨(R Z750 u31 31),(R u45 Z1854 45),(R (R Z3118 u123 123) u128 128),(R Z750 u31 31)⟩,⟨Z1053,Z2062,Z3613,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),(R u98 Z2158 98),Z3741⟩,⟨Z342,(R u82 Z1319 82),(R (R Z2482 u111 111) u128 128),Z3923⟩,⟨Z559,Z1532,Z2897,Z4154⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z3333,(R u82 Z907 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1177 u95 95) u119 119),Z2241,Z3799⟩,⟨(R Z378 u16 16),Z1370,Z2630,Z3957⟩,⟨(R u45 Z628 45),Z1753,(R u125 Z2944 125),(R u45 Z628 45)⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),Z3463,Z952⟩⟩,⟨⟨Z249,(R u96 Z1223 96),(R (R u45 Z2297 45) u61 61),Z3841⟩,⟨(R u65 Z447 65),Z1424,Z2680,Z4030⟩,⟨(R Z694 u16 16),(R u34 Z1814 34),(R (R Z3016 u114 114) u126 126),(R Z694 u16 16)⟩,⟨(R u82 Z1011 82),Z2043,Z3553,(R u82 Z1011 82)⟩⟩,⟨⟨Z307,Z1264,(R (R Z2379 u109 109) u126 126),Z3886⟩,⟨Z513,(R (R Z1471 u31 31) u61 61),(R u125 Z2743 125),Z4063⟩,⟨(R (R Z776 u95 95) u111 111),Z1881,(R (R Z3122 u123 123) u128 128),(R (R Z776 u95 95) u111 111)⟩,⟨Z1065,(R u45 Z2083 45),Z3637,Z1065⟩⟩⟩,⟨⟨⟨Z113,Z1126,(R u107 Z2200 107),Z3761⟩,⟨Z346,(R u82 Z1328 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3934⟩,⟨(R Z590 u16 16),(R Z1551 u126 126),(R (R Z2907 u119 119) u128 128),Z4158⟩,⟨Z922,Z1971,Z3341,Z922⟩⟩,⟨⟨(R u1 Z211 1),Z1182,(R u107 Z2252 107),Z3806⟩,⟨(R u80 Z399 80),(R (R Z1390 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3964⟩,⟨Z650,(R u107 Z1777 107),(R u125 Z2955 125),Z650⟩,⟨Z963,Z2018,Z3488,Z963⟩⟩,⟨⟨Z277,Z1227,Z2329,Z3858⟩,⟨Z459,Z1429,Z2691,Z4038⟩,⟨(R u80 Z711 80),(R u98 Z1828 98),Z3088,(R u80 Z711 80)⟩,⟨Z1037,Z2051,Z3577,Z1037⟩⟩,⟨⟨Z314,Z1274,(R u63 Z2392 63),Z3901⟩,⟨Z520,(R u125 Z1482 125),Z2753,Z4109⟩,⟨(R u96 (R u80 Z813 80) 96),(R (R Z1900 u97 97) u109 109),(R (R u125 (R Z3175 u109 109) 125) u126 126),(R u96 (R u80 Z813 80) 96)⟩,⟨(R Z1074 u81 81),Z2100,Z3651,(R Z1074 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),(R u34 Z2125 34),Z3686⟩,⟨Z323,(R Z1286 u81 81),(R Z2457 u16 16),Z3913⟩,⟨Z550,(R Z1494 u95 95),(R (R Z2800 u114 114) u126 126),Z4135⟩,⟨(R u80 Z821 80),(R u98 Z1936 98),Z3317,(R u80 Z821 80)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u55 55),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3773⟩,⟨Z351,Z1343,Z2594,Z3940⟩,⟨Z615,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,(R (R Z4166 u62 62) u126 126)⟩,⟨Z936,Z1985,Z3405,Z936⟩⟩,⟨⟨(R u65 Z232 65),Z1212,(R u107 Z2259 107),Z3829⟩,⟨(R u1 Z420 1),Z1398,Z2655,Z3976⟩,⟨(R Z667 u109 109),(R u107 Z1790 107),Z2969,(R Z667 u109 109)⟩,⟨(R u18 Z983 18),Z2027,Z3524,(R u18 Z983 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1239,(R u45 Z2338 45),Z3875⟩,⟨Z497,(R u96 Z1437 96),Z2700,Z4047⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1840 98),Z3112,(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1048 u17 17),Z2059,Z3595,(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1109 82),(R u98 Z2151 98),Z3733⟩,⟨Z336,(R u18 Z1299 18),(R u80 Z2474 80),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u107 Z556 107),(R u96 Z1527 96),Z2874,Z4139⟩,⟨(R u18 Z891 18),(R u98 Z1944 98),Z3325,(R u18 Z891 18)⟩⟩,⟨⟨Z158,Z1161,Z2236,Z3792⟩,⟨Z372,(R (R Z1366 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3952⟩,⟨Z621,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),Z621⟩,⟨Z948,(R Z2006 u111 111),Z3456,Z948⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1217 96),Z2269,Z3835⟩,⟨(R u65 Z441 65),Z1410,(R Z2673 u50 50),(R (R Z3980 u62 62) u126 126)⟩,⟨Z671,(R u34 Z1802 34),Z2995,Z671⟩,⟨(R u82 Z1000 82),Z2040,Z3540,(R u82 Z1000 82)⟩⟩,⟨⟨Z303,Z1254,Z2370,Z3883⟩,⟨(R Z509 u66 66),Z1447,(R (R Z2726 u55 55) u61 61),Z4056⟩,⟨(R u80 Z751 80),(R u45 Z1866 45),(R (R Z3119 u123 123) u128 128),(R u80 Z751 80)⟩,⟨Z1059,Z2063,Z3620,Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1119 82),(R u98 Z2160 98),Z3756⟩,⟨Z343,(R u82 Z1322 82),Z2488,Z3924⟩,⟨Z565,Z1534,Z2898,Z4155⟩,⟨(R u82 Z910 82),Z1955,Z3335,(R u82 Z910 82)⟩⟩,⟨⟨Z194,(R (R Z1179 u95 95) u119 119),Z2242,Z3800⟩,⟨Z386,Z1375,Z2636,Z3958⟩,⟨(R u45 Z631 45),Z1765,(R u125 Z2945 125),(R u45 Z631 45)⟩,⟨Z960,Z2011,Z3464,Z960⟩⟩,⟨⟨Z261,Z1224,(R (R u45 Z2299 45) u61 61),Z3848⟩,⟨(R u65 Z449 65),(R u96 Z1425 96),Z2681,Z4031⟩,⟨(R Z695 u16 16),Z1824,(R (R Z3017 u114 114) u126 126),(R Z695 u16 16)⟩,⟨Z1023,Z2044,Z3560,Z1023⟩⟩,⟨⟨Z308,Z1265,(R (R Z2380 u109 109) u126 126),Z3895⟩,⟨Z515,(R (R Z1473 u31 31) u61 61),(R u125 Z2744 125),(R (R Z4064 u62 62) u126 126)⟩,⟨(R u96 (R u80 Z806 80) 96),Z1882,(R u127 (R u125 Z3161 125) 127),(R u96 (R u80 Z806 80) 96)⟩,⟨(R Z1070 u81 81),(R (R Z2088 u33 33) u43 43),Z3639,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1129,(R u107 Z2205 107),Z3762⟩,⟨Z347,(R u82 Z1329 82),Z2525,Z3935⟩,⟨(R u80 Z598 80),(R u96 (R u80 Z1644 80) 96),(R Z2908 u119 119),Z4160⟩,⟨Z924,(R Z1979 u55 55),Z3343,Z924⟩⟩,⟨⟨(R u1 Z212 1),Z1185,(R u107 Z2253 107),Z3809⟩,⟨Z402,(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3965⟩,⟨Z652,Z1778,(R u125 Z2956 125),Z652⟩,⟨(R Z964 u81 81),Z2019,Z3489,(R Z964 u81 81)⟩⟩,⟨⟨Z281,(R u96 Z1228 96),(R u45 Z2330 45),Z3860⟩,⟨Z460,Z1430,Z2693,Z4041⟩,⟨Z722,(R u98 Z1836 98),Z3089,Z722⟩,⟨Z1038,Z2053,Z3578,Z1038⟩⟩,⟨⟨Z315,Z1277,(R u63 (R u45 Z2396 45) 63),Z3902⟩,⟨Z524,Z1490,(R (R Z2779 u50 50) u62 62),Z4110⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R Z1903 u97 97) u109 109),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u96 (R u80 Z815 80) 96)⟩,⟨Z1076,(R u107 Z2106 107),Z3660,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),(R u34 Z2134 34),Z3688⟩,⟨Z329,Z1288,(R Z2458 u16 16),Z3914⟩,⟨(R u107 Z551 107),Z1500,(R (R Z2801 u114 114) u126 126),Z4136⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z1937 98),Z3318,(R u96 (R u80 Z822 80) 96)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1155 u31 31) u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3786⟩,⟨Z353,Z1355,(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨Z618,(R u98 Z1735 98),Z2932,(R (R Z4167 u62 62) u126 126)⟩,⟨Z937,Z1988,Z3432,Z937⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1213 96),Z2261,Z3830⟩,⟨(R u1 Z421 1),Z1402,Z2656,Z3977⟩,⟨(R Z668 u109 109),(R u107 Z1792 107),(R (R Z2990 u50 50) u62 62),(R Z668 u109 109)⟩,⟨(R u18 Z985 18),Z2028,Z3536,(R u18 Z985 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1247,Z2342,Z3880⟩,⟨Z504,(R u96 Z1438 96),(R (R Z2721 u55 55) u61 61),Z4048⟩,⟨(R (R Z748 u16 16) u31 31),Z1850,Z3113,(R (R Z748 u16 16) u31 31)⟩,⟨Z1051,Z2060,Z3596,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1113 82),(R u98 Z2154 98),Z3735⟩,⟨Z340,(R u18 Z1303 18),(R u80 Z2476 80),Z3918⟩,⟨(R u107 Z557 107),(R u96 Z1528 96),Z2878,(R (R Z4140 u62 62) u126 126)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1948 98),Z3327,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z159,Z1167,Z2239,Z3793⟩,⟨(R Z374 u16 16),(R (R Z1367 u31 31) u59 59),Z2623,Z3955⟩,⟨(R u45 Z622 45),Z1746,(R (R Z2938 u59 59) u61 61),(R u45 Z622 45)⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),Z3460,Z950⟩⟩,⟨⟨Z244,Z1218,Z2275,Z3837⟩,⟨(R u65 Z443 65),Z1414,Z2678,Z4017⟩,⟨Z691,(R u34 Z1803 34),Z3007,Z691⟩,⟨(R u82 Z1007 82),Z2041,Z3542,(R u82 Z1007 82)⟩⟩,⟨⟨Z305,(R Z1259 u17 17),(R (R Z2376 u109 109) u126 126),Z3884⟩,⟨(R Z510 u66 66),(R (R Z1469 u31 31) u61 61),(R u125 Z2731 125),Z4060⟩,⟨(R u80 Z752 80),(R u45 Z1867 45),(R (R Z3120 u123 123) u128 128),(R u80 Z752 80)⟩,⟨Z1063,Z2064,Z3632,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),(R u98 Z2163 98),Z3758⟩,⟨Z344,(R u82 Z1323 82),Z2499,Z3928⟩,⟨(R Z587 u16 16),(R u96 Z1538 96),Z2904,Z4156⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1958,Z3337,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),Z2243,Z3801⟩,⟨(R u80 Z387 80),Z1381,(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨(R u45 Z633 45),(R (R Z1768 u33 33) u43 43),Z2946,(R u45 Z633 45)⟩,⟨Z961,Z2013,Z3465,Z961⟩⟩,⟨⟨Z262,(R u96 Z1225 96),(R (R u45 Z2300 45) u61 61),Z3849⟩,⟨(R u65 Z450 65),(R u96 Z1426 96),Z2682,(R (R Z4033 u62 62) u126 126)⟩,⟨(R u80 Z700 80),(R u98 Z1826 98),Z3071,(R u80 Z700 80)⟩,⟨Z1025,Z2045,Z3574,Z1025⟩⟩,⟨⟨Z309,Z1267,(R u63 (R u45 Z2385 45) 63),Z3896⟩,⟨Z517,Z1478,(R u125 Z2746 125),Z4105⟩,⟨(R u96 (R u80 Z809 80) 96),Z1888,(R u127 (R u125 Z3163 125) 127),(R u96 (R u80 Z809 80) 96)⟩,⟨(R Z1071 u81 81),(R u107 Z2093 107),Z3641,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1141,(R u107 Z2211 107),Z3763⟩,⟨Z348,(R u82 Z1332 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3936⟩,⟨(R u80 Z604 80),(R u96 (R u80 Z1646 80) 96),(R (R Z2909 u119 119) u128 128),(R (R Z4161 u62 62) u126 126)⟩,⟨Z926,(R Z1982 u55 55),Z3385,Z926⟩⟩,⟨⟨(R u65 Z221 65),Z1188,(R u107 Z2254 107),Z3817⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),Z2647,Z3969⟩,⟨Z656,(R u107 Z1780 107),(R u125 Z2957 125),Z656⟩,⟨(R Z966 u81 81),Z2020,Z3495,(R Z966 u81 81)⟩⟩,⟨⟨Z282,Z1231,(R u45 Z2331 45),Z3861⟩,⟨Z471,(R u96 Z1432 96),(R Z2696 u114 114),Z4044⟩,⟨Z724,(R u98 Z1837 98),(R Z3092 u59 59),Z724⟩,⟨Z1039,Z2054,Z3579,Z1039⟩⟩,⟨⟨Z317,(R Z1282 u81 81),(R u63 (R u45 Z2398 45) 63),Z3906⟩,⟨Z529,(R u125 Z1491 125),Z2782,Z4111⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1906 34),(R u63 Z3269 63),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u18 Z1077 18),(R (R Z2115 u97 97) u109 109),Z3680,(R u18 Z1077 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
