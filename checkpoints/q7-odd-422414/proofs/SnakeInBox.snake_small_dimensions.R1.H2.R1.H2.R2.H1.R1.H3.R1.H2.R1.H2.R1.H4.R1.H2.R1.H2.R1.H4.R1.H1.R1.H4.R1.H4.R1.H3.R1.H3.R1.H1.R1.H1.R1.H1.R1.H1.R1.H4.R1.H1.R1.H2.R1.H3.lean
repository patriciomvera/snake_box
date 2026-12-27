import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (lf 90119) (lf 1433647) (lf 114912858316945) (lf 1056879)) (node (lf 96216999387271) (lf 1499191) (lf 136903762026649) (lf 3277139)) (node (lf 12282159251) (lf 68723839311917) (lf 1925227) (lf 128653330300956)) (node (lf 2214797329) (lf 14027399367) (lf 134706483716275) (lf 13826023502))) (node (node (lf 10134610055) (lf 96768768655502) (lf 14295916691) (lf 1056889)) (node (lf 114910844559497) (lf 101167352135846) (lf 8389369885) (lf 3309941)) (node (lf 7969714099905612644488) (lf 516143) (lf 1126029664986939562) (lf 1015843)) (node (lf 88521156264080) (lf 129206375243915) (lf 16443662549) (lf 131955220676686))) (node (node (lf 5033385995) (lf 132503030849681) (lf 16443482325) (lf 3211543)) (node (lf 10134659219) (lf 12416639129) (lf 133606435250403) (lf 9664503824)) (node (lf 85772310036618) (lf 106115221553312) (lf 7584210991) (lf 12214362166)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 4722911483303528562744) (lf 133056611369066))) (node (node (lf 112710479126669) (lf 16308920467) (lf 118761350283414) (lf 3309875)) (node (lf 10537345173) (lf 138001394393267) (lf 127558852821190) (lf 10201374744)) (node (lf 8117414157133615939724) (lf 1745101) (lf 132506789224625) (lf 128655343566906)) (node (lf 58827026554891) (lf 999913480378728590) (lf 8255332459) (lf 58827026554891)))) (node (node (node (lf 1204359) (lf 2287612463763440320526) (lf 132505178579089) (lf 1007679)) (node (lf 113811198697607) (lf 65424767508503) (lf 67076383981642) (lf 3211609)) (node (lf 48932092846103) (lf 106115557187741) (lf 4501501009324950700074) (lf 10469998620)) (node (lf 270353) (lf 15638077641) (lf 133605898215603) (lf 15704342595))) (node (node (lf 13355901063) (lf 35737416622121) (lf 5973385299) (lf 1056833)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 14832730268) (lf 3187075)) (node (lf 7969822190145161560200) (lf 4722659250934311747632) (lf 62129722712141) (lf 11677491246)) (node (lf 319523) (lf 1053955576127045770) (lf 8121147495) (lf 15435874405))) (node (node (lf 11476770955) (lf 131953275027600) (lf 14564352199) (lf 3227941)) (node (lf 12013723795) (lf 136901614297241) (lf 827491) (lf 133050571571216)) (node (lf 1286173) (lf 680003) (lf 7449927759) (lf 126456051843126)) (node (lf 127005875298439) (lf 15906480269) (lf 136905641107641) (lf 136355548954736))) (node (node (lf 1140973579) (lf 133603213598867) (lf 8120901717) (lf 3326269)) (node (lf 1237015) (lf 138001260044443) (lf 1908841) (lf 133051108442136)) (node (lf 4228128795) (lf 13893181639) (lf 132506722107568) (lf 12483264570)) (node (lf 102816082649227) (lf 5436465229) (lf 8255266875) (lf 102816082649227)))) (node (node (node (lf 1597587) (lf 4058562945234340462606) (lf 1080978823360118928) (lf 576527830432464958)) (node (lf 1187857) (lf 4353710855362368127014) (lf 1810525) (lf 3309923)) (node (lf 84122774184073) (lf 4362592315) (lf 130307900334283) (lf 12885426211)) (node (lf 4362346525) (lf 1663051) (lf 1099011914909499570) (lf 16241942642))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 5973385237) (lf 3227907)) (node (lf 1204243) (lf 66524816023607) (lf 70374918914080) (lf 9663963152)) (node (lf 3959660571) (lf 106115557171377) (lf 110016382146554406048989228) (lf 126455514972206)) (node (lf 368675) (lf 6241787981) (lf 7986798647) (lf 16643981413))) (node (node (lf 13624270987) (lf 63225610002451) (lf 14564253847) (lf 3162407)) (node (lf 14161436819) (lf 136902151184537) (lf 1892455) (lf 10200834072)) (node (lf 121506840682651) (lf 1728707) (lf 62129856946257) (lf 136351656640566)) (node (lf 1035927981531652230) (lf 44535523139599) (lf 136905573990584) (lf 16644014200))) (node (node (lf 3154239499) (lf 2007219) (lf 8120901657) (lf 3227973)) (node (lf 3691175955) (lf 1126003273486385306) (lf 108807751488355205353373736) (lf 95667980976156)) (node (lf 34087008157710) (lf 13893165191) (lf 4501537042520553046098) (lf 12885729344)) (node (lf 102266259726474) (lf 62127843434513) (lf 16846250171) (lf 102266259726474)))) (node (node (node (lf 2617434119) (lf 96218744414351) (lf 7718215763) (lf 8658067569)) (node (lf 97316510998665) (lf 101717107957927) (lf 761885) (lf 3244397)) (node (lf 119307280507017) (lf 4228341807) (lf 138004481532075) (lf 15704342563)) (node (lf 88521223381137) (lf 5302214667) (lf 13724918087124272316500) (lf 1597564))) (node (node (lf 1138699) (lf 62126769446929) (lf 16443416787) (lf 3350935)) (node (lf 3422740499) (lf 66524816023577) (lf 63229100089443) (lf 105562780467216)) (node (lf 221195) (lf 869298094524989600) (lf 16108069068) (lf 136351119769646)) (node (lf 56628003282983) (lf 14832738507) (lf 66528440393785) (lf 133056342933606))) (node (node (lf 7453250302387237781643) (lf 12282388627) (lf 14966907031) (lf 3326251)) (node (lf 10268876947) (lf 4501284810151336165402) (lf 4353927053985891008550) (lf 105563317338136)) (node (lf 121508719763613) (lf 1679555) (lf 62129722499121) (lf 13087752250)) (node (lf 1400875) (lf 495439944778039310) (lf 8389615731) (lf 1400875))) (node (node (lf 5301985295) (lf 1548437) (lf 14564368537) (lf 3162439)) (node (lf 10268893331) (lf 35738222026781) (lf 136905372803273) (lf 13087506460)) (node (lf 2214830105) (lf 1646665) (lf 138005152948451) (lf 133053792796736)) (node (lf 1053944579064422538) (lf 5436416017) (lf 4722929499901061201980) (lf 1053944579064422538))))) (node (node (node (node (lf 155655) (lf 26941189349391) (lf 132505178595529) (lf 1056831)) (node (lf 113809185431687) (lf 31339772796951) (lf 136903761928345) (lf 3293523)) (node (lf 12282159239) (lf 68723839311901) (lf 61030211084363) (lf 131951865233436)) (node (lf 4362346521) (lf 14564270279) (lf 138005018599635) (lf 1597541))) (node (node (lf 11208351879) (lf 96218677297294) (lf 16309182611) (lf 8658034753)) (node (lf 114910844690577) (lf 101167352135830) (lf 14832795852) (lf 3342709)) (node (lf 7969822190145161576596) (lf 1581121) (lf 1126029114627145898) (lf 100067235512366)) (node (lf 105563922071704) (lf 129206509461643) (lf 16712114389) (lf 133054732320846))) (node (node (lf 5033517067) (lf 132504104607889) (lf 16443416725) (lf 3293463)) (node (lf 10403094675) (lf 16711622839) (lf 128658297348290) (lf 126453501706256)) (node (lf 102265051635858) (lf 869298094524989600) (lf 7449960551) (lf 13087719478)) (node (lf 100617059360903) (lf 14027432077) (lf 4722911483303528431672) (lf 136355146301546))) (node (node (lf 112159850864778) (lf 102816619585683) (lf 122060287819926) (lf 3326259)) (node (lf 117108525703317) (lf 138001394393259) (lf 127558852821158) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 116561924391106) (lf 132506990739664) (lf 131953878499386)) (node (lf 90067113590792198824411146) (lf 999913480378695822) (lf 1007731) (lf 90067113590792198824411146)))) (node (node (node (lf 1597575) (lf 4058562945784431853606) (lf 132505178546321) (lf 974959)) (node (lf 783705509597364358) (lf 65424633258023) (lf 67076383981594) (lf 3277145)) (node (lf 3246771085906328846344) (lf 12685107357) (lf 4501501009324950503466) (lf 11677319203)) (node (lf 532513) (lf 14027399305) (lf 1126034063570518226) (lf 15705071722))) (node (node (lf 13356032135) (lf 62125695688745) (lf 6241820755) (lf 3162371)) (node (lf 7674638256168252850316) (lf 1515577) (lf 1827023) (lf 3219847)) (node (lf 1269787) (lf 4722659250934311747616) (lf 68726792478797) (lf 13087653934)) (node (lf 352291) (lf 1679437) (lf 8121147447) (lf 15704342629))) (node (node (lf 13624254603) (lf 131954281685136) (lf 14564352151) (lf 3260709)) (node (lf 14161207443) (lf 12953526425) (lf 860261) (lf 136349106503696)) (node (lf 51131384569883) (lf 811075) (lf 7449927727) (lf 128655075131446)) (node (lf 100067236438150) (lf 8707854109071898132620) (lf 136904835801273) (lf 16107143280))) (node (node (lf 3154255887) (lf 1515699) (lf 5973385241) (lf 3350935)) (node (lf 1677910035) (lf 846779546229620890) (lf 66528037642343) (lf 136349643374616)) (node (lf 1812127759) (lf 127007486189767) (lf 1085497268139327664) (lf 12885450816)) (node (lf 129205167055019) (lf 5436465225) (lf 1007675) (lf 129205167055019)))) (node (node (node (lf 106662426919046) (lf 97318524510375) (lf 1080978823360086160) (lf 2056415)) (node (lf 88520417992841) (lf 4353710855362368126998) (lf 761941) (lf 3342691)) (node (lf 119307280507029) (lf 4362592311) (lf 138004616011947) (lf 1597475)) (node (lf 2214797329) (lf 5302231115) (lf 1126033512673722546) (lf 16643981379))) (node (node (lf 110511187435657) (lf 62126769446957) (lf 6241820693) (lf 3260675)) (node (lf 1543675923) (lf 66524279136281) (lf 70374918848544) (lf 95667175669776)) (node (lf 3959644179) (lf 106115557171361) (lf 132507057873101) (lf 128654538260526)) (node (lf 1315106069726691362) (lf 7315529805) (lf 13798705064518622167094) (lf 1015909))) (node (node (lf 11476885643) (lf 11289668611578869858322) (lf 14967005383) (lf 3326247)) (node (lf 7748434236364146507923) (lf 1531963) (lf 4353927054535982596166) (lf 95667712540696)) (node (lf 121508719730843) (lf 1859779) (lf 62129856946225) (lf 12214829110)) (node (lf 3288670247) (lf 61028331806735) (lf 1121530463204868280) (lf 3288670247))) (node (node (lf 5301723147) (lf 1548473) (lf 66526426767385) (lf 3260741)) (node (lf 3691175943) (lf 1126002723126591642) (lf 136905372803303) (lf 100066027552796)) (node (lf 34087008124942) (lf 127007486173319) (lf 4501537042520553046066) (lf 126456722931776)) (node (lf 128655344124075) (lf 7583965261) (lf 138004951548090) (lf 128655344124075)))) (node (node (node (lf 4764917767) (lf 792729753094504590) (lf 7718199315) (lf 1056893)) (node (lf 114908697043081) (lf 101717107957911) (lf 8389369885) (lf 3309933)) (node (lf 119307280490633) (lf 516155) (lf 1126029664987136202) (lf 16107044899)) (node (lf 106113677893785) (lf 99740291179273090748661770) (lf 13724936101522781798484) (lf 13825253454))) (node (node (lf 2885804043) (lf 91882494582086001678942224) (lf 14295916693) (lf 3293449)) (node (lf 5570224147) (lf 66524279021593) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 483355) (lf 106115490054320) (lf 7584211051) (lf 11677958190)) (node (lf 30239724199943) (lf 15906480331) (lf 66528440164409) (lf 136354877866086))) (node (node (lf 86321394720907) (lf 16308953267) (lf 122060287918278) (lf 3211569)) (node (lf 117108257235091) (lf 4501284809600976371738) (lf 128108608643239) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 1745091) (lf 132507057856721) (lf 113262180548666)) (node (lf 58827026571307) (lf 495439394686681102) (lf 8389615723) (lf 58827026571307))) (node (node (lf 81605370723237347941498886) (lf 2007229) (lf 16711885001) (lf 3342667)) (node (lf 100615582834823) (lf 68723839311931) (lf 131957033582792) (lf 113260167282716)) (node (lf 2214830097) (lf 7047028807) (lf 138005152948435) (lf 136352327729216)) (node (lf 3288703019) (lf 7583965201) (lf 4722929499900524331068) (lf 3288703019))))) (node (node (node (node (lf 9518817198302440800262) (lf 26941189316623) (lf 114912858284177) (lf 1007735)) (node (lf 113811198713999) (lf 31339772698647) (lf 1117012018828214424) (lf 3342675)) (node (lf 819738705199775878) (lf 11658900734477227884572) (lf 59930565173291) (lf 133051376877596)) (node (lf 270361) (lf 15638012103) (lf 138005018599603) (lf 15435874371))) (node (node (lf 13355835527) (lf 1450033) (lf 1089987672217763986) (lf 1056881)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 121510263619740) (lf 3162487)) (node (lf 7969822186296669536392) (lf 35738356260921) (lf 1941613) (lf 102266258800686)) (node (lf 105563922071696) (lf 927853687049044106) (lf 136355885498580) (lf 136353267253326))) (node (node (lf 9597722763) (lf 105564995960976) (lf 9003002018649834406036) (lf 3178789)) (node (lf 14161191059) (lf 106115288719513) (lf 133056343859394) (lf 128652524994576)) (node (lf 102265051635850) (lf 581699) (lf 7449960527) (lf 113261912113206)) (node (lf 127005875364007) (lf 15906611405) (lf 4722911483302723125304) (lf 15704490090))) (node (node (lf 112160656195725) (lf 133603213631667) (lf 122059885166742) (lf 3211577)) (node (lf 14295441557) (lf 102816351084699) (lf 127558852591782) (lf 128653061865496)) (node (lf 8117414157133615890572) (lf 1630279) (lf 132506990739632) (lf 133053390143546)) (node (lf 90068884478223274941366282) (lf 999912930287337614) (lf 8255332411) (lf 90068884478223274941366282)))) (node (node (node (lf 1204363) (lf 4058562945784431853582) (lf 1080978823360118984) (lf 974911)) (node (lf 927820697673220230) (lf 65424633258007) (lf 67076383916058) (lf 3318163)) (node (lf 3246879176145877778452) (lf 12953559197) (lf 4501501008774590709802) (lf 12214255651)) (node (lf 2214830105) (lf 15638143177) (lf 1126034063570518194) (lf 16107724912))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 7852433491) (lf 3187075)) (node (lf 7674638256168252850312) (lf 35737953558569) (lf 6241787937) (lf 83572547584016)) (node (lf 3959660571) (lf 4722659250934311682080) (lf 68727060930637) (lf 113261375242286)) (node (lf 417827) (lf 5436448843) (lf 7986896999) (lf 16107044965))) (node (node (lf 10403045515) (lf 1466419) (lf 14967054535) (lf 3309861)) (node (lf 12013756563) (lf 16711688377) (lf 893029) (lf 9664692240)) (node (lf 3394471143134332141588) (lf 1630403) (lf 7449731119) (lf 131953610063926)) (node (lf 126455515504774) (lf 1695823) (lf 136905574121688) (lf 136355683172466))) (node (node (lf 5301739535) (lf 1548467) (lf 8120901705) (lf 3178821)) (node (lf 1677910023) (lf 1126003273486450858) (lf 66527500755017) (lf 10201563160)) (node (lf 17593931055118) (lf 15503794375) (lf 1990771) (lf 13087801408)) (node (lf 129204361715851) (lf 7583965263) (lf 16846315755) (lf 129204361715851)))) (node (node (node (lf 1006706695) (lf 97318524510351) (lf 1080978823225868432) (lf 2048222)) (node (lf 97317584773263) (lf 4353710855362368028694) (lf 761933) (lf 3211625)) (node (lf 119307817394327) (lf 4362592303) (lf 138004481728715) (lf 13825064995)) (node (lf 4362346521) (lf 58829174317131) (lf 2007157) (lf 16644595832))) (node (node (lf 109960827576454) (lf 35737416572945) (lf 14564368595) (lf 3293443)) (node (lf 1812111379) (lf 35737953443865) (lf 70374650413088) (lf 100065222246416)) (node (lf 221203) (lf 106115557105825) (lf 16108069098) (lf 131953073193006)) (node (lf 1368103) (lf 5436448781) (lf 2039929) (lf 128658296356966))) (node (node (lf 13624369291) (lf 11289920813158002606098) (lf 14967005335) (lf 3162411)) (node (lf 1220629) (lf 4501284810151336230954) (lf 4353927054535982596134) (lf 100065759117336)) (node (lf 121506840682645) (lf 11953940565911115726914) (lf 62129856716849) (lf 105565599039546)) (node (lf 3825541159) (lf 495439944778072134) (lf 136904768684216) (lf 3825541159))) (node (node (lf 3154239495) (lf 1515669) (lf 12691900403601361141784) (lf 3293509)) (node (lf 10256632912558071889926) (lf 1548349) (lf 132506789404873) (lf 102265050841116)) (node (lf 34086605471758) (lf 15503777927) (lf 4501537042520552914994) (lf 128655746220096)) (node (lf 128654538793098) (lf 5436448785) (lf 4722929499901061333084) (lf 128654538793098)))) (node (node (node (lf 9597689991) (lf 96768768688294) (lf 12470512450370236071954) (lf 8658067521)) (node (lf 114910844559501) (lf 101717107859607) (lf 8389369941) (lf 3285391)) (node (lf 119309428007049) (lf 4228309039) (lf 1126029664987136170) (lf 16241279011)) (node (lf 106113677893777) (lf 129206509478091) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 5033287691) (lf 106114751783057) (lf 14832836821) (lf 3244303)) (node (lf 5570256915) (lf 11511308765289750265880) (lf 106994141352965631956762658) (lf 13087408144)) (node (lf 102814874558611) (lf 106115490054304) (lf 7584211047) (lf 102266795671606)) (node (lf 56628540203047) (lf 13758980237) (lf 66528305946681) (lf 15436054630))) (node (node (lf 112709673787531) (lf 12550824083) (lf 999917878626533526) (lf 3162419)) (node (lf 10537312403) (lf 103916399648939) (lf 128108608413863) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 1679561) (lf 132507057856689) (lf 12483076154)) (node (lf 58827831877675) (lf 999913480378728646) (lf 1024123) (lf 58827831877675))) (node (node (lf 96216999387275) (lf 2007189) (lf 14564270233) (lf 3244369)) (node (lf 10268893319) (lf 68723570860077) (lf 136355080093896) (lf 10469810204)) (node (lf 4362346525) (lf 5973352521) (lf 138005152948403) (lf 12885917760)) (node (lf 4094009387) (lf 101553901283135817486237712) (lf 1056891) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 61026184060943) (lf 132505178595473) (lf 1007727)) (node (lf 113811198697611) (lf 65424767508519) (lf 6241804315) (lf 3178841)) (node (lf 1253401) (lf 12953559227) (lf 4501501009324950700106) (lf 136349911810076)) (node (lf 4362346513) (lf 14564335817) (lf 138005018468531) (lf 15436636262))) (node (node (lf 11208417415) (lf 35737416622125) (lf 1744981) (lf 8657969217)) (node (lf 7674566190327676371080) (lf 101167352037526) (lf 14832795804) (lf 3252619)) (node (lf 7969822190145161576584) (lf 35738222010417) (lf 68727060930667) (lf 105564793733166)) (node (lf 105563922038928) (lf 1053954476615417994) (lf 8121147507) (lf 13825441870))) (node (node (lf 10403029131) (lf 131954281685166) (lf 14967054547) (lf 3195173)) (node (lf 10403111059) (lf 136902151184567) (lf 133056612294850) (lf 131951059927056)) (node (lf 102264984453258) (lf 614467) (lf 7449960495) (lf 12214640694)) (node (lf 127005338427527) (lf 14832738445) (lf 136905641238745) (lf 133057014022256))) (node (node (lf 1171471) (lf 133602945163411) (lf 1777753) (lf 3277117)) (node (lf 14295474325) (lf 138001260109995) (lf 127008761233574) (lf 131951596797976)) (node (lf 2214813711) (lf 12027736542807803314182) (lf 132506990543024) (lf 136351925076026)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 1007723) (lf 90068884532266470469812234)))) (node (node (node (lf 1597579) (lf 4058562945784431820814) (lf 941365585509941392) (lf 909375)) (node (lf 927837190347636870) (lf 65424633159703) (lf 67075712827418) (lf 3162467)) (node (lf 3246879176145877778440) (lf 105565801365660) (lf 138004616012003) (lf 12482723875)) (node (lf 2214830097) (lf 15638012041) (lf 1126034063570387122) (lf 16241279043))) (node (node (lf 9740205152083120300038) (lf 62126769446959) (lf 7852466261) (lf 3195139)) (node (lf 7674638256168252833928) (lf 35737953558553) (lf 70374918914128) (lf 85771570872336)) (node (lf 237595) (lf 4722659250934043246624) (lf 68727060930605) (lf 11677769774)) (node (lf 811043) (lf 6241755211) (lf 7986896951) (lf 16241279077))) (node (node (lf 11476787339) (lf 63225878470707) (lf 14967054487) (lf 3326245)) (node (lf 14161240211) (lf 16711622809) (lf 958565) (lf 85772107743256)) (node (lf 3394471143134332141580) (lf 1663171) (lf 1974385) (lf 133053121708086)) (node (lf 126456052375686) (lf 61028331806795) (lf 136905574121656) (lf 16241361010))) (node (node (lf 43433863553039) (lf 1466517) (lf 5973286937) (lf 3195205)) (node (lf 3691192343) (lf 1126003273486450842) (lf 66527500754985) (lf 10469269532)) (node (lf 34087008157718) (lf 15503843527) (lf 64329148424243) (lf 113262583201856)) (node (lf 129205167022219) (lf 5436465169) (lf 16846315707) (lf 129205167022219)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 1728595) (lf 8658067577)) (node (lf 114909770817679) (lf 4353710854812276670486) (lf 1024093) (lf 3309929)) (node (lf 101715094462601) (lf 532543) (lf 138004481728683) (lf 15435874339)) (node (lf 4362346513) (lf 7181295691) (lf 68727597867123) (lf 1015875))) (node (node (lf 109961364447366) (lf 62126769446953) (lf 14832804051) (lf 3326211)) (node (lf 1812127763) (lf 66524816023593) (lf 1859683) (lf 102264245534736)) (node (lf 3959644171) (lf 106115288670369) (lf 15906717900) (lf 133052584837166)) (node (lf 30239724216359) (lf 14027432139) (lf 66528440393817) (lf 131956831289446))) (node (node (lf 13624500363) (lf 12550856883) (lf 14161600663) (lf 3244331)) (node (lf 86321931657363) (lf 4501284810151336230938) (lf 4353927054535982366758) (lf 102264782405656)) (node (lf 103914654638221) (lf 1646787) (lf 62129722695761) (lf 12482797626)) (node (lf 7046897705) (lf 495439944778072078) (lf 2056315) (lf 7046897705))) (node (node (lf 5301723143) (lf 2007225) (lf 16711885013) (lf 3342661)) (node (lf 100615582834835) (lf 35738222026797) (lf 136904835915977) (lf 105563585773596)) (node (lf 1318945) (lf 8486430125394151096454) (lf 4501537041969656250418) (lf 131954281152576)) (node (lf 128655344099466) (lf 7583965257) (lf 4722929499901061333052) (lf 128655344099466)))) (node (node (node (lf 11208302727) (lf 96768768688270) (lf 16309199059) (lf 8658034801)) (node (lf 97317584773257) (lf 100617327796375) (lf 8389369933) (lf 3277173)) (node (lf 6789122479188201341064) (lf 516151) (lf 1062978719843958954) (lf 16643981347)) (node (lf 106113677861009) (lf 113813212455051) (lf 16712114419) (lf 128656685744206))) (node (node (lf 2885902347) (lf 132504104607919) (lf 16443449557) (lf 3162391)) (node (lf 5570453523) (lf 12953526455) (lf 106994141370980030466244642) (lf 113259361976336)) (node (lf 102814874558603) (lf 106115489988768) (lf 7584211023) (lf 105565330604086)) (node (lf 56628003266567) (lf 14832771277) (lf 4722911483303528562776) (lf 131957099724906))) (node (node (lf 112710479093899) (lf 16308986035) (lf 122060287918230) (lf 3277107)) (node (lf 14295408787) (lf 103916399648923) (lf 127008828350631) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 1745097) (lf 132507057660081) (lf 126456320278586)) (node (lf 58827831894059) (lf 936862535504150670) (lf 8389615675) (lf 58827831894059))) (node (node (lf 113809185431691) (lf 1098981675520901268) (lf 16711884953) (lf 3162451)) (node (lf 12282175639) (lf 68723570860061) (lf 136355549880520) (lf 126454307012636)) (node (lf 270365) (lf 5436416009) (lf 134706483716307) (lf 13825065027)) (node (lf 7315365933) (lf 132505178595533) (lf 1056887) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e11882390e4d 0x1f4c359822f0d71 0xfb429f83d48fa7 0x14f429f879c8fab) (w 0x1f661c383628faf 0x1f6e1f2838107c1 0x1f763db85410e61 0x1f7429e854b0e69)) (q (w 0x1f7e116832e8fbb 0x5ba3f0c4710dc5 0x62c18b87e38276 0x11c437347e58ece) (w 0x13c04547e78f92 0x1fae20083e08fd3 0x1f843dd47ed810a 0x1fbe1c384848fc3))) (q (q (w 0xd8a3f8c4c109c1 0xc4c39147f388fa 0x62c25a47f5862a 0x1fe609d875e8fef) (w 0x5ca3fdc5eb0c21 0x14f430847fd862e 0xc4c15882908fff 0xa840da84d49003)) (q (w 0x201615582a29007 0xf8a403c5ab0b81 0xedc3ec48098042 0xd8a406c3e31017) (w 0xd8a407c401080a 0x7ac1114811873e 0x20560de820a9027 0xa9a40bc1d905e1)))) (q (q (q (w 0xcba40cc0fb0386 0xbe4381481b845e 0x207e07482a2903b 0xfec410c1930969) (w 0x209618c87269047 0x118a413c31f0e7d 0x150c3db482981fa 0x4ec0b8482b8a76)) (q (w 0xf92417c18b105b 0x16ac3a4480d901a 0x16c43dd48318b52 0x832418c8310ea2) (w 0xc44392483383be 0x9a40094835862a 0x1976354865c906f 0x20e61c284dd09f9))) (q (q (w 0x184c1ff839f07b9 0x20f617d83289077 0xda41fc22f0415 0xe1c2314841803e) (w 0x13ac26b48438702 0x21162d4854309af 0xe041bb83ff06c5 0x21260778172908f)) (q (w 0xcaa425c31f030a 0x186c0c5884d85f6 0x13cc0e284e2909f 0x1ddc393873f0ee6) (w 0x11fc2ea48518ef6 0x215618b832c90a7 0x1da242bc3110659 0x1e6400948598bba))))) (q (q (q (q (w 0x21763b6801290b7 0x19da42fc7590025 0x218632783550c72 0x1fca431c36f07b9) (w 0x71410e47f388f2 0x514006814290cb 0x51612682d68287 0x219e3d285ab0e89)) (q (w 0xaa2434c7430025 0x11fc2e8486b838a 0x1994355864690db 0xc1c39e46658366) (w 0x21c62ec85f890df 0x1dba439c66d06a9 0x193a43ac7770a7e 0x88a31cc1b30c72))) (q (q (w 0x167c2e8464f809a 0xbbc02982ec90ef 0x21ee0f5821c90f3 0x21f61a6835108c9) (w 0x148243fc31d0e4d 0x1de2440c5f103d6 0x1dea441c77b0b4e 0xcea442c73f0b56)) (q (w 0x130428e4887847e 0x222e26085929113 0x22363de84f30f95 0x1f2a447c36f07c5) (w 0x1dea448c73b047e 0x22a449c6290c42 0x22561f183dd00a2 0x1d8244bc26d0541)))) (q (q (q (w 0x1c9244cc5e70bd6 0x2276190889b8636 0x139244bc1c5112d 0x714111489f838a) (w 0xbec17c87089143 0x22962ec86109147 0x229e38083030f89 0x22a6393854d0edd)) (q (w 0x22ae18b83210e4d 0x22b61a6835309cd 0xbc215ec6650579 0x193e30981e90c9e) (w 0x4a332c72b0025 0x1e0400948af90fa 0x22ce0f4821e9163 0xc8410748b5810e))) (q (q (w 0x211e4238568916f 0x11e445cc42108bd 0x15941c484fc9177 0x14f43df48bd8ace) (w 0x18843e448bf8a86 0x95c17648c18c4a 0xa8a462c3071187 0x15a2463c0f704c6)) (q (w 0x1052464c387071a 0xf8c1f28387076e 0x1efc2a387349197 0x150429d8732919b) (w 0xf0429c48cd919a 0xd7c1b08414919f 0x234e2cb85c291a3 0xcaa46ac37307c5)))))) (q (q (q (q (q (w 0x77c16c48d78606 0x93c16b48d985fe 0x12402780a491b7 0x237e29385f491bb) (w 0x2386135827305dd 0xa5a471c2ff0bf5 0x76410848e5849e 0x23a60ef821091cf)) (q (w 0x1914475c6a90c55 0x784476c1b3000a 0x13a42e048ef83b6 0x23ce077829491e3) (w 0x21c247ac225041d 0x18ac00248f785fe 0x149c2fd462b8c5a 0x23e601483e28c5b))) (q (q (w 0xb6247dc5970ae9 0xcb247ec21f03b2 0x6d414a48ff844a 0x240e112832e9203) (w 0x241615782b10dd5 0x241e3b381df0e71 0xd8a40bc2f5102d 0x6f410849098806)) (q (w 0x14c02a85229217 0x13c0288522921b 0x24460de820e921f 0x88a489c2b1065d) (w 0x245e0da891583b2 0xa4248cc1eb043d 0xac43ca4291849e 0x93c2bb491b8eda)))) (q (q (q (w 0x247e0778292923b 0x3e422e49218566 0x15da22ec0110fe6 0xbd41964923882e) (w 0x249e2928562924b 0x19fe33686a90cfd 0x1b1a494c5970f4d 0x8bc495c735045a)) (q (w 0x1f4c495492d8402 0x24be159877a9257 0xf92498c36908c5 0xbfc37b493386de) (w 0x24de27585c0926b 0x24e6013802b08c9 0xf7249dc43d06c5 0xac231493d86d2))) (q (q (w 0x158a4a0c027127f 0xdc4232494389fa 0x251e2cb8570928b 0x17d24a4c24d0551) (w 0x77c3aa494b8a4a 0x253e21b8362929b 0x25462e682770ba9 0x13524a9c5970b81)) (q (w 0x13ec2e64955837a 0x25660f6822292af 0xaa24adc5f10a35 0x1b74009495d839a) (w 0xd04139833e92bf 0x14475866c92c3 0x9b419e466d86aa 0x258e13282a891d7))))) (q (q (q (q (w 0x6ca4b2c26505e5 0x16542fc486190c2 0x25a624d85fa92cf 0x25ae30d86290ef9) (w 0x129e25383610951 0x20a2254c3fb0969 0x11042c548298fe6 0x11941c1845e92db)) (q (w 0x404081801292df 0x17bc132859292e3 0x25d612c82a292e7 0x25de18d82fb05ad) (w 0x18424bcc5a70c21 0xe64336497b8c36 0xe0427243998726 0x187446b497d8712))) (q (q (w 0x25fe311832a91af 0x11124c0c3c50a6d 0xf5a4c1c45708a2 0x141a4c2c53f07da) (w 0x261e2ed853b0a4e 0x5ba4c4c4f30ad1 0x263609d898b8636 0x12324c7c19b0679)) (q (w 0x4bc24649918276 0x158a4c9c5e7072e 0xe5c28649959302 0x26662f68424932f) (w 0x266e138827b05d9 0x5ba4cec06d02e1 0x17124cfc31b025a 0x268e27589a188e2)))) (q (q (q (w 0xda4d2c5ef0c29 0x269e05780ab003a 0x26a6255836f08c9 0x26ae2ee84970919) (w 0x26b61f180231129 0x26be02a804d07c1 0x19ea4d8c54d0c21 0x141cd86370cd6)) (q (w 0x19ee2d486108737 0x16324d9c7dd0e62 0x9c42c949b584ca 0x16842c749b78b16) (w 0x26ee097816e9373 0x1b44dec3ef07ad 0x27060368172937f 0x17424e1c47708c1))) (q (q (w 0x185c39d49c584d6 0x272624b873a938f 0x1cea4e5c1850962 0x126425849cd8c36) (w 0x27462ee873a939f 0x274e2f681ef12c9 0x275626085a10b15 0x1fea4ebc3eb0969)) (q (w 0x12c23fdc725113a 0x125c25849d988e2 0x277627484d293b7 0x1b4a4efc3ef0969) (w 0x4ec0b789e1830a 0x118444e80e901fe 0x125c2fa49e38e4a 0x279e25084b093cb))))))) (q (q (q (q (q (q (w 0x11824f4c31f0c21 0x27ae255897106ee 0x1b4a4f6c5490c21 0x271423384811396) (w 0x272e2f6859d0b1e 0x26e62f682651371 0x1fea4f7c309131d 0x1cb42a485a91372)) (q (w 0x26e64e886108ff7 0x4924f8c5490b52 0xc7c4f840e581ca 0x1fee39687fb0e46) (w 0x184233bc67706a9 0xc408f49f18bbe 0x1ce425587fa93e7 0x1c8a3fdc7311396))) (q (q (w 0x17b44ea49cb863e 0x27544e687fa93ab 0x27562f686148ff7 0x14944f247fb8ff6) (w 0x279639d85dd0b2a 0xcaa48fc31f123d 0x19c0b949f5832a 0x27e61f384b293ef)) (q (w 0x18424fdc497095d 0x13ac26949fd8bba 0x7bc41b49ff8a92 0x280e16583409403) (w 0x281622d802908bd 0x25da503c1950961 0x941ee4a098276 0xf9c2574a0b87c2)))) (q (q (q (w 0x283e15585c0941b 0x17ea508c02107c9 0xddc22d4a1385f6 0x16542fa4a15940a) (w 0x18642f6858b142f 0x119c2574a198e76 0x285e50b858e9437 0x27a250eca1b12ad)) (q (w 0x1cd430c87230b62 0x1cec2ee87dd0e62 0xd9423389e293d3 0x1ce42d489ff095e) (w 0x12ac39683ed143a 0x99450c84b70b02 0x1cd430c852513d2 0x125c2ee85330e62))) (q (q (w 0x1cac3fd83630e76 0x17b424b8a1713aa 0x14cc39a86190a4a 0x1fec1b1873b0bba) (w 0x9c0e647fb8e56 0x1c8a4f1c2a10546 0x27a644e831f04ca 0x26da4ffc3ed095d)) (q (w 0x17b43fd8a178982 0x286609d848a8ff7 0x122250ec1890d65 0x167c4ab4a1f8722) (w 0x16a439c84471443 0x288e4ea87310ff6 0x184425981690915 0xfb439d84970bba))))) (q (q (q (q (w 0x1fec20b84ab0e5a 0x189451187dd13aa 0x186439d41698e6a 0x1b4c1218a029447) (w 0x6240c287270d66 0xd8a512c1770316 0x28a62998a27883e 0x5a63fd872b02d2)) (q (w 0xa8a515c9ff0e59 0x12ac5154a2d8196 0x167c12d858c9457 0x19c63388354945f) (w 0x125c4ea8a2b0e69 0x9ac2c64a2b8e76 0x119c4f28a3190ee 0x5a426085ed1456))) (q (q (w 0x28ae2db85f493cb 0x1382519c37309cd 0x114c4ea4a3589fe 0x13044f28a350ff6) (w 0x13cc2e6416982d2 0x1cac514816893cb 0x12220b4c9cd0ff6 0x4ac24547fb892e)) (q (w 0x4c07c89e09453 0x17241514a378e56 0x4ec16d45c98b1e 0x93450087251473) (w 0x1cac1bb84610b92 0x181430684ab0bda 0x76439885b10e46 0x172401584609403)))) (q (q (q (w 0x1c9a51dc26512c6 0x93417d82a3058e 0x1c9409d82db05b2 0x18342f68a011476) (w 0x1cc42d887230c0a 0x113c5104a0183b2 0x5a42f685211402 0x4c13385c8947b)) (q (w 0x1c922e4c97113d6 0x25c42e48a3b1322 0x125c51e83910742 0x1c8c30285ed0e56) (w 0x172639d87310b62 0x26e24b8c0ef02dd 0x21da4f5c7dd063e 0x99416382a3089e))) (q (q (w 0x26e451dc89d1156 0x27542e489eb0e46 0x17263ee872b06c6 0x163a4dcc031014d) (w 0x17224f5c59f04b6 0x12122e4c7351446 0x288e22d846501fe 0x12ba33ac67506a9)) (q (w 0x16fa51ec3ed0c3e 0x28fe27585a90c3e 0x1b4c07f82c50545 0x16a430f89fc9483) (w 0x291613b89e29487 0xc7c39182650b1e 0x1cc42f68a43113a 0x1f7439a873b0e72)))))) (q (q (q (q (q (w 0x61425845c98b92 0x12c423389c49487 0x17b4512859f0b1e 0x172439d84970c36) (w 0x28ee51d89ca948f 0x12ca524c06d07ad 0x1ce43108a4b892e 0x102435981890e76)) (q (w 0x5a4523894307ce 0x17262e4872b06c6 0xd52523c4670961 0x90c359467f8cfe) (w 0x29360c581890e4e 0xe924eec9dd0b99 0x28041bb8521000e 0x16c4391829b1386))) (q (q (w 0xd840b4872b13fa 0x163c23b85d11476 0x15242f685c90b3a 0x1cc44ea84ab0e5a) (w 0x26462f589909387 0x270e39d861b1385 0x26ca500ca430da5 0x38c22249b38bba)) (q (w 0x28ee0c584b0888b 0x147428d80570749 0x15242d489fc949f 0x271c39d8a518e62) (w 0x295652688bc94a7 0x1ce42c789e914a5 0x11c4520872293d3 0x294451e88ab063e)))) (q (q (q (w 0x27e251ec4970e6a 0x125c51e894314aa 0x293c4f485810e76 0x271c4ea84ab0e5a) (w 0x17241b089c30e72 0x17260b485ed0e56 0x116a4e1c30905dd 0x12ac30a49c786de)) (q (w 0x28f61b287d493d3 0x172450bc5ed142d 0x290627985628b93 0x25fa528c6190c21) (w 0xd941ec4a538572 0x295e157832e94ab 0x296615180270541 0x131252dc2c70ba1))) (q (q (w 0xd4421244c586a6 0xe961a783a4884b 0xe9a1bbc34d06ed 0xd3c1d443a7869e) (w 0x202e1a7880a8753 0x24aa431c4ab10c5 0x17b4444492b8646 0x26661a889989113)) (q (w 0x166a0f2c1ab03c9 0x18a43fb459b899e 0xd161a283668fef 0x13c20f3c1ab03cd) (w 0x133c2cc43678996 0x9560d6825489e3 0x14c20d6c1ad04a5 0xd2420e4253899a))))) (q (q (q (q (w 0x78e0d581e2883b 0x12f20e0c1a90381 0x6bc25d44bd835e 0x12fe0d784be8977) (w 0x2512298c0f91175 0x189441145998956 0x20f6188883c9047 0x225a45dc6250951)) (q (w 0x177c46c43318662 0x23662ee897a912f 0x213a1cdc3470735 0xc7c490484f862e) (w 0x23be0d588ee9243 0xe624a2c31f0525 0x17742444399868e 0x297e31484b094bb))) (q (q (w 0x12ba4bbc5df12ed 0xd344234a618c4a 0x268e31089a2908f 0x12531c1811319) (w 0x18dc00246358c6a 0x18be31780048c6f 0x12318c6310009 0x19140d940058c66)) (q (w 0x191632381b28c67 0x6ca323c6490365 0x19340d946498c96 0x192e33783548367) (w 0x16ca1aac67306a9 0x1aa434745b38d4a 0x19be35486788c9b 0x194231fc6a90c7d)))) (q (q (q (w 0x1aa432a46518d52 0x16ce35485b28cab 0x1912317c6ab0c5d 0x1aac32546458d56) (w 0x18c635386308c97 0x19c2323c6a70c8d 0x1a7400246718d4e 0x192634e8648800b)) (q (w 0x18ea1aac69d06a9 0x1a34321463b8d1a 0x19ce34686828c87 0x19d231ac68d0c69) (w 0x19ac32946758d1a 0x196633586588ca7 0x19a2331c66b0cc5 0x19ac31b46698cd6))) (q (q (w 0x12f61a584bc8c6f 0x12fa25dc34b0975 0x132425e434b8696 0x12ee26484ba897b) (w 0x130a1a5c4c90695 0xd4c00944bf86a6 0x19ae38980128993 0x4a33cc7830025)) (q (w 0x1e4400946838f0e 0x1a3e3c680128d1b 0x4a34ec6f90025 0x1e2c00946a58f2a) (w 0x1aa635e80128d4f 0x2002355c61d1079 0xc6c41747138b56 0xc6618c88968f07)))))))) (q (q (q (q (q (q (q (w 0x276a400c1891339 0x16a44d1482f8c36 0x225e30f8a2a907b 0x268e3958a270b91) (w 0x289e1f0804f0cc9 0x15a2515c5430c21 0x179c3084a6589fa 0x29a61e2856694cf)) (q (w 0x13bc4304a6b866e 0x14c0fa44ef89da 0x29be17d885694db 0x25b2538c397091d) (w 0xe5c4c3496d886e 0x299e2a28a6694e7 0x184253ac8cd0c21 0x1441d34a778a8a))) (q (q (w 0x29ee1f183dd14f3 0x18e253ec5370ac5 0xbfc4b44a7f8602 0x2a0624d899092d3) (w 0x264a541c59d13c9 0xfc45244a858936 0x2a260e482a6950f 0x1cb2545c04f03e9)) (q (w 0x2a361c8839710c6 0xcf2547c9030acd 0x105c2c74a918596 0x2a562d586109527) (w 0x201254bc4f31329 0x23fc2b44805849a 0x40c3324a9989e6 0xb143694a9b8202)))) (q (q (q (w 0x2a7e20d8398953b 0x2a862f1848b091a 0x165c2f1894b1285 0x15c625b85709297) (w 0x184252ec39714b9 0x14942b34aa38b5e 0x4c42454aa58bf6 0x2aa62f18610954f)) (q (w 0x178c24d83030bf1 0x14fc3084aab8b2e 0x2abe0118012955b 0x1a6a40fc24d103d) (w 0x7fc34dc2530cea 0x2ace02886649563 0xcba55ac597147d 0x169c5564ab78556))) (q (q (w 0x184255dc7391573 0xe5c1ea4abd8bca 0x126c47b4abf8a8a 0x14bc296886091ef) (w 0x14be12483408a5b 0x1742560caad0e69 0x105c22f4ac3956e 0x2b1e2ca85d0958b)) (q (w 0x2b26097849b0915 0x1192565c5e30911 0x19fc20e4acd804a 0x2b3e50f851a8cff) (w 0x1222568c9ff0e69 0x105c5674ad3882e 0x250c567c5c90982 0x2b5e223861495ab))))) (q (q (q (q (w 0x1cdc56cc5970be9 0x2b0256dc52502d2 0x114c51a4add8bba 0x1cc4260861515bf) (w 0x1cdc2e48add0b52 0x177439c87331572 0x105c22d4ab98e6a 0x1f5456ec48906ca)) (q (w 0x116c06584248fab 0x13a45074ae188c6 0x293439385650686 0x2a4439343438316) (w 0xbd41a14a0f8316 0x165c2fa88710a4a 0xd0e39c85a70e76 0x17d443881ff04a5))) (q (q (w 0x19c434c873b0b2e 0x1cbc1a184b307d2 0x11a423687350e52 0x5c55041ff8e72) (w 0x1bc4097816f02e2 0x12cc1f786b30332 0x94e385872f02ee 0xd0e1b684f509c1)) (q (w 0x7fa34cc0770c6d 0x11c4369825314ee 0x2aec2d3846d08d2 0x13a449341ff8e72) (w 0x1cec2cb85bf0bea 0x7fc25783e70b4e 0x7fe55d87350e72 0x122a129c27105dd)))) (q (q (q (w 0x3fc0e54927882e 0xcfa55dc0271543 0x27240ff4ae38486 0x2b961b684e083ff) (w 0x130455c835d149d 0x149429387330bda 0x2b042d488970e62 0x1ce41e6872b0e76)) (q (w 0x2ae639a81ff0e6e 0x1072560c4c10685 0x236439d40bd817a 0x2b04398854915cf) (w 0x29dc399873702d2 0xd8c2048a1c95d3 0x1cac2e48ad5083e 0xe242b24a1d8bda))) (q (q (w 0x287650e8a4d0ace 0xcb40ea83010365 0xd2c39384d5065e 0x13a434882430e62) (w 0x19d43598ac1044a 0xfbc56a85670ac6 0x287425983e707d2 0x17b438587290e5e)) (q (w 0x11a453b87330e6e 0x7fc55c8ae908da 0x492385c73b0e72 0x97c2c6827704fa) (w 0x3f427381f1003e 0xe84211866506ea 0x2b0428d8a4f0b92 0x152439888890982)))))) (q (q (q (q (q (w 0x1ccc2f68ae90e16 0x119c1e6872b14ee 0x11c436981ff0e6e 0x1a42385cab90e72) (w 0x19ce25e841d0ce6 0x1cea50ec2c10545 0x139a526c5250bea 0x108c33283750392)) (q (w 0x146c52785c90742 0x1cac2f684c11582 0x26ac05e848894ef 0x17d429583550d02) (w 0x1cec1cb87290e5e 0x1c8c5268a770e66 0x16a42d585b70e62 0x11a423683cd0e16))) (q (q (w 0x2ae439c81ff0e6e 0x15a20ffc9ff017b 0x2894258452b8486 0x2f605e81ff0e6a) (w 0x118a0ffc4c10a35 0x272405e470b81fe 0x28dc07e89e0817b 0x28960c5832a8e53)) (q (w 0x185251bc59711bd 0x1cc31b4a4d8bae 0x2ae6137812494ef 0x2b06273838509c5) (w 0x293a56ac3ed0969 0x293e26081ff0772 0xbc2574c37508c5 0xbc2575c2f304da)))) (q (q (q (w 0x2bbe0f78aed827e 0x2bc607e80f90cc9 0x185205ec9d10179 0x16f42fc49d18be2) (w 0x2bce29c895a8b7b 0x2bd61af836d15c1 0x5ca57bc4170ae9 0x9941504af981d2)) (q (w 0x2bf61cb83d695f7 0xd0257fc2ab0655 0x1b4c1688b018486 0x63c0c687270d66) (w 0x2a620c7c1770322 0x195c0f2419193f2 0xfb425941e58c8e 0x195e2d689ec8c8f))) (q (q (w 0x159a4f6c2c70675 0xac0e54a998486 0xa9a581c4e309c2 0x1742582c2a904d6) (w 0x10d44054b0788ce 0x2c2e15585ce9613 0x2c3623d847706c5 0x1382587c4670fed)) (q (w 0x13dc5724b1189ee 0x2c4e0818ae895cb 0x1206241848106c5 0x2542241c2d10681) (w 0xefc3ec4b1589e6 0x13e44a847d9887a 0x2c6609682d8962f 0xa9a58dc2d10ba9))))) (q (q (q (q (w 0x78a58ec46309ba 0x1cda58fc6330caa 0x98c1544b219552 0x1cc458a87349647) (w 0x2f2592c5490a7e 0xb0c2e84b27962a 0x2cae12b82ee9653 0xfb45254b2d8616)) (q (w 0x263a597c73b0e6a 0x1bc416485d104f6 0x62c0bf86d30e4e 0x16bc3918b2f030a) (w 0x1cec5928b2713fa 0x27f2593c0bd0e6e 0x2c9c3988b2f8b5a 0x1cec39b80bd164a))) (q (q (w 0x195e2f18656964b 0x2a7a565c3911595 0x13cc5684a9f8832 0x2f424b846715a3) (w 0x119c52f4b27964a 0x1b4c2958727032a 0xfbc39a86b308fe 0x2cc625783e707da)) (q (w 0x2c942338497164e 0x1cc2592c73b017a 0x195e39b8b250cae 0x11ec2e485ed15ad) (w 0x2b3a592c657017a 0x17b430284f702d2 0x27aa567c73b092e 0x1182593c5ed08aa)))) (q (q (q (w 0xa8a599c5c9070a 0x2c9c59985890586 0x2a6a593c5ed0c2a 0x4ec599872513a6) (w 0x122424684170256 0x167c5944b338c0a 0xe44593851a966b 0x1222593c5ed1666)) (q (w 0x13e429c4b338c0a 0x125c593816906ba 0x1cc42d887230e76 0x2f432b8b25159e) (w 0x2c9e2cf85cc959f 0x2c9432b80bd159e 0x2b465688730959f 0xa8a592c25b0b21))) (q (q (w 0x2c942c38b378896 0x2b5e56b858a964b 0x16c42618723164a 0x195c3958ad109a2) (w 0x119c24b85c70b96 0x65452f4ad1817a 0x125c59880bc964b 0x642568cad108ce)) (q (w 0x2b4439d4b3185f6 0x105c5994ad1959e 0xf5c0b3848c9667 0x125c1cb83ed0966) (w 0x2ce609d89aa82cf 0x125c59989730e4a 0x130c39885b10e46 0x1cac0b3873509e6))))))) (q (q (q (q (q (q (w 0x181430580bd0cae 0x1cec5938733072e 0x2b3c56880bd0cae 0x2b3e074816e82cf) (w 0xbba07dc0fb1511 0x6144174a8984ca 0x119c05e847f0da6 0x2cce12f858e95a3)) (q (w 0x2b4439d4b3b8b3e 0x17740b3861095a3 0x2cf62cf89e482cf 0x152429f87310e6a) (w 0x2b4405e865702ce 0x130457240bd8e76 0x147c02781f082cf 0x13143ee853312b6))) (q (q (w 0x195e1ce886307c2 0x150c46684f30e61 0x14cc1b1495b8e66 0x2b961b784e095a3) (w 0x280259fc27b0679 0x2d0e2338b4188fe 0xf741f2807f11a1 0xa7427384c70746)) (q (w 0x10e454d85d113ca 0x271c1b78ae108c6 0x16b42d787310e46 0x20b254dc7370e56) (w 0x2f439683e100ce 0x1bc41868a0e968b 0x62c0c786d30e4e 0x1f745a28177030a)))) (q (q (q (w 0x1c9405e872d10c6 0x17420c7c95b0be2 0xe4459c4a0f8b46 0x1cec2f88725031e) (w 0x191432d418f92b6 0x2024231423b8476 0x63c30a465b86e2 0x1c9a0c7c9511642)) (q (w 0xf92404c6d31636 0x10e41b1495b80fe 0x118c55d84e69673 0x2a6c5904abb86de) (w 0x2c865a180bd0e5a 0x2d16041807f0cc9 0x23445a28a1f07c9 0x2b8421c842113ca))) (q (q (w 0x178c4e3836f082e 0x843f44a1f8e6e 0x12241c883e50a3e 0x2d1e22d8463082e) (w 0x65c36984830e4d 0x15844fc8177030a 0x2f439684070d66 0x6140cb88089693)) (q (w 0x101c3598b4913f2 0x2a6c0c78a1f0fba 0x2c845a180bd0e5a 0x202627981cc831f) (w 0x287e2ea82c91605 0xf8a54dc5e11455 0xdbc431865b1566 0x2d0e3ee8aa89643))))) (q (q (q (q (w 0x9c45a4c27b05dd 0x28063f98a009697 0x1cb43958863073a 0x118a5a6c467017a) (w 0x271c1b78b210196 0x2d3e09d81749643 0x2f43968b4d1641 0x286e1f38a1a96a3)) (q (w 0x10845a28acb07c9 0xdbc20b8ae111a2 0x2d4450d8737138e 0x169c5a180bd0e5a) (w 0x286e39b818f0e72 0x2b2e2338a0d1699 0x169c56d8571168d 0x165c2f180bd0e5a))) (q (q (w 0x2c8420b84070e76 0xdbc56589c715ea 0x15c639b80bd0e5a 0x119c39586571401) (w 0x1cb42d38611141a 0x119c39b85e3017a 0xda457046578e72 0x252c39d4acb86be)) (q (w 0x27e24a5c7370e72 0x252c20386b30312 0xf824a5c0bd0e5a 0x2b2c4a549f9809e) (w 0x1cb439c85710cae 0x15c60c78a1b017a 0x1b4a32bc5d915b1 0x119c238846315e2)))) (q (q (q (w 0xd845698a229297 0x14401183a70396 0x218c1f18a8d071a 0x1ccc2f0818f1642) (w 0x2b941b784e70e6e 0x1cb43958571098e 0x2a8250dca0d017a 0x252c23186d3000e)) (q (w 0x139c50d846708e2 0x131c0c7873906de 0x2f4396872b0ae2 0x36e06d80d29297) (w 0x28d2438c59710e1 0x105c2324a1b8712 0xe4402884890e52 0x1cc2394c3dd07c6))) (q (q (w 0x17844a58a8d9456 0x1ce42d385710e66 0x17d20c7c737031e 0x15462cb84af0aa2) (w 0x72a2b8c3690b91 0x67419e494b8046 0xbfc39386f1058e 0xbd42f7872505f6)) (q (w 0x2b66163833c9543 0x13c2550caa10bf5 0x21da350c6750d42 0x1b4c393847f05a2) (w 0x12c439c81850316 0xee449d4adb831e 0x12bc1f387289687 0x2f4396836f0962)))))) (q (q (q (q (q (w 0x1fc450d8b50968f 0x2f4396836f0982 0x1cec2ee8b469437 0x26ce56d873b1366) (w 0xf9c55d89e10965 0x119c4e38b210b06 0x278630a80bd0e5a 0x61436982c910ed)) (q (w 0x2b6e562848a9577 0x12cc1fd8aa10d65 0x175c2d887231576 0x29d42f687330a4e) (w 0x119c39a85d70bda 0x2784398873b0e72 0x1a8621786a093c3 0xf82550c38507b9))) (q (q (w 0x40422f4abb8746 0x1a842fa4b478846 0x15c62b8845a8d43 0x63c4d989e10c29) (w 0x1c8c1b7870a93c3 0x2d362d485ab0e62 0x2d342ee8a1b14e9 0x1b4c23380bd0e5a)) (q (w 0x286e39d85b508e2 0x11c43698b4d15cd 0x1f7405e872d08ce 0x63c4d989e11436) (w 0x1fae1ce87ea9367 0x13cc43183bb0ac5 0x150c39949e187fe 0x286e2eb85ed0c22)))) (q (q (q (w 0xe742e4844907b9 0x29d61ce83dc8b93 0x2b92484c3ff1211 0x13cc4f289c70afe) (w 0x174414d859095cf 0x2d3620f859d08be 0xd8c20184f914f9 0x1acc0c4882c96a3)) (q (w 0xe7c1f0806700fe 0xffc32d866516a7 0x27542618b4d16a2 0x1c8c5a389a50e4a) (w 0x2b9c398872b0b62 0x1cb40c789b31682 0x196c5134b55817a 0x5a41b1852107fe))) (q (q (w 0x108c20f85ed0e56 0x100c49e41698ae2 0x1ccc2ed8a2a927b 0x1cc45aa89d5144f) (w 0x1cb44d9818f15ce 0x2d065a0873b017a 0x199427c83a302d1 0x15c4211865b164e)) (q (w 0x1cac2b8841f1212 0x1c945a98b50964f 0x2d1c4d28b4d0cca 0x2c9c573872b0986) (w 0x1cb4233865b0e72 0x2b9c5464725817a 0x119c59387330bb6 0x2a3605e872d0e72))))) (q (q (q (q (w 0x2d362e8826b0b21 0x1c9439185b11519 0x119c57387310e76 0x1c9605e872d0e72) (w 0x2d4420f859d1699 0x2c9c261872507fe 0x2f4396872b15ce 0x63c5a084670e72)) (q (w 0x139a392c9b30e72 0x108c2c186650046 0x203441d8af11352 0x20ee1b0872b06de) (w 0x20ec39885a91435 0x26cc1ae8361090a 0x1c942da80bd0e5a 0x29e41f1483b831e))) (q (q (w 0x280250dc36f10c6 0x20ee233872b1076 0xe7c5788ad31351 0x1ca253cc8630722) (w 0x130c4db84b10892 0x121439985db14f2 0x1cac1ae83610b92 0x16d405e872d031e)) (q (w 0x1cec41d84670e4a 0x2834233872b1402 0x107c48444c388ce 0x172639589c71642) (w 0x268a394c36914f5 0xf720b4c169073a 0xda432d83e31566 0x15c421181690806)))) (q (q (q (w 0x172439885a9144e 0x5a639d80bd0e5a 0x5a2201c26905e5 0x1c944d9818f0986) (w 0x63e130858e82d3 0x287a261c3b9129d 0x1726260857189e6 0x2f439684ab02d1)) (q (w 0x5a60e48a32817b 0x1c960e4837309c9 0x109205ec9c90179 0x11dc212483b886a) (w 0x118c06589c6929f 0x26a24d1c36f0956 0x17424d9c0cf018e 0xe3451a49c9853a))) (q (q (w 0xdac5884a0189c2 0x283645d86b286d7 0x287e1b4842308b5 0x267241bc83705dd) (w 0x93c48f4a27825e 0xd8c1e285629467 0x2f64e680bc94f3 0x22724e6c4f309c1)) (q (w 0x279c3784a8d860e 0x2b9e13d85ce9567 0x2bc630486030bed 0x2acc0bb819d1419) (w 0xcf40bb80bd0c06 0x2f2506c4670e6a 0x28365068ab3951a 0x2f418f82bf0e45))))))))) (q (q (q (q (q (q (q (q (w 0x183430188d29623 0x2d063018870964f 0x283639d8b111419 0x18a588c38d09fd) (w 0x2a7439143bd877a 0x12ca54ec31f030a 0x2a3419e4b4d87f6 0x2c840e64a8d817a)) (q (w 0xa8c15084ab0206 0xf9c1f6872d04ae 0x227418f87230966 0x2c860bb80bd0c06) (w 0x1cd25a9cac70bf1 0x125c5068a8d1642 0x2a742584a0d8e76 0x2a3624b80bd0c06))) (q (q (w 0x11c436982c51395 0x2f454682cd0e72 0x28d2506c73b141a 0x32c0094a8d8982) (w 0xdc42314a9d804e 0x2d5624b87529643 0x2d5e3a585450e89 0x20c25acc49714bd)) (q (w 0x7a41784b5b86de 0x2d7e15c875096bb 0xbca5b0c4990965 0x29542314b6383d6) (w 0x2d96238882e94ab 0xe9a5b3c4c10a45 0x20325b4c3e50802 0x16641b88463086a)))) (q (q (q (w 0x2db623888ba96d7 0x87a316c5db0c59 0x1e40b84b6f91fe 0x4cc09b863696e3) (w 0x89c11486328267 0x2dce042821e826f 0x2dd609a81390c69 0x2dde11382290365)) (q (w 0x1fb25bcc5ad1579 0x5f41964b7b873a 0x1ad40c488ba96fb 0x8c10b81ca96ff) (w 0x2e0e30089da9703 0xcfa5c2c4990915 0x1cfc3798243061a 0x6240c5817f0d6a))) (q (q (w 0x1d4c2338b8302ee 0x2e1e2a487449707 0x2e2621f84350b15 0x1504391808516fd) (w 0xd025bfc53f0e8a 0x1b5411e80ad023a 0x6240c2873f0d6a 0x2d5425881770316)) (q (w 0x1504391860116fe 0x1c8e5c1874d08ce 0x20025bfc0810441 0x18044fd4b838276) (w 0x2e2e120821e93f7 0x12ba5c6c1eb05e1 0xf9c300846716aa 0x157c10f47238e46))))) (q (q (q (q (w 0x2e3e04383e48abf 0x88a5c8c1cf0445 0x7dc1114b938056 0x2e5e1208220972b) (w 0x2e662b385130c29 0xe925cdc3b7074d 0x2e76291851d0776 0xbba5cfc30d1521)) (q (w 0x4f40af4ba184d2 0x2e96186833c9747 0x5925d1c0dd1745 0x269a061c1610186) (w 0x16324d3c0af071e 0x142a5d3c25f0b3e 0x3341764395872a 0xf144a14ba985e2))) (q (q (w 0x2eb6031815c9757 0x5c25d7c3970919 0x20c1f14bb1825e 0x6d41074bb386e2) (w 0x2ede27d8950976b 0x2ee622d8a9d08c5 0x118a480c90109cd 0x3240094bbb9076)) (q (w 0x2e6e5cd83e2977b 0x2c261f18b0908c5 0x119422f838306ed 0x2f060fe88ec977f) (w 0x2baa5e1cb0d0ba1 0x7141534bc583d2 0x2f260da8296978f 0x118a5e5c1cb09cd)))) (q (q (q (w 0x2f361b88599086a 0x139a5e7c1f10a45 0xd9426c4bd186de 0x2f561b78bca97a7) (w 0x11925ebc1cd1609 0x6e44764bd99776 0x2c244d441b9837e 0x20320dfc36f1266)) (q (w 0x1352584c4350892 0xdbc2724bdb8972 0xe341c2846297bb 0x2f5c0118b0497bf) (w 0x8c01284e697c3 0x2f960da821097c7 0x1ca61ae88430e51 0x82a421c1d90a3d))) (q (q (w 0x13cc2714be7836a 0x2fae28a83a697d3 0x2522568c8c915a1 0x12e42b94949836a) (w 0x14741dd852297db 0x27c630c89f097df 0x2fc603c806b0d7d 0x1fd63fa887f0e7d)) (q (w 0x5ca43fc62515a9 0x3bc3fe4bf380f2 0x2fde117885497eb 0x1bea5fcc1890d71) (w 0x2ff63ad8bfb825a 0x23625fcc18b17f1 0x2b5c4e24bff8b62 0x14e428e49c58b1a)))))) (q (q (q (q (q (w 0x1e43b7453997de 0x1b2411e877895af 0x30062cb88f697df 0x87c10e804d155d) (w 0xc7c18d873c955f 0x272e19089ca9807 0x30161788ba9155d 0x2bf2413c317104d)) (q (w 0x180c49b4afd87e2 0x183c57e4c078c1a 0x302613b858c95fb 0x302e16582c1104d) (w 0x14da5a0c4a11681 0x30362b285690782 0x1d52607c3ef0965 0xe5c4d54825904a))) (q (q (w 0x304e13982ec9823 0x304a603c597180d 0xfec3d04c1384d6 0x12643844c1587de) (w 0x11c43674c17892e 0x20d44124c198e0e 0x20d65ef84fc904b 0x277e238860313bd)) (q (w 0x208a5efc4990de9 0x108c5df4c1b88e2 0x307e30189ce983b 0x2e72610c1c30551) (w 0x125c2454b9d8be2 0x268c2e58ae49847 0x309e13582ea984b 0x1e8a5d0c5ef1741)))) (q (q (q (w 0x305c25849299252 0x183430185c29853 0x2c9e2388b269857 0x7d25ecc5ef17b1) (w 0xc1c19e4c2d8be2 0x21be437833c985f 0x30c611e8b4d0d69 0x30ce36a8c0b10dd)) (q (w 0x30ca618c6031861 0x30ce1698827063e 0x292a61ac31f10d1 0xf1c0314c3787f6) (w 0x2e760f58b9c9873 0x2a4a61dc1eb0a45 0xe5c2854a938b2a 0x30fe18f874c987b))) (q (q (w 0x163a578c52715e1 0x31065d085ef019e 0xc7c41382d310dd 0x1d445b68c3290df) (w 0x30fc11e86b5059a 0x6044e58827047e 0x30cc4e5823d0d6a 0xcfc413886f063e)) (q (w 0x3032437c827060e 0x882619c21d03d6 0x131c2714c43838e 0x882622c5f10bde) (w 0x2ef4623c021004e 0x312e15382a11893 0x148428f85ed0989 0x17441c684fa989b))))) (q (q (q (q (w 0xd74209438d8b9e 0xd8420744118822 0x313e10982a08827 0x9ec4cd805305dd) (w 0x1312628c61304e2 0xcc0904c538b02 0x315e279856498ab 0x1842553c5eb154d)) (q (w 0x18a44fa4c598c52 0x31763148a5698b7 0x272a62fcbf10419 0x318612b826b110e) (w 0x2ef2631c40b06c5 0xa8415380870112 0x16b42694c658442 0x2b84004837689a7))) (q (q (w 0x172c5884c67884a 0x31ae60482a298d3 0x31b629984f506c5 0x1f42637c055028d) (w 0xa82638c61b0c42 0x65462e4c73858e 0x31d61c484fe98bb 0x87a63bc2c70ba9)) (q (w 0x31e61c484fb0ac2 0x1f1263dc499154d 0x9c41504c7d872e 0x3206067845e98ff) (w 0x320e22d83851429 0x237a642c04f0439 0x321411048df892e 0x173c21f8ad0990b)))) (q (q (q (w 0x1f6a21fc5d5181a 0x25c2568c35d074e 0xc2419e4c8782f2 0x7ac4cd4c8985a2) (w 0x1d341f687449917 0x323e0c48170991b 0xd8a648c12d02e1 0xf042904c938b46)) (q (w 0x325e0968318992b 0x326617f812d05ad 0x1d1264dc0e10251 0x165413f4c9d80f2) (w 0xb5c2fc80d5049a 0x3562ef82ff029a 0x327e33b80710c6d 0x131a650c5471065))) (q (q (w 0xd4454e44c786a6 0x328e4378c02953b 0x2d121dec04b0779 0x17b40ff4b45810a) (w 0x24ce255893283ff 0x2d0a5cfc19b173d 0xd442614b43869e 0x32260cd8c888987)) (q (w 0x2bba4e3c4ab138d 0x18745374aef8be2 0x100e2f7840294df 0x2e8a49ec4ab1279) (w 0x12ac5d94ba38616 0x2e9e2f78ba69767 0x21c25e6c4ab1799 0x186431648718c2e))))))) (q (q (q (q (q (q (w 0x30860818c208c5b 0x2b2a32dc4ab0cb5 0x184c5ec4acb8956 0x191e312864697b3) (w 0x19fa414c00b1051 0x177c4b4467f8692 0x28de2f08a3692d3 0x1ca250dc4ab1435)) (q (w 0x12ac0df47298956 0x2c261a88b08837f 0x17d2652c61712f1 0x185c5554ca78c32) (w 0x32a63128aac9557 0x17e2527c5ed149d 0x13342964cab8c3a 0x295e1898a568a5b))) (q (q (w 0x6e25b5c00b16d5 0x132c27741b98352 0x13be29d8a508997 0x3172528c6210969) (w 0xc5440d4c5d8626 0x2a3e3118a8e9037 0x2cc2480c5ab1201 0x177456443118622)) (q (w 0x2cc618d882c9593 0x2b2a50fc4ab143d 0x9a46204cad88f6 0x28de30f8a369883) (w 0x3182584c4471611 0x17646524c6184da 0x265e2a28996994b 0x294a543c53f150d)))) (q (q (q (w 0x12ac5b54caf832a 0x13be2ed84ee96d7 0x206a54dc5ad1535 0x18042a8481b8c4e) (w 0xc4631483108aa3 0x1ea0c8c6290321 0x1c2203dc6310c7a 0x84566463182fe)) (q (w 0x2b360e18b048c7b 0x73a658c3031955 0x1b32659c02b09ba 0x1bea65ac7a707de) (w 0x7da65bc6af07de 0xcea65cc21d190a 0xd7429b4cbb857e 0x32fe28c821e997b))) (q (q (w 0xcec660c26d0545 0xddc2314cc3857e 0x331e01082a6998b 0xe3265eccbd09f9) (w 0x33c2c94cc9838a 0x333666482a69997 0x131a667c053155d 0x2b0427f4cd18a2e)) (q (w 0x15c0f84ac189c6 0xcf228ec51d0a36 0x13cc2e74cd3857e 0x335e12c82a099ab) (w 0x33662e782710545 0x336e2b183c914f9 0x50266ec4e91341 0x31c0824cdf818e))))) (q (q (q (q (w 0x338e183888699c3 0xb343a98b270ea1 0xaac1998ba10e9e 0xc7c07c86d519c6) (w 0x2c9e0808c03018e 0x8fc1a082bf1945 0xde1c780369743 0x13f41b1847714b5)) (q (w 0xdc05483890812 0x87c0f68049181a 0x3c62381a100fa 0x3fc11f8c85038a) (w 0xc6c42f827b061a 0xafc443823f188e 0x221c1838ba1164e 0x4bc0b64ca3857e))) (q (q (w 0x1d1435a86f300da 0x41445a819f0336 0x2c9c6518c0310d2 0xc7c11f80e9188e) (w 0x338a593cba102ee 0x2682651cc031816 0x30cc274860d0c06 0xb343a882ab0daa)) (q (w 0xc1c4438ca3047e 0x22f24d0c31f1806 0x8fc606823f197a 0x8c10f81eb1867) (w 0x8fc16689a1038e 0x26866018307110e 0x3032672c4070341 0xb34155875119ba)))) (q (q (q (w 0x18343018307110e 0xc7c65186d5047e 0x31841754cdd9806 0x309a673cc03009a) (w 0x221c6738c35027a 0x87c4d08c030612 0xc1c5d44c27847e 0x17c44d0807d186a)) (q (w 0x300c66e81eb043e 0x7ac61381a1047e 0x328c5d08c0319ba 0x2c9c11f8cc29343) (w 0x318444e49a19342 0x30b41774b279342 0x2e8600680c705d6 0x1384263844f13a1))) (q (q (w 0x173c0e6859f08a2 0xa84013880918ee 0x22741638b270546 0xbba593c9a11396) (w 0x309e18388c514da 0x1acc39c89df0e59 0x24cc0bb83210da6 0x9c0e687e900ae)) (q (w 0x1ace4e582a10546 0x1acc175813f0341 0xc8433246b3913a 0xcf459386b28fd3) (w 0x9c3f4833b0486 0xafc1518ba10542 0x227463083071396 0x318415180ff1342)))))) (q (q (q (q (q (w 0x26844e582bf113a 0x1fa607f82a28d67 0xbb24d0c49b10e1 0x99460449df8bde) (w 0x30260e28ac0964f 0x30b63e585970f8d 0xcea630c49b0e0d 0xc1c4628ca38426)) (q (w 0x18343048bec9987 0x2c7e0fe8b1e97db 0x292a66ec31f0de5 0xfec43781770c06) (w 0x1926324866699cf 0x1acc61f8ce70d69 0x21bc4138cdd033a 0x199e24d831f1806))) (q (q (w 0x2a8266ec31f0e89 0x3012550c4fb0712 0x191a673c5f103d6 0x30fc601886f02ee) (w 0x33a633388270d66 0x2ecc61a89a3039d 0xfec35a80850442 0x12c4259846707ce)) (q (w 0x180c18f8c31116a 0x30fc601886f02ee 0x337433388270d66 0x2bca333c9cb19d2) (w 0x30c61a9834f06b2 0x18da61ac02b07c5 0x95c6134c3f81da 0x337645084c4984f)))) (q (q (q (w 0xbaa674c25705e5 0x88a675c30b04ae 0x9944ef4ced8102 0x33c60ce833e99df) (w 0x99457d80270545 0x33d612b82a299e7 0xe0c49d4cf7804e 0xe0e22f846510fa)) (q (w 0x24ee25f837509c9 0x1752663c023198d 0x88a67cc389070e 0x4fc6754cfb8386) (w 0xbac06382a299d7 0x165c5784cfd84c6 0x32f665e8c0c95e3 0xa8267fc1010545))) (q (q (w 0x2a4c2fc4d01838a 0x40c1534a938916 0x175413b89e49a07 0x173a682c4f3089e) (w 0x2d244da4d07859a 0x21bc36b4b498bde 0xbd44384d098636 0x34362cb8cb09a17)) (q (w 0xa8a687c06d1661 0x6f43a24d1184e6 0xc6c16c4d138f3a 0x12e42d889549a2b) (w 0x151c3da49558a8e 0x226c05e4d178a96 0x346618d8ca09137 0x142a68dc4f31605))))) (q (q (q (q (w 0x34762f481df0a8e 0x1cf268fc5e905b1 0x236a690c31b063a 0xe5c4c848db8bca) (w 0x34960e78c849a47 0x1d82693cc8510bd 0x1ee2694c5e50bc2 0x16bc1494d2b8b62)) (q (w 0x77c3a54d2d849e 0x18842594d2f8e7a 0x34ce31089d89a63 0x34cc3744d358dae) (w 0xc6c2d782909a67 0x250630989408523 0x83269bc12f0de9 0x6f445b4d398636))) (q (q (w 0x1ac69c4d3b80d6 0x27664ec86e49a7b 0x34fe03581891661 0x323e09d806b191d) (w 0x35062a381df1a79 0x350e0078011028d 0xb5a4f8c31b13e1 0xabc4fa4d458636)) (q (w 0x3e407e801293eb 0xb3c16181049a8f 0x22da6a4c00d000e 0x2d3a6a5c54d00f2) (w 0x1ff26a6c31b00f2 0xc6c3084d4f80d6 0x13c433186a29aa3 0x1654583466384aa)))) (q (q (q (w 0x24b43e987769aa7 0x1d2c0de87b48fa7 0x1dd2496c20f1942 0x1e7a6aac7c50d56) (w 0x2aa6abc54d0a8e 0x8f419f4247848e 0xd4c1a889b69ab3 0x3576132858e9ab7)) (q (w 0x5c26afc49102c1 0x19c5984d6180d6 0x35960cb8a6e9ac7 0x127624f849d0ced) (w 0xbba4ebc46d13ad 0x11a433a4d6784ba 0x35ae1c889909ad3 0x23526b6c06707c5))) (q (q (w 0x7b410f48d58106 0x27c2487c90f1adf 0x1f445949f18a76 0x35ce043821e9ae3) (w 0x2e526bac3911309 0x16e41954d778112 0x16e430285f88b73 0x35e611286aa8b73)) (q (w 0xbec30e831b0655 0x35f62ef8d509af7 0x35fe299839d0a41 0x13c26c0c03306c5) (w 0x4ec6a244f18d46 0x360e112821e8d47 0xac46bd4d8583b2 0xa3614682d69b0f)))))))) (q (q (q (q (q (q (q (w 0x174216bc31b11f9 0x30da47ec59f059a 0x3cc3154c378c32 0x362e144832a9b13) (w 0x102c2408a8306c5 0x19b26c6c9890812 0xc6c64c4d8f86fa 0x9ac4434c998bbe)) (q (w 0xe2c2b44d9184da 0x18a4196438b871e 0x364e01181ce871f 0xa3618d828d0c21) (w 0x236a6cac627065d 0x152c30848db8636 0x8bc5374d978b62 0x82c14582d49b33))) (q (q (w 0xdec1b3428b8636 0xf821b3c4d509b2 0x177c145437b873a 0xf141b1428b85f6) (w 0x2c626cdc5671192 0x17b45b34b198636 0xa16142817296cf 0xb56127831b05a9)) (q (w 0xd9a6c4c0f11b11 0x11b4257434b8696 0x367e166833c9b3b 0x18d26d0c0790421) (w 0x366a6d1c07500e2 0xbd446d4d9b887a 0x125c09d8a929b4b 0x18a45124da78bbe)))) (q (q (q (w 0x36ae24b88709b53 0x35426d6c5b90c21 0xbec6d54daf8c52 0x4ec0a28da69b63) (w 0x11d20a2c5df0636 0x318a325c64b0d12 0x321462446898812 0x31260e28bc70542)) (q (w 0xe325bcc31b16f1 0x32146254c6384e2 0x369e56782a29897 0x354240fc81f02dd) (w 0x10bc2cd4db38bd2 0x15a2217c5c10b8a 0x1ffa205c4f50816 0x9cc150459b8636))) (q (q (w 0x1e45984db584da 0x10fe21f85649b6f 0xb1c279823f13c5 0x1c142cb87089b73) (w 0x20ac45f87b49b77 0x36f6158832a9057 0x36fe3e085450f45 0x244a6e0c4970fa1)) (q (w 0x205c1064dc3845a 0x6d41044817865a 0x3a417882a703b2 0x5c40b982f50256) (w 0x312a104c613065a 0x2bb2625c00b0386 0x37163098aed83d2 0x2a4a6e3caf90545))))) (q (q (q (q (w 0x2a6c3e14a938bba 0x372e04482209b93 0x6d410282210179 0x310a102c22500ce) (w 0x119c4174c438112 0x373e11a832e9b9b 0x58a324c6490609 0x17742fc4dd18092)) (q (w 0xc0c37d4dd3892e 0x375e32387be9bab 0x33b26ecc3ab06c5 0x303c35a4ced83d6) (w 0x377665a84b29bb7 0x1f3a6efcc170965 0x2b5c0b94de18bc6 0x2241114de3817a))) (q (q (w 0x141628285729bcb 0x13926f3c2710ba1 0x14ec3d04de9911a 0x13cc3a64deb8a8a) (w 0xfb43634ded8e92 0x1d4a60acc150d7e 0x37826f7c667063e 0x152c3ce4de18bba)) (q (w 0x184c43c4df18a9a 0x5640a882ee90f3 0x2d7c36a4df38c26 0x24bc36c4b5f920a) (w 0x179c3e04905920a 0x152c488492f8bc6 0x37d615587de9223 0xeb40388d8910e5)))) (q (q (q (w 0x122c2468bb10852 0x5bc25984b106fa 0x327a6fbc12f0932 0x106c21483ad00ea) (w 0xdf4245848d1762 0x4bc24c84b30962 0x37d41044c9f8bc6 0x1c6464f4df5845a)) (q (w 0x1f0438087ab0f12 0x244c10281728f13 0xbb443c81f4840b 0x12445234df98c26) (w 0x1e946e186be9bf7 0x15342a087a09bfb 0x81610282949bff 0x1dbc37d85dd1961))) (q (q (w 0x125c3664e018f4e 0x381603c8bb09c07 0x1bda703c6470e06 0x382e56b8e099762) (w 0x94a706c3bf081d 0x4ac129c6130616 0x2f45f887f502e2 0x5dc23f85d10fea)) (q (w 0x83a707c4ab059e 0xa1611687df050a 0x383c0d24e118a9a 0x17442ca8e009c1f) (w 0x1182700c47f059e 0x3e40678e1386ee 0x2d2c70ac1410012 0x381c27c84f318a2)))))) (q (q (q (q (q (w 0x11fc30988530ba2 0x66460b8e01059e 0x2f425581771c1e 0x37f43b74b4b8fea) (w 0x19d45bb4dfd8e8a 0x1b2c417891308d2 0xfa435d86b10d82 0x236233ac3ef07d6)) (q (w 0x19d425946b18b56 0x370c36646759bb6 0x19d633a87d10ea6 0x1aee3be888511b1) (w 0x380c24b82850ea5 0x37f42a686bb0cea 0xa164b5817717e2 0x1e9437d82b111ad))) (q (q (w 0x19d63d387450ede 0x1ec438f8df70e0d 0x153435885dd0f26 0x17741818dac8d77) (w 0x153435d86f30ea2 0x1aec5d887088d77 0x17746fb46bb80f2 0x1dac3be86f70e7e)) (q (w 0x19d435d87710e22 0x66433ac96b182e 0x12ac0bb8b4b050a 0x1922142c7f5017a) (w 0xcb410682b703fa 0x84235dc22d0fbe 0x1c1a360c1ab0352 0x95c3f4476b9762)))) (q (q (q (w 0x370e14282c91697 0x376e26e842508c1 0x8225dacbb5054d 0x31aa104c32f0556) (w 0x37de30982650982 0x37f65f88df50d7d 0x822700cdf50d95 0x7645f2420997e2)) (q (w 0x1b225f2ccef12c6 0x36b417a8be512f2 0x82411686cd0bba 0x2f42a68bf101fe) (w 0x8246fa8e028413 0x34c2104c0bd17e2 0x8247004df587de 0x82605e8bf11bfa))) (q (q (w 0x8225f2c0ff17c9 0x370c449828502ee 0x292a104c8ab0956 0xfbc3be8dfd82ee) (w 0x12ac104876f0d72 0x1e8a104cdc31126 0x152c3ce8df71556 0xc0c2ee8dad1aae)) (q (w 0x305c3d286fb0f4e 0x1fa417a8afe9c03 0x1c125f2c26517ca 0x15346d68303194a) (w 0x1c2464f87ce9c0f 0x381c3cb87b30e42 0x1e43b58be51bc2 0x38042a68c171126))))) (q (q (q (q (w 0x8423b5c0ff1126 0x1daa5f2c1d90032 0x22ac05e84ab02ee 0x8240cc82851b86) (w 0x2f410481991c16 0x8260bb84ab1156 0x1bea142cb310ed1 0x3a45da476b933e)) (q (w 0x36343d14dc382e6 0x81c5374e078f3a 0x80c5984e0b9662 0x4ec17d8a6f05b2) (w 0x18a470842038bd6 0x3fc1648bb485b3 0x8b42a682d90e7a 0x37f216cc4ab0eb6))) (q (q (w 0xb643b386bb0c52 0x1d6c35b854d07de 0x2fc40bb870f0eba 0x18a40d281490956) (w 0x12ac5f8878285b3 0xb246f387e88d77 0x37f635d889a976b 0xcbc0da82ab054d)) (q (w 0x1aec16c4e0f841e 0xb66104889b104a 0x1aee3ad8e050de9 0x382e2a68e0b0f4d) (w 0xed46c74e118956 0x12cc25884310166 0x12640a6814f131a 0x1e6c5fd86fb05f2)))) (q (q (q (w 0x1e4038877f0e2a 0x2cc431484ab00ea 0x1bcc2d587068167 0x12c41c98d68829b) (w 0xaac12687e8829f 0x5dc05986ba85f3 0x12ac10488251136 0x2cc2059c2d90332)) (q (w 0x2cc16cc75515ae 0x5dc104889b0956 0x82627985d48167 0x1d4a15ec7470579) (w 0x18a442a43938bba 0x17e41d98ab0876b 0xd3427044318bea 0xc5c30846bb86a6))) (q (q (w 0x62c3fe48558c52 0x35a612f8df89563 0x56c2e883c70901 0xb3c185825302be) (w 0x17743e8425381c2 0x18a418b82049b1f 0xeb424642058316 0x5c270bc4950966)) (q (w 0x386e5bb8e1996ea 0x236240bc613102d 0x95c4f14e1d862e 0x2cb63098b2c9c3f) (w 0x38860038009028d 0x388e3ee84c11199 0x1cf2712cc930ba1 0x1840ae4e278276))))))) (q (q (q (q (q (q (w 0x38ae6cc87a09c53 0x812716c0e1023d 0xc5c5f987a50562 0x241c3e142058316) (w 0x13cc1678852920f 0x15342a5879d1bfe 0x386a717c4ab017a 0x3cc70dc18b062e)) (q (w 0xcbc1038ab19562 0x18a418b87450562 0x1e6c38a877f0316 0x38c62a684ab0f4a) (w 0xaac46380fb1161 0x18a47008aef065e 0x12ac2a5879d1aae 0x249407f80bd0a9a))) (q (q (w 0x249618b818b0c52 0x386c00181ad0ae5 0x12ec09b865d0b2e 0x37dc3d181370c9a) (w 0x3fc49282070f4e 0x38bc3d28e310502 0x1dfc38a879b0f3a 0x15342a585471aae)) (q (w 0xc5c05e86070c16 0x1e9a001c2d30956 0x5ba0d6c4ab1c3a 0x6cc45b807516ea) (w 0xc5c15682870512 0x1e6c38a877f0316 0x6b419784ab0e8a 0xc5c05e87a70602)))) (q (q (q (w 0xc255818b0c52 0x62c3148317065a 0x81e2ee87a6835b 0x1e042d885af1c0d) (w 0x8b43d086bf10aa 0x1d140d68225045e 0x81c0018317017a 0x4fc59641ad8956)) (q (w 0x9bc09142899162 0x3fc16484bb8546 0x6b623f80b3035a 0xc5c0b8812b102d) (w 0x352a326c18b0c52 0x18a418b832f050e 0x193240bc18b0cbb 0xc5c05e864d80f2))) (q (q (w 0x15c41a98d8c924b 0x4ac47382f095df 0x184c0b98171051e 0x1e442a818b062e) (w 0x2f9417848e785ea 0x5cc0b8812b16ea 0x1c343a08be596ee 0x184c17a88e70e8e)) (q (w 0x239e03c818b062e 0x18a418b8d8b02e5 0xcaa6c5c0790316 0x239c6c5870d057a) (w 0x18a418b810710aa 0x249411482270316 0xc5c05e8003035a 0x239e12f82ee857b))))) (q (q (q (q (w 0x2dd434886970695 0x6f40b9817101e6 0x37843e285c90f7a 0x11fc3a987210f2e) (w 0xc5c05e8229045e 0x178c2f385dd0c0a 0x8bc15e85dd0f96 0x1e4001818b124a)) (q (w 0x6b618b80bd035a 0x9942218ddb0399 0x17440938123003e 0xa9c15188c710a6) (w 0x11fc0d680ff0592 0x3cc70c41ad8166 0x8160c58317040a 0x1c7c3d887931561))) (q (q (w 0xc32687a500f2 0xc5c05e84ab0f4a 0x2caa15ec1ad0ea2 0xc5c30981710256) (w 0x2cb4383434b8316 0xc5c0b88bb10256 0x12ac3d280790316 0x6b418b80bd057a)) (q (w 0xaf62d58854835b 0x169c3d14443840e 0x81e25582068b93 0x1e8c326c2651439) (w 0x215407f84ab0b4e 0x12ac2218745040e 0x1ecc0a486488887 0x12ac0c583170cea)))) (q (q (q (w 0xaf42ee85b505a6 0x110c49282270452 0xc0d68317017a 0x6b422180790d82) (w 0x192618b80bd0006 0x53e1ed89d7029d 0x62c18b861317c9 0x1c343a382f500f2)) (q (w 0x110c49286490e82 0xc5c05e8003035a 0x18a418b8dbc8c93 0x3d2348c18b0ceb) (w 0x125c6d646418c82 0x62c3a986978c52 0xc0d686490d22 0x19243488393062e))) (q (q (w 0x1e41a54393835a 0xd2e18b80bd05ea 0xc5c31489b10885 0x3fc32687ce8c93) (w 0x1a5c32485a70c9b 0x110c1c9834b0316 0xc0d68317017a 0x17742f1864c8007)) (q (w 0x1d6a001c3930006 0xc5c05e854d1c22 0xcba0d6c4ab0316 0x362409b8633055a) (w 0x62c314831702de 0x1c543bf80710697 0x2f417b87830f36 0xe4e09d8745062e)))))) (q (q (q (q (q (w 0x62c314828d1319 0x1d141c9813b0bd6 0x1ada146c4ab0eb6 0x2bbc3b143939bfa) (w 0xe4c6db875f0eca 0x16bc112822f045a 0xc5c05e88170b62 0x1cf21c9c47f0316)) (q (w 0x62c42a83931b6e 0x2f400181ad051a 0x36dc3b34393862e 0x6b4146818b0726) (w 0x6b618b80bd0006 0x2ed2146c5eb10b1 0x96c3f4439388fe 0x36dc3d244438582))) (q (q (w 0xa340d683930ece 0x12ac0c58317017a 0x1c410241ad8006 0x16ac489834b16ee) (w 0x1e6c3a2813b05ee 0xc5c3ad877f0e2a 0x16d4255818b0c52 0x153415e873c840b)) (q (w 0x62c10282bd9b6e 0x1d141588a24840b 0x81415e8629062e 0x2f414684ab0316) (w 0x2adc6e14205862e 0x18a403c854d062e 0x12ac3ad818b057b 0x2dd400d814e8697)))) (q (q (q (w 0x125c5bb817102e6 0x15340c58629062e 0x1d6c1a5876900f2 0x12ac38787570eba) (w 0x53e18b80bd040a 0xbec1a5c4ab0f4d 0x6b40c5814f1b6e 0x53e18b80bd0006)) (q (w 0x1d6c2a686970ed1 0xc5c05e84ab0316 0x289417c8d448c93 0x192409d8629062e) (w 0xc0d68205029e 0x4a001c003051a 0x80a0a7c87914b2 0x16c05341ad862e))) (q (q (w 0x8164b586108407 0xbe637d83970e01 0x3672324c527194d 0x2a7c245464d87d6) (w 0xb3c43b4691891a 0x1b0624b87bc8d2f 0x205e3e585db0f7d 0x21662ee85e70f89)) (q (w 0x1f2a463cd570c21 0x149c3d049258bba 0xc2c37d4a258f3e 0x1d1415887a4953f) (w 0x2bbe24c86469563 0x1f12595cc530719 0xd3c5e74b75892e 0x33525dac353001e))))) (q (q (q (q (w 0x1fd43084be58b3e 0x1df26c5c8a918a7 0x17743be4d8d91b2 0x1cfc6cb87729b3b) (w 0xc39387f51b3a 0x94c3aa4d9792d6 0x26ac4c886f70256 0x125c1cb876d150a)) (q (w 0x36b6442861084a7 0x176c3b7854704a6 0x1dd43fa80b30efa 0x173a059c0030e4e) (w 0x12ac05942538b3e 0x14946ba81fe8167 0x1df42ca8497194e 0x362c2d78779138a))) (q (q (w 0x36743b7873f0c26 0x365c23f85710eee 0xc3938ad70166 0x130455187788ae3) (w 0x1cfc0598d970ae2 0x178c00188a90fea 0x365c2b884c10ef2 0x362a059c0030166)) (q (w 0xc0598d9d110a 0x1842059c96b0956 0x152c33d4571904a 0x35d61c980b29547) (w 0x36743938aa30ee5 0x22ac0018d750ef6 0x365e0bf86f69b17 0x362a51cc1df1471)))) (q (q (q (w 0x126437b4d8b92d6 0x99451c87549b3b 0x264e24c89929b7b 0x165c2fa85050421) (w 0x151c3bd87791106 0x9340da8dbd0bb6 0x3fc2ed87e9054e 0x2cc56b84970582)) (q (w 0x1df43938d751126 0x12ac45580030eea 0x22a44498aa88a0b 0xc6ba88830ef2) (w 0x36f62f287549aeb 0x2d9c6edc3911355 0x37f40ec82da9bfb 0x17743aa824d0276))) (q (q (w 0x3fc3be8df718d6 0x2cc3098d750982 0xe00185051b16 0xa059c13f10b9) (w 0x1d22001c8ab0956 0x1d3a282c5af0b5a 0x1bd2695c5051a56 0x17a43e04d7582fe)) (q (w 0x1f12694cd290eca 0x2a426c5c5d90bc2 0x214a6fbc3090336 0x20c43084dfd85a2) (w 0x1d8c49b87669c03 0x62435749378ebe 0x179c3e14e0782fe 0x115422381229c23)))))))))) (q (q (q (q (q (q (w 0x32d44f38cb69c33 0x2641e54e1b896a 0x186c3e540998142 0x77c3df4e1d8c4a) (w 0x16ac3e84e2f8ec6 0xc1c5484e318ea6 0x3fc55c87e89523 0x38ce0cf8b009573)) (q (w 0x1d6a71ac26d0fd1 0x3fc1534e3780f2 0x38ee0cf8a909c73 0x32da71ec5ad0f69) (w 0x32de5f884b31762 0x2e7c71fcc171c0e 0xc4e580bd1c66 0x39044368c709c83))) (q (q (w 0x3906001833d04f6 0x1842721cbb10de9 0x5fc7024e45851a 0x9ec4368e45029a) (w 0x38746ff833d173e 0x390400189cb017a 0x391e0bf899e9c8b 0x236c3d186130289)) (q (w 0x1d6c3a287a70276 0xcf417a8e1d1c8a 0x38fa720c0031c82 0x390405e819f0336) (w 0x1c2271fc0031396 0x38fc30d87691922 0x67c5f8819b02ee 0xc4e580bd1c82)))) (q (q (q (w 0x39065988e429c7f 0x390e2f285df0f9d 0x390c3b485d90ec9 0xc1658e3e9c8b) (w 0x1cf42d587669c7f 0x392e183833a9c93 0x13cc27c8e1505dd 0x11fc183827118a2)) (q (w 0x27bc309886d10a6 0x31c460b8cb69c2b 0x3854183833d02ee 0x2f471f8e3b13de) (w 0xc16580031396 0xcec0cf8248996f 0x38fc0018307067a 0x32de00182cb196e))) (q (q (w 0xc65b82c51c69 0x38fe03c820e9c2b 0x1d6c3d38c990df5 0x6d45f8820f0a9a) (w 0x3fc3f482a7049a 0x67c4c7889d1136 0x385419d8225067a 0x2d2c0018cb7058a)) (q (w 0xe0018cb7058a 0xa4c7cd410d95 0x21e40a040038956 0x5ec5d84cb785de) (w 0x61436c4e1580d6 0x16ac3e44e4d8316 0x16c43714e4f8e9a 0x17ac39e4e518daa))))) (q (q (q (q (w 0x21e466f82a29ca7 0x337e309825705de 0x39560c2817f0d9d 0xcf419d82430341) (w 0x2ff65fe816e9caf 0x1e923b5c76b0eb5 0x390272cc6df08e2 0x179c5d74e5b8642)) (q (w 0x397609d8766975f 0x1ab272fc4710ecd 0x39641f786cb08e2 0x1d52730c4b10966) (w 0x5c40958b2d1662 0x3996255875a9cc7 0x399e37684710fa1 0x1b5a734c9691831))) (q (q (w 0x2a643f34e5f9cbe 0x12cc323852507ce 0x12ac72c8e691cc2 0x399c10080031cbe) (w 0x2a6660b82010006 0x32d2734cc170962 0x12d425884970956 0x12ac24b8e609cd7)) (q (w 0x8040018e6b1cce 0x12c424b8cb49cd7 0x9c46dc4e6d896a 0x370a737ca5b18ee) (w 0x39b42338e6f1bfe 0x12ac6e1c22517e2 0xcf40bb819d1cd6 0x38da735c2bf0676)))) (q (q (q (w 0x39be6ff88b7131a 0xf7c1c889911cc9 0x13740748e6f079a 0xa8415189e3036a) (w 0x2a6463b8a5b04e2 0x305c10084b108ce 0x395c0d080950146 0xcec0bb82251cd6)) (q (w 0x80400182bf067a 0x337e0ce8cde9533 0x395e73084971ccd 0x8040018e6d1b86) (w 0xcec19e8a9919be 0x395c7364a998956 0x2a6615f8a9899bf 0x2a6654c817719a5))) (q (q (w 0x9ec151844f14b5 0x39a26e1ca9904da 0x370e6e18a99061a 0x159a72bca4714b5) (w 0xc1c6e14e6999ca 0x39526e1c2bf1532 0xc6e18e6b861a 0x42a54cca990402)) (q (w 0x381460c402f805e 0xfb43f3410b9cb2 0x370e25884b31cb2 0x38160c481850d59) (w 0x17ea737c4c10ec1 0x2a62738c7a7144a 0x398c7044a998642 0x393419084ab15ae)))))) (q (q (q (q (w 0x2a6610080031532 0x16fa580c19d1601 0x1d6a2abc5f50aae 0x6745714e09931a) (w 0xc8c54c86149cc7 0x39d65f98e089ce7 0x2ff61908bf317f9 0xa9c232802b177d)) (q (w 0x1ac1188ca09cef 0x173c23d84fa9943 0x39ee24b86469cf3 0x397a6e1cc171b85) (w 0x16a45334e7d931a 0xce618683389cff 0x6747048d4b044a 0xa8407481b519be))) (q (q (w 0x41c66f4e098546 0x2cdc52d4e81830a 0x1642741c57b0b0e 0x1382742c5cf09b6) (w 0x31da743c45b0b8e 0x15e4743845109ba 0x3a0c1518c731d0a 0xa7c22884e69d0b)) (q (w 0xa9c26e84649d0f 0x15f452d85cf1d0e 0x15f67418e850b0a 0xa8c70480e917f9) (w 0x15f412d8185020e 0x382673983231532 0x61473ac3211ce9 0x382615f8e089d07)))) (w 0x39da742c25b13c5 0x278c2c38e8301d2 0x39cc1918a990402 0x704c2bf1c12))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(23,43866308891222801248818069028651270150),(27,128103306305670),(61,1582191371073917348503010435743750),(76,71334740848004539675189385),(89,58035339130936131205513280),(94,11677450286),(97,8117414157133615882380),(106,31240590181263027303997944923905302554),(109,64383048328715367900954771),(114,7969952807728494854280),(125,1040432681274515591),(133,614080524921327516825631973408),(153,15089733922307694616582),(155,14315123796898765725730),(161,12483526811),(162,9224466481941360115771),(166,1116992773615968284),(167,552179897360348958132444479634),(179,1121529913650503881),(180,1040455772629557383),(199,1126034063570387091),(200,616566985867561287265359986720),(214,562985691509022752),(217,1819509227992186914),(220,255045873673460613462607675402),(223,127007485771918),(224,10847144912192706764806),(241,10994520702001000833034),(242,262473513171289620815049670666),(243,10994736881380184383498),(255,1094504467595583690),(257,62870046285209169762017416),(258,864758206584176702),(259,14966284366),(260,1121528813870317752),(285,277328793753403656305107025936),(291,594274090083935931278956806284),(297,136905507012792),(298,1378164161762451474),(322,102262903144462),(324,552183524100896284628149649486),(325,2535595863433667105373334754680874),(326,1523835),(328,517946396499173414),(350,6751864151085607673888),(362,4501523500931586908202),(363,53199193063047703353057306),(364,7600923351755667136544),(380,1053955572971954204),(392,616566985867709920896671506464),(396,4612167936026263920666),(408,8523265060698026549423),(412,869295894964732061),(417,132506655146185),(418,1468229558448218118),(421,14966292558),(426,14794739153262386675778),(435,7301964598591474088643648282755110),(437,1121523315976560841),(443,1035941177416278150),(445,8670969628123868012686),(449,999920627405652118),(453,132504641470601),(454,1121530463741853880),(455,292768064666468384),(457,16711606425),(458,36876296268389994860224554),(460,247613398214211335395356065798),(461,262466865186225991416331452422),(466,113263389532298),(467,128656552321162),(468,128656686538890),(474,35738154827808),(478,13624279181),(513,1094477525197996179),(517,1085494517279621265),(520,131955422773392),(521,959381633421082768),(526,1522279351851835410),(530,133055135768722),(535,921066079429888123372256952376),(536,1427417854162500322854617336213607913999630402),(543,9187564043773922443440),(545,16308953241),(546,73752592536779443454320793),(558,8191300236812263563411),(576,1121515617918664857),(577,1121502421899804825),(590,15053106169082238533698),(595,1810588),(596,576522880616235025),(605,7969822202790015082646),(606,194621209362531),(607,15705358563),(609,121510196502728),(610,16242229475),(611,16242262243),(612,124804368777350),(613,299613227610234533880162254882),(617,4243246590093725286470),(619,36574359983911165934223398),(631,563014832191529022),(632,1837534626517499988),(642,126456051982451),(654,9224435015574619635886),(661,1085495067505336465),(662,309519165997517732023195992098),(663,8855306451275415290000),(664,122060086124691),(668,1126031864010391722),(680,309521886523473356839325499480),(683,21270183535853054370894117059628302417),(687,8892398111550401233038),(696,58035302313994332433989742),(702,621521164319689982060994691255),(716,115462613680263),(717,4722915986902954598459),(729,14352107386729908715574),(732,2596457950851631942132952361041952),(734,316950433490470847659435851833),(740,1089984367642468430),(789,14351864145614343323654),(790,563012083009683516),(791,14499438098204019736582),(792,10469998625),(793,1747451633954258978),(794,14942159955973048975366),(795,15089733908562725388294),(796,1842027226129039394),(797,3318025),(798,122059884716167),(799,3186967),(800,14462490561363849658374),(801,3318039),(802,1769969632091111458),(803,62128581632032),(804,4612235521361185693788),(805,297135835857880420980431011864),(806,576527278931566665),(807,8228094636420488282251),(808,3186983),(809,3350823),(810,3186987),(811,4722929499351238410332),(812,3350827),(813,118761216139399),(814,35968458011863079627120672),(817,36272091640008663909163026),(818,783706608773414958),(819,12214837311),(820,3350845),(821,80273610948643),(822,2028448957264014187361744988487686),(823,3187015),(824,14647165200672710262850),(825,4206317070399232958482),(826,544971293066715168),(827,15052993570294320398402),(828,80273610948709),(829,4722915988552020713534),(831,34458075586179676921987090),(833,1035908187906162790),(836,1085484072456175761),(838,1089951383434608754),(839,1080944184179867760),(840,2474738728081079476284038643400710),(843,136905506881689),(844,123615579938415747535069194),(845,2271899778577775247328590166507564),(846,702641815480746012),(848,1427417854162581457445396562946634865632149570),(849,67074236309554),(850,1116972981198831736),(851,1053922586415644778),(852,657604719695413264),(853,562985691509096496),(856,563016481257275447),(857,16174817343),(861,15571148995),(864,15435874397),(901,999917877821104281),(905,544971292731129894),(913,119309226336310),(914,1044962121035997319),(916,128656753631382),(949,7600896313666167898134),(961,4362559502),(964,599233706930532178885857370144),(1001,8855301942176215605295),(1002,67103352531553044843323466),(1003,126457662546031),(1004,121510599205058),(1005,999912930287362190),(1006,131956831797359),(1007,38688024583651682209234961),(1008,1117019161626460249),(1009,34088820146198),(1010,1116994970222862358),(1011,1117024659184681049),(1012,101167352135833),(1013,8670969627573977489550),(1014,8191286726563405881489),(1015,1117012018828288152),(1016,1094503917638443206),(1017,119310703411353),(1018,105565331505215),(1019,5906235457),(1020,126456320278555),(1021,68727664689226),(1022,35736275566606),(1023,4722915986902954598462),(1024,43434870259729),(1025,455617249380839685924370309218),(1026,100615380738099),(1027,4722911482203211235383),(1028,9187564044322335940742),(1029,119311240405195),(1030,67103389830416842886758542),(1031,954878033860771985),(1032,7822351843989569159307),(1033,1058448728514674830),(1034,33249260347934903160397866),(1035,131957099815024),(1036,828762948495417479),(1037,508942495779250208),(1038,8855139778499468304443),(1039,6789226011945207070746),(1040,576509136183959569),(1041,62128312754193),(1042,105565599940671),(1043,12886392895),(1044,999911280751091847),(1045,131957100691567),(1046,34088820146190),(1047,8389328928),(1048,136354878374007),(1049,33249407921889691860066318),(1050,1117020816129376406),(1051,619043469044415206315850285190),(1052,136355079839911),(1053,133055471313042),(1054,544997684231471129),(1055,34156212980577554080808998),(1056,109962371203209),(1057,1062978719843958827),(1058,4464621031426389229606),(1059,72846340956976084891861126),(1060,279253415614423054),(1061,3691192334),(1062,38690238206454625577926688),(1063,68723839295544),(1064,559606930624056423382736355374),(1065,136904768422041),(1066,67078129041473),(1067,4722659249834732945440),(1068,1917051),(1069,80273610948732),(1070,864771402066083904),(1071,837749804301860922),(1072,247613398103517356856353030178),(1073,127007553347786),(1074,1040432131049119914),(1075,1117005969500332110),(1076,819735405792378934),(1077,1040432131183337622),(1078,136905573728409),(1079,102816552321087),(1080,563016481593065532),(1081,14315123807345938333762),(1082,1080977173152391232),(1083,136905506881720),(1084,1004406083547447435),(1085,1058448728581857446),(1086,14899765398),(1087,62128313196576),(1088,1062978718233223343),(1089,1117025761380720704),(1090,1116998272918937664),(1091,1085473625686343855),(1092,1094504467595583658),(1093,9224466540772346970290),(1094,1121524408642306150),(1095,1040453573673607310),(1096,869292043183980590),(1097,16644571265),(1098,67103057766500568564629638),(1099,309521886523491371237633654873),(1100,15704998011),(1101,12483674158),(1102,12483674175),(1103,1044962120432017583),(1104,1040432130981970062),(1105,85766269542459),(1106,4722929497701970985022),(1107,1053928081825734717),(1108,927847088032440384),(1109,12886327359),(1110,15503745190),(1111,999881590447358086),(1112,927821796849270862),(1113,842269899086741643),(1114,932347939015483531),(1115,495422350444249102),(1116,999917878827466899),(1117,62128312811537),(1118,1117025214578606256),(1119,131957099716711),(1120,16644964481),(1121,1126003273486491818),(1122,1126006022265561258),(1123,70729761082542005487648815),(1124,132505715417264),(1125,72543740508641409404895374),(1126,131957100232815),(1127,16108069073),(1128,131955691233424),(1129,38690238458686994794610744),(1130,8523395675534191108231),(1131,4611978786491785805853),(1132,68727396483134),(1133,517946946456313882),(1134,6494024117452704669832),(1135,4722929499901061374059),(1136,137451504345242),(1137,38690238463185095320100893),(1138,35667554709024130031992854),(1139,1126033510123397274),(1140,33249407921889691792883726),(1141,106115221577888),(1142,247607956756593337525648572422),(1143,264949393987743655112111964166),(1144,8596759265629327753272),(1145,4353710855362368028697),(1146,6530642832140206915598),(1147,4722929496602458939421),(1148,8191291231259122057351),(1149,37783433413511580656222258),(1150,136905506881729),(1151,6530723898583773839392),(1152,571996609764109536384279568406),(1153,6530723898583773806624),(1154,1116998270905163831),(1155,9150639005139001606187),(1156,1085484072456282306),(1157,33249260347934903093248014),(1158,1126029114626760843),(1159,9224430507023834407051),(1160,3800308532600855977998),(1161,38690090632502035633012768),(1162,96218408665131),(1163,96216797241383),(1164,1058448728581857422),(1165,1116999922856960055),(1166,36876591447815424003498039),(1167,531455546046693401),(1168,545000429789265945),(1169,7785075503138874343474),(1170,16107135088),(1171,116006664765466),(1172,1089984367642452046),(1173,1080959577744744497),(1174,4746653354682745509547569660157966),(1175,16242262139),(1176,999917878425231510),(1177,127007486197902),(1178,7084252354570109820987),(1179,5030631862444568640833098671931448),(1180,122059884912775),(1181,1053969871388590215),(1182,132505044336841),(1183,999917875740459143),(1184,138003206168711),(1185,9150670557827942711496),(1186,531455546046693398),(1187,37783433413511580656353362),(1188,100615380688935),(1189,100067236438159),(1190,7084387452663326171179),(1191,1121529362686566546),(1192,16712007896),(1193,38690238458686994794741816),(1194,4243233079294842822703),(1195,9187577558973267247304),(1196,1058442130840731787),(1197,8191286724913869758603),(1198,8486326530506415587462),(1199,684627416971264024),(1200,12953452704),(1201,1094477526070509718),(1202,9224466514380846350490),(1203,9039481125597648486460),(1204,576529479028400157),(1205,1572993),(1206,1126033512673812693),(1207,122059885191318),(1208,279253415614431257),(1209,1094498968359362743),(1210,101167351906451),(1211,562985691509047322),(1212,4722915988552356315198),(1213,563017031550353470),(1214,127007620407462),(1215,4464404833902378024992),(1216,15906717917),(1217,9003002016999626956948),(1218,62127709175822),(1219,563012083009732682),(1220,1121528813870252208),(1221,32437740716054),(1222,3959685142),(1223,74958714018891020299010095),(1224,6174621755),(1225,7181295645),(1226,1085496168627806416),(1227,549497984988602410),(1228,1130532713315066002),(1229,137455396675754),(1230,355818457570426897),(1231,32437740740630),(1232,563016481592803357),(1233,127008090218643),(1234,16309272763),(1235,70427603630808318149271692),(1236,127007687565462),(1237,8389214234),(1238,67103057766500568564818064),(1239,999913480378343563),(1240,4722915986900672561199),(1241,127007485812883),(1242,9224471048769685119159),(1243,137455262777554),(1244,62870046267194771252543623),(1245,34087008182294),(1246,495439394686246926),(1247,60478441734161),(1248,355818457570394129),(1249,9224241334399142174874),(1250,1126036812416835810),(1251,127008090243279),(1252,9187577545775973195927),(1253,12215238719),(1254,1121528813870399686),(1255,70374650019869),(1256,15772401851),(1257,8966176068551893532811),(1258,16309379294),(1259,576527278059102240),(1260,70727768834181494295199776),(1261,70377133506592),(1262,616567892008640794358029500486),(1263,1094478076094857386),(1264,1121528813870244045),(1265,1035929081647349934),(1266,1121530463808970968),(1267,576529477686001693),(1268,2048207),(1269,1126036812349456567),(1270,1121502422705299632),(1271,869297544769020057),(1272,563014832191529019),(1273,55616491349509745386070151),(1274,4722659250934311739417),(1275,78619242397718),(1276,8191291231262544846987),(1277,68726926540880),(1278,576529479699906622),(1279,576522880885129295),(1280,9150666051479267909830),(1281,106114684551321),(1282,122060287918215),(1283,576511335744413721),(1284,563017027993165874),(1285,999913480378728583),(1286,131954348769326),(1287,136903694917816),(1288,8191286724913869807751),(1289,38690238463185095320150075),(1290,69521425955102886645530818),(1291,133606435250386),(1292,67076383981627),(1293,1053969320358043852),(1294,100617260572822),(1295,1094493470600011923),(1296,9187573055373639876808),(1297,74961592125354319019557047),(1298,8855491110951476633678),(1299,355818457570451473),(1300,85220339187794),(1301,4722915986902551945278),(1302,950360688727310483),(1303,1126036812349587639),(1304,9224493567318718955736),(1305,4353949547791953354777),(1306,9150666051479267770566),(1307,4612231017211802509404),(1308,4501487473234079531055),(1309,70374918914113),(1310,109408990912586),(1311,544999334170386520),(1312,1121528814205984976),(1313,70374918914073),(1314,1103508364825346222),(1315,119305602301984),(1316,495439944778072081),(1317,70377133441056),(1318,1818747),(1319,73450951463264434129584322),(1320,66526359715872),(1321,4464404833902377828377),(1322,67103352657652184336949262),(1323,4722659247085215547417),(1324,101167352135815),(1325,1121530462130938039),(1326,563008783468085327),(1327,50583440990240),(1328,62128581705808),(1329,32437270921233),(1330,9150670554527931367600),(1331,576525630670757950),(1332,1085489020191482032),(1333,72845935029523422786298017),(1334,128654538793115),(1335,562985691509030944),(1336,549497983914860570),(1337,563012083009732687),(1338,8670969628123868012742),(1339,123615579938415747535069190),(1340,72846340916443688849703106),(1341,8634076139976448901318),(1342,1085496168627699916),(1343,123617277192009961460531234),(1344,68724443275293),(1345,9187573055923462799573),(1346,68726658031645),(1347,62127709175825),(1348,9224466514930870706330),(1349,128654538793103),(1350,74962367014719950362837190),(1351,596758433233301061579059953696),(1352,106115422748825),(1353,619043468453849145890480554010),(1354,4722915988552020377655),(1355,9187564044875917402320),(1356,1004403330808021039),(1357,576523981403512894),(1358,116009685147786),(1359,927845439637143580),(1360,8855486620552499159242),(1361,4722915988551550615599),(1362,596749969572003696644192960572),(1363,50583038287901),(1364,576525631207882814),(1365,563016481592844317),(1366,4722915986902954401854),(1367,7158129430352400441490),(1368,9150512902143969075257),(1369,106115557081134),(1370,4612231017211802476632),(1371,6825871803763126566944),(1372,972878686863958152),(1373,8670969628123867496587),(1374,4722897970854976012347),(1375,58829241442374),(1376,1117024664487215270),(1377,616567892008685805612539707424),(1378,122060287426643),(1379,136903694680181),(1380,8389279773),(1381,133055404171465),(1382,100617059221639),(1383,83017288908826),(1384,8634076139426289926282),(1385,116006664765514),(1386,576522880616620064),(1387,927847080649941007),(1388,1121502422705299616),(1389,8191327228718113062938),(1390,8191327213322936860743),(1391,74962256293718163120087240),(1392,1089993170111594694),(1393,1085473625686147217),(1394,127558852821199),(1395,136904768463032),(1396,1040453574210011271),(1397,137451504222362),(1398,9224218816400803995787),(1399,62127708831773),(1400,37783396492999086156800060),(1401,8855495625551522644155),(1402,1089998118316605641),(1403,7785075503138941591602),(1404,83017288908814),(1405,1094477526137757862),(1406,4169446089253424603150),(1407,6825871803763126665248),(1408,1085473625417687185),(1409,1044962122311057582),(1410,12282282134),(1411,136905573728345),(1412,119311173279886),(1413,136905574121529),(1414,136903761952962),(1415,14563278913),(1416,136355549880537),(1417,1040453574210281607),(1418,136905372786904),(1419,136905372664009),(1420,549472143847800861),(1421,1121523865061171353),(1422,70428452388232080121061526),(1423,247606446115854679850090774538),(1424,999917878424813703),(1425,842273746773524627),(1426,50583440990233),(1427,9224466535821591650487),(1428,136905573990583),(1429,9187559539076998037683),(1430,1004405533523026074),(1431,4722929496052367941694),(1432,3959685134),(1433,1126034063570387131),(1434,136905506881719),(1435,977397129965658290),(1436,1103497920874348738),(1437,1126036812349456571),(1438,1121529914053157080),(1439,134703127920800),(1440,4612231017208446681117),(1441,121510599155912),(1442,932325396946477102),(1443,1094496769738727571),(1444,8966135536155247394970),(1445,102816686727321),(1446,576522880884670481),(1447,34088820064270),(1448,75264524655613069059784898),(1449,616559428347356915480281186364),(1450,12214575158),(1451,1053955574717079606),(1452,68725382848544),(1453,1117006520397512823),(1454,9224218816400803971211),(1455,1116992773347090489),(1456,70374113148957),(1457,9224430485583491883162),(1458,68727597170713),(1459,1094503917571096746),(1460,579423041480217957366827696266),(1461,113809520967815),(1462,544997679466487825),(1463,433330398336668531378723717152),(1464,355818458577109018),(1465,932341891634380945),(1466,15704342621),(1467,14905419607257471377442),(1468,576523981604839483),(1469,8670969627573977735313),(1470,4722659250934311682077),(1471,792729752825897095),(1472,100067437764751),(1473,43434870530065),(1474,67075712458778),(1475,927841586246377526),(1476,1126033512673779925),(1477,1085463728873414798),(1478,9224430486133851676826),(1479,8191286724913870004363),(1480,8486322025257252274310),(1481,896312544523829383),(1482,8633913992245169733770),(1483,1085463728604979342),(1484,8892389111500186714283),(1485,70730351734181270345859210),(1486,8670987641421523443850),(1487,12953297049),(1488,6936818042713322741907),(1489,990894733097410707),(1490,106115221422237),(1491,136905506963643),(1492,1126003273486385299),(1493,74962293182699961126068424),(1494,544755278406032920444406988938),(1495,58830046748698),(1496,34087008182286),(1497,114363102011527),(1498,1126029112546640046),(1499,1121528264047395016),(1500,8191327255111224582282),(1501,8929224046804464746642),(1502,873796744135131270),(1503,8486502188486216564870),(1504,2028404386888058061867123749240838),(1505,1121530461325639864),(1506,1126002722925133963),(1507,1040432681274695830),(1508,6161743979463571816470),(1509,8523413684433464967302),(1510,117111881121927),(1511,75566534713553545852207242),(1512,127008761307302),(1513,7342335626572483805222),(1514,8523413689381267292294),(1515,1035928531287326854),(1516,1130512370671730834),(1517,35667554925223303713710118),(1518,127558852665510),(1519,102265051127866),(1520,1035928531287326863),(1521,127008760782983),(1522,1121529914053157048),(1523,6161707950666083065898),(1524,1121528813870399654),(1525,1130528314731618442),(1526,4280162597888548397106),(1527,8929021365024385925136),(1528,113259361722383),(1529,355818458577109014),(1530,292764214496534542),(1531,4722875425365692899360),(1532,12886081569),(1533,927827290380263451),(1534,7600896313664087523350),(1535,563010433473560631),(1536,4722929499351238008861),(1537,12483739711),(1538,75565021909394468820607146),(1539,37783396492999085888364600),(1540,9150666051479267631279),(1541,12416393279),(1542,132506856521904),(1543,576511335140163601),(1544,68726658031642),(1545,137451504345258),(1546,131955220938833),(1547,1278045),(1548,1116978479696125980),(1549,66528036986897),(1550,73450730043775005798588550),(1551,48382739742749),(1552,100617260753031),(1553,68727664689178),(1554,9187519004479986278547),(1555,9224425985283003441326),(1556,85770497622048),(1557,544999332492337208),(1558,1090003059340124272),(1559,106115422945440),(1560,131957167513787),(1561,9150670556728430960815),(1562,8191291231260195799175),(1563,68727060299793),(1564,121505699700874),(1565,9224430507025579335855),(1566,4501501009324950544426),(1567,123615100178949695544115210),(1568,1099011912359174291),(1569,1040445325188653191),(1570,9261310487122358526118),(1571,96768768532615),(1572,8523269561548874842287),(1573,828762948562706567),(1574,1062978720112394410),(1575,6789226075725338370219),(1576,134705141211275),(1577,58035154740041742757576814),(1578,65289410570967669760229521),(1579,1121528814205984944),(1580,549504033107746878),(1581,292768064666533913),(1582,35737819283481),(1583,62264992867876677941059626),(1584,1116978477884440669),(1585,1121528264047132851),(1586,62569069330520607659778214),(1587,599232500440079157037668876488),(1588,131957033476281),(1589,9224466535821323157654),(1590,72846525446946367144100034),(1591,111612913737874),(1592,2031745),(1593,1121502422369714342),(1594,136355549880529),(1595,1121523865061171383),(1596,8597218681173656813710),(1597,5503410205),(1598,128651182596171),(1599,134702523932838),(1600,999917874935152787),(1601,70428415494743934446977218),(1602,96768768655499),(1603,279253415413104665),(1604,1121502422637977753),(1605,1126034612789141679),(1606,1080977172481056822),(1607,34088820269073),(1608,279255614637711374),(1609,1121531011081502914),(1610,9224430497679931949226),(1611,563008781253206045),(1612,68723436568605),(1613,7969822190145430036616),(1614,927841582420713487),(1615,2596433185702030191560951693836317),(1616,4169446079907307577361),(1617,7121289990348647784615),(1618,563016481593212990),(1619,4612235521361185701980),(1620,549504033309188158),(1621,4612235521359776063548),(1622,136905439699145),(1623,544971293200973849),(1624,4612235521359776063517),(1625,128106460790951),(1626,113259362353233),(1627,75566091820550744108662930),(1628,1053944579198673062),(1629,106115490046128),(1630,9150670558377967141040),(1631,9261323982526869790862),(1632,103916198355094),(1633,75564985011401072976453799),(1634,69521425955100687219212422),(1635,101167351849095),(1636,75264635363083714307678375),(1637,9224466535820987424915),(1638,75264635363083714307678358),(1639,7158129430351393734795),(1640,138004951490731),(1641,106115490046112),(1642,1121530463808970936),(1643,101167352037523),(1644,1121523862913605782),(1645,1085496168627699853),(1646,8929246549407895470222),(1647,9150512885655724359712),(1648,819740354534367366),(1649,1085473625619234991),(1650,8892272009660383592600),(1651,8670843516337842946223),(1652,1126002723462135962),(1653,842273747042017419),(1654,8670811983992216232071),(1655,1094478076094898346),(1656,869298093987963025),(1657,1094477526137757831),(1658,102816686727318),(1659,842274297670328455),(1660,136903225057464),(1661,824254950485901447),(1662,6936818046012461760659),(1663,101167352135827),(1664,1040432681274720431),(1665,101167352037511),(1666,1121528813870375063),(1667,136905574121665),(1668,819743103312715800),(1669,851249057170874460),(1670,37783433413509929845137437),(1671,43434668982289),(1672,103916131205270),(1673,8486430115490425069607),(1674,549472143847800858),(1675,128658296397871),(1676,481917598943272974),(1677,9187564043226314096814),(1678,486447588594638895),(1679,3947882487940049616922),(1680,102266795712559),(1681,58830046748731),(1682,8486322025807343607942),(1683,56221544654215406439940154),(1684,133056611958907),(1685,133056343490679),(1686,4243030392569445408790),(1687,8633913996085943459883),(1688,66526628151328),(1689,8928908745346887942176),(1690,6862873409089941487648),(1691,102265050841115),(1692,4058549434985549742094),(1693,4058747597217511890961),(1694,4058549434985549742097),(1695,3959808017),(1696,481917598943272977),(1697,13087752347),(1698,549472143847866394),(1699,106662896787594),(1700,136901614035083),(1701,43433930907686),(1702,43434669105174),(1703,292759816449998865),(1704,576527830432464955),(1705,136901546647641),(1706,8633940975902601445424),(1707,128656685785135),(1708,869298093920878737),(1709,16779206851),(1710,9224471048768611377335),(1711,6936696433977169379421),(1712,279249017567920145),(1713,9597050912),(1714,562985691509030929),(1715,1126003273486254227),(1716,8966171584743811276974),(1717,13623853115),(1718,999913480378695695),(1719,1058442681200525451),(1720,842269899086766219),(1721,932341891634380939),(1722,102265050841121),(1723,70729798237268071574225031),(1724,797205857883873336),(1725,562985691509096480),(1726,576529479699906619),(1727,9224457533571481575594),(1728,7822338328239730204809),(1729,96218677100593),(1730,96216797290539),(1731,4612230989720387510304),(1732,14351864157160289263626),(1733,15704481907),(1734,864756007023673406),(1735,16644006008),(1736,132504104624303),(1737,126456052375695),(1738,4169256928722756698144),(1739,105563585773601),(1740,4612194960923368480800),(1741,8892326058356624605360),(1742,105563586011200),(1743,136902151209120),(1744,4058639514674678546470),(1745,14942159963120948363279),(1746,851243555451494426),(1747,6789226075717619679258),(1748,35738289143864),(1749,68727597850684),(1750,614076294640081489210523516990),(1751,549504033107746875),(1752,563016481592844347),(1753,576525630872313915),(1754,12685074598),(1755,43434669105184),(1756,75264524651099022461124785),(1757,1089956879851757596),(1758,864793391291850816),(1759,1089999766509469807),(1760,16643981405),(1761,74962256181089684763443232),(1762,8228094636420488208523),(1763,6789226075717619679246),(1764,74962034468860235621392446),(1765,932341891634348167),(1766,14563647520),(1767,38688024583651681806581777),(1768,66497856824778177679360139),(1769,70377133735996),(1770,7600761188634916823101),(1771,8855491055973680406560),(1772,116561655906381),(1773,13624123418),(1774,7600707147091743047712),(1775,85770497556512),(1776,1982587),(1777,62266764043539230660755478),(1778,932341341542989959),(1779,136903694680243),(1780,75264155558576713945186406),(1781,131955220668523),(1782,9187527987483609186358),(1783,1491007),(1784,126457662529583),(1785,8228243255208392794269),(1786,544986137748570129),(1787,106115422724249),(1788,8634080632579617603758),(1789,121510598541344),(1790,136904768495769),(1791,131955220668463),(1792,74961887138106424339316798),(1793,9664438288),(1794,10201727009),(1795,10470162465),(1796,601701125893685949599953838105),(1797,7600558493665061101600),(1798,995410430440046736),(1799,30409133081966396258690910418658131982),(1800,136355146326136),(1801,69521204567150204940370054),(1802,34088014815249),(1803,576527827680362522),(1804,8228198217561643622548),(1805,7600761199083632918560),(1806,1966209),(1807,1035930730981941422),(1808,12483518599),(1809,1094506666081501295),(1810,9187451438390478127288),(1811,102266795638811),(1812,66498483964537087903039633),(1813,594273483148730020290487509024),(1814,6789122481387425939592),(1815,8855491099955487432747),(1816,136351656673399),(1817,1085473625417654417),(1818,103916198355097),(1819,927843781712404495),(1820,101167352037529),(1821,106115422691473),(1822,1053968764628787306),(1823,4058639514674745696294),(1824,837755296758890510),(1825,16241352763),(1826,16241868923),(1827,3959660566),(1828,1116994974384054330),(1829,106115422945456),(1830,12886147105),(1831,1117024661198004336),(1832,1035927980054863896),(1833,102266796204086),(1834,10470228001),(1835,75264635151413978373783584),(1836,1117005967486820430),(1837,837755295752257550),(1838,136351925075995),(1839,1116994972370542650),(1840,74961001559291693955252256),(1841,1085473625686122641),(1842,122608029384762),(1843,136349643407449),(1844,72846488427326089379152024),(1845,106115556900897),(1846,927820696666177568),(1847,8966158076143817539642),(1848,594281948618065073955322576956),(1849,1126006021996675119),(1850,927843780974084118),(1851,69521425928079088381517974),(1852,9187577558973267255480),(1853,68727060684832),(1854,9150422813659485175830),(1855,4722911477255341989950),(1856,1117005966950268953),(1857,927843780974026774),(1858,1094501165637755054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da2743c2710b9d 0x15f47424e898276 0xc8c54c82011ce6 0x397c7238c188afb) (w 0x9fa723cc170962 0xd4c2bc890901ce 0xc3419d856115ca 0xf946b586b68af3)) (q (w 0x305c0b9806700d6 0x160c4e34e85830a 0x31d44688ae50fde 0xdbc4d68e850af2) (w 0x41c10089e30542 0x38241918a990642 0x3a42be825b1ce6 0x218c1dd85668af3))) (q (q (w 0x101c12185839436 0x3a160ce8ba49437 0x3a40c281071c8e 0x1b2a2bcc57d0af2) (w 0x399c23887e7186e 0x161c4d4457d820e 0x161c30a4e478c2a 0x391c0e685991d17)) (q (w 0x118a723c2a3054e 0x15e47234e8d9402 0x38241918a990402 0x38261df84a28af3) (w 0x391e3af85a90ecd 0x1ada2bcc2bf0af1 0x5cc0b7806b0276 0x40408184c89d1f)))) (q (q (q (w 0x2a644d285789d23 0xc3465d45798646 0x14be29782490342 0x217a5fec18517f9) (w 0x114463b4e93931a 0x39ca74ac4f3139a 0x27dc4994e978be6 0x278c7418e930746)) (q (w 0x3a408181010402 0x1ee2741c321030a 0x3a0a74cc5a70b52 0xc347344e83857e) (w 0x15842ad833b0682 0x8041b78ae5112a 0x131c08383231532 0x18522adc0270af2))) (q (q (w 0x15e474b4e9b8be6 0x15e47418e969d3b 0x3a5e2638bd09d07 0x27c274fc5ad0f99) (w 0x90c74749f18b5a 0x3a8607481850642 0xd3c751c3a30025 0x2540ce8bfd07c2)) (q (w 0x40c750852f0146 0x41c1918a990402 0x36d419e8cbb01d2 0x3a0c14d80c9053e) (w 0x253c73b40959d3a 0x2f5c2b0802b135a 0x96466c8a5b19aa 0x9b44f6824304e2))))) (q (q (q (q (w 0xb1c15182a70402 0x2ff6163852e929f 0x137423b899908c9 0x9c412c8cd914b6) (w 0x185416382a3054e 0xb1c151894f18c6 0x39de1638cd8929f 0xc8c54c894f1d35)) (q (w 0x26a41b78bba929f 0x26a2741c2a304b2 0x2f344844e9d81a2 0x734005802b135a) (w 0x253c1008e811d06 0x2a6404a82a70af2 0x9b419d4e818646 0x2541518e810486))) (q (q (w 0x118c21a89089d03 0x21f44d4836f135a 0x3a0615f8e80935b 0x1c1a49ccbbb1271) (w 0x3a0e3b387d11932 0x370a750c0951609 0xafc660833d033a 0x2544a78e8119be)) (q (w 0x330608381850af2 0x10d428a87ef10c5 0x26a41b784631402 0xc8c54c86151982) (w 0x41c2bc8095129e 0x32943e347ef9d02 0x32943d34ea58f96 0xac49c4ea78f46)))) (q (q (q (w 0x3a843f781cd0012 0x2541918a990402 0xdbc74647ef8af2 0x131c1918a991982) (w 0x2544a78e810fde 0x32843e449398af2 0x33063b386cb0f86 0xc846608e990c21)) (q (w 0x15e46948095129e 0x80474087ef119a 0x28fc37f4cc19272 0x77c3e24d299b76) (w 0x34a42508dbb8ed2 0x3a0c258820b1c5e 0xcf419d819d044a 0xac231826d08ce))) (q (q (w 0xa9c12681b5039a 0x6141918a990546 0x330415f8201119a 0x253c74087ef1272) (w 0x2562bc8321012a 0x256a3f7ce4312f1 0x2bd451a49398746 0x1f224a7c36f1402)) (q (w 0x1f343dd87c313e2 0x1f3a4adc7670fa2 0x2f5a3f7c7690fde 0x27c65828be1186a) (w 0x2c145f0c02b17ad 0x95c74a82a2986b 0x2c046144cc1858e 0x27442638cc119be)))))) (q (q (q (q (q (w 0x61415f83231532 0x34a608380950af2 0x274474b829d0ab5 0x2541918a990af2) (w 0x3a064d682a68ab7 0x286c2ad89ad17a1 0x274426382011a52 0x2541918a990af2)) (q (w 0x34a61638e1e935b 0x3a3674c8e9f0f75 0x8044d682bf1c3d 0x3a1461449ad812a) (w 0x14be10082c70a5e 0x1e9270fc6470f8d 0x3a943e44e979d4e 0x37fc74b8ad51d33))) (q (q (w 0x15e44d6852f0642 0x253a74bc107030a 0x3a5c74fc9d1098e 0x41c1918a990a5e) (w 0x26b404a8579030a 0x3a5e74686108a5f 0x2a644e8892f1a52 0x3a8610087dd0646)) (q (w 0x3a82752c92f0c21 0x15e419089ad0a5e 0x169c3e4452f812a 0x17243d249ad8f8e) (w 0x3a862d687b68b93 0x3a9e3ce85ad0f45 0x306415f8b0119bd 0x61472c80791762)))) (q (q (q (w 0x156c2314ea9820e 0x3304754836f1436 0x25419089d1098e 0x2a642bc852f08ce) (w 0x152c46c455b8646 0x34a474687bb1cce 0x41c19082010ab6 0x14bc23880950af2)) (q (w 0x168c26e8ae08ab7 0x174463b825718e6 0x119c1918a99058e 0x2fcc0748a549983) (w 0x1f2472c807907da 0xc8c54c8dff1982 0x15e40c281070642 0x14bc2388467012a))) (q (q (w 0x10e45704a558ab6 0x329a660c36f138e 0x1742754c527092e 0xc8c54c82c71982) (w 0x3ab61b784629d57 0x2a6452a8eab1d3d 0x119c04a85790646 0x229252ac55b0a5e)) (q (w 0x34a473387cd1d1a 0x8042ad8a550fba 0x2542bc81070642 0x345204ac52f08e2) (w 0x34f4365452f83be 0x3a3468b86108ab7 0x22962f5875a8af3 0x24cc406c34f1019))))) (q (q (q (q (w 0x155c2574a5586de 0x381c5cf86ac8aaf 0x276c3764d298312 0x2e7c6144e9f812a) (w 0xcf274fce9f1d57 0x381a735c1771cd6 0x77c5f34eaf973e 0xc8438086f51b6a)) (q (w 0xd041128e6b173e 0x3a7c0bb817f067a 0x2f9e1918a9913aa 0x1d8469f8e330d89) (w 0x2f9c2a388cd0dca 0xc8c54c820113aa 0x66c19c4be7812a 0x1ab469f86d68673))) (q (q (w 0x125c73584b09d63 0x3ad604a8eb38dda 0x3ad2406c80d07c9 0x38d456c4eb79d56) (w 0x3ad675a8eb702ee 0x3a7a72dcbf11cb5 0x2547598e331d5e 0x165c24b85569d3f)) (q (w 0x1bac37386e90b4e 0x391475585578dda 0x21c43824eab812a 0x2e7c3188c170e0e) (w 0x5dc0bf833d05ea 0x3ad474f85571d56 0x155e5f38e45012a 0x13cc63b84511ced)))) (q (q (q (w 0x25e43754be7939a 0x1ab474286ce92f3 0x1b9c3728ca1192e 0x25d264bc6d70dda) (w 0x39143084e7781ee 0x3a7e2798c769d0b 0x1ab45808a1b0215 0xc8436b8c8f1cd6)) (q (w 0x1fa42c3845e8217 0x27540858eab81fe 0xc8c54c8615012a 0x42e2ab84671d3e) (w 0x1ab45808c9f1831 0x1b5c3748c8f1cd6 0xc8437086d10db6 0x3fc7408e5a9603))) (q (q (w 0x2a645cf8e070402 0x2545808e330646 0x42c2ab84671d3e 0xc8c54c89d48217) (w 0x2ff61008bfc9603 0x17445fe819d167d 0xc8458086e912f2 0x1bb42ef855708ce)) (q (w 0x42c37385410dae 0x207c64c4979812a 0x25e472a86cf025a 0x25419086d70dda) (w 0x266401a80e4903f 0x2c4c22f8af501a2 0xc8c54c80ff0fd2 0xc8c54c861508ce))))))) (q (q (q (q (q (q (w 0x3965808557103e 0x25e60cf8e350679 0x39225dc0ff0975 0x1ab2072c81f12f2) (w 0x1b5c37386e51942 0xdb401a8ab8903f 0x207c07f8b1308c6 0xc8464b436d88ce)) (q (w 0x207e04a810b01ca 0xdb440f819f0975 0x25419083231532 0x394085855708ce) (w 0x42e04a8eb081cb 0x34a460b82711cad 0x8040858b9f13c6 0x2b62085c0e5012a))) (q (q (w 0x3264367819d061a 0x1b5c37689e3049a 0x155e13689e286db 0x42c1b6819f15b2) (w 0x42e07280950402 0x1bac37185df1545 0x25419086d70dda 0x118c5f082a686db)) (q (w 0x305c258846701fe 0x8045cf8e07103f 0x42c1b683231532 0xac0e6497981ca) (w 0x2a8e19086109333 0x42e08580e506d9 0x42c0cf88eb13c5 0x3964bc80e50402)))) (q (q (q (w 0x42e3de8c990dfd 0x309a072c2bf01c9 0x9221b6c9d10bde 0xc2419e833b033a) (w 0xdb42638be7058e 0x2a6407289d10402 0x354c2fa48eb8646 0x23ac36784a10962)) (q (w 0x131c5f386e70a4e 0x274437285db06da 0x3941918a990402 0xdb616380950dda) (w 0x152c4d28b2f0dd1 0x1bb4375836d0dc6 0x25419083231532 0xb145a5436d81ca))) (q (q (w 0xdb61b680e50bb7 0x3954375830915b1 0xc1c56c48eb82ee 0x25e44f7870692f3) (w 0x5dc0bf88eb058a 0xdb6072809506da 0xc844d28ca50dd1 0x2744372854706da)) (q (w 0x1bb41918a9901ca 0x275425f4095812a 0x23ae4a986e886db 0x6d419d8bf111e9) (w 0xa9c170819f06de 0x3fc3f484bb08c6 0x2a6419084b108ce 0xb144f78c170646))))) (q (q (q (q (w 0x12ee73980e5012a 0x355c71980ff1d01 0x8044e884bb119a 0xb1407283231532) (w 0x80440f44bb812a 0xb144f783231532 0x12ee25d80e5012a 0xb1425d8177185d)) (q (w 0x3a1204ac0e5012a 0x34d43b340e59d1a 0x207e2f78d5c8977 0xb6a3e9c2010fa5) (w 0x17bc4da42db8636 0x254e18d8d1e91eb 0x265a4dac5ef1675 0xb0c66c49978bce))) (q (q (w 0x2c060648ba09573 0x2d22589c31f190d 0xc4c4fa4b2f84ae 0x1f7e18a87de93eb) (w 0x2952326c6210c99 0x177c4714a558956 0x2c9e2f78b2691c7 0x1a6a58fc1ab163d)) (q (w 0x182c145469b899a 0x244618e89108517 0x28e259dc1871a9d 0x12ac6604a398bce) (w 0x2d2e31085c29693 0x1702496c31b1259 0xc4c4894ba18c2e 0x17162d485c48627)))) (q (q (q (w 0x3522dcc5ff0b71 0xc840b840d58636 0x1a462f186909227 0x162a4a7c4ab129d) (w 0x34b25f0c4c10bda 0x18844eb4be78636 0x2ff630d8dd293af 0x154251cc31b1471)) (q (w 0xafc66145518c0e 0x24b668b892c990f 0x36a2189c6230625 0x5fc4dd4c8f862e) (w 0x32861908bf2992f 0x16e2660c17f1761 0x186c0a245b98c1a 0x327e0bf8c9e828b))) (q (q (w 0x2eea209c35f0825 0x2e125ddc63d004a 0x64c36b4b858262 0x1bc4de4cc38d6e) (w 0x162a037c6b70eb6 0x26843814cd986a2 0x34a609887089a3f 0x2332696c49b0de9)) (q (w 0x38543824d3593a2 0x173a6a7c3210d92 0xb1c136827b1b72 0x357613180129aa7) (w 0x1e826d4cb790ecd 0x1f5e3eb87b70a92 0x7ac29c4db98c22 0x11cc2964dd38be2)))))) (q (q (q (q (q (w 0x7144568c4888e7 0x1f042a187b88a5b 0x1f142a187bc9c2b 0x184470a88d31c6b) (w 0x32f665e88bc91a7 0xd272bc5490f4d 0xcc4669438b8716 0x2ace5598cd29cb7)) (q (w 0x2acc669c23f12c1 0x39ae4ea882a9567 0x32e2739c67b0f79 0x3ac672d8e81838a) (w 0x3ace3b085430ebd 0x3ad637f85430e01 0x27544d28c331135 0x2fb412688029d6f))) (q (q (w 0x200e27585970972 0x3a344978d351545 0x7540218b1e9547 0x141c28485f70b82) (w 0x149c25c859709aa 0x1cc439b873309d6 0x1cd439787390e76 0xb4c551892f1d1a)) (q (w 0x244a021c9d11a6a 0x269402144d597e2 0xd341ad8a228087 0x4c54e8ad10a13) (w 0x85c10982eb027e 0x30841518cff0542 0x8f419a81a104ae 0xb8c5b981a08b83)))) (q (q (q (w 0x18542e0833b0612 0x1a3c24b8a368b83 0x4fc353885b0d1a 0x33fc150821305d6) (w 0x2bf22fbc2571842 0x1f0c3d286cb00da 0xcd40d085f70f92 0x10c72585c1047a)) (q (w 0x17065e983e48087 0x184415f8043185d 0x2694746882b125e 0x1d7a021c5db13a2) (w 0x1d943b187611006 0x1844415831b0ed2 0x10c74688991056 0x1f346d487ba8bb7))) (q (q (w 0x176e021882b0bb6 0x1d943b18c070ebd 0x20ac308831b0ed2 0xaac74680431132) (w 0x176e021895b0bb6 0x17ea2fbc87f0eb5 0x306c35b472f9a5a 0xc343974731847a)) (q (w 0x1b5c398833b05ea 0x1da43b085271132 0x110c021889d0636 0xfec701472f8bb6) (w 0x20ac39786108e63 0x1b0a397c0431132 0x66c0ce86e31836 0x1d7c4b486ff174a))))) (q (q (q (q (w 0x16a43da85270b52 0x10c39785a90f7a 0x1b9c0748a628e5f 0x96c22186c70546) (w 0x226a399c763047a 0x1cce3998735812a 0x119c3f38eab0c29 0x1c0c0bb87cb13ce)) (q (w 0x66c3f3882e8e77 0xd040bb873b1007 0x10c39787cb0e66 0x238a2edc2bf0bb6) (w 0x149c3b3870718c2 0x1cbe3e887c90f86 0x1f24365857d1175 0x5dc0ce819b0dd6))) (q (q (w 0x176c39782bf174a 0x30dc35b457d8086 0xcea397c23d0bb7 0x128444d872f1a16) (w 0xf82397c765012a 0x11ca399cc4d042a 0x24dc51f84190576 0x165c38787571592)) (q (w 0x165c2fa87630ebe 0x1bd40bb872e8577 0xaea239c0430ec6 0x9b43f486d71a5a) (w 0x1d9437a8473067a 0xaee0218e451d1a 0xaec18d80431d09 0x300437f44739d1a)))) (q (q (q (w 0x11cc29e87b90e5f 0xbfc68f44738576 0xaec23987c70e06 0x1fba15dc57d13aa) (w 0xc6c3e587bd0a7a 0x10c15d89d50ed2 0x165c49b42bb8afa 0x11ce74682ab0eca)) (q (w 0x1cbe3dc872f0ebd 0x30b43b188f70e05 0x1cbe397853d0f8e 0x10c7228d5108e5) (w 0x10c39782bb1d1a 0x1f3c29e8b788577 0x11ce3e587bd0ed2 0x15f44ea80430576))) (q (q (w 0x1b5c5b686b68577 0x1cee24b85508e5f 0x1d5e29e87b90fc2 0x66c397831b0c22) (w 0x39147468177033a 0xafc02182bb174a 0x2e940bb88028e5f 0xaac3f385c28fdf)) (q (w 0x1cbc61687ef058a 0x10c2398e8d0576 0x3a5a15dc57d13aa 0xc6c3e487bb0a7a) (w 0x1f4402187670bbe 0x10e2be89d50576 0x302415dc0951419 0x11ce02189d1098e)))))))) (q (q (q (q (q (q (q (w 0x165c2b9457d8e6a 0xc6c30687690eca 0x267c38245739c8a 0x391430885a70eca) (w 0x170c29f876a8b87 0x2ef412680870ae6 0x2f1c1508cc701d2 0x145c450821d066e)) (q (w 0x22b460484b7098e 0x5dc2be81c50c2a 0x3522b9c04308e6 0xcc419b849b0262) (w 0x30242638517043a 0x1c0c39a81c50c2a 0x11cc2b987cb0ec6 0x1cd2239c1770086))) (q (q (w 0x170e2398573934a 0x71415085851581 0x161474882a88e5f 0x1cbc19b8c09190a) (w 0x11cc2e18615038a 0x15cc2be44738086 0x15cc72d89608ae7 0x2e92239c04308e6)) (q (w 0x21c66f457d857e 0x5dc0cd8bc71d22 0x87472d8337047a 0x11cc26385171142) (w 0x10c0e28c090c2a 0x321474844738576 0x1cbc1548eb1066e 0x170e2608585134a)))) (q (q (q (w 0x71430a8c0908e6 0x2cc2239c0430576 0x1d9c0338e5b02ee 0x33444e888a1043a) (w 0x7145608615098e 0x170c021857308e6 0x15cc0e286151582 0x119c56240438086)) (q (w 0x15ce0748ca088e7 0x1acc2e1c0950179 0x89468c472f8086 0x1dae4e88c328e6b) (w 0x23623f7c5450f39 0x1dac39748038a92 0x395c3de476b8086 0xafc0338dc691c7))) (q (q (w 0x3a6c289821f1b22 0x185411f88bd0d66 0x5dc3b580430e5e 0x10c39782011566) (w 0x10c39782011d6e 0x23de15f8c488ed7 0x8fc3b581c5115a 0xf92021c0430e5e)) (q (w 0xd34007834f0116 0x2674361472f8016 0x1d8c29e875e8ed7 0x24de2f287669227) (w 0xd942bb894909b1 0x136622f8463082e 0x40c080829d1a4d 0x4c60988bae8aef))))) (q (q (q (q (w 0xbb24a4c26319fd 0x14224adc2a10426 0x256a284c35706a2 0x95c150495b84ae) (w 0x1eea4cfc1c512d3 0x13624f3c7c90a7a 0x2ad43b244d98972 0x28de3b487630ebe)) (q (w 0x35ba51fc26719fd 0x14f43f34a6380fa 0x16c0d14aa38fc2 0x1de20d1c0ad0152) (w 0x2a2562c77d156a 0x1dda0abc0ad02ae 0xc5c562c773158a 0xbec5fe4ad18086))) (q (q (w 0x2c7e3e58c2d15fb 0x2db63aa81950dad 0x2cbe4e984bf165d 0x20f25b9c1cd12c5) (w 0x1d8c3af86d70572 0x20f6021831b0eaa 0x1b9c5d2c2fb195d 0x2fb6735861097a7)) (q (w 0x1df43bc84711569 0xc5c36c87730eee 0x4044ae4ab58086 0x3a92600c26312bb) (w 0x301e4e88e8d1056 0x4fc6144ab5956a 0x2ad64d28ab49837 0xc6c619c3170ea9)))) (q (q (q (w 0xf82668c04318c3 0xe8c0438c4d119e 0x14f434148cf83da 0x1d5c3de4d0b8d1e) (w 0x2f4c3e547578a7a 0x3a5c51b8ac50eae 0x2a8c46c47579c8a 0x3a3466887571cce)) (q (w 0x2e9437147578086 0x391c2d487bd0ee6 0x20f40218a4d17da 0x1dda3abcab50eae) (w 0xd94269483d862e 0x3fc23184eb0972 0xc5c3b987790eea 0x119c41e860f13a2))) (q (q (w 0x13ae3ab804315a2 0x20f607b81cd1645 0x1362551c0ff115d 0x13ac60344d981fe) (w 0x2cbc09f86f689d7 0x2ad60c5885d02fe 0x2b462f78d5b0025 0x15c2275c9a509d5)) (q (w 0x391474680430fba 0x1cec3dc457189d6 0x3a34308853d0f7a 0x10c2758c611c8a) (w 0x13ac51b8ac5163e 0xb043f44a378086 0x1f5c46788af01a2 0x117c63080e51056)))))) (q (q (q (q (q (w 0x28dc3ab80ff08ce 0x3962b884eb0086 0x39ca2b8c67b0ee5 0x39ac2b8818b105e) (w 0x13ac0728c61149a 0x62c41745718086 0x211251bc7770f96 0x27541538761036a)) (q (w 0xc6c60587630ebe 0x211607f846306ca 0x16a42db8ea90f69 0x3a2c15445b78c22) (w 0x1ef42d484d7036a 0xd944ea8e6b0b6e 0x3fc22f828d08c6 0x3942b88467108a))) (q (q (w 0x236226bc75709d6 0x39ac46c45b78fba 0x135c3e587b70b52 0x3942b88467108a) (w 0x1fa2072c75709d6 0x135e23886d91816 0x5fc37b813d0165 0x1b3c64f86e88167)) (q (w 0x13ae37086d10db6 0x1ea437f8c9f0f71 0xbba2b8c7170f0a 0x1f8c3ad47579aba) (w 0x1f7603f8aba8f0b 0x211630885bb1035 0x117a55dc5eb10bd 0x3fc4af4ac588ce)))) (q (q (q (w 0x3fc73e4b1f818e 0x4045914ba581d2 0x2a8e551895e9647 0x2f4e0f5826305e5) (w 0xcba5f6c0670f05 0x4a2aac4b50aaa 0x17ac3aa4c078a12 0x15562aa8610993f)) (q (w 0x1dba693c18b1b2d 0x62c3b94d2d8316 0x1dd4538876e9a6b 0x2ce0c580b29adf) (w 0x327a6cbc18b10b9 0xcc0534da98316 0x1a41fe84b49b8f 0x19c433b867d0c6e))) (q (q (w 0x263400b85c509da 0x124c24a82b90f06 0x2d1c56544ed8962 0x14c400887f306c6) (w 0x14f45978e968b8b 0x1ce43e483150f76 0x395c60086a49caf 0x396e6cc87d09caf)) (q (w 0x1d9a735c9071a29 0x1ce4021877b1cb6 0x10c3bd8e570f92 0xc5c3bd4e5781ca) (w 0x14f4021877b18b2 0x396e07287c90f76 0x3a344b2c5ef12c9 0x395c0f48e5b1ce7))))) (q (q (q (q (w 0x25242f788e09caf 0x1a9418b86111d1a 0x14f4021877b1cae 0x395e07287c90f76) (w 0x12c42338acf15b5 0x4ec72dc31b159f 0x395c6e08e7d8ece 0x11cc2454e5781ca)) (q (w 0x9d406944738962 0x4041338423147e 0x395c0728d8e9d0b 0x1d9c4e987cc9caf) (w 0x274e70885eb0bc6 0x2b3a745c5eb0ecd 0x3a9638383170932 0x394021877b027e))) (q (q (w 0x1d9a754ce570256 0x3aa472b812b1cb6 0x396e0728dc101ca 0x323c6a280e91009) (w 0x3a92402c31b02de 0x4ac021877b027a 0x395c0728e5b0d4a 0x3aa613b85909d4b)) (q (w 0x166c67f8e8d06da 0x33c06687bb0f92 0x1d9c72b8e5b0d4a 0x38421b6c0e51d4a) (w 0x3a2c072836d13a2 0x1dec0c580e506da 0x3312072c04301ca 0xdb6212835f086a)))) (q (q (q (w 0x166e2f881ef19d1 0x4bc27584d90e09 0x12c4567846708e2 0x345c2b88789182e) (w 0x3a3402188ab017a 0x1961ff806489b3 0x21c1f080591716 0x7a41c883970ede)) (q (w 0x1dd424c812f091a 0x18442cd83170dee 0x1dcc2a1877489d7 0x150c55587c48ae3) (w 0x10ec0d281208f13 0x2b2c2128b8b006a 0x3fc3ce845f010e 0x1e243da87e10a8a))) (q (q (w 0x3ad44e784670ae2 0x13640f484eb1c2a 0x3407280430b36 0x15c4fc44d99d1a) (w 0x22ac2bc80bc89d7 0x1f45c545798086 0x15e40f48cea8b37 0x13664d289d109b2)) (q (w 0x301a2bcc4d70961 0x15e23c4c4d91802 0x21743be8263092e 0x15e626c8043062e) (w 0x7ac291834f0025 0x1a9a4fcc5f117a6 0x1dd2565c6830a86 0x2f4e3b987791536))))))) (q (q (q (q (q (q (w 0x2f4c1978225108d 0x119c22f84630842 0x2524155810111a6 0x15e46038101106a) (w 0x1314746878913f2 0x269426c80e50086 0xdb61b68bbe89b3 0x226c2bcc1ad0f79)) (q (w 0x3a5c2a587730ebe 0x334402187899136 0xadc6e7483589b2 0x3a346688610908f) (w 0x2d6471a48d389b2 0x300646980430ae2 0x331601a82c10249 0x101c6624cd18b36))) (q (q (w 0x109421d8cd109d6 0x3fc394c729158a 0x150c2a486e50f3e 0x33162388467001a) (w 0x151407f87290f39 0x119c66287b50fc2 0x20d400688d31802 0x157c28f472981ca)) (q (w 0x7b41d1808707c2 0x1b646d886e88a3f 0x39b472f84711cce 0x166c28f836d01fe) (w 0x131441a872903da 0x3426c80e50086 0x125c17d85b88abf 0x1da461988d88e53)))) (q (q (q (w 0x184241ac0431d66 0xc6c469c82f1c6a 0x30ce18d88d89803 0x33163f085430dc9) (w 0x331407f813b15b5 0x11c423384971866 0x18e415b842e998b 0x19dc17b869f0996)) (q (w 0x4ec70b880506aa 0x1ecc3be87210f2e 0x11a42368cc50f7a 0x15b402188351802) (w 0x1dcc39487bc856f 0xadc217ce470b52 0x27542af84d90086 0x99c4ae42b78abe))) (q (q (w 0x2ff41928c2a8997 0x1d543b287690b2e 0x157e30883258636 0x216a34fcdb11c69) (w 0x217442f868d1b62 0x24a457e876e906b 0x20bc3b4495d8f4e 0x3a34021855e95fb)) (q (w 0x1a7e34f85708abf 0x14c42e2890906f5 0xa1427680670dda 0x1c843d980b10a9e) (w 0x15244ae837b8f2e 0x12c424b87bd0efa 0x10c57e85090d3e 0x2d643e744ed8abe))))) (q (q (q (q (w 0x136402184ed0ef2 0x13b615b8c0701ca 0x32aa284c2c11cbd 0x157e24b859705f6) (w 0x399a34fc2c10db1 0x11c434f855f0582 0x21343e7469f8086 0xaac021869f0ef2)) (q (w 0x34467f85090636 0x301c08084ed158a 0x1df226cc2b709b2 0x3a1460344ed93b6) (w 0x293415b84d90a13 0x13665ae8756856f 0x1a7e3af85490eb5 0x2b423abc0d11459))) (q (q (w 0x1fbc3da484d965e 0x257648483dc8fdf 0xada516c13d1851 0x28b46034afd9836) (w 0x1b62516c2b715fa 0x399c3748c191556 0x10c09f845f01fe 0x28b42388467056e)) (q (w 0x2bf458f845e95fb 0x28b42388467056e 0x2b3c18b84d695fb 0x2a8c09f8c1704ae) (w 0x28b42388afd019e 0x24bc15b812b0086 0x2a8e5d2836c945b 0x2744516ca2d1d35)))) (q (q (q (w 0xc94722878895fb 0x39b2192c04315fa 0x14c192859b0a3e 0xadc2628a2d01ca) (w 0x3fc2a587e0864b 0x391444d8bd71d2e 0x10c57e832518c2 0x1e2428f8aa28f13)) (q (w 0x28b4262800d064a 0x1da2192cafd01ca 0x13b45ac87bd06f6 0xf340088a2d01ca) (w 0x20d406780c7177e 0xadc0218afd064a 0x2b140678c0686f7 0xc941bd8471163e))) (q (q (w 0x15243cf4325856e 0x18421bdc7ef0a86 0x14c4cd44ed98c2 0x25cc47a80cf180e) (w 0x12fc19282b70bde 0x1fbe44c88d28f13 0x11ca41ac4431ccd 0x20d45d28473892e)) (q (w 0xadc0958c610fde 0x1e24192842f1132 0x3aa467f42b78086 0x1fbe0668cca8f13) (w 0xade19289d5056d 0x34d42a5818b1b19 0xadc02188ab017a 0x20f455a43259d1a)))))) (q (q (q (q (q (w 0x36a430848359c9a 0x34d42a5883d8b52 0x101c3ee48d38086 0x20d446982b6945b) (w 0xadc02188ab017a 0x25b42514325864a 0xcc27e8c0c906b 0x5dc2cd8a6311ba)) (q (w 0x10c5fc82411c9a 0x234e25c894689fb 0x16a43bc87750efa 0x34c20b818b125e) (w 0x3dc69a89f904c6 0x349c7268d9701ae 0x318441e48dd898a 0x1fac2e2483d8086))) (q (q (w 0x15c42a4876f010a 0x39346cb8bf9107a 0xc9469a84fd11ba 0x62c02180e5056e) (w 0x99c50e45c5856e 0x13f46cb80f70b8a 0xc9415b80431c9a 0x333c6cb44fd81ca)) (q (w 0x3340638a1c8b8b 0x2cc1208d430b8a 0x10c27e8e4d17f2 0xade0728325056e) (w 0xc5435289d31d2d 0x1ce42a580430ef6 0x1f42192c2b70f76 0x62c4268767035a)))) (q (q (q (w 0xc9439c80430ef6 0xbec0a24325856e 0x171651587c289fb 0x200c3d2451f8a3e) (w 0x1eec4e987d10a3e 0x1a94021877b062e 0x3a3426280e5064a 0x62c73e40e5856e)) (q (w 0x1d9c3e885df092e 0x269415b80430ef6 0xc5c55440e581ca 0x1ce42a580430ef6) (w 0xadc3e68e8d0f76 0x3722192c0e50996 0x1f42265c00d13f2 0x4ec080818b08e6))) (q (q (w 0x1f342f184cb0ece 0xc5c0728325098a 0xadc3dd80430ef6 0x396072800d0a12) (w 0x33ca192c2fb1a29 0x70c6bb4473964e 0xbec18186f48997 0x2f3421285988a13)) (q (w 0x245dd451f8012 0x139463482a48bc7 0xf8a152cbd10b12 0x108c2c9473980a2) (w 0xd341a783dc9007 0xd441a6845a87bb 0x2376537875a907b 0x2f424a3c38506ed))))) (q (q (q (q (w 0xdbc4d18bb90992 0x23ee12788fa9347 0x134a4e9c0ef17cd 0x2fec4a944d38972) (w 0xa460da829093f3 0x2e4250ec5a313c9 0xbec3164aa383d2 0x2ad62d5874a9553)) (q (w 0x1bca482c9050e7d 0xc663a9874b0632 0x2b163e28baf0f4d 0x1bdc3ba81310edd) (w 0x14fc3df41318eaa 0x842314afd9bd6 0x348c3d34b1f804a 0x20e41544b278f8a))) (q (q (w 0x184c22f84630b0e 0x185c30c87c88b0f 0x2cbe30980431073 0x2d660c3817d0d5d) (w 0x1b325aec99d0d99 0x16ac5334ba580da 0x1e942d4879c9777 0x2fee20b8a1897cf)) (q (w 0x30063bd8b650db1 0x301e39f85b10ee5 0x2afa209c4131c11 0xe5c2eb861315ba) (w 0x184c2488ace95bb 0x306e09d831b0bae 0x3fc75582c90b0d 0x25ac60d45878c26)))) (q (q (q (w 0x2b3e09d8ace9837 0x1742615c1771835 0x10dc2bd84a314d6 0x26543098a971906) (w 0x31c47304a6b8bda 0x30ac0cd8a6b198b 0x104c253849102ee 0x30ae5fc8c1a94d7)) (q (w 0x332e3cf8d410d7d 0x3312668c1df1a71 0xc345cf833d059a 0x33145cf8e04998b) (w 0x129c2488a6b1856 0x15141cb89be94d7 0x331616785d09857 0x1dd2679c0e91319))) (q (q (w 0x35066918d398316 0x34b26a1cd2d0bda 0x124460d8d779a82 0x6744b04c1b8bda) (w 0x29ac60d8d8d8486 0xbec7384a6b894e 0x2b7260dc96b0ede 0x348c6eb4db187da)) (q (w 0x17b42eb8c1b1b93 0x29ac2f684911aee 0x1e9c6d887ca9aef 0x12446bb8dcf8f8a) (w 0x367a6bbca6b0bda 0x186c5674dd7861a 0x124418d85d70c26 0x6145cf86de959f))))))))) (q (q (q (q (q (q (q (q (w 0x6145cf86e49caf 0x12445678e571a46 0x35dc6e784a70bda 0x29ae2f6849114d6) (w 0x12c2567c3ef15b9 0x122409a867f08d6 0x1d742eb856d175e 0x2b741f583e9072e)) (q (w 0x186c3ad87610316 0x1b5c2f684910ed2 0x17bc3aa85ef14d6 0x2a5c3b34d7794d6) (w 0x373e2d885ab0ebe 0x373c39e85871aed 0x2b741f3899514ce 0x1d843ad849118c2))) (q (q (w 0x29ac3b4861b0bda 0x2b3c35b45878bde 0x129c24885871b1a 0x29ac2f687610eb6) (w 0x36c43b145878bde 0x29ac3ad87610b0e 0x161e2f785ed0922 0x5e637b81790db1)) (q (w 0x301a535c1830d9d 0x12c2567ce51032a 0x1244233896b1a86 0x306c3d34add8b0e) (w 0x306e6a084b0980f 0x1f0a6a1ce1d0961 0x35de0218ab5956a 0x55413f825b1259)))) (q (q (q (w 0x2a5c2e585c7067a 0x2fc41868b9f090a 0x366c112823f017a 0xc6c2f68d8d132a) (w 0x128c1df835d094e 0x55656e8587087a 0x395c23384911a85 0x674055492d894e)) (q (w 0x11fc6bb4bf1847a 0x1efc0c28ca90dca 0x184c2488dfb1a46 0x3874496831b0bae) (w 0x161c2f68add02aa 0x119c2488a3a82ab 0x1da43aa861d0b0e 0x191a496c5ef02aa))) (q (q (w 0x26fc35b4a3b8316 0x1f646cd824315bb 0x17b43b08545072e 0x17bc2c3875b125a) (w 0x2fc435b4d4382aa 0x19c71b806d1136 0x129c25183c7130a 0xe5c4968d430ec6)) (q (w 0x5543ad87610fb2 0x17bc2f68587087a 0x161e159890082ab 0x128a496c1830ed9) (w 0x5545f8c35b06b2 0x350e2d88d7c82ab 0x26326bbc99d0d89 0x55430a4db181de))))) (q (q (q (q (w 0xd741af84a29bf7 0x396e7188a669caf 0x1dba730c49117f5 0x15143ba4e7d94de) (w 0x37d43bd4e858ede 0x1cfa6fac76f0d72 0x2a92745c77317fe 0xa342488a6f044a)) (q (w 0x3a6e17d896b05a6 0x11042c7824d0d45 0x3a6c1df84a3086e 0x55417d82d3051a) (w 0x12c42de8c8e8d47 0x3a6e69187748b7b 0x3a9624886a30ede 0xaa404082670025))) (q (q (w 0x35062488d409d53 0x34b2755c0030c29 0x20d26a0cea51a82 0x20d652784c1078a) (w 0x2642351c18b0d45 0x2cd439f4a4f87a2 0x30cc2d485b10ef6 0x5546a088350ee6)) (q (w 0x16a46be46a38d46 0x1744135858e9d4b 0xaac5a94eb78882 0xefc5344b53991e) (w 0x1dbc2a4877294d3 0x20d435184fd191f 0x117a351c1551a82 0x12dc4db4ad395a6)))) (q (q (q (w 0x2a5c5418e089a83 0x3ae618d86b09c13 0x25444d823f1d01 0x1e9475c87451d03) (w 0x398c35a4eb985a6 0x36343654ebb861a 0x16ac7408eba9d7b 0x3ae44ce8c331d7a)) (q (w 0x4ec25382d30636 0x3ae604a8ab29d03 0x35f475e85ab1d76 0x129c74081770312) (w 0x12fc5fd89b69d03 0xa340aa84911d02 0x332c05e4bfb85a6 0xc6c1128243047e))) (q (q (w 0x1e44194ccb94d2 0x90c11f86c5017a 0x2674534831b044a 0x20ce09d831b1996) (w 0x90c665ceaf1c09 0x12fc4b684a314d2 0x12fc4b684a31066 0x1a8c0aa8bfb1c12)) (q (w 0xefc5d548338c36 0x56415f88869757 0x129c04a889b1566 0x2fec4188c3297f7) (w 0x20cc41a86a305a6 0x350c3a24bfb82aa 0x226a6a1c79d166a 0x1ad404a82c7110e)))))) (q (q (q (q (q (w 0x5640ce86c30b62 0x3af612189609d03 0x3ae475d85b10d86 0xc6c4ce8e811d73) (w 0x3ae2740c13b05a6 0x30cc74081770312 0x1a8c2538bfb1a86 0x20ce0aa8833106a)) (q (w 0x21de534833710ed 0x163a419c61b1065 0x128c21b84411b22 0x226c5fdc23f14d2) (w 0x384a740cd571a87 0x350a709c0090192 0x55474088351be2 0x15ac24189a69a87))) (q (q (w 0xf141df8243033a 0x350c41949a7878e 0xa12351c2d30d46 0x20ce16984b3149e) (w 0x12444b5877d0316 0x2b12527c6a30f4e 0x9ac7194ac58922 0x6242c786ed0d9a)) (q (w 0x20cc21b8441030a 0x2b1441a8bab0946 0x395c0aa849118e2 0x293c351813b0f4e) (w 0x1e9c18d8b5c958b 0x10dc75b4b5d8276 0x1b340c48b5c9a87 0x2b146a184a3134e)))) (q (q (q (w 0x55425386a3149e 0x293e41c8d7c8d47 0x2b163bd85a90ee5 0x350e6f58afd0f3d) (w 0x348c55a4a4f949e 0x3a060aa84fc9bd7 0x1dd429388971835 0x3a043b787770ef6)) (q (w 0xb4c1468491149e 0x1e7a44bc6a31072 0x293e18d87a109de 0x293c6918ca90f7d) (w 0x293e169828d0636 0x5dc0ce819b19bd 0x219c04a889b1d62 0x348c740c83917ce))) (q (q (w 0x6746bb4eb785a6 0x226c3da8eb102ee 0x1f0c04a85a90276 0x293c7408deb1d6e) (w 0xb4c18d8491094e 0x225e44b86a31072 0x10ba527c7d71aa1 0xa3452785a91a6a)) (q (w 0x1dea217c83905a6 0x20d42178a4f89fa 0x10be44b86a302aa 0x24426bbc7d71af9) (w 0x20d46dc49118462 0x1a8c41c8155112e 0x20e618d82d3051a 0x15f40bb819d0ed5))))) (q (q (q (q (w 0x2674365476b8636 0x16a42be8177033a 0x20c45f3813b0ed6 0x10bc25388351072) (w 0x10be44b831b02aa 0x20d43518d431af9 0x1dae3518d7702aa 0x348c3df8a3b0ee9)) (q (w 0x5542488835180e 0x20e635182d3051a 0x225e3ce85b10e89 0x301e3da85b10e95) (w 0x1fa227ec4fd0edd 0xa344b34d778592 0x191a4b3c49105a6 0x259c4ab4d7d9c9a))) (q (q (w 0x1a8c72b8839085e 0x36e62488e9a92cf 0x7b41bb8e9108c1 0x146c44d85811842) (w 0x398450a8a990a42 0x110425183c50772 0x395c169828d02aa 0x16c439f8db912ae)) (q (w 0x13f44b382fb0ee6 0x5543b588391cae 0x1dda2c0c42f0d46 0x1a8c2c086190c3a) (w 0x1dae0c286468b03 0x10be21788fd0b01 0x16063db85b10e99 0x12ca41cc5b10d69)))) (q (q (q (w 0x1df24b3c3ed0316 0x1f2c2488a3b9476 0x36e621787a70d46 0x12cc0c28b9f0dd9) (w 0x36e42538e1d07da 0x1a8c21787a70f96 0x5f4535442f8922 0x29ae4a187d68d47)) (q (w 0x34d2463c867118d 0x293c4b5882f1d4a 0x36e672684b0949f 0x1244521ca430dbd) (w 0x16026f5c61b08ce 0x1b9a730c61b13fe 0x3a062588ca9030a 0x119c2488c1b09f9))) (q (q (w 0x306e217815518e2 0x306c41a8a6b149d 0x129c2338485173e 0xf1472b81550fb2) (w 0x293e217843d0946 0x158c25f85c70b15 0x348c3df4563952e 0x158c6f589ff14d7)) (q (w 0x1f6421e84a3078a 0x11fc2488467088e 0x5542178dfb149e 0x25ac6dc45638c36) (w 0x293c23f84670922 0x37c462f4c1b885e 0x366c112823f1136 0x317e169831b134e))))))) (q (q (q (q (q (q (w 0x2cae1638b2b0545 0x186c5218e611d01 0x76460d8c5f1656 0x158c41a851b0a42) (w 0x2d0c1e28a4f08fe 0x129c72b84a30fb2 0x5542488dfb089e 0x119c169828d0636)) (q (w 0x1ef22b1c42f087a 0x293e3e287d11cfe 0x16a465489430f95 0x1f4459388350f7a) (w 0xa3418d81550922 0x395c3ec87a705a6 0x10bc21e84a3078a 0x281c37649438ac6))) (q (q (w 0x1df44b5894308fe 0x10bc2b184670922 0x2c9e2d88752940f 0x20cc70e89a716b9) (w 0x250c23f86ed030a 0x1e9c25384a3140e 0x1244217843d0ac6 0xb4c6db889a885f)) (q (w 0x299c4ec87c28ac7 0x250e3238e4e9067 0x102a4eccaff178d 0x3e40904a078482) (w 0x17ac50c4b2b81ae 0x365a5aec4171433 0x35647024c1b80fa 0x6746ac4c5f82ee)))) (q (q (q (w 0x1dbc59286de9953 0x207640e8776964b 0x1842217cbf1085d 0x9945224db990ce) (w 0x1a8c0bc48f591ea 0x1a8e6ea87a682f3 0x1d843b48a730ec5 0x20c46294dd58eb6)) (q (w 0x24fc5b94c538fae 0x4bc589493f92c6 0x1bac38387511627 0x289465387a09bd7) (w 0x329e03c890a944b 0x2b5c3b9890b0e7d 0x2a5c2424ad78642 0x20da730ce57087a))) (q (q (w 0x397c258483795da 0x2c9672c8b249cff 0x88464285771d51 0x15de12081c51892) (w 0x1d9c7048a691619 0x9042bb873d1776 0x25ac63089bf0d6e 0x1d6c3b083970a8a)) (q (w 0xfd44304577885e 0xc0411a846908da 0x16f4189882f0966 0x1c543d287450d7e) (w 0x2ad235fc79b0efe 0x1dfe4df88d9072e 0x1b143658bbb0d69 0x209c6fa86bf0efe))))) (q (q (q (q (w 0x3f449384608d7f 0x4fc09e88b106ea 0x239a3bfc4910256 0x55466f877f153e) (w 0x52625388590292 0x1dfe2a28c0f0d89 0x1dfc0a484671cd9 0x25ac42c84910d7e)) (q (w 0x7a460941498aee 0xaa457d810115a2 0x1dfe13281c51842 0x5243e88cb51a61) (w 0x5542bb84910efe 0x2dfa0a4c413152e 0x4f40094413838e 0x20da430c13f0eff))) (q (q (w 0x90420988610616 0x129c2bb8149137f 0x26fc5fc414982aa 0x55425385770292) (w 0x25ac35f8ddc8293 0x12447558e7e8aef 0x1da430e814902aa 0x382235fc42f0eaa)) (q (w 0x1afe35f8a970fb2 0x231e45588c70179 0x4ac2de82f511cd 0x2f403c885902e2) (w 0x291c56949bf8922 0x212c07486eb0006 0xe5c4df875117e6 0x231c03c8611156a)))) (q (q (q (w 0x55445580bd1aae 0x21640a486bf12d6 0x119c56949bf8922 0xc1cb84b101d2) (w 0x1dbc60087751bc6 0x25ac42c8491137e 0x1f124dfc1491156 0x25ac4df87a71cb6)) (q (w 0x258a4dfc1491156 0x1dfa54bc1c90206 0x2b466778a8900a6 0x26fc54bca970616) (w 0x1afe35f84a702aa 0x11fc25183bf1cc1 0x1afc4dfce09087a 0x2dfe0c587548d7f))) (q (q (w 0x2f46ab818b1b59 0x1afc42c896b0fea 0x5545bf8a970292 0x26fc21784a70d7e) (w 0x395c5d584a28293 0x52425f815512da 0x231e44988c68d7f 0x90435b8197181d)) (q (w 0x1d5430e84a314d2 0x10bc248875b0ed2 0x5540a484bf12da 0x1afc0a484bf174e) (w 0x1da46e788d898c3 0x373c517873c9b9f 0x10bc41284a3077e 0x52425f896d06f6)))))) (q (q (q (q (q (w 0x209663086bf02aa 0x1dbc3a28c5d0dbd 0x1afc5d3882498c3 0x2fea0a4c149097e) (w 0x348435846bf82aa 0x1afc44d80950e7a 0x1d6c3b085450292 0x1d9c21787690c2e)) (q (w 0x35a430a46b1885e 0x1afc0aa86b10612 0x1ba358c4a70292 0x15141cb84a3134e) (w 0x1be3ad87611136 0x1ba412c61b0f4d 0x26fc25f896d174e 0x10bc0aa86bf0d62))) (q (q (w 0x29ca037c149094e 0x1d8c52e84171a82 0x12443ad87610ed2 0x1ac651482ee8293) (w 0x1afe0e384ff1275 0x20dc4d3c13d0991 0x15da35fc6bf15da 0xc2c35f457797f2)) (q (w 0x2b7c4db46bf8292 0x184235fc6150d7e 0x231c72686471c9e 0xc4498d4310b2) (w 0x12446fd8a971156 0x1bc0a48e570d7e 0x5260aa842f094e 0x1efa35fc9431065)))) (q (q (q (w 0xfc5d7489387da 0x12f4349865903c6 0x149c18089870a16 0x1d543b183970c5a) (w 0x350c3ad87610ed2 0x1ac2463c20109a2 0x26d420b85890616 0x19c0b846b18922)) (q (w 0x15b435888c69287 0x71c27346b18922 0x1dfc41b49bf86ea 0x1ac45d3477f95da) (w 0x10bc2b68491118e 0x129c0a4806f10b2 0x4fc4d346b182aa 0xf641cb8892906f))) (q (q (w 0x26d46ea489387b6 0x37e2463c42f096e 0x12dc6ea88c70b12 0x5243588dfb085e) (w 0x12dc6ea830b00de 0x231e253806f085e 0x2db4001847f0fa9 0x1d843b183970c8e)) (q (w 0x4f445847d58eb6 0x2e9c3ea49a7827e 0x52435888c70922 0x5260378859085e) (w 0x226c39e8d211775 0x23043ad87610ece 0xcf443088e08d63 0xe40f147d58612))))) (q (q (q (q (w 0x1a4c211865910be 0x12f40fe89b7137e 0x18b44c3850b096e 0x1da43b183970a4e) (w 0x15b4248875b0ec2 0x78e10084d11a86 0xdd40e384ff09c9 0x78e0f183090efe)) (q (w 0x230444d80950d61 0x23046a18db883fb 0x5dc0cd86be897b 0x230424884bd0faa) (w 0x7f41848ad11396 0x21640378e5703c6 0x129c0a48155085e 0x10f407e8484897b))) (q (q (w 0x28a232cca0508ca 0x196420b849110b2 0x28d2349ce5706ea 0xc2434982ef0b12) (w 0x19640aa842f03fa 0x395c0f18e5706ea 0x21640378149094e 0x35a425e8155085e)) (q (w 0x395c0f181fd0612 0x2164253842f02aa 0x2b720f1c14900de 0xe5c31682f51952) (w 0x1d6c71b898483fb 0x1d8c1cb81fd141a 0x350c3ad87610ed2 0x239c0a88d9e83fb)))) (q (q (q (w 0x387425941518612 0x6746cf44bd982a 0x196609581708b13 0x7f2349cc150965) (w 0x5240f1849102a2 0x1bc253842f02aa 0x1d8452e87688293 0x38020a8c4910eb6)) (q (w 0x26e20f1c8ab11ea 0x7f62bb81990102 0x20c44138e4d1065 0x12fc23981fd164a) (w 0x39c446c8a4e83fb 0x564426886f1062 0x7f43bf82f502a6 0x108c4608d430922))) (q (q (w 0x1bc4db841702a2 0xefc21784a710b2 0x12fc4b684a3078e 0x350c0f181550292) (w 0x26dc20b81511182 0x1bc0a484bf02aa 0x18420acc42f10b2 0x11cc0f1c8311bde)) (q (w 0x230425f8d430efe 0x23d40f141fd8612 0x10bc0a8815903fa 0x23046a18859094e) (w 0x5544db841700de 0x299a0a8c149097e 0x186439e85b11806 0x1da43b1875f145e)))))))) (q (q (q (q (q (q (q (w 0x56625f875b0ec2 0x5620f1c1e90025 0x12fc037842f174e 0x1be0a881550292) (w 0x20d434f8e4709d9 0x185c146806f02aa 0x52621787690ece 0x1d520a8c15517f6)) (q (w 0x1d9c30b849112ce 0x1d6c0a887630ed2 0x397c5304159885e 0x1d8c0ac83ed173e) (w 0x1d6c253849102a2 0x212c36b4151885e 0x254690861082b3 0x15340a488351c8e))) (q (q (w 0x1d9c30b81511136 0x5543ad8769051a 0x30120a4c06f085e 0x546195822505ea) (w 0x7f61e283b91101 0x128c21b84411665 0x1bc0aa81fd08e7 0x10f450a44ed8292)) (q (w 0x2eac2394577886e 0x1bc41a8e570292 0x31c4629447382aa 0x249451d87a68d63) (w 0x20d424886b10bba 0x13b4239815500de 0x20c463886108d63 0x1dac37646bf8fae)))) (q (q (q (w 0x1f5610385dd124a 0x1bb235fc9cb0d7d 0x24943d3876b1bee 0x11cc24886bf0bba) (w 0x524358806f106a 0x11ce2768155094e 0x3a4449f84430909 0xf141dc852103de)) (q (w 0x395c2bb84a311ea 0x1ac60aa806f106a 0x1afe21b8441103d 0x91c0958bf909a9) (w 0x258c68880231512 0x2f45d5845516e6 0x129c35888ab1be6 0x128c1e383bf1cae))) (q (q (w 0x20d435f8a45103e 0x8e132815500de 0xc2402182bf029d 0x291440f84230046) (w 0x20d4638847304ca 0x129c0aa814909da 0x344c41f402380de 0x1d320a4cdf10f42)) (q (w 0x3a02123c7b7194e 0x272c52189ff0b02 0x1d7c5ff873c878f 0x37bc239c7690d3e) (w 0x13b621b89b489ab 0x1afe0fe86b18946 0x1b7c5a9832711e5 0x225c3a28d1318c2))))) (q (q (q (q (w 0x25ac6f787a70ede 0x89403c820c864f 0xee429081d914d2 0xc9c27684a3078a) (w 0xc9e6f88def0922 0x295a419c4471369 0x1d4c37682250316 0x128c2ee8a690efa)) (q (w 0x2f441984ed064e 0x25ac6f786bf0006 0x55441a8dfb09aa 0xc9e217806f0046) (w 0x128c586844112ad 0x35f412344419cae 0x2f40ec8ad70292 0xee40fe8c4d0006))) (q (q (w 0xc9c3eb8441078a 0x8c217849109aa 0x37bc0aa806f106a 0x10bc23941499bf6) (w 0x37bc0aa806f106a 0x1ac443b8d9e848f 0x2882193c3091066 0x7f43ea83c708ce)) (q (w 0x32241938e1d0882 0x12446fd8149048e 0x20d472b8023094e 0x27aa037c15500de) (w 0x8c6fd8b35088e 0x34c2011c06f02aa 0x544197406f8312 0x2a240298cee8293)))) (q (q (q (w 0x55672f887e82a3 0x319a011cbf10045 0x7f60118a150aee 0x1f32123c9290f49) (w 0x1d42193c5ab0b5e 0xf1e193874f0b4e 0x10be3d285450f85 0x11063d385450f89)) (q (w 0x11ce24683cf0965 0x3084253c1010025 0x304c15144d58552 0x88a276c61304ae) (w 0x98c14f80130042 0x1ac60108cfa8aef 0x123235fc61b0f9d 0xb3450747d58722))) (q (q (w 0x20d61a98cd89067 0x2a02426cb370b21 0x9c44f1486f872e 0x21de1638e9f14b6) (w 0x73c642808d0441 0x8746c9821e9103 0x5bc4c68d36918f 0x23d6035817291e7)) (q (w 0x26ea30cc6190f9d 0x1c1437480ef0c1a 0x24a60bb819d033e 0x100403f8b0d1345) (w 0x24fe49988630956 0x4ec3748c890ec9 0x5cc0ba8d4f0302 0x1f1c118820f051e)))))) (q (q (q (q (q (w 0x1cdc0e584e509e6 0x19c1b7860b0c1a 0x34ac49f86c91266 0x72e3c883270502) (w 0x624118cc370f8d 0x2e3c4d184771212 0x1e4449f86c90396 0xdbc25583270f9e)) (q (w 0x72e1408d2b10c6 0x72c147c0210bc5 0x12ac1408d2b1266 0xedc5f586148397) (w 0x8401383e309ce 0x34ac1b784ab0a3e 0x2fd22f1c0070502 0x259e033893f832a))) (q (q (w 0x11dc23f8a550dd2 0x25b61408d2b064e 0x18342ff8d831585 0x131c5e5805100ae) (w 0x268c1d183271692 0x12ac4b685e30f22 0x261e1408d2b06de 0x5dc0be815d0e09)) (q (w 0x268c0258055130e 0x32b426185e30f22 0x12ac570843b064e 0x34ac4b689c706de) (w 0x392c2f9496d8502 0x2f4461282170c2a 0x29541ce84c71796 0x1a344d18477161a)))) (q (q (q (w 0x261e1b784ab0f22 0x26e6586883306c5 0x1de46568987073e 0xc9c3c885e312da) (w 0x72c2f1c2811a56 0x109408289a88397 0x2cea4b6c47708fe 0x1de44b6846301d2)) (q (w 0x1fc39b86c90396 0x12ac003800d171e 0x34ac2f1893306de 0x268a0e5c3270502) (w 0x1b224b6c4ab163e 0x1ba420087c71046 0x11dc23f8b0d12ba 0x12ac193879108ce))) (q (q (w 0x34ac2f1886306de 0x6d445b49878502 0x261c0e5896c9377 0x34ac3c885e31266) (w 0x2cfc2e841cb8502 0xc9c23f82d10bc7 0x1c140368cc0930f 0x261c0cf819b0d92)) (q (w 0x261e0e587a30c1a 0xc9a4e5c27d0ba1 0x16c0ae49ff859e 0x34ac1048e1e940b) (w 0x11fc4ff81cb0f46 0x27fe24b8281064e 0x1f3a507c365157d 0x261c3bc818b13fe))))) (q (q (q (q (w 0x27fe4e086c8930f 0x72c3d1860d17e5 0x261c374818301de 0x2c3450e83629443) (w 0x90462b85690782 0xc9c3c884f3140e 0x34ac3068a21017a 0x11bc33b4a078502)) (q (w 0x17fc25a4a1d88d6 0x28ee53f87ce9443 0x60c30685ff065d 0x29fc24e84b29487) (w 0x17fc4fa87cf0bfe 0x1c740c1823707da 0x1ba415787c71486 0x1e3c0e587a3130e))) (q (q (w 0x261c374846f0f5e 0x281c3e383ed096a 0x60c0e587a30bfe 0x60c4ff89870dd2) (w 0x3bc0e587a30c1a 0x5ca11bc9870dd2 0x281e03689ff8302 0x3bc0e587a30c1a)) (q (w 0x26e2521c9870dd2 0x90c295840b0812 0x1e442798a430d92 0x102e1408d2b064e) (w 0x1de419382cd0bc5 0x1b2411b87791252 0x119c0c28ad4864f 0x72c3d185ff064e)))) (q (q (q (w 0x102c3e389870dd2 0x183450382370ef2 0x1ba407781cb0f46 0x32b45db41cb930e) (w 0xc9e095816e846f 0xaac1128c490179 0x102e1968bf70656 0x178e1618c7f0ba1)) (q (w 0x1d94494ca6f0f9d 0x26e621c8424930f 0xaa2521ccf9176d 0x293e0e28a4584ae) (w 0x1e8a52bc07f07c5 0x223e0338079111e 0x2ca252ecb0d1c49 0x72c3a7845f0872))) (q (q (w 0x1a3441981a294c3 0x3fc0818101006e 0x1e44586836314c2 0x15a427c81cb0e9e) (w 0x21041388d768347 0x20ce16185e30ba2 0x11fc01b88411a05 0xf2405482c31066)) (q (w 0x159c0e5874f0346 0x33fa054c56909f2 0x20ce00981a384b2 0x1de2420c1011171) (w 0x1d3c2ff8095045e 0x125c3e748b98396 0x2a060c4817294c3 0x2dc07a4a9780d6))))))) (q (q (w 0x5cc10781710032 0x10e427d85d29587 0x1e43d1836906c6 0xd5426883ab1586) (w 0x1a1c345863f0b66 0xc23a845f08c6 0x1e4408382c901fe 0x182c306878f0f5e)) (q (w 0x1de40c5820108ce 0x72c3a785ff012a 0x2c822d9c5b50a9e 0x2f5a31fc4ab0206) (w 0x18fc0338201037e 0x72c3a780790f46 0xd0f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(17,16309264590),(23,43866308891222801248818069028651270150),(27,128103306305670),(33,1117014766332076160),(50,8892272009660047949965),(55,66526628151313),(61,1582191371073917348503010435743750),(74,106115154051119),(76,71334740848004539675189385),(84,41377130308683792241553742328325136498),(89,864793943195303969),(94,11677450286),(97,8117414157133615882380),(106,3813548606111209387693410556813338),(109,64383048328715367900954771),(114,74961887318280648151580800),(125,1040432681274515591),(133,1035913683047768114),(152,70729761370807568561832000),(153,15089733922307694616582),(155,14315123796898765725730),(161,12483526811),(162,1126033505894498363),(164,41542310118784200922116060791016194080),(166,1116992773615968284),(167,552179897360348958132444479634),(168,9224466514930870706315),(170,74960263689511699854344224),(171,62871116281940435107168392),(172,837753097467387918),(179,1121529913650503881),(180,1040455772629557383),(188,105563586494497),(199,1126034063570387091),(200,616566985867561287265359986720),(209,12349530259),(214,562985691509022752),(217,1819509227992186914),(220,255045873673460613462607675402),(223,127007485771918),(224,10847144912192706764806),(229,133048893849655),(241,7158178969948368552070),(242,262473513171289620815049670666),(243,10994736881380184383498),(254,69521425977624183317266626),(255,1094504467595583690),(257,62870046285209169762017416),(258,864758206584176702),(259,14966284366),(260,1121528813870317752),(280,8929305064313119309841),(283,9187568551774012506319),(285,277328793753403656305107025936),(291,1117025762320228430),(297,136905507012792),(298,1378164161762451474),(322,102262903144462),(324,552183524100896284628149649486),(325,309520977762821076142776508458),(326,1523835),(327,133055806300295),(328,752164363649351735),(338,40380168722265586201373020524677218454),(347,74961887318280646809354361),(349,1080970025723347072),(350,6751864151085607673888),(362,4501523500931586908202),(363,53199193063047703353057306),(364,7600923351755667136544),(365,549471593488007194),(380,1053955572971954204),(392,616566985867709920896671506464),(393,544971292731113504),(396,70728875764892618084179994),(402,4612235493320014774298),(403,85216312164374),(408,8523265060698026549423),(412,869295894964707481),(417,132506655146185),(418,1468229558448218118),(421,14966292558),(426,14794739153262386675778),(435,7301964598591474088643648282755110),(437,1121523315976560841),(438,73148498588871348504903814),(443,1035941177416278150),(445,128658297176175),(449,999920627405652118),(453,1085464276884332678),(454,1121530463741853880),(455,292768064666468384),(457,16711606425),(458,36876296268389994860224554),(460,247613398214211335395356065798),(461,262466865186225991416331452422),(466,113263389532298),(467,128656552321162),(468,128656686538890),(474,35738154827808),(478,13624279181),(483,136355683680375),(494,122059751022787),(513,1094477525197996179),(517,4685716994491857718273126477299744),(520,131955422773392),(521,1040428282691068039),(526,1522279351851835410),(530,133055135768722),(535,1117021364273741935),(536,1427417854162500322854617336213607913999630402),(543,9187564043773922443440),(544,128656685891695),(545,16308953241),(546,73752592536779443454320793),(558,8191300236812263563411),(569,38690127733172260196057114),(576,1121515617918664857),(577,1121502421899804825),(590,15053106169082238533698),(595,873798943158386822),(596,576522880616235025),(605,9150422813659686715424),(606,1080977169931010080),(607,15705358563),(609,121510196502728),(610,16242229475),(611,16242262243),(612,124804368777350),(613,70729798237272470224715911),(617,4243246591743059877958),(618,7158160957199395111050),(619,58035191651540438180429887),(620,619028659481759492426704306310),(629,999913480378474635),(630,1004405533523132566),(631,563014832191529022),(632,1837534626517499988),(638,75566829771381231005057083),(642,126456051982451),(644,837755300987019325),(654,9224435015574619635886),(655,133054799724679),(661,1085495067505336465),(662,1040432681274704047),(663,4501487472134567878682),(664,122060086124691),(668,1126031864010391722),(680,37783396492999086425473112),(682,2596450522304480486197048061132832),(683,1035931830493569198),(685,614061785242768749088372809770),(687,4612235524110098636859),(689,95662813700128),(696,1053968769527701568),(697,83018429882400),(699,480377259277109102104450097290),(700,8485961676806473244704),(702,106115154313373),(704,1080990366620901488),(705,8892384612848361922736),(707,571996609764109536384212213782),(708,1121502422705086609),(716,115462613680263),(717,1085463728873414795),(729,338961449703630536861287168579111051722799),(731,8855473078960781180990),(732,37783396511001936975593504),(734,316950433490470847657825239072),(736,4503207500242928278891040940507174),(737,869295345074438206),(738,614088986368912060159487696958),(740,1117025762320244814),(749,6862837382493355065376),(753,136903694672038),(763,7600896290027339202592),(780,133049564938353),(789,14351864145614343323654),(790,563012083009683516),(791,14499438098204019736582),(792,10469998625),(793,1747451633954258978),(794,14942159955973048975366),(795,15089733908562725388294),(796,1842027226129039394),(797,3318025),(798,122059884716167),(799,118761148833927),(800,14462490561363849658374),(801,3318039),(802,1769969632091111458),(803,62128581632032),(804,4612235521361185693788),(805,297135835857880420980431011864),(806,66526628143177),(807,8228094636420488282251),(808,3186983),(809,3350823),(810,3186987),(811,4722929499351238410332),(812,85216312164366),(813,118761216139399),(814,35968458011863079627120672),(817,36272091640008663909163026),(818,783706608773414958),(819,12214837311),(820,3350845),(821,80273610948643),(822,2028448957264014187361744988487686),(823,3187015),(824,14647165200672710262850),(825,4206317070399232958482),(826,544971293066715168),(827,15052993570294320398402),(828,80273610948709),(829,4722915988552020713534),(831,34458075586179676921987090),(833,1035908187906162790),(835,73147981755730280294244367),(836,1085484072456175761),(838,1089951383434608754),(839,1080944184179867760),(840,284756435575684562473986506758),(841,8855364976077250986016),(843,136905506881689),(844,123615579938415747535069194),(845,277331515939597768003812868140),(846,702641815480746012),(847,1035941176476033082),(848,1427417854162581457445396562946634865632149570),(849,927827290380312637),(850,1116972981198831736),(851,1053922586415644778),(852,657604719695413264),(853,562985691509096496),(856,824254950485975175),(857,16174817343),(861,15571148995),(863,16241401970),(864,15435874397),(901,999917877821104281),(905,544971292731129894),(913,119309226336310),(914,1044962121035997319),(916,4612231019407604146208),(919,999912929817378960),(920,79172421263441),(921,4787230567801684267853193982386351),(922,797195961876471822),(924,8191291231262612177035),(925,4612231017211802542168),(939,116010826260627),(949,62128581632025),(959,619043469044415206317259726982),(961,4362559502),(962,7600896270784140673046),(964,8966135548799631114387),(1001,1080969473349263407),(1002,111608618254362),(1003,131956832059503),(1004,121510599205058),(1005,999912930287362190),(1006,8670969628123867521163),(1007,4722659247634904252433),(1008,1117019161626460249),(1009,34088820146198),(1010,1116994970222862358),(1011,1117024659184681049),(1012,101167352135833),(1013,8670969627573977489550),(1014,8191286726563405881489),(1015,1126033512673271955),(1016,1094503917638443206),(1017,119310703411353),(1018,105565331505215),(1019,5906235457),(1020,126456320278555),(1021,68727664689226),(1022,35736275566606),(1023,4722915986902954598462),(1024,43434870259729),(1025,1126033512673460371),(1026,55312857545690234961002522),(1027,4722911482203211235383),(1028,9187564044322335940742),(1029,119311240405195),(1030,8191331766408306016398),(1031,954878033860771985),(1032,7822351843989569159307),(1033,1058448728514674830),(1034,33249260347934903160397866),(1035,131957099815024),(1036,828762948495417479),(1037,508942495779250208),(1038,8855301932278463569979),(1039,1099011913835569335),(1040,576509136183959569),(1041,62128312754193),(1042,13825482830),(1043,12886392895),(1044,999911280751091847),(1045,131957100691567),(1046,34088820146190),(1047,8389328928),(1048,136354878374007),(1049,873799495061684358),(1050,137455330025667),(1051,1022419930287661190),(1052,819734305005428752),(1053,133055471313042),(1054,14899937475),(1055,34156212980577554080808998),(1056,999917878827737235),(1057,1062978719843958827),(1058,21270122686145945190403326650142285856),(1059,38690090632502034693357585),(1060,279253415614423054),(1061,3691192334),(1062,73753441132045027646038194),(1063,68723839295544),(1064,559606930624056423382736355374),(1065,136904768422041),(1066,67078129041473),(1067,4722659249834732945440),(1068,1917051),(1069,80273610948732),(1070,864771402066083904),(1071,837749804301860922),(1072,873801142584434822),(1073,127007553347786),(1074,1040432131049119914),(1075,1117005969500332110),(1076,819735405792378934),(1077,1040432131183337622),(1078,136905573728409),(1079,563008782595481629),(1080,563016481593065532),(1081,14315123807345938333762),(1082,1080977173152391232),(1083,9187564034977762304174),(1084,1004406083547447435),(1085,1058448728581857446),(1086,14899765398),(1087,62128313196576),(1088,69520835506151446830776454),(1089,1117025761380720704),(1090,1116998272918937664),(1091,1085473625686343855),(1092,1094504467595583658),(1093,9224466540772346970290),(1094,1121524408642306150),(1095,73148535482360593018904591),(1096,869292043183980590),(1097,8855491058171831173134),(1098,67103057766500568564629638),(1099,1035941176207663182),(1100,15704998011),(1101,12483674158),(1102,12483674175),(1103,1044962120432017583),(1104,1040432130981970062),(1105,85766269542459),(1106,113262180917326),(1107,1053928081825734717),(1108,927847088032440384),(1109,12886327359),(1110,15503745190),(1111,999881590447358086),(1112,927821796849270862),(1113,842269899086741643),(1114,932347939015483531),(1115,495422350444249102),(1116,8928760122710826557487),(1117,62128312811537),(1118,1117025214578606256),(1119,131957099716711),(1120,16644964481),(1121,1126003273486491818),(1122,1126006022265561258),(1123,1035927981665935530),(1124,132505715417264),(1125,72543740508641409404895374),(1126,131957100232815),(1127,72544220182542367950495883),(1128,131955691233424),(1129,309521886523486868737450893394),(1130,8523395675534191108231),(1131,4611978786491785805853),(1132,68727396483134),(1133,517946946456313882),(1134,62266542461941661187833888),(1135,4722929499901061374059),(1136,137451504345242),(1137,126457662636143),(1138,35667554709024130031992854),(1139,1126033510123397274),(1140,33249407921889691792883726),(1141,4908719496545885456885798201131032),(1142,247607956756593337525648572422),(1143,264949393987743655112111964166),(1144,8596759265629327753272),(1145,837755296758890518),(1146,279249017567887377),(1147,8523269566496677167279),(1148,8191291231259122057351),(1149,309521886523486868735772811319),(1150,136905506881729),(1151,6530723898583773839392),(1152,571996609764109536384279568406),(1153,6530723898583773806624),(1154,9150449851754151936057),(1155,9150639005139001606187),(1156,1085484072456282306),(1157,33249260347934903093248014),(1158,1126029114626760843),(1159,9224430507023834407051),(1160,4169428061659701846030),(1161,1080990366889271354),(1162,96218408665131),(1163,96216797241383),(1164,1058448728581857422),(1165,1116999922856960055),(1166,36876591447815424003498039),(1167,531455546046693401),(1168,545000429789265945),(1169,7785075503138874343474),(1170,16107135088),(1171,116006664765466),(1172,8928737577771030937632),(1173,1080959577744744497),(1174,107215268880409),(1175,16242262139),(1176,999917878425231510),(1177,127007486197902),(1178,7084252354570109820987),(1179,1116994970424639603),(1180,8670969627573507727499),(1181,1053969871388590215),(1182,132505044336841),(1183,35737819095054),(1184,138003206168711),(1185,78619242397722),(1186,531455546046693398),(1187,1049465170840576134),(1188,102816686727315),(1189,100067236438159),(1190,7084387452663326171179),(1191,9150675063626660593871),(1192,16712007896),(1193,481918149437243418),(1194,4243233079294842822703),(1195,9187577558973267247304),(1196,1058442130840731787),(1197,75564800543960335880954031),(1198,72845971941027068830597314),(1199,684627416971264024),(1200,12953452704),(1201,1094477526070509718),(1202,1094477526070542490),(1203,78619443912729),(1204,102816686727334),(1205,1572993),(1206,8523368653385798639754),(1207,122059885191318),(1208,279253415614431257),(1209,1094498968359362743),(1210,101167351906451),(1211,562985691509047322),(1212,1121502422638190752),(1213,563017031550353470),(1214,127007620407462),(1215,4464404833902378024992),(1216,15906717917),(1217,9003002016999626956948),(1218,62127709175822),(1219,8929061863882639147040),(1220,1121528813870252208),(1221,32437740716054),(1222,3959685142),(1223,74958714018891020299010095),(1224,6174621755),(1225,7181295645),(1226,1085496168627806416),(1227,58830449401898),(1228,126457193283751),(1229,137455396675754),(1230,355818457570426897),(1231,1040434330609311919),(1232,563016481592803357),(1233,69823657410004893865951366),(1234,16309272763),(1235,7600900817820719300686),(1236,127007687565462),(1237,8389214234),(1238,1117025764601946224),(1239,999913480378343563),(1240,4722915986900672561199),(1241,127007485812883),(1242,136905506832571),(1243,137455262777554),(1244,134706416476306),(1245,752161614132011022),(1246,495439394686246926),(1247,127008761045127),(1248,355818457570394129),(1249,9224241334399142174874),(1250,1126036812416835810),(1251,127008090243279),(1252,9187577545775973195927),(1253,136903694680213),(1254,1121528813870399686),(1255,70374650019869),(1256,15772401851),(1257,517946396499173401),(1258,16309379294),(1259,66525755678752),(1260,4685689757393953524971057977983008),(1261,70377133506592),(1262,616567892008640794358029500486),(1263,1094478076094857386),(1264,1121528813870244045),(1265,1035929081647349934),(1266,1121530463808970968),(1267,1117024664419237999),(1268,2048207),(1269,1126036812349456567),(1270,1121502422705299632),(1271,869297544769020057),(1272,69521425919072438815408278),(1273,55616491349509745386070151),(1274,576496490458308633),(1275,78619242397718),(1276,62265435576232444986613802),(1277,68726926540880),(1278,576529479699906622),(1279,279236922268852238),(1280,9150666051479267909830),(1281,106114684551321),(1282,66496823744058005491163275),(1283,355818457100632081),(1284,563017027993165874),(1285,999913480378728583),(1286,131954348769326),(1287,109408588267599),(1288,8191286724913869807751),(1289,38690238463185095320150075),(1290,69521425955102886645530818),(1291,133606435250386),(1292,6174687291),(1293,8892384612848294699153),(1294,15052993573043099418649),(1295,1094493470600011923),(1296,65426848088096),(1297,74961592125354319019557047),(1298,594281948618051563158051192910),(1299,355818457570451473),(1300,85220339187794),(1301,4722915986902551945278),(1302,8892389111500119351435),(1303,1126036812349587639),(1304,9224493567318718955736),(1305,4353949547791953354777),(1306,9150666051479267770566),(1307,131954281152600),(1308,58827831918639),(1309,1012708096353835794439290028066),(1310,109408990912586),(1311,133603012305043),(1312,1121528814205984976),(1313,9187559539076260044984),(1314,102816619479190),(1315,119305602301984),(1316,495439944778072081),(1317,70377133441056),(1318,1818747),(1319,1040434330542137494),(1320,66526359715872),(1321,4464404833902377828377),(1322,1040450825162973326),(1323,8191291231262276198539),(1324,101167352135815),(1325,1121530462130938039),(1326,1121508470824648888),(1327,50583440990240),(1328,16241279069),(1329,1058442681200550027),(1330,9150670554527931367600),(1331,576525630670757950),(1332,132505983885488),(1333,8855491059272215289915),(1334,128654538793115),(1335,562985691509030944),(1336,549497983914860570),(1337,563012083009732687),(1338,8670969628123868012742),(1339,123615579938415747535069190),(1340,72846340916443688849703106),(1341,8634076139976448901318),(1342,1085496168627699916),(1343,123617277192009961460531234),(1344,34086336995342),(1345,9187573055923462799573),(1346,68726658031645),(1347,62127709175825),(1348,9224466514930870706330),(1349,128654538793103),(1350,74962367014719950362837190),(1351,596758433233301061579059953696),(1352,106115422748825),(1353,619043468453849145890480554010),(1354,4722915988552020377655),(1355,34088014757905),(1356,1004403330808021039),(1357,576523981403512894),(1358,116009685147786),(1359,927845439637143580),(1360,8855486620552499159242),(1361,69520134529876093897367686),(1362,596749969572003696644192960572),(1363,50583038287901),(1364,4612194984015327404091),(1365,563016481592844317),(1366,4722915986902954401854),(1367,7158129430352400441490),(1368,9150512902143969075257),(1369,1085473625350602798),(1370,1117021362663121002),(1371,6825871803763126566944),(1372,136904768413846),(1373,837749804301860987),(1374,4722897970854976012347),(1375,58829241442374),(1376,1117024664487215270),(1378,1117019164310954048),(1379,136903694680181),(1380,8389279773),(1381,8634112134683976319087),(1382,100617059221639),(1383,8486367065100608528417),(1384,619043469044415206317796597894),(1385,8191327228718113062986),(1388,1121502422705299616),(1389,8191327228718113062938),(1392,1089993170111594694),(1393,1085473625686147217),(1394,127558852821199),(1395,136904768463032),(1396,1040453574210011271),(1397,137451504222362),(1398,9224218816400803995787),(1399,62127708831773),(1400,37783396492999086156800060),(1401,8855495625551522644155),(1402,1089998118316605641),(1403,7785075503138941591602),(1404,83017288908814),(1405,1094477526137757862),(1406,1080992567254704207),(1407,6825871803763126665248),(1408,846779545961029779),(1409,1044962122311057582),(1410,12282282134),(1411,136905573728345),(1412,119311173279886),(1413,136905574121529),(1414,136903761952962),(1415,14563278913),(1416,136355549880537),(1417,3691225113),(1418,136905372786904),(1419,136905372664009),(1420,549472143847800861),(1421,1121523865061171353),(1422,70428452388232080121061526),(1425,102816619479187),(1427,100063880601703),(1429,7969714102104837218440),(1430,1004405533523026074),(1431,9261382549664131637373),(1432,3959685134),(1434,136905506881719),(1436,1103497920874348738),(1437,35737282199569),(1438,1121529914053157080),(1440,4612231017208446681117),(1441,121510599155912),(1442,932325396946477102),(1443,1094496769738727571),(1445,545000433883217976),(1446,576522880884670481),(1447,34088820064270),(1448,75264524655613069059784898),(1450,12214575158),(1451,1053955574717079606),(1452,85771571175457),(1453,1117006520397512823),(1454,14160724027),(1455,1116992773347090489),(1456,70374113148957),(1457,9224430485583491883162),(1458,68727597170713),(1459,1094503917571096746),(1460,579423041480217957366827696266),(1461,113809520967815),(1462,864793393237540897),(1463,433330398336668531378723717152),(1464,355818458577109018),(1466,15704342621),(1467,14905419607257471377442),(1468,576523981604839483),(1469,8670969627573977735313),(1470,4722659250934311682077),(1471,105565598990369),(1472,100067437764751),(1473,43434870530065),(1474,67075712704541),(1475,927841586246377526),(1476,1126033512673779925),(1477,1085463728873414798),(1478,9224430486133851676826),(1479,8191286724913870004363),(1480,8486322025257252274310),(1481,896312544523829383),(1482,8633913992245169733770),(1483,1085463728604979342),(1484,8892389111500186714283),(1485,70730351734181270345859210),(1486,8670987641421523443850),(1487,12953297049),(1488,4612231018861271253048),(1489,990894733097410707),(1490,79173159346191),(1491,136905506963643),(1492,1126003273486385299),(1494,544755278406032920444406988938),(1495,58830046748698),(1496,34087008182286),(1497,114363102011527),(1498,1126029112546640046),(1499,1121528264047395016),(1500,8191327255111224582282),(1502,873796744135131270),(1503,8486502188486216564870),(1504,2028404386888058061867123749240838),(1505,1121530461325639864),(1506,1126002722925133963),(1507,1040432681274695830),(1508,6161743979463571816470),(1509,8523413684433464967302),(1510,117111881121927),(1511,75566534713553545852207242),(1512,127008761307302),(1513,73148646198845037141819454),(1514,8523413689381267292294),(1516,1130512370671730834),(1517,35667554925223303713710118),(1518,127558852665510),(1519,102265051127866),(1520,1099011915513651410),(1521,127008760782983),(1522,1121529914053157048),(1523,1117019165250478158),(1524,1121528813870399654),(1525,1130528314731618442),(1526,9597100091),(1527,8929021365024385925136),(1529,355818458577109014),(1532,12886081569),(1534,8389558332),(1536,9150449835259665580064),(1537,12483739711),(1538,75565021909394468820607146),(1539,1053968768856678506),(1540,9150666051479267631279),(1541,12416393279),(1542,132506856521904),(1543,576511335140163601),(1544,68726658031642),(1545,137451504345258),(1546,131955220938833),(1547,1278045),(1548,1116978479696125980),(1549,58034896359533268515733537),(1550,73450730043775005798588550),(1551,48382739742749),(1552,100617260753031),(1553,68727664689178),(1555,9224425985283003441326),(1556,85770497622048),(1557,7181295633),(1558,1090003059340124272),(1559,106115422945440),(1560,131957167513787),(1561,68727396483131),(1562,1035937327984525462),(1563,68727060299793),(1564,121505699700874),(1565,9224430507025579335855),(1566,4501501009324950544426),(1567,123615100178949695544115210),(1568,1099011912359174291),(1569,1040445325188653191),(1570,9261310487122358526118),(1571,96768768532615),(1572,8523269561548874842287),(1573,828762948562706567),(1575,6789226075725338370219),(1576,134705141211275),(1578,65289410570967669760229521),(1579,1121528814205984944),(1580,549504033107746878),(1581,292768064666533913),(1582,35737819283481),(1583,869298093920813089),(1585,1121528264047132851),(1586,62569069330520607659778214),(1587,599232500440079157037668876488),(1588,131957033476281),(1589,9224466535821323157654),(1590,72846525446946367144100034),(1591,111612913737874),(1592,2031745),(1593,1121502422369714342),(1594,136355549880529),(1595,1121523865061171383),(1596,8597218681173656813710),(1597,5503410205),(1598,128651182596171),(1599,134702523932838),(1600,999917874935152787),(1601,70428415494743934446977218),(1602,96768768655499),(1603,9224241334399477866663),(1605,1126034612789141679),(1606,1080977172481056822),(1607,1035941176878686272),(1608,279255614637711374),(1609,1121531011081502914),(1610,9224430497679931949226),(1611,4160987158),(1612,68723436568605),(1613,7969822190145430036616),(1614,927841582420713487),(1615,105565599522880),(1616,43433863675926),(1617,7121289990348647784615),(1618,563016481593212990),(1620,869298093920854161),(1621,4612235521359776063548),(1622,136905439699145),(1623,544971293200973849),(1624,4612235521359776063517),(1625,128106460790951),(1626,113259362353233),(1627,75566091820550744108662930),(1628,1053944579198673062),(1629,106115490046128),(1630,1117025214444388528),(1631,9261323982526869790862),(1632,4160987150),(1633,837753103238774817),(1634,136905573990553),(1635,101167351849095),(1636,75264635363083714307678375),(1637,12953190433),(1638,75264635363083714307678358),(1639,7158129430351393734795),(1640,4058765613815044628494),(1641,132504104591520),(1642,1121530463808970936),(1643,101167352037523),(1645,1085496168627699853),(1646,8929246549407895470222),(1647,9150512885655724359712),(1648,819740354534367366),(1649,1085473625619234991),(1650,8892272009660383592600),(1651,8670843516337842946223),(1652,1126002723462135962),(1653,842273747042017419),(1654,8670811983992216232071),(1655,1094478076094898346),(1656,869298093987963025),(1657,10133921824),(1658,102816686727318),(1659,842274297670328455),(1662,6936818046012461760659),(1663,101167352135827),(1664,1040432681274720431),(1666,1121528813870375063),(1667,136905574121665),(1668,819743103312715800),(1669,8855473063568490938479),(1670,37783433413509929845137437),(1671,43434668982289),(1672,103916131205270),(1674,549472143847800858),(1675,128658296397871),(1676,481917598943272974),(1677,9187564043226314096814),(1678,486447588594638895),(1679,72541305124045229455704124),(1681,58830046748731),(1682,8486322025807343607942),(1683,12886179873),(1684,85770228949019),(1686,113262583201825),(1687,8633913996085943459883),(1688,66526628151328),(1689,8928908745346887942176),(1690,126456722931745),(1692,128655746220065),(1693,4058747597217511890961),(1694,4058549434985549742097),(1695,3959808017),(1697,131957100494959),(1698,549472143847866394),(1699,106662896787594),(1700,136901614035083),(1701,43433930907686),(1702,43434669105174),(1704,576527830432464955),(1705,9187564022333110149297),(1706,8633940975902601445424),(1707,128656685785135),(1708,869298093920878737),(1709,16779206851),(1710,7158178974346951868550),(1711,6936696433977169379421),(1712,279249017567920145),(1713,9597050912),(1714,562985691509030929),(1715,1126003273486254227),(1717,13623853115),(1718,999913480378695695),(1719,70729761370772379223457818),(1720,842269899086766219),(1721,932341891634380939),(1722,102265050841121),(1723,136901480038553),(1724,797205857883873336),(1725,562985691509096480),(1727,9224457533571481575594),(1728,7822338328239730204809),(1730,96216797290539),(1731,4612230989720387510304),(1732,14351864157160289263626),(1733,15704481907),(1734,132504104444049),(1735,16644006008),(1736,132504104624303),(1738,4169256928722756698144),(1739,864771402066083873),(1740,4612194960923368480800),(1741,8892326058356624605360),(1742,105563586011200),(1744,4058639514674678546470),(1745,14942159963120948363279),(1746,851243555451494426),(1747,6789226075717619679258),(1748,105565599522849),(1749,68727597850684),(1750,614076294640081489210523516990),(1751,549504033107746875),(1752,32439284269081),(1753,576525630872313915),(1754,12685074598),(1755,43434669105184),(1757,1053944575707963435),(1758,864793391291850816),(1759,1089999766509469807),(1760,16643981405),(1761,74962256181089684763443232),(1762,8228094636420488208523),(1763,62871558931738411075223692),(1764,8855491048276226433056),(1765,932341891634348167),(1766,14563647520),(1768,66497856824778177679360139),(1769,1080993118353318063),(1771,136902150979741),(1772,116561655906381),(1773,13624123418),(1775,85770497556512),(1776,1982587),(1777,62266764043539230660755478),(1778,932341341542989959),(1779,136903694680243),(1780,75264155558576713945186406),(1781,1116992773616238712),(1782,9187527987483609186358),(1783,1491007),(1784,126457662529583),(1790,136904768495769),(1791,131955220668463),(1793,9664438288),(1794,10201727009),(1795,10470162465),(1797,7600558493665061101600),(1798,995410430440046736),(1799,30409133081966396258690910418658131982),(1800,136355146326136),(1801,69521204567150204940607635),(1802,1089999768120082543),(1803,576527827680362522),(1804,8228198217561643622548),(1805,7600761199083632918560),(1806,1966209),(1808,12483518599),(1809,1094506666081501295),(1811,102266795638811),(1812,66498483964537087903039633),(1813,594273483148730020290487509024),(1814,6789122481387425939592),(1815,8855491099955487432747),(1816,136351656673399),(1817,1085473625417654417),(1818,128658296504431),(1819,927843781712404495),(1820,101167352037529),(1821,106115422691473),(1822,1053968764628787306),(1823,4058639514674745696294),(1824,837755296758890510),(1825,16241352763),(1826,16241868923),(1827,1117019163908300858),(1828,1116994974384054330),(1830,12886147105),(1831,1117024661198004336),(1832,1035927980054863896),(1833,102266796204086),(1834,10470228001),(1835,1810633),(1836,1117005967486820430),(1838,136351925075995),(1839,1116994972370542650),(1841,1085473625686122641),(1842,122608029384762),(1843,136349643407449),(1844,72846488427326089379152024),(1845,5030616993865470451630607920750618),(1847,8966158076143817539642),(1849,74961887160654662267519095),(1850,927843780974084118),(1851,101167351931027),(1852,9187577558973267255480),(1853,68727060684832),(1854,62266763822870545299800096),(1857,1116994972639232050),(1858,1053955575388168256),(1859,136904768422067),(1860,12483264539),(1861,69520318997289341054091326),(1862,136355684073591),(1863,6862837347854309392406),(1864,124806851911818),(1865,6862846396840844460054),(1866,75264524642109965819371671),(1867,74962330076136975482339390),(1868,9150675063618673688638),(1869,8633940968207362293819),(1870,1040445325389774995),(1871,9187564043225643098295),(1872,1080990362393010288),(1873,8670902071379805487238),(1875,1089997567486255182),(1878,1040453574210478230),(1879,106113140916257),(1881,1053968769125048378),(1882,1053968767111782428),(1884,596756619291345008391443374096),(1886,132504104468625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc561c4950965 0x4d43154ad587e6 0x3a40b78ad510e6 0x1c743c787af0d0e) (w 0x2543bc818b0c1a 0x1d3c03880750bfe 0x42419746878396 0x16cc374868702e6)) (q (w 0x1de40c584670c1a 0x72c3a785ff012a 0x16cc42287cc8b67 0x62c302860b0c1a) (w 0x1d3c2ff80950ef2 0x16ec19745b38396 0x1de40c5860d0f9a 0x72c3a785ff012a))) (q (q (w 0x10e46ec83548b77 0x174422f84f90d16 0x3fc001885308ea 0x16d423381070592) (w 0x174427c8b3886ab 0xeac55b84758baa 0x1de40c5860d0f22 0x72c3a785ff012a)) (q (w 0x1e41ec468788be 0xcb415a8a3a8d17 0x17fc38e87af065e 0x62c34386770c1a) (w 0x119c2ff80950ef2 0x1f1c2dd83550dd2 0x72c3a782010b66 0xd563c887af0f1e)))) (q (q (q (w 0x1a1e0e582c30e9d 0x101c1f0839f1925 0x1e4403380790f46 0x62c30681731477) (w 0x1d3c2ff80950ef2 0x175427c85d10396 0x13e459d86c889f3 0x40c080868d0d0e)) (q (w 0x2543bc835501d2 0x1f1c2dd84670bfe 0xd560e5874f0b66 0x1d9409581d919d1) (w 0x18343c18171041a 0x2543bc818b0c16 0x13e60e5874f0bfe 0x13e22d9c3e91585))) (q (q (w 0x184c25587a300f2 0x62c0b9435586aa 0x35dc5e38c6289f3 0x17fc04a80bd01fe) (w 0x72c3a782c70c1a 0x2b5663182a29587 0x25405e8ad7978e 0x1d3c163860d0bfe)) (q (w 0x1ba40c28af90396 0x1de42a7860d1586 0x2b760bb88ba9587 0x31245f7833115b2) (w 0x17fc04a80bd0f22 0x1d3c3bc82c70c1a 0x208c5f74adf8396 0x25405e827b13da))))) (q (q (q (q (w 0x72c3a785ff0ef2 0x119c23f86e90c1a 0x2b7c23d84fb0b9e 0x1de4163854f08ce) (w 0xf8a411c1cb0e9e 0x1b43d18adf8956 0xe145f782171586 0x71427d89ed1486)) (q (w 0x25405e85e304f6 0xb1c2a7860d0bfe 0x1d3c3bc8c7714b6 0x1d92411c8230396) (w 0x31244cf8bef1706 0x183404a80bd1d1a 0x10c25587a30f22 0x72c3a785ff0ef2))) (q (q (w 0x1d3c3bc82bf1046 0x23dc74648238396 0x208c3e3823f0f22 0x1d3c2ff8095017a) (w 0x23de3bc860d0396 0x113c0d084090151 0x296c15187e9161a 0x86413d830d1b22)) (q (w 0x27b46da87910682 0x2f441187c7047e 0xb1c30685ff012a 0x72c3a7877911ee) (w 0x6842cd80128153 0xc346c887e919fe 0x2a40e1823f0682 0x23dc16389ed1b6a)))) (q (q (q (w 0x2f441187c7047e 0x17fc3c88779012a 0x2a60e5874f0c1a 0x1c12204c60d15f1) (w 0x20040d3812d02b6 0x9bc3b285d108fe 0xa8c136825704e2 0x1b245fc87a30812)) (q (w 0x2abc2cd8087008a 0x2a4191860d0026 0x87c03381c30f22 0x1d3c0d181cb0e9e) (w 0x273c38248238396 0x119c5868a6902c6 0x9b4138826f0ba2 0x2a40c585ff0f22))) (q (q (w 0x1d9430687e291ef 0xa8c07480a90316 0x7a4024805311ee 0x70c3c881a30026) (w 0x208e41181cb0e9e 0x23de70984ab08bd 0x331c4cfc1010d19 0x208c1108c85054e)) (q (w 0x27da411c1cb0e9e 0x14a41ca49cf8c1a 0x5bc03b81330cee 0x1814305860d02e6) (w 0x1752099c46b08de 0x4cc3d184ab1542 0x1c743c787af08ce 0x4ce02b81d90f8e)))))) (q (q (q (q (q (w 0x2a841cac4510ba9 0x87c02b84ab07ca 0x40c080868d139e 0x3fc05483231c9a) (w 0x1d3c624882301d2 0x1fda294c7910396 0x14a43d18a4387da 0x7b43b287c10266)) (q (w 0x1a344e7821f03d2 0xc8c72681030202 0x312407f86e90152 0x3a43c881cb0e9e) (w 0x1d3a099c8230f8e 0x4cc41181cb15aa 0x72c3a787911892 0x14a602b89328267))) (q (q (w 0x21c0e5874f1142 0x9c422885d09047 0xa84111805707ca 0x29724e7c4ab010e) (w 0x2b0e3c8839f195a 0xf841f28c790729 0x84c25580871586 0x72c3a78823139e)) (q (w 0x40c4cf48238266 0x72c3a78823133f 0x72c4cf874e9047 0xbe05a802e939f) (w 0x1c1402d89cb02c5 0x5bc17a814b0256 0x191c3648491065a 0x290c23384f900da)))) (q (q (q (w 0x4cc112860d0bfe 0x273c3d180a90316 0x10220a5c0e91046 0x1f1c12086c900da) (w 0x4cc41187a30296 0x2a20a5c0a90316 0x89412b87651252 0x4cc15180a90316)) (q (w 0x4ce0e5874f0296 0x4ca0a5c0eb0c6d 0x4ce0e5874f0586 0x3a407f8e4d0ff9) (w 0x2a41918bc70813 0x4cc74688a100ce 0x1d3a27cc1cb0e9e 0x2a419181cb0812))) (q (q (w 0x102413582a88813 0x714450806709f2 0x72c3a781331d1a 0x13e60e28b048813) (w 0x72c3a781331d1a 0x1b412086c89047 0x24cc3fe8c090f46 0x321402b8e4d098e)) (q (w 0x267c07f804f03da 0x714204882301d2 0x72c3a781331d1a 0x3352099c0a90646) (w 0xd52204c2c318fe 0x22e421384b508de 0x208e20087c706c6 0x208a494c18b0151))))) (q (q (q (q (w 0x1e441f38407080a 0x3fc37489290bfe 0x1e43d181cb0e9e 0xd52411c1330e6e) (w 0x4cc39b846f08d6 0x18ec0178da286ab 0xc043e7402f80ea 0x5bc15a802f0366)) (q (w 0x1e3c3d7832f065a 0x2a430685ff0e3a 0x24a407481330e6e 0x3fc37483550122) (w 0x19b2017c1cb0e9e 0xba03ac433016a 0x22e41aa8a2107ee 0x1d3c07f86e91252))) (q (q (w 0xbe09987370396 0x114451d86870ba1 0xbc3e383e3195a 0x72c3a7899f1d1a) (w 0x1e43d184ab00ce 0x223c41181330e6e 0x1e43d184ab1046 0x18340b981330e6e)) (q (w 0x1b22017c92901d2 0x3a4494802f11ea 0xbe09987370c1a 0xfc00c81d51781) (w 0x5c4107820d016e 0x2d6197832d02e6 0x29840eac5ff0961 0x118c1b78c34841b)))) (q (q (q (w 0x4cc0e5874f0956 0xc061068467005e 0xbc1618de70545 0x119c0e5874f1d1a) (w 0x2c542dd4355841a 0x10ce23381330e6e 0xb0467a8db70ec9 0x1ba401783010f46)) (q (w 0x1cdc4c487cd08e2 0x83421982250266 0xbe0e5874f06aa 0xf9c0e5ca4b0f9d) (w 0xbe2ff802f041b 0x12d21aac4ab1d59 0x182c30685ff108a 0xe1427d44338c0a))) (q (q (w 0x11fc16484630baa 0x1e405a45bb8006 0x17fc38e878f0f5e 0x22e4054860b0c1a) (w 0x1f1c18087a30e6e 0x2a40c58133005e 0x2a62a08610805f 0x2a2099c02f0c21)) (q (w 0x2e7c3824301805e 0x18ee0c5877902fe 0x18ee31d81850dd1 0x5d204ec09d02c9) (w 0x1842343c32100f2 0x80a411c5411bc2 0x34667420380fe 0x57408d80ae908b))))))) (q (q (q (q (q (q (w 0x1e41ed488f80c2 0x4c161894887b7 0x209c3b688ab0386 0x1dea45cc31b0eaa) (w 0x4c13188b909ae 0x209c3b688ab0386 0x1dd226bc31b0eaa 0x17c43bc841711a6)) (q (w 0x23843bd8c4101a6 0xb0c13b827504e6 0x209c131860d0c12 0x1dcc3be831b0eaa) (w 0x70c0098949038a 0x1d54413876d1156 0x5e460f48b98636 0x252409e8c0b0dee))) (q (q (w 0x1db400984d71172 0x22ac0e1831b0eaa 0x4c08084d7904e 0xc6c3aa876d03d2) (w 0x22e645588270386 0x1de437b8b410ef9 0x207c17a830b0ef6 0xbb422784550ba2)) (q (w 0x22e42768c131336 0x209c18d875504ae 0x36d4327481f8c26 0x13b4111802110ba) (w 0x209c40f8b231156 0x1352327c31b0eaa 0x207c32781e904ae 0x22ac18d87550eda)))) (q (q (q (w 0x21c009464f904e 0xf9245ccde5103f 0xfc41ec48d39736 0x1bdc542877c87e3) (w 0x267e54286f69253 0x7a44138ceb1251 0x24a6455831b0eaa 0x272e18d8ceb0ea9)) (q (w 0xbcc0268cdd1219 0x24a43ba85f104ae 0xc6c3aa81e9104e 0x126c54949299156) (w 0x272c09586f70efa 0x54413282f305ea 0x180c0f489290bde 0x209c455831b0eaa))) (q (q (w 0x70c4a4885c82a3 0x209c455831b0eaa 0x40c42e492982a2 0xc6c3aa8949139f) (w 0x5460a88a21904e 0x209c0a88929054d 0x24a610c88d282a3 0x1dec51dc27b0719)) (q (w 0x1df43bc877715e2 0x193c30a4a4385ea 0x170402a82ea9527 0x1d54307860d1486) (w 0x1de425c81b50636 0xadc3bd4a438ee6 0xf9463c84510baa 0x1c3018055135e))))) (q (q (q (q (w 0x7a404388271142 0x2884455831b0eaa 0x2b0e32781510ede 0x1f541f0806500b1) (w 0x126c521859b1586 0x1dd454985ef025e 0x272c3be86f713a2 0x21c11188a1053e)) (q (w 0x1d543048a2103d2 0x193c41388ab0636 0x209c67a81510ede 0x3572032c31b0eaa) (w 0x54615382a30386 0xaa23eac9a10ded 0x209c12b882709ae 0xdb226bc31b0eaa))) (q (q (w 0x209c18d8755149e 0x21c00680070c9e 0x1344b284d71156 0x1d5426b81e9104e) (w 0xdb24d0c8ab0636 0x1de402a84b90b82 0x304c13985ef05d6 0x1c327860f0c1a)) (q (w 0x6d44508773001a 0x268441382230532 0x1d5426b81e900ca 0x304a2e0c8ab0636) (w 0x7a42e087750be2 0x22ac18d875509ae 0x7ac60944d780ca 0x22ac18d87550be2)))) (q (q (q (w 0x2a143b745c180ca 0x22ac4e580870dee 0xbaa327c8270efa 0x217406389a184e6) (w 0x1d5435882230c9e 0xa6c14e88ab0636 0x1dd4032882709ae 0x7a426a45c18b82)) (q (w 0x1d543b685c10c9f 0xa6c14e88ab0636 0x196032882709ae 0x265a26bc5f116c5) (w 0x71427345c1896e 0x22ae01588d2904f 0x2afa4e5ca470ba1 0x13cc35d4a2187ce))) (q (q (w 0x1ae418986ca9487 0x2d7c4824a478d6a 0x293e46d873e920b 0xb6a549c0c710b9) (w 0x443544ac3849e 0xc5c0324af1801e 0x2c7e2eb861095f3 0x2af23fac7f50179)) (q (w 0xc543084abd8636 0x2c9645286109643 0x1dba594cab1065d 0x2be41024b339562) (w 0x9ec136858e840b 0x256c19d4b378c26 0x2ce6183895b8c26 0x5c259fc3091951)))))) (q (q (q (q (q (w 0x101c2b34b41830e 0x2a262f78a889693 0x2b257fcaff0ba1 0x572056c0810062) (w 0x25ac2584b5381ae 0x2d8e18482f096bf 0x82a573c27315cd 0x18342ff832f050e)) (q (w 0xb3412942878c16 0x2dce166833a84a7 0x37925a6c6251699 0xacc5a54b83838e) (w 0x25fe158897e9757 0x18425c0cb8107c5 0x29b41764bbb8a8e 0x140c2464a6d85de))) (q (q (w 0x152c40a45038bf6 0x2f061658886902b 0x2ec214803d0cd9 0x5c70b8aa71322) (w 0xdf4096816f02e2 0x23b2336c4b30962 0x254c01d801703ba 0x77618d816f02e2)) (q (w 0x23b65378d851a29 0x17ea5ebc49b175d 0x2b6a5f8c2fb0bbe 0x2a6c3df4adb8bae) (w 0x2fde12b8d1097eb 0x95c15182bf15f1 0xa8c1618e9897f7 0x17c44158bfb04ae)))) (q (q (q (w 0x70c3c684d91512 0x230226ccbf7038a 0x1a3a544c96b058e 0x2fd25fdc13d027e) (w 0x1f1c2f882a31512 0x1edc0298cef05da 0x1f246168cb09513 0x9dc16187771882)) (q (w 0x54438187cb057e 0x2a2434789250936 0x1f2c0e2878d04ae 0x13645fd870317ee) (w 0x328c67e41518386 0xbb2544c2bf124b 0xa6614c82c7165e 0xa644ad8ad50085))) (q (q (w 0x2be4544868f00a6 0x2fdc26c81510c06 0x29140e281c30f96 0xa665f188a082a3) (w 0x3214111807d0495 0x13524adc1e909b3 0x54414d829d0f1a 0xafc0a8829d12b6)) (q (w 0x60e0c181728537 0x5ba4adc29b0541 0x29163bb8af902fa 0x70c5fd8703060e) (w 0x3a4179812b12b6 0x15da179c25702a2 0xbc414f8223009a 0x5443c682f305da))))) (q (q (q (q (w 0x2fec522870285e7 0x88c14f82eb0256 0x15de0a886b101d2 0x1b1c57c81871381) (w 0x15dc043807d0f42 0xa6c0748cfd0d1e 0x15de3bb81510d62 0x15dc17a830b1a3d)) (q (w 0x1f2c46080430f8e 0x1f2417986130bde 0x3404415861085e7 0x25ac16e81eb0536) (w 0x25ca460c2f315f2 0x2bec0e28a9d097e 0x23024adc1e903d6 0x1f1c2f089ad060e))) (q (q (w 0x1efc0a8829b12b6 0x25a2460c2f303d6 0x24941024a458536 0x7140e1882b0d1e) (w 0x26b40f488c1148a 0xa6c4ad87c70bc2 0xbcc0f587bf02a2 0x404081868e85e7)) (q (w 0x2d644e045e182a2 0xbac18587a10d8e 0x3a4026808700fa 0x54414f85e103d2) (w 0x230657c8777148a 0x22ce46088b30bc1 0x8946758b7d0e05 0x17840f482f51166)))) (q (q (q (w 0x15dc57c877712d6 0x2eda2bbc5e103d2 0x1e845c787db08a2 0x5dc363816d00da) (w 0x85c11e812b00aa 0xc1c65d82eb15b2 0x7142bb8cc918a2 0x17840f48a45053e)) (q (w 0x544074829b05e6 0xafc1c68b2e82a3 0x1f1424d870082db 0x1d9c15887548537) (w 0x15de097870085e7 0x17863bd817d0e0d 0x35423edc13b0ec5 0xafc59c48b38b5e))) (q (q (w 0xe1e1c384149183 0x10564158e1d0c21 0x2442492c5ad005d 0x151c6a8491180d6) (w 0x291607481be935b 0x3152544cdbf0c21 0x13145ce4ad58332 0x247e157891e95f7)) (q (w 0x24e09280930245 0x118a04ec0a30139 0x21140ae4b2f8006 0x120442d8a6900be) (w 0x2ce63cc8e77022a 0x32d25bec7d91b35 0x2e640ab81f709d6 0xb4c23384b507ce)))))))) (q (q (q (q (q (q (q (w 0x9b41518cc9089e 0x25ac139827b0ba2 0xdc0ca82d3061e 0xb4c1878b390dda) (w 0x17446648ae704f2 0x9cc13682a304f6 0x38d45ed40378efa 0x7ac3e789250f8a)) (q (w 0x1ef401b876912b6 0x9cc13682a3036a 0x345201bcae709d2 0x2cda0abc1d91a52) (w 0x293472181ed153a 0xc343b481571132 0x9b41518037060e 0xde11082f504e6))) (q (q (w 0x1e620abc32102e5 0x256e04a830f8c36 0x325259cc1850dc5 0xc540324b99876e) (w 0x2fd61908b7097b7 0x17425fbc45909cd 0x2fe25fdc83b1372 0x131a5ffc177014a)) (q (w 0x302e5e889330746 0x2f260fc96b1531 0x30c2612ca0d0d66 0x7bc58080131486) (w 0x7344628307184e 0x29640f7c8c10c26 0xb1c12b8c730546 0x1a943108094984f)))) (q (q (q (w 0x309c43c8b010cca 0xc1c12b8a590546 0x8a332c2bf1182 0x256252cc61313d2) (w 0x12ac3d24c2793ee 0x674365813b133a 0x1d9c18d857d02ee 0x15bc3314c2d8cca)) (q (w 0x2e142fc80bf085a 0x3a0c17f84970bbe 0x1f4461687070502 0x2fe332876718e2) (w 0xb141a0823d1c0d 0x5dc2be8e5502ee 0x305469842c59136 0x3644136833b047a))) (q (q (w 0x10b615f87e90956 0x19b4367456f817e 0x1ab411e8961033a 0x12ac09d8e59133a) (w 0x11c436d86d10dc2 0xa3405f8c710962 0xb142b7831b0cca 0xd2a2b7c6651136)) (q (w 0x674366813b1002 0x15bc24b8c170afa 0xb14258434b8636 0xd2c3b4849718e2) (w 0x10b472f456f8cca 0xd2c3b484970ade 0x199444d80bf058a 0xb162d487fe817f))))) (q (q (q (q (w 0x256412d84c71811 0xafc0e28d010bc6 0x9c466680be8697 0xafc10082a31b22) (w 0x15be10080be885b 0x1da22bec6650519 0x10522fcc7630bb6 0x30ac3b044158636)) (q (w 0x14e420a86b70eb6 0x178c26289250426 0x12ac22a844f13d6 0x8fc33286130afa) (w 0x1056216856f047a 0x199420a898d0ebd 0x10560bb842d01d2 0x9ec2278a5b017d))) (q (q (w 0xafc10084150676 0x3fc21640bf885a 0x395c0228162882b 0x4c27f834b009a) (w 0x113c081889f0bc6 0x9bc20a81a108b2 0xcc466b823f047a 0x7144568c491a02)) (q (w 0x2fe15f842d017e 0x9ec198838d0add 0x2fc5598341067a 0xa1205fc201057e) (w 0x20943768079030a 0x199444d80950c36 0xd2e25580bf0006 0x10560bb8ebd1c09)))) (q (q (q (w 0x2f92216cc2b0edd 0x213459a44598586 0x15be161825b0b3e 0x5d22beca430f19) (w 0xc1c5b94663863e 0x1bec24d8a248d9f 0x5b41758595134e 0x23044e88c87060e)) (q (w 0x182439687a7038a 0x5b657c86b30642 0x8dc304c4511195 0x10c0e28217047a) (w 0x17bc19d8a0d046f 0x180c46283070c26 0x1b4657c829d0d66 0x1b4236dc0bf0c29))) (q (q (w 0x9c14f816d0642 0x1b461838af882db 0x4c0a780a309d5 0x1cb43958b010492) (w 0x1b4419e833b0426 0x9c14f829d02da 0x5b657c86b30642 0x5b457c82bf0541)) (q (w 0x119c56e416d84ae 0x36d42f186b715b2 0x1d8c3ac8c65047a 0x227418d875b0d66) (w 0x180c02182c702da 0x167c11b424995f2 0xb1c664827b13da 0x180c57c80430d66)))))) (q (q (q (q (q (w 0xc6c3ad8249113a 0x5b444e80bf02da 0x2b5a0b6cdef15f2 0xafe0218249858e) (w 0x5b435986db0c26 0x30943018af91bde 0x1e120b6caf90642 0x9ec56c816d02ee)) (q (w 0x3a402182c71992 0x5dc3f146d1857e 0x3a40b68db515b2 0xafc3ad86d10086) (w 0x1b6e25f856e8da3 0xcec6da827b1991 0x207a370c043058e 0x39e445686090042))) (q (q (w 0x31cc06485e304e2 0x8f402182c7046e 0x31cc2cf8cc8846f 0x1b44370823704b6) (w 0x8de02182c7057e 0xafe1a6834f07c9 0x18261f283b707c5 0x1b32368c95b1779)) (q (w 0x8dc2e146e191ea 0x1b8211bce1d02da 0x2b6412181770c36 0x3a40b68db513da) (w 0x31c411b82c7054e 0x15844f846e1812a 0xa7c1388ab919aa 0x114444a472b858e)))) (q (q (q (w 0x3a7c66a85a31212 0xa8c4f180270afa 0xb1c2a782430e56 0x9ec66a89e28e57) (w 0xb1c39589ed04da 0x1cb663880428e57 0x5b405e86e10e56 0x354c1a046e1846e)) (q (w 0x252395c2c715b2 0x5b405e86e1104a 0x4ec6c88da68dc3 0x1cac0bb82c702da) (w 0x1b843ad88250086 0xb1c3964043846e 0x68404283e28e57 0x296c08a845119ca))) (q (q (w 0x364413d830d0546 0x8fc3958341110e 0x8dc37080430e5a 0x5b42e140438696) (w 0xc9c17541159c3a 0xa841838cbb0426 0x45467a825701d2 0x1cb4163897902ee)) (q (w 0x456021816d0cca 0x31ca11bc4dd09f5 0x19944d245c384ae 0x131c74a46e18086) (w 0xc1c4e8888713c6 0x33dc15186e103de 0x10c16385c304ae 0x10c332872d022a))))) (q (q (q (q (w 0x108c08084648087 0xd444b9411586de 0x1ae20f7c0130992 0x295c44a466591ea) (w 0x1cae1178e2e8dc3 0x2d6437b817b0d71 0x1ace3598af882f7 0x25aa3c2c3cd15f9)) (q (w 0x17c45c647e98696 0x21362f88c3a8fff 0x1a2a44ac2c11ced 0x3c422468b8a9a) (w 0x205618e8814908b 0x32421edc54d07b5 0x14fc1f8489d8636 0x227e41e8bb887e3))) (q (q (w 0x1dfa15bc621056d 0x17bc568477f8bde 0x23162f788e69183 0x211a41fc315107d) (w 0x20f450a48478c46 0x249641e8c8291cf 0x2f4a4adc3211d1d 0x12ac4d1497980ca)) (q (w 0x27c62f28d449347 0x5ba485c54b1215 0x1e144494a15863e 0xc8619088f48f0b) (w 0x23da0f2c1ab03c9 0xd4423a40d181a2 0x1b8600386e088eb 0x102a0fec83d03f9)))) (q (q (q (w 0x664447440b8c4e 0x223e0328de28c4f 0x26a22aac6290aa9 0x180423942a5854a) (w 0x224e4b58dac88e7 0x16f2037c3ef00dd 0x17fc75c45bd8c52 0x23d618d89d88c53)) (q (w 0x383a05ac3170169 0x188c3084315862a 0x188e18d866c862f 0x20fa15bc5b5056d) (w 0x187c162466d8a82 0x20fe4b58978858b 0x34218ec31d1215 0x185c32b40c98192))) (q (q (w 0x195e30e8bf081a3 0x224a152c36f0549 0x3fc2dd489380ca 0x155e16385568b77) (w 0x88411c80251bd1 0x8940e384130d9a 0x13cc21f423989a2 0x23de2f3878a887f)) (q (w 0x234a485c80f1765 0x1fcc090497980ce 0x295444f49d980c2 0x2f445f1836f000e) (w 0x15fc22d4a2597aa 0x1cb61a5872c94af 0x22461128d191121 0x1f443838a850f85))))))) (q (q (q (q (q (q (w 0x1c1c51386ca9567 0x12240958d5e944f 0xe1411b4ad1891e 0x139c28b8b94846f) (w 0x387415d43858d62 0x331c01483848a2f 0x170c4568615177a 0xb1c0e28d01178e)) (q (w 0x39e42f140298e5a 0x2fc01482c704e2 0xe163968c730a2e 0xd5c45d8467176d) (w 0x33fc009868f0d52 0x2b6419d8177047a 0xb1c1c68c6304f6 0x70c39680bf0052))) (q (q (w 0x1cb2014c517070a 0x28344c680e90492 0x9262fc8e1d012a 0x5446758c170c8d) (w 0x10c014851703d2 0x28ec4f642498492 0x92439682c7047a 0x2b62124ce1d0576)) (q (w 0xb1c12481771476 0xc6c61342498e5a 0xf2c24886470ec6 0x14544ac8b0d008a) (w 0x114427384c70a1e 0x2b6420885e302ee 0x1854198823d04b6 0x3a428b80bf0a5a)))) (q (q (q (w 0xf3463985c3054e 0x3c39682c70086 0xaea014c2490052 0x38741248029038a) (w 0x352c1128c0c8053 0x33dc02182011012 0x25a40da834b13a2 0x2fe39682c70052)) (q (w 0x1cb41638ce30051 0x92405f8c248493 0xb1c21f8556817f 0x92639689ed0052) (w 0x25215dc2010f32 0xaee15d83318c36 0x89404a86031c7d 0x10c2a681b50576))) (q (q (w 0xe844218d3c812b 0x15740818b0d0da2 0x33542e786cd098a 0x9c443b82250486) (w 0x8041a589d50492 0xb1c15380430a9a 0x1da43cc809518e6 0x1cb401480bf0662)) (q (w 0xcec03c88908493 0xb1c021854f1b6a 0xa419887c50ed2 0x25405f82490e5a) (w 0xd040bb81728087 0x2fc021889b047e 0xa8c07480670052 0x226c6c8872d058e))))) (q (q (q (q (w 0xa435980bf0086 0x296c2338c28812b 0xdc30d830d04f6 0x254110821f0386) (w 0xd040bb852d110e 0x2fc021889b047e 0xa639682c70052 0x390201bca43087d)) (q (w 0x10e0148d2715f2 0x181c23985450aed 0x2be40148dee812b 0x92672a84b0817f) (w 0xaee303812f08e5 0x7b44448c6d0a71 0x26fc163c7f10026 0x13042118453083e))) (q (q (w 0xcc6309883517c2 0x34d434f813b08e5 0x15243038d9104be 0x1f5c307854d017a) (w 0x4ec26b869e8697 0x8fc50143858256 0x5dc69a8b39071b 0x125c1a5838508e6)) (q (w 0x181c19887d70f7a 0x153405e85490956 0x9ec571434b8c1e 0x20040bb8d350d86) (w 0x1f5c303860f08e6 0x9c41c243a18a92 0x12ac3de84970742 0x183c2a680bd0a92)))) (q (q (q (w 0x114c16343858696 0x168450b8d5b0846 0xb1e26089bf0c26 0x153405e834b070a) (w 0xc2c462434b8c1e 0x254095813b0ec2 0x2562a2860708e6 0x34e41c2c38d0829)) (q (w 0x350c5ba809502ee 0x15342a280bd0696 0x34b204ac4ab0c1e 0x1d6a1a5c177070a) (w 0xe161838b3716ba 0x2f041c6ce59105d 0x8fc60684f3070a 0x355c05e837b1a86))) (q (q (w 0xe1622084970c1e 0x32140fb8a2911c1 0x163420b84db043a 0x184c13b826b0b1e) (w 0x4bc54f88c48743 0x200c00944118256 0x8840f484db038e 0x10440b88067043e)) (q (w 0x1e041a5861304be 0x2543078d57017a 0x1046255837b1a86 0x2ac42088d7b0eb5) (w 0x303427983a10a5a 0x1dbc22084970c0e 0x350c1bd834b070a 0x12ac3078d57017a)))))) (q (q (q (q (q (w 0x13cc59443a1812a 0x84c26a89bf1276 0x1a8c17688790efe 0x1d6c12f832d05ea) (w 0x1dbc1d0822514de 0x18043098441070a 0x2f43c0837b0696 0x2546a1860f1aae)) (q (w 0xbfc0a2432d8956 0x39621c2c7a70c26 0xe862338b9f11fa 0x14941d08a130edd) (w 0x12cc41783e70ace 0x8fc73e43a1892e 0xd2c3d383a1044a 0x18043ad83850df6))) (q (q (w 0xe1625580950c0e 0x108c3b788ff155d 0xbb42c782f5060e 0xd2c12f899b09ae) (w 0x2543c0860f0c02 0xe140f586130956 0xb1c198434b865a 0xcb4255834b0fae)) (q (w 0xacc63587448697 0x39644db8b4b08aa 0x16542cf82710f4a 0xc36f860b0c26) (w 0xd2c05e8df10982 0x12ac04a832d0c1e 0x1fc4636851c870b 0x1634229841f04be)))) (q (q (q (w 0x1e04309838517c2 0x37c42608dff012a 0x12ac307834b017a 0x57c0bc4095865a) (w 0x3bc3a9417982ee 0x125c691432d8dda 0x1da431187088697 0xe163cb87210f66)) (q (w 0x4c41c285090b79 0x50c02381648263 0x1e40214047828e 0x1e44164043817a) (w 0x1d9a0a1c7a70ed2 0xd21d0c6d70572 0x10460928123033e 0x1bb437585bd0db1))) (q (q (w 0x11c44428b4a887f 0x32ac3bd4453995e 0x241421f84530fa2 0x114e09d875a887f) (w 0x1b7a284c13b14e1 0x10c60f87a5195e 0x2be42558003017a 0x1e0c3bb450f8052)) (q (w 0x20e436145158ec6 0x108c13485928a2f 0x1e9c6968e2a84d3 0x83a28ec0791c6e) (w 0x1340a3420f95f2 0x155e5f38b248a73 0x28522bbcc151bbd 0x3404645c381de))))) (q (q (q (q (w 0x16f451345f98012 0x2c9c3de46b18606 0x5dc0b08d268d67 0x1cb60c5877a8da3) (w 0x1f22179c2f30e79 0x1fc63a687770562 0x32da311c4990c45 0x29cc55a48038c26)) (q (w 0x20267278e3110ce 0xe5c2598a491c05 0x9265838248905b 0x300a349c96b0d25) (w 0x1ada41ccaf90052 0x1d82421c6c51a46 0x210c4008c2b0276 0xe5c65a8a489087))) (q (q (w 0x210c5ba84971c06 0x2cc40ac873c9087 0x1cf42d8875e82b3 0x21e641c8e4090ef) (w 0x22463d388dd0edd 0x1d6a416c82d0f89 0x25ac52544fd89fa 0x226c41687a69137)) (q (w 0x29ac3b1482d92d6 0x1e9a44dc4fd07da 0x30ac35b44fd89fa 0x27d246ecb310ec2) (w 0x1d6c3b786df05f6 0x1b6249dc96b0e8a 0x265c3e249599b62 0x1e40ac49ed8f4e)))) (q (q (q (w 0x284e726893b141b 0x39345098a0d0f4d 0x8bc73d8890941b 0x20ba28ac51d0a2a) (w 0x2caa28ec5b51cbe 0x343c3aa4a138fe6 0x1df250bc76f0d72 0x30dc28b4a279d16)) (q (w 0xcb228bc6b30b02 0xe343d3432d91b2 0x1d4c49f86ec871b 0x2be428a8142927f) (w 0x145624b87a68287 0x399a514c0790f41 0x276251dc4b10bba 0xc2c3bf81650062))) (q (q (w 0x664070800314b2 0x9dc22a858e8eff 0x96c3098d0110d6 0x2926193816293b3) (w 0x1bb43b484151b61 0x26d430d8e1d0ea6 0x1f4447e844708fe 0x1c22310c61b0c42)) (q (w 0x200464b86cd033a 0x1bb419e8e8901de 0x111c23f8b37136a 0x23f416687530f4e) (w 0x4ac50a4a5b8956 0x1da412f830705de 0x28560c280ef1b62 0x67c535c23d12c1))))))))) (q (q (q (q (q (q (q (q (w 0x2e7c60b806f0d9a 0x1e9c50a86ed0006 0x296c3e886130ea6 0x370a037c4ab017e) (w 0xcf40bb819d0486 0x337c13b827b0676 0x9ec19e81770b3e 0x322c42c4a1584ee)) (q (w 0x221c2bb4a5b851a 0x28540018b9f033e 0xcf40bb86210956 0x337a2bbc27704f6) (w 0x1f2250ac6eb030a 0x1c1a3b5c2430ed6 0x67619f819d1626 0x674183830d11e5))) (q (q (w 0x6140778a150ed6 0x1d443d28dc10dd6 0x6145b2419d8cce 0x199c2d589fc8ed7) (w 0x1dac36a49fd833a 0x20ba0cec19d13fa 0x111c59b833d02ee 0x67447e82cd08ce)) (q (w 0x1bc31080950956 0xc1c6208802833b 0x1e6c33f476b84be 0x26ac21480bb07a2) (w 0x39040b58e170916 0x1774259837d11e6 0x12ac2b6816b905e 0x18845cf876b182e)))) (q (q (q (w 0x15dc0ce806f0cce 0x5dc5358e0680df 0x6740018b9f00de 0x305c693816a80df) (w 0x12ac037896b15f2 0x2643f9419d8ada 0x9cc13c8e188133 0x305c32387ca8aef)) (q (w 0x349c255819d0f4e 0x1886001824100de 0x12dc41884c11011 0x14d41d480988ccf) (w 0x351c0f58123023e 0x9f4628899b1ab6 0x2964255861304ee 0x200a04cc0030482))) (q (q (w 0x2642c784230aee 0x266309862104be 0x200c13982790249 0x163c22384550846) (w 0x4922bbc61304be 0xe12310c44708aa 0x25ac60b828d033a 0x6762bb806f1a4e)) (q (w 0x18844db86670c21 0x167c13b827d14b6 0x90404c809f033a 0x25ac04a84ab0c26) (w 0x266001806f15f2 0x27e08f844f0251 0x163c2238455024d 0x184c04f827d04de))))) (q (q (q (q (w 0x1ae46d786b6813f 0x4a64b584b307de 0x38c444286b10299 0x12ac448828d0252) (w 0x1bc6938af9012a 0x9e4401419d982e 0x97c2c784231c32 0x894309886d033a)) (q (w 0x9e60378099034a 0x24091847d0069 0x9c462888031a8e 0xe3a01ac27b04fa) (w 0x38c4442814d0606 0x305c01a88910252 0x9e42cf8a5b1ab6 0x2542558613013e))) (q (q (w 0x8940018d2715f2 0xd60378099034a 0x163c0ce84231005 0x9dc139826b059e) (w 0x184c1128099006a 0x2661c58692806b 0x2d7c2338123188e 0xc69384ab04fa)) (q (w 0x69404f8c17006a 0x12ac04c412980de 0x74110409980de 0x3054416401f803e) (w 0x7c440838b0662 0x254255809f0252 0x69401a80031a4e 0x7c04c412980de)))) (q (q (q (w 0x163c22384550242 0x4a413b826b04ea 0xc6938613182e 0x7e03781a5006a) (w 0x7a4259889b0709 0x1f426d821f181a 0x12fc2098013190a 0x305c693896b10b2)) (q (w 0x4a60b583848133 0xcc446381eb051a 0x2be44b584ab0ada 0xd4001806f1a4e) (w 0x108c0c7416b982e 0x5ac04c418f8c26 0xd4001806f0956 0x63c3098835003e))) (q (q (w 0x4c53181308133 0x3a0c14686210062 0x93412f826f04d6 0x12ac04c858d0b16) (w 0xc0378d2712d6 0x184c41a801f006a 0x21b204cc18f182e 0x26604c8131859e)) (q (w 0x4a657c896b0251 0x118404984df0441 0x108c13480f9097e 0x12ac2b681291006) (w 0x9dc138801f006a 0x2d7c233827b04fa 0x184c0018a5b182e 0x4a60378d270132)))))) (q (q (q (q (q (w 0xc40b5c1cf0441 0x298c6a381250126 0x2d7c2338129058e 0x9dc13e8d5b182e) (w 0xc01a801f0132 0x7e0378d270c26 0x399c60c83031b59 0xd64b5843f16be)) (q (w 0x5345f0812f124d 0xd42ca82051062 0x1bc6938af9012a 0x25ac51d8c17003e) (w 0x305c00f806f1a4e 0x221446b814c806b 0xd442c82051c62 0x24146938af9012a))) (q (q (w 0x2bfa01ac01f00de 0x25ac309858f088e 0x167c0378d2715f2 0x9ac1244099806a) (w 0x7c037896b0132 0x26601a8c170b3e 0x228c37a83030ed1 0x4a412f88028253)) (q (w 0x167c0c7809905ea 0x2c4c37b4035806a 0x7c01a873f0db2 0x39345b8401f80de) (w 0x4ac0f580030fea 0x81c18582ef05da 0x1bc57c8613051a 0xa3412f8859003e)))) (q (q (q (w 0x8040018a0c806b 0x266255825f00de 0x63e39f8a6f0e79 0x29bc18989cb0ecd) (w 0x3a6c3aa419d892e 0x25ac24b818f033a 0xc4c5e187d0831f 0xf2c0c787530efa)) (q (w 0x89412080a30a6a 0x5940b1884518de 0x254255884300b6 0x9bc12f8a59003e) (w 0x20d4130826d04d6 0x26405e861304e2 0x2e52051c06f15f2 0x19c0518013038e))) (q (q (w 0x20d4130825f02b2 0x26405e83310c26 0x28e138806f15f2 0x6645ca806711b9) (w 0x51c009815f038e 0x984136826f04be 0x58a0acc271106a 0x23720c7c0450a72)) (q (w 0x2be432c815f0332 0x8940cc8a46833b 0x16f20d2c845008e 0x1b2c3668e0305f6) (w 0x57c0cc86b90d6e 0x5640ce806d034a 0x984136826f04be 0x28e19880a310da))))) (q (q (q (q (w 0x2be462c8af9144d 0x56604a806f006a 0x20c43598dcd0ba1 0x28c135827102b2) (w 0xd43098a59003e 0x26405e826b04e2 0x13f204cc06f15f2 0x97c309806f0956)) (q (w 0x11e023815e8147 0x11c0bb80990145 0x97c137826d04c2 0x184204cca59003e) (w 0x1bc4b58af9006a 0x222c55a40a3812a 0x20c42458baf082e 0x219c718849702b3))) (q (q (w 0x4ac25580350146 0x26400f830b05de 0x249c4da419d8c26 0x29b411c8d94834b) (w 0x1acc2d884c1111a 0x69424b87530efa 0xaac5d382ef0256 0x6962cf85cd0ba2)) (q (w 0xb3c0d2832d02dd 0x26d441b84470ba2 0x4ac0ce859f174e 0x26457c830b05de) (w 0x1bc00f8613006a 0xe5c737419d812a 0x69650c848910ee 0x1e9c4338cc51275)))) (q (q (q (w 0x163c20b8447034a 0x184c01a80990b1a 0x28c0ce84ab00de 0x392409d8158834b) (w 0x2640d2859f10ce 0x6742558613006a 0x24544f640358146 0x19c03c84db017a)) (q (w 0x130422382850b9a 0x167c2c6858f096e 0x145424b86b31c62 0x12ac0ce80a3006a) (w 0x264309806f15f2 0x1846c0809e806b 0x163c0b285a104ee 0x2fe40bb8099166e))) (q (q (w 0xd47268d5b01c2 0x184c52c801f00de 0x27e13980468133 0x11542118e190efe) (w 0x39340708d5b0132 0x7c01a817717f2 0x7e52c861300de 0x2f410880790719)) (q (w 0x13b446081d90386 0x393457c80950956 0x2cd41a880290886 0x9cc15481b5088e) (w 0x7c12d84550546 0x4c4818a62806b 0x1e0c03c80bd1842 0xd442218e4d0976))))))) (q (q (q (q (q (q (w 0x163425f82ab0846 0x115415182770aae 0x111c59a861304b6 0x7c3f4802915f2) (w 0x1b02037c4ab012a 0x1bc6e086110b52 0x2be42238b35051a 0x25400f87e90052)) (q (w 0x1bc600877c80df 0x2cd401484431c9a 0x83a037c01f088e 0x15a4112889100f2) (w 0x2f460f81430d12 0x12ac03789d909b6 0x110c7268af9012a 0x6d420f83510052))) (q (q (w 0xa8c13b858d0552 0x7c12d861308aa 0xd402381a7006a 0x9d421184430052) (w 0x96c22a82a304e6 0x307a01aca59003e 0x2f428780430d46 0xa457c84ab13b2)) (q (w 0xd44018447166a 0x96c22a82a304e6 0x337a021c423003e 0xd4401804300de) (w 0x108c59a82a304e6 0x1fa4255844708aa 0xa42218e4d04b6 0x393466f4035803e)))) (q (q (q (w 0x23cc02d8a488087 0x53c0748e910086 0x9f46ad8a3f0546 0x163c4f5859304ee) (w 0x2be47268035166e 0xa43f4825b0886 0x184c2558a59003e 0xd62f789e8803f)) (q (w 0x582021c8b90445 0x10a037c19900c2 0x71407b8bbd03da 0xc72021cbc71a02) (w 0x14f43b9409580ce 0x206400940998eee 0x1ef2051c2c1112a 0x50e3e580f78a7a))) (q (q (w 0xb6c17d824f0f9d 0x17943c8414f9a2a 0x120458d41598eb2 0x10f43ec8a78833b) (w 0x1ddc1f6876e834b 0x83e1f68762840f 0x1c2211cc59f1389 0x1362124c6f50bbe)) (q (w 0xfac24e426183da 0x79213cc4b1096a 0x1ce449e428583f6 0x1e22163c3691212) (w 0x99c2118115097e 0x69458a432d803e 0xb2458e41a589e6 0x23c42b4433181fe))))) (q (q (q (q (w 0xe2e2a486de870b 0xe363b1853b0ec1 0x48609382750241 0x1bd21c7c5450e01) (w 0x1bea21ec12f0276 0x20e4479438f871e 0xf8c02889a2887f 0x3072221c65b10c6)) (q (w 0x30ba223ce8d003e 0x7c30a4455859a 0x262225dc5ef093b 0x1fba26ccc570782) (w 0x117a276c4c10bda 0x13f600f841f08f2 0x1e9c3be8079127d 0xcbc3558b6c8a1f))) (q (q (w 0xa2c308455792d6 0x186c2fa457783be 0x16360ef88148b17 0x257203ac37f00e9) (w 0xdfe3f98479073a 0x21722c7c35506de 0x27522d0c0f901fa 0x7c6f045e5803e)) (q (w 0x18861d18b8e8beb 0x208232cc9a306de 0xa4726466787de 0x1a4e24b877c8cff) (w 0x8b6116806b0169 0x1ac63de83030dfd 0x342360c06b0d8d 0x36643de4739892e)))) (q (q (q (w 0x1c9627987248eff 0x3a4457482a50a3d 0x5a40e480070956 0x8447c41698e4a) (w 0x29d436d883a854b 0x40c1b88599161a 0x2c00484ab0c7e 0x2c3431f459982d2)) (q (w 0x16662cc83ff0016 0x1b6e15184fb1d0d 0x25ac1e6816d156d 0x1b6c01485991256) (w 0x5a431f810308f6 0x2daa0b4c2010b32 0x5a404186db8206 0xb405083e282d3))) (q (q (w 0x18fc08183711196 0x2240e182210956 0x5a405e47258b32 0x5a61e6816d0e4a) (w 0x119c48584a90d71 0x1ddc31f8103179a 0xa44b5800b02d2 0x11fc31f41698b32)) (q (w 0x132a0b4c1690cfe 0x12ac4e844a9800e 0x16662ee86ec8997 0x19fe14684bb1bc1) (w 0x14861d184eb0a41 0x123c246842b0839 0xe6e3128e170736 0x2a8a312c61b0f89)))))) (q (q (q (q (q (w 0x3492392c007010e 0x1e2646381f7000e 0x266459747e9847e 0x5f60be869c8fdf) (w 0xe7c02e84eb00b1 0x217202cc07f135e 0x156432b405d82fa 0x7520beca6f0966)) (q (w 0x9b43ff41d588ce 0x303c357426d89ae 0x195e2198b208ab3 0x1c0437f86590df5) (w 0x1be429d853d0a7e 0x1abe57b845e8cb3 0xd5425580fd0cb1 0x14f437886fb0dfe))) (q (q (w 0x306430885410a7e 0x1c1c2d3861f08ce 0x154430846598bb2 0x169c30f8c170cb2) (w 0x17ea2a8c7070bb2 0x7722a9c61b0aa6 0x2e414187470e82 0x35140b782350356)) (q (w 0xc6c537832b1a2a 0x77630e82fb0bd2 0x2c32141ccc3105d 0xd0a18dca4313c2) (w 0x29f41b1838114ae 0x27941b18167003e 0x290c26c8b0d1506 0x33443ba416789e6)))) (q (q (q (w 0x143c49d80790cba 0xb4c140860b1c9a 0x1304129860d017a 0x13cc18d847f044a) (w 0x16bc0178167167a 0xd0e14084f31606 0x143e27084490b21 0x3554216c42d0d71)) (q (w 0x130430685ff065e 0x3354155826b0a1e 0x90411f8e050b3e 0x2cf423f831b0686) (w 0xbc2798167044a 0x3594718431b8b5e 0x90411f86cb0ef6 0x8942d5831b0502))) (q (q (w 0x2214121898e8687 0x182c2ff8e310aee 0x1f0c11282810c0a 0x130418d860d017a) (w 0x143e2d585af005e 0x156e44282430ab5 0x241a1a1c3430a1d 0x156a287c01f13aa)) (q (w 0x182c718850f0516 0xb4c2d7802f0502 0x2f411285ab0636 0x15845c0428b8c1a) (w 0x143e1b78ae517a2 0x4ec287899d0f49 0x8fc365877b030e 0x18341a1828b0482))))) (q (q (q (q (w 0x16bc0178281003e 0x38c2145c5ab0636 0x16ac3e183971356 0x76416d43438502) (w 0x7c4ea83428ab7 0xc6c09d85af005e 0x5dc4b0872c8687 0xd0c3d245778b56)) (q (w 0x2daa1a1c5ab0636 0x2f544a5861d804e 0x33cc0df461f97a2 0xa2c2bb86599ac6) (w 0x18241b1428b8636 0xa2e14583428637 0xf8a1a1c18512e1 0x17b46bf45779ac6))) (q (q (w 0x159c39981f08cbb 0xffc32e839d0a66 0xbec62d8e5083e3 0x17443b982ab059e) (w 0x1ef4306859f11fa 0xa0441885af005e 0x75232ec28b0b62 0xa2c32e87bd092e)) (q (w 0x18a437f41d58b62 0x5dc0c98acf031a 0x197423f8e5103aa 0x16c414582811062) (w 0x64e24b8a18831b 0x34d20eac5b10f7a 0xd744c68b39033a 0x117c473892501d2)))) (q (q (q (w 0x1e1c00f81d5082e 0xa0441885af005e 0x16c459c41d58b62 0xa2e140883108fe) (w 0x1e740ea846710fe 0x16c4140818d0b02 0x2a8432d8ea283ab 0x173450f8389097e)) (q (w 0xbc00f89571462 0xa04418818d0b5e 0x18a60ea85b10f0e 0x18a4233828b0961) (w 0x16c43de85ff092e 0x119c14589da8c53 0xa2e2d887bd0bfe 0xd741b4838914f5))) (q (q (w 0x17b414589570b9a 0x16bc017801f0c52 0x7541408831031a 0x18142ff88de83ab) (w 0x1ef4140818d0b02 0x301c2d881d50b2a 0x16bc01782810bda 0x16bc24e802e83ab)) (q (w 0x366442e41d583aa 0xc6a145c85b0d1e 0x271c20f831b86de 0x9d40b14369803e) (w 0x127622889508713 0x6ac0d789970e31 0x16061838bc0835f 0x1aa22e6c307067d)))))))) (q (q (q (q (q (q (w 0x6fc0e389a7181e 0x5bc03380e90442 0x31c409e812b02e2 0x270c5768497197a) (w 0x18a61848d91017e 0x1b743ca80ef0b0d 0xba4557834d0e86 0x161e2f784c7027a)) (q (w 0x19765e8836f1251 0x7a42638c7119be 0x184c2f7858705d6 0xc2465e8d910c52) (w 0x160401480bf0342 0xb34443458182ee 0x23aa2c0c581060e 0x26922c3cdeb16ca))) (q (q (w 0xf1c2c346298ed6 0xb3463882770c52 0x2cfc0bb84e90052 0x25841558581033e) (w 0x12ca2c0cce3181a 0x2a922c3cc1718e2 0xbd42ee858707ce 0x305c638834102ee)) (q (w 0x1e222c3c887061a 0xa4606858709e6 0x186c52545878b02 0x161e16685868c53) (w 0x70c08189631729 0x105c28441c3800e 0x1e405e81c3177e 0xa457c801f0f4a)))) (q (q (q (w 0x1bc603387c30bd2 0x2e4002865f04a9 0xe414087930e3e 0x15b42f486a51a8a) (w 0x70c735465f802e 0x3a4378832d0cbe 0x2be40b8816f00ce 0x1f0c2f482d30052)) (q (w 0x1eec2a1896b1d2e 0x1f0c2f4802915f2 0x1dec17d87d08387 0xa4396465f8052) (w 0x4ec32f81c28de3 0x197e05f86108387 0x2be4014831f0e9d 0x1d0669987cc8df3))) (q (q (w 0xc82099c6f90265 0x2c4c374432181de 0x1dae38280290e9e 0x35823c4c3730d19) (w 0x1be471d86c90c76 0x4bc38247938e6e 0x208a3c9c793173e 0x1cdc3e386f9005e)) (q (w 0x33c230cc7c70c32 0x1d3c58987050612 0x1fd637482430052 0x1be40bb806b1091) (w 0x1b2437480290e9e 0x1cdc3c986190fea 0xcf4166874080d7 0x1dac03587930612))))) (q (q (q (q (w 0x1fd47028a610f26 0x26c2035c6190f26 0x1f1a30cc6f9005e 0x894121858d0736) (w 0x1434080290e9e 0x1ee4501878f0e3a 0x3c43748a45033e 0x36c4033801700e2)) (q (w 0x1be431d8b3102de 0x4ec3d180290e9e 0x1ac3b28de10e6e 0xe6c69f86c88737) (w 0x186403587650e6e 0x1ae39b8de10d7e 0x2d7a1cdc96b0265 0x16360358779032a))) (q (q (w 0x25ac39b86f90601 0x15341cd430180d6 0x162a30cc06b0e6e 0x1f3c2928a7f09e2) (w 0x11ac11282291692 0x34cc2588c5d0656 0x2a43e387af0e3a 0x1be40178737055e)) (q (w 0x1ac4b58779032a 0x1ba453086190f46 0x29842c6446b9bc2 0x8246f389e289e3) (w 0xc043e382c30b1b 0x13c423384710f9a 0x11ac3a78de10dd2 0xe6e035839a88d7)))) (q (q (q (w 0x12d424983eb0ced 0x13c62d98a1d0962 0x2622180c67f0601 0x1de415c87cd048a) (w 0x1cdc2a587b900d6 0x6544b583e70fbe 0x1b2403587790dd2 0x1cdc18087c708d6)) (q (w 0x1ba40ca896b0396 0xe6a0cac06b0ef2 0x6560ca81cb8cfe 0x123a122c9d10ec9) (w 0xe6e09a816f0176 0x235434680f90b1d 0x15343d18a2d080e 0x151c3e0854b0f72))) (q (q (w 0x1e440ca80030e6e 0x72e0e583010f8e 0x1c743e085470459 0x25ac39b87af0f1e) (w 0x1b2403587790c76 0x218c3d143018396 0x8b42a587b90a9a 0x1de431d81cb0d92)) (q (w 0x1c743c787af12d6 0x110a235c06b0e6e 0x11ac1ce836f0fe6 0xc040ca80030f22) (w 0x15343d1854b0f72 0x18ec0e586c9045a 0x1ebc035896b0ef2 0x83439b871d0f1e)))))) (q (q (q (q (w 0x1ae035863b12d6 0x6566f086bf0265 0x1aa0e5c4710ccd 0x1be419385f1178a) (w 0x1f1a106c0e90c76 0x385429d88a10a1e 0x18443e084c700d6 0x1be40178d73010e)) (q (w 0x24bc03581e90d7e 0x1be40178a89041a 0x836106892f0d7e 0x1f3465780f90dd1) (w 0x1f3c3bc84970322 0x31c17582f5060e 0x2e0c3e3868d177a 0x4cc6df8e150a76))) (q (q (w 0x1afc03586f90f22 0x1602099c7c1125e 0x84c6064191847e 0x36fc32e8e148603) (w 0x1ac31d8133098e 0x1be40178611041a 0x204a017c92f0d7e 0x135a099c0270042)) (q (w 0x4cc3468bbd018e 0x1ac3c8820d005e 0x29041098b98805f 0x1aa106c53309b2) (w 0x1c1409682ff05ae 0xb5e3b287cf1c8a 0xcdc19a84a101a9 0x4b41128a6f0ef2)))) (q (q (w 0x1afc3e782d702ee 0x227206ac7650e0a 0x1c140bb80d500ce 0x17c44cd40d58eca) (w 0x1be44a142d783d6 0xc961928778864f 0xc9c37c8a4502dd 0x8fc1188bee864f)) (q (w 0x2582118c32300d6 0x170c37440d581aa 0x354014874f173e 0x177c192823105a6) (w 0xd58f9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(15,1990879),(17,16309264590),(20,1581239),(23,1089993168164937842),(26,16309149883),(27,1121528813870055600),(33,4766938247725361725835215040094342),(35,66497856892333821558685842),(44,8191291231262745960587),(46,7084252366119948566561),(50,12885426239),(53,16241770610),(55,66498484090637877469454481),(58,136128400686889749762659555718424179056646),(61,1582191371073917348503010435743750),(73,65288783350142316842197135),(74,644071375254183978),(76,1080990367291924544),(78,66498631664601462463430801),(79,66497783100853927093108882),(81,873798944769122442),(84,4722915986902954262575),(86,62870636662092568835793031),(89,864793943195303969),(90,21269879245223013181600171728495181838),(94,11677450286),(95,63),(97,8117414157133615882380),(100,1035946674974253203),(104,563016481593196636),(106,8928737574471355072538),(109,64383048328715367900954771),(114,74961887318280648151580800),(123,126452159619183),(125,1040432681274515591),(133,1035913683047768114),(138,8966158073396448387219),(144,972865490711134344),(148,102265050898493),(152,16712106137),(153,1058448728514551943),(155,14315123796898765725730),(161,131956831387759),(162,1126033505894498363),(164,41542310118784200922116060791016194080),(165,123615100178949695544049670),(166,1116992773615968284),(167,73144513385005465263751194),(168,1080966727188471920),(170,74960263689511699854344224),(171,25840670916622),(172,133053994713211),(179,1121529914053157040),(180,136903090692231),(181,8486322025807343632518),(182,639039),(188,66498004475290311619412001),(189,105563586428961),(190,38690238422643900768804896),(193,292768062317445134),(198,132499137585207),(199,544750443661985150461935739019),(200,8892384591956231446653),(201,8389279803),(202,16241279086),(206,9187523495984113393817),(209,12349530259),(210,9187564043225978699970),(214,562985691509022752),(215,15704121379),(217,1819509227992186914),(220,255045873673460613462607675402),(223,127007485771918),(224,10847144912192706764806),(225,74962034928262032564641824),(229,576527278058709009),(234,126451823632439),(238,450647957179637375412354629649),(241,7158178969948368552070),(242,32040223775792190040899594),(243,10994736881380184383498),(247,8965959893568273334406),(248,4929222291819169870857984336674954),(254,8486502194534202065096),(255,1094504467595583690),(257,62871780292669494613074056),(258,105561304514670),(259,1080977173152145472),(260,1121528813870317752),(262,619045284167350264563475275943),(263,1080966170586767418),(278,2596420806301637351269001584705553),(283,131957033328807),(284,137455665570018),(285,277328793753403656305107025936),(290,1090000317339025466),(291,1117025762320228430),(292,102265051373596),(297,136905507012801),(298,1378164161762451474),(304,8855495606857878519947),(308,1126033512673534099),(310,129205167055002),(316,1010197762295234399225214681120),(321,6862873421736540045370),(322,32040223789304088434638858),(323,35967941457989171128123424),(324,552183524100896284628149649486),(325,594269252683394874094970593312),(326,1523835),(327,133055806300295),(328,752164363649351735),(332,8523413676186657964167),(333,128653330301021),(338,999913480378310791),(347,1035949972367917177),(349,499950141474865181),(350,6751864151085607673888),(351,122059683815566),(354,549505682576826430),(355,72845971941027068763455627),(362,4501523500931586908202),(363,134705946517679),(364,7600923351755667136544),(365,549471593488007194),(377,9150449853955188408377),(380,1053955572971954204),(384,8892384613395902849191),(391,1597569),(392,616566985867709920896671506464),(393,544971292731113504),(394,3712052378169726105789533627088910),(395,4501550554418610970686),(396,70728875764892618084179994),(397,69823657391990495759581326),(398,463901001343385614),(400,247723820176318481),(403,8929264576996449714202),(406,1094503366204514451),(408,75264229494202588986794137),(412,869295894964707481),(417,34088551661593),(418,1468229558448218118),(421,68726658031675),(426,127008090218646),(435,7301964598591474088643648282755110),(436,73450766910242108565110926),(437,1121523315976560841),(438,73148498588871348504903814),(443,1035941177416278150),(445,128658297176175),(447,596758131518787415624314798233),(449,999920627405652118),(450,596749969572003694444901466168),(451,1080983221607956624),(452,8117414170877511286924),(453,927825093571960856),(454,1080992565912526906),(455,1053955572972249116),(457,16711606425),(458,1121523863920246935),(460,247613398214211335395356065798),(461,549479840630439955),(464,9150422813657874776121),(466,113263389532298),(467,128656552321162),(468,128656686538890),(474,35738154827808),(478,13624279181),(483,136355683680375),(493,43435675926575),(494,122059751022787),(504,508950193299922958),(513,1094477525197996179),(516,1121528813870047398),(517,571986937804114269992246542368),(520,534850550383536969121187135622),(521,1040428282691068039),(522,132504104402977),(526,1522279351851835410),(530,133055135768722),(534,927847086019141696),(535,1117021364273741935),(536,1427417854162500322854617336213607913999630402),(537,36574396877382818128584736),(542,12483526683),(543,102265050628118),(544,128656685891695),(545,69823657410005444494672066),(546,73752592536779443454320793),(547,74961887246204911702032503),(553,113262180548635),(554,136902151200928),(556,1121529914053157047),(558,8191300236812263563411),(569,4501505504126605459482),(570,9187564034978970435768),(576,1121515617918664857),(577,1121502421899804825),(590,136904768544919),(595,873798943158386822),(596,8634008573885799587975),(605,1990843),(606,1080977169931010080),(607,15705358563),(609,121510196502728),(610,16242229475),(611,16242262243),(612,124804368777350),(613,15772278971),(617,4243246591743059877958),(618,7158160957199395111050),(620,1121528813870227632),(629,999913480378474635),(630,1094503917570711699),(631,563014832191529022),(632,123315156417578443341037593),(636,127005875363990),(638,133604958216342),(641,316950433490425819909700681754),(642,126456051982451),(644,549497983914860603),(647,72846304045479037058334897),(650,13825187918),(651,8855473083360102768672),(654,6862873411290910900256),(655,133054799724679),(656,75566571647585086510588043),(660,1040445324852838539),(661,1085495067505336465),(662,1040432681274704047),(663,4501487472134567878682),(664,122060086124691),(668,102264984453263),(680,74959156763271189135605788),(681,37783433377478933802876977),(682,302093037066671931799896522784),(683,475425195744571289917301653552),(684,47153420203775101304569884),(685,770182610449481754),(687,4612235524110098636859),(689,95662813700128),(695,136905506963639),(696,1053968769527701568),(697,83018429882400),(699,8191291231262275493920),(700,8485961676806473244704),(702,136904701403248),(705,8892384612848361922736),(707,75264524655602621618708605),(708,1121502422705086609),(709,563017031416119388),(710,9187564034977158324398),(716,10201554968),(717,1085463728873414795),(720,864775251229229120),(729,70374046408736),(731,8855473078960781180990),(732,37783396511001936975593504),(733,9187559539074045165721),(734,37783433413497283649437728),(736,124801751048234),(737,30238717460505),(738,614088986368912060159487696958),(740,1117025762320244814),(742,106115422879904),(749,6862837382493355065376),(752,1116998271174115361),(753,136903694672038),(754,1990891),(762,1826939),(763,7600896290027339202592),(764,113259563843727),(772,999912930488664206),(782,113810661818503),(783,1040455772629549230),(784,8670969627573507973259),(785,316949525984201681319196098589),(786,15704531050),(787,4462667441652123926058495919726737),(788,8389263392),(789,14351864145614343323654),(790,563012083009683516),(791,14499438098204019736582),(792,10469998625),(793,1747451633954258978),(794,14942159955973048975366),(795,15089733908562725388294),(796,1842027226129039394),(797,16241279009),(798,122059884716167),(799,118761148833927),(800,14462490561363849658374),(801,3318039),(802,1769969632091111458),(803,62128581632032),(804,4612235521361185693788),(805,297135835857880420980431011864),(806,66526628143177),(807,58639802157849682434678950),(808,3186983),(809,3350823),(810,3186987),(811,2596450523211174949995458282774560),(812,127007485026336),(813,118761216139399),(814,579425762190568947732821926026),(815,70376932425838),(817,30238314774542),(818,58033752292059892903313430),(820,3350845),(821,80273610948643),(822,508942495175229478),(823,3187015),(824,14647165200672710262850),(825,4206317070399232958482),(826,544971293066715168),(827,15052993570294320398402),(828,80273610948709),(829,4722915988552020713534),(831,123),(833,1035908187906162790),(835,43433863626774),(836,1085484072456175761),(837,43985767284783),(838,1089951383434608754),(839,1080944184179867760),(840,284756435575684562473986506758),(841,12885663808),(843,136905506881689),(844,123615579938415747535069194),(845,277331515939597768003812868140),(846,702641815480746012),(847,1035941176476033082),(848,1427417854162581457445396562946634865632149570),(849,927827290380312637),(850,1116972981198831736),(851,1053922586415644778),(852,657604719695413264),(853,562985691509096496),(855,549710664971540758177021583410),(856,1035913683047817277),(857,126456052023415),(861,15571148995),(864,1080943082922696719),(871,136902151200944),(872,8117432186925086769185),(877,113811735560327),(880,8191291231262276436107),(888,136351723749409),(901,999917877821104281),(905,544971292731129894),(913,119309226336310),(914,8486434621845811880075),(916,4612231019407604146208),(917,72544183090809514660061227),(918,136352327729185),(919,999912929817378960),(920,79172421263441),(921,4787230567801684267853193982386351),(922,797195961876471822),(924,68727597850732),(925,4612231017211802542168),(939,116010826260627),(959,69517404051404735983771680),(961,4362559502),(962,1080992558731542542),(964,73148535414801652954251378),(1001,1080969473349263407),(1002,58034195288669679358836796),(1003,131956832059503),(1004,121510599205058),(1005,131953878499355),(1006,8670969628123867521163),(1008,1117019161626460249),(1009,34088820146198),(1010,1116994970222862358),(1011,1117024659184681049),(1012,72846414743941933497237679),(1013,8670969627573977489550),(1014,8191286726563405881489),(1015,8486475147094625820822),(1016,9150666030035837517881),(1017,119310703411353),(1019,5906235457),(1020,126456320278555),(1021,68727664689226),(1022,35736275566606),(1023,1058449279075868826),(1024,43434870259729),(1026,55312857545690234961002522),(1027,4722911482203211235383),(1029,119311240405195),(1030,8191331766408306016398),(1031,954878033860771985),(1032,7822351843989569159307),(1034,463901001410535466),(1035,131957099815024),(1036,828762948495417479),(1037,508942495779250208),(1038,8855301932278463569979),(1039,7637825841060530741382),(1042,13825482830),(1043,1040455772025577647),(1044,999911280751091847),(1045,131957100691567),(1047,8389328928),(1048,136354878374007),(1049,873799495061684358),(1053,133055471313042),(1054,14899937475),(1055,1089999768120721472),(1056,999917878827737235),(1058,96768768565387),(1059,4464404833901102759953),(1060,279253415614423054),(1061,3691192334),(1062,1058470170803527855),(1063,68723839295544),(1064,559606930624056423382736355374),(1065,136904768422041),(1066,67078129041473),(1067,4722659249834732945440),(1068,1917051),(1069,80273610948732),(1070,864771402066083904),(1071,837749804301860922),(1072,873801142584434822),(1073,127007553347786),(1074,1040432131049119914),(1075,1117005969500332110),(1076,819735405792378934),(1077,1040432131183337622),(1078,136905573728409),(1079,563008782595481629),(1080,563016481593065532),(1081,14315123807345938333762),(1082,1080977173152391232),(1083,1035930181091385402),(1084,102265050628110),(1085,1058448728581857446),(1086,14899765398),(1087,62128313196576),(1089,1117025761380720704),(1090,1116998272918937664),(1091,1085473625686343855),(1092,1094504467595583658),(1094,1121524408642306150),(1095,7600923345158597246998),(1097,9150449851752139046976),(1099,1035941176207663182),(1100,15704998011),(1103,999917877820973194),(1104,1040432130981970062),(1106,113262180917326),(1107,1053928081825734717),(1108,927847088032440384),(1109,70730351734161475378430087),(1110,15503745190),(1111,999881590447358086),(1112,927821796849270862),(1113,4722915985253485469751),(1114,932347939015483531),(1115,495422350444249102),(1117,62128312811537),(1118,1117025214578606256),(1119,131957099716711),(1121,1126003273486491818),(1122,133603280773274),(1123,1035927981665935530),(1124,132505715417264),(1125,72543740508641409404895374),(1126,131957100232815),(1127,72544220182542367950495883),(1128,131955691233424),(1129,8634076139426088599690),(1130,8523395675534191108231),(1132,68727396483134),(1133,517946946456313882),(1136,137451504345242),(1137,126457662636143),(1138,35667554709024130031992854),(1139,8486502191785020342472),(1140,33249407921889691792883726),(1142,3549773293393632533466952254095386),(1143,264949393987743655112111964166),(1145,837755296758890518),(1146,4685689757393953524971057843757088),(1147,15705071739),(1149,309521886523486868735772811319),(1150,136905506881729),(1151,6530723898583773839392),(1152,571996609764109536384279568406),(1154,1116998272919207993),(1156,1085484072456282306),(1158,1126029114626760843),(1159,9224430507023834407051),(1160,508963386433069073),(1161,1080990366889271354),(1163,96216797241383),(1164,1058448728581857422),(1165,1116999922856960055),(1166,36876591447815424003498039),(1167,531460493849018393),(1168,545000429789265945),(1169,7785075503138874343474),(1174,107215268880409),(1176,999917878425231510),(1177,127007486197902),(1178,7084252354570109820987),(1179,1116994970424639603),(1180,8670969627573507727499),(1184,138003206168711),(1185,78619242397722),(1186,531455546046693398),(1187,1049465170840576134),(1188,102816686727315),(1190,7084387452663326171179),(1191,9150675063626660593871),(1192,16712007896),(1193,481918149437243418),(1194,4243233079294842822703),(1195,9187577558973267247304),(1196,7084234306636160098336),(1197,837748698682490902),(1198,72845971941027068830597314),(1199,684627416971264024),(1200,12953452704),(1202,1094477526070542490),(1203,78619443912729),(1204,102816686727334),(1205,1572993),(1206,8523368653385798639754),(1207,122059885191318),(1209,1094498968359362743),(1210,101167351906451),(1211,562985691509047322),(1212,8634076139426088566799),(1213,563017031550353470),(1214,127007620407462),(1215,4464404833902378016800),(1216,15906717917),(1217,9003002016999626956948),(1218,62127709175822),(1219,8929061863882639147040),(1220,1121528813870252208),(1221,32437740716054),(1222,3959685142),(1224,6174621755),(1225,7181295645),(1226,1085496168627806416),(1227,58830449401898),(1230,355818457570426897),(1231,7084252354572995649600),(1232,842274847090622618),(1233,8523368653385798598790),(1234,16309272763),(1235,7600900817820719300686),(1236,127007687565462),(1237,8389214234),(1238,4722915986902551584815),(1241,127007485812883),(1242,136905506832571),(1243,137455262777554),(1244,134706416476306),(1245,752161614132011022),(1246,495439394686246926),(1247,127008761045127),(1248,355818457570394129),(1251,127008090243279),(1252,9187577545775973195927),(1254,1121528813870399686),(1255,7084373966059203543104),(1256,15772401851),(1257,517946396499173401),(1258,16309379294),(1259,66525755678752),(1262,616567892008640794358029500486),(1263,1094478076094857386),(1264,1121528813870244045),(1266,1121530463808970968),(1267,1117024664419237999),(1268,2048207),(1271,869297544769020057),(1272,517946946456272922),(1273,55616491349509745386070151),(1274,576496490458308633),(1275,78619242397718),(1276,62265435576232444986613802),(1277,68726926540880),(1279,279236922268852238),(1280,9150666051479267909830),(1282,66496823744058005491163275),(1283,355818457100632081),(1284,563017027993165874),(1285,999913480378728583),(1287,109408588267599),(1288,8191286724913869807751),(1289,61662374857708949526962312),(1291,7600923351761035984928),(1292,6174687291),(1293,8892384612848294699153),(1294,15052993573043099418649),(1296,114906146398278),(1297,74961592125354319019557047),(1298,69823805010981830958432430),(1300,1080977167783157775),(1301,4722915986902551945278),(1302,8892389111500119351435),(1303,1126036812349587639),(1305,4353949547791953354777),(1306,9150666051479267770566),(1307,131954281152600),(1308,58827831918639),(1310,109408990912586),(1312,1121528814205984976),(1313,136905372786883),(1314,127007485706263),(1318,1818747),(1319,58035154474294176209395738),(1320,66526359715872),(1321,4464404833902377828377),(1322,1040450825162973326),(1326,1121508470824648888),(1327,50583440990240),(1328,16241279069),(1329,1058442681200550027),(1330,9150670554527931367600),(1331,576525630670757950),(1332,132505983885488),(1335,562985691509030944),(1339,123615579938415747535069190),(1341,8634076139976448901318),(1343,123617277192009961460531234),(1344,34086336995342),(1345,9187573055923462799573),(1346,68726658031645),(1347,62127709175825),(1349,128654538793103),(1350,74962367014719950362837190),(1351,596758433233301061579059953696),(1352,106115422748825),(1353,7084247865269100265536),(1354,4722915988552020377655),(1355,34088014757905),(1356,1004403330808021039),(1357,576523981403512894),(1358,116009685147786),(1359,927845439637143580),(1363,50583038287901),(1364,4612194984015327404091),(1365,563016481592844317),(1366,4722915986902954401854),(1367,7158129430352400441490),(1369,1117021360918298703),(1370,1117021362663121002),(1372,136904768413846),(1373,837749804301860987),(1374,576525631207882811),(1375,58829241442374),(1376,1117024664487215270),(1377,4501523500381562552346),(1378,1117019164310954048),(1379,136903694680181),(1380,8389279773),(1381,8634112134683976319087),(1382,100617059221639),(1384,56825417187133273766772810),(1385,8191327228718113062986),(1386,65289410557456870878118033),(1389,9261265442876794044442),(1391,114363102445710),(1392,1089993170111594694),(1393,1085473625686147217),(1394,127558852821199),(1395,16712007869),(1397,137451504222362),(1399,62127708831773),(1400,107212048482320),(1401,8855495625551522644155),(1402,1089998118316605641),(1404,1572927),(1405,73148683092340885102649482),(1410,12282282134),(1412,119311173279886),(1413,136905574121529),(1414,136903761952962),(1415,14563278913),(1416,136355549880537),(1418,136905372786904),(1419,136905372664009),(1420,549472143847800861),(1423,1130473883133919294),(1425,102816619479187),(1429,7969714102104837218440),(1430,1004405533523026074),(1432,3959685134),(1433,9150512907648506642489),(1434,136905506881719),(1436,126454038577185),(1437,35737282199569),(1438,1121529914053157080),(1440,292768062384513038),(1441,121510599155912),(1442,932325396946477102),(1443,1094496769738727571),(1444,1085497266461343889),(1445,545000433883217976),(1446,62128581246993),(1447,34088820064270),(1448,75264524655613069059784898),(1449,66496823744058005826723980),(1450,12214575158),(1451,1053955574717079606),(1453,1117006520397512823),(1456,70374113148957),(1457,9224241334398605303962),(1458,68727597170713),(1459,1094503917571096746),(1460,579423041480217957366827696266),(1461,113809520967815),(1463,433330398336668531378723717152),(1464,355818458577109018),(1465,136902151209136),(1466,15704342621),(1467,14905419607257471377442),(1468,576523981604839483),(1469,8670969627573977735313),(1470,1085489020795371696),(1471,105565598990369),(1473,1040445325121503367),(1475,927841586246377526),(1476,1126033512673779925),(1477,1085463728873414798),(1479,8191286724913870004363),(1480,8486322025257252274310),(1481,896312544523829383),(1483,1085463728604979342),(1485,70730351734181270345859210),(1486,8670987641421523443850),(1487,12953297049),(1488,4612231018861271253048),(1489,990894733097410707),(1490,79173159346191),(1491,136905506963643),(1492,1126003273486385299),(1493,4464643554371321651225),(1494,544755278406032920444406988938),(1496,34087008182286),(1498,1126029112546640046),(1499,1121528264047395016),(1501,4722915986902551609391),(1502,873796744135131270),(1503,8486502188486216564870),(1504,1085473625686270105),(1506,1126002722925133963),(1507,1040432681274695830),(1508,6161743979463571816470),(1509,8523413684433464967302),(1511,75566534713553545852207242),(1512,127008761307302),(1514,8523413689381267292294),(1515,563008782595235866),(1516,1130512370671730834),(1517,12885418031),(1518,127558852665510),(1519,102265051127866),(1521,127008760782983),(1524,1121528813870399654),(1525,1130528314731618442),(1526,9597100091),(1529,355818458577109014),(1530,43433863675930),(1531,1040455773703159959),(1532,12886081569),(1533,1121529362283692178),(1534,8389558332),(1535,7084342435913606955041),(1538,75565021909394468820607146),(1539,1053968768856678506),(1540,9150666051479267631279),(1541,8929264576999940276363),(1542,132506856521904),(1543,576511335140163601),(1544,68726658031642),(1545,137451504345258),(1546,131955220938833),(1547,1278045),(1549,58034896359533268515733537),(1551,1004408282301333551),(1552,100617260753031),(1553,68727664689178),(1557,7181295633),(1559,106115422945440),(1561,68727396483131),(1564,121505699700874),(1566,4501501009324950544426),(1567,123615100178949695544115210),(1569,1040445325188653191),(1570,9261310487122358526118),(1573,828762948562706567),(1575,6789226075725338370219),(1576,134705141211275),(1583,869298093920813089),(1587,599232500440079157037668876488),(1588,131957033476281),(1592,2031745),(1594,136355549880529),(1596,8597218681173656813710),(1597,5503410205),(1598,128651182596171),(1600,999917874935152787),(1602,96768768655499),(1606,1080977172481056822),(1607,1035941176878686272),(1611,4160987158),(1612,68723436568605),(1613,7969822190145430036616),(1614,927841582420713487),(1615,105565599522880),(1616,43433863675926),(1618,563016481593212990),(1620,869298093920854161),(1622,136905439699145),(1625,128106460790951),(1628,1053944579198673062),(1630,1117025214444388528),(1631,9261323982526869790862),(1632,4160987150),(1635,101167351849095),(1637,12953190433),(1641,132504104591520),(1642,1121530463808970936),(1643,101167352037523),(1645,1085496168627699853),(1647,9150512885655724359712),(1648,819740354534367366),(1651,8670843516337842946223),(1653,842273747042017419),(1654,8670811983992216232071),(1655,1094478076094898346),(1657,10133921824),(1658,102816686727318),(1664,1040432681274720431),(1666,1121528813870375063),(1667,136905574121665),(1668,819743103312715800),(1669,8855473063568490938479),(1670,37783433413509929845137437),(1674,549472143847800858),(1675,128658296397871),(1677,9187564043226314096814),(1678,486447588594638895),(1681,58830046748731),(1682,8486322025807343607942),(1683,12886179873),(1686,113262583201825),(1687,8633913996085943459883),(1690,126456722931745),(1692,128655746220065),(1693,4058747597217511890961),(1695,3959808017),(1697,131957100494959),(1699,106662896787594),(1700,136901614035083),(1702,43434669105174),(1704,576527830432464955),(1706,8633940975902601445424),(1707,128656685785135),(1708,869298093920878737),(1709,16779206851),(1712,279249017567920145),(1713,9597050912),(1714,562985691509030929),(1715,1126003273486254227),(1717,13623853115),(1718,999913480378695695),(1719,70729761370772379223457818),(1720,842269899086766219),(1721,932341891634380939),(1722,102265050841121),(1724,797205857883873336),(1725,562985691509096480),(1731,4612230989720387510304),(1732,14351864157160289263626),(1733,15704481907),(1734,132504104444049),(1735,16644006008),(1736,132504104624303),(1739,864771402066083873),(1740,4612194960923368480800),(1742,105563586011200),(1744,4058639514674678546470),(1745,14942159963120948363279),(1746,851243555451494426),(1748,105565599522849),(1749,68727597850684),(1752,32439284269081),(1753,576525630872313915),(1754,12685074598),(1755,43434669105184),(1757,1053944575707963435),(1758,864793391291850816),(1759,1089999766509469807),(1760,16643981405),(1762,8228094636420488208523),(1763,62871558931738411075223692),(1764,8855491048276226433056),(1765,932341891634348167),(1766,14563647520),(1768,66497856824778177679360139),(1769,1080993118353318063),(1771,136902150979741),(1773,13624123418),(1776,1982587),(1778,932341341542989959),(1782,9187527987483609186358),(1784,126457662529583),(1790,136904768495769),(1791,131955220668463),(1793,9664438288),(1794,10201727009),(1795,10470162465),(1797,7600558493665061101600),(1798,995410430440046736),(1800,136355146326136),(1802,1089999768120082543),(1803,576527827680362522),(1805,7600761199083632918560),(1806,1966209),(1808,12483518599),(1809,1094506666081501295),(1811,102266795638811),(1812,66498483964537087903039633),(1814,6789122481387425939592),(1815,8855491099955487432747),(1816,136351656673399),(1817,1085473625417654417),(1818,128658296504431),(1819,927843781712404495),(1820,101167352037529),(1822,1053968764628787306),(1826,16241868923),(1827,1117019163908300858),(1828,1116994974384054330),(1830,12886147105),(1831,1117024661198004336),(1833,102266796204086),(1834,10470228001),(1836,1117005967486820430),(1838,136351925075995),(1839,1116994972370542650),(1841,1085473625686122641),(1842,122608029384762),(1843,136349643407449),(1844,72846488427326089379152024),(1849,74961887160654662267519095),(1850,927843780974084118),(1853,68727060684832),(1854,62266763822870545299800096),(1858,1053955575388168256),(1860,12483264539),(1862,136355684073591),(1864,124806851911818),(1865,6862846396840844460054),(1870,1040445325389774995),(1872,1080990362393010288),(1875,1089997567486255182),(1879,106113140916257),(1881,1053968769125048378),(1882,1053968767111782428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d92118c2fb12a5 0x4bc09d87050616 0x310c12e868c864b 0x1e4467382ef1c2a) (w 0x184c192806b116a 0x4ec3b2812b032a 0x36fc19287fe866b 0x1ac09d8765066a)) (q (w 0x138a192c12b032a 0x1ffc17884c70426 0x1e2427343358c26 0x84c12e84c71b7e) (w 0xbc41778bc50ffe 0x4ec38287650616 0x654309806b025e 0x1ffa192c3250256))) (q (q (w 0x4ec38287650616 0x4ac1928e15025e 0x11ca192c19500d6 0xc94303863b14c2) (w 0xc960ca84ab0f46 0xcde1f2805711a5 0x30320a5c14b1439 0x32cc1f1446b89e6)) (q (w 0xc1c12544a18442 0x1286250856889af 0x1d9406ac13b01a9 0x764192863b005e) (w 0x131c192865c805f 0x1ac0ca8dbf1c2a 0x15a404381be8ad3 0x38546df806b005e)))) (q (q (q (w 0x14c4484402f832a 0x1ba42c183250f22 0x87c033874f1096 0x7146218d730d1a) (w 0x1f1c70a806b043a 0x6546df87c10a76 0x76406a402f805e 0x358c31d806b043e)) (q (w 0xc944e8863b0eca 0x17c44c3402f805e 0x1ac11f87790c2a 0xbc11283250c76) (w 0x1e8c31d832681ab 0x1f1c29e87b90a7e 0x91206ac19501aa 0x35606a83250276))) (q (q (w 0x9160df821717a1 0x1f1c1b788270a1d 0x1f046df8e150a76 0x65401780d5098e) (w 0x33b2017c32500d6 0x25ac4fa406b838e 0x304c68040d58646 0x6560f585f104ae)) (q (w 0x2d3a192c04d1525 0x3a40ca875500ca 0xa443588a100ce 0x6540f684d4832b) (w 0x65601481c50eda 0x1f436c89ff0d71 0x331c0748bbd01fe 0x1db4032826b160a))))) (q (q (q (q (w 0x19c0148195038a 0x273c58243279142 0xa419381ed04b2 0xa43938195038a) (w 0x71410a8cb8832b 0x9660148727032a 0x209c0e284510bc5 0xa43938195098e)) (q (w 0x1945fc87e2864f 0xc9c56085698482 0x9641108b0501d2 0x65426381c50eaa) (w 0x96612b80290e4e 0xc9e014876d0c9d 0x2b040fb85691909 0x21ac193875501d2))) (q (q (w 0x7140ca84c704b2 0x3402193c0290e4e 0xa439382590586 0x3fc7024259864e) (w 0x194043876f1382 0x90435c80e91142 0x8740ca84c71582 0xa439381c504b2)) (q (w 0x131c14c876d094e 0xa43938259032a 0x1dbc1f886b8864f 0x40442e808700fa) (w 0xa0419385b510a2 0xa64413836509a2 0x22840338195098e 0x13e4014872704b2)))) (q (q (q (w 0x21aa12cc0290e4e 0x21c42e82670202 0x96401487270112 0x1df40c7899e8533) (w 0x25946da82750046 0x1dbc2fc808d009e 0x63e0148021064a 0x1dd40c7825b10d5)) (q (w 0x71412c8299032a 0x34020c7c0290e4e 0x1c9c0c7829984b6 0x8820c7c02904b2) (w 0x1c9c0e2818f0496 0x25ac0e543258052 0x1ae4294876f0052 0xb0436c84590ef6))) (q (q (w 0x63c45083250532 0x1354014872704b2 0x1c9c0e2876d04b6 0x1dba0c7c02904b2) (w 0x76402b8933132e 0x1dd4748807d1142 0x2b0425b886b032a 0x96c68082c3038a)) (q (w 0xa4393824104b2 0x99c26a41cb831e 0x72c642841310ba 0x1c9c0e28259031e) (w 0x21720c7c0290eda 0x72e01481030202 0x16fa133c53f0dcd 0x14ba192c5970c2e)))))) (q (q (q (q (q (w 0x8fc606432785f6 0xb1e1af82c687e3 0x15d2253c36f0885 0x93c43888db090e) (w 0x121e2ef85ab0b2e 0xf561ea84ad0919 0x12b6249849510e5 0x1bb21c5c38b0dc5)) (q (w 0x150436945298c36 0x14be5718d590dce 0xba2b4c9d5005d 0x1b43a24145828a) (w 0x1b43d245758d6a 0xd3c42645818d96 0x624365458f86a6 0x185e30d8dba8bbf))) (q (q (w 0x6dc0dd825111dd 0x180c2ff82950526 0x31c422a896a836f 0x277c01741bb8c2e) (w 0xba128c1b7049a 0x186c3de44558bde 0x18ee30d87968c33 0xba327c61b0f65)) (q (w 0x191434a4667934a 0x255425c81d706ce 0x6dc68d87bd037a 0x18042ff802f098e) (w 0x76c0d582010052 0x193c2da854f0c4a 0x26d20dbc96b1c3a 0x335468d84c70afe)))) (q (q (q (w 0x75e4b58c710052 0x18ec5d3861b036d 0x31c410081d7097e 0xa4a0dbce1d0c2e) (w 0x6dc155833304a2 0x25ac31286030bfe 0x76430b863b0c9e 0x186c36641b78376)) (q (w 0xa430d87528377 0x134c01741db92d6 0x118c25f8365174e 0x11fc0eb84e9111a) (w 0x1bb4168800310a6 0x31c42a7896b0c02 0x6dc07780e90c36 0x8043128e1d03b6))) (q (q (w 0xc1c4b541b78c2e 0x94630d876883af 0x13cc68d8253098d 0x2dcc63842538052) (w 0x186c384429392d6 0xa4c11288148667 0x25aa149c1db036e 0x2c64199425384a6)) (q (w 0x17f4183830d04a2 0x1864149896b05ea 0x6dc1008c7104a6 0x94e2c9802e836f) (w 0x3872149c6bb0f0d 0x60419041b7836e 0xc861218b488303 0x942199c2cd12d5))))) (q (q (q (q (w 0x34ec30c436791ca 0x14a40c081da89a7 0xcec12181bb10a6 0x6064b5833304f6) (w 0x18040c084f309a5 0x90c0dd822503b6 0x25ac199827b0676 0x10545f988248303)) (q (w 0x6ee4b586030956 0x17fc0dd89d106cd 0x335430c81bd0c06 0x604199886d03b6) (w 0x179401741bb836e 0x6de0db81bb0487 0x76c43680ef0a51 0x38740db81810666))) (q (q (w 0xa4463418198e2 0x180c0c080bd047e 0x212429441b792d6 0x6dc27984d9033a) (w 0x87c0338c7102ee 0x180c0c080bd047e 0x67618781db12d6 0x31c40ce83330681)) (q (w 0x60405e896b047e 0x1fa20cece1d0c06 0x275411f81670bde 0xa400f8e1d0c2a) (w 0x25ac3018181017a 0xb5412841b798e2 0x76c19d82f503ae 0x31c44b585fd0666)))) (q (q (q (w 0x6dc017819d03b2 0x67411f8e1c833b 0x180c4b58181017a 0x1a9402a8b8e8303) (w 0x6764d984ab06de 0xdc404481eb066d 0x18746f241b78956 0x18420dbc089036e)) (q (w 0x6dc71041bb8302 0x2a6c4e887c2836f 0x5b44d2802f0302 0x6743dd84ab079a) (w 0x2e0c0ce41d78012 0x2a6c42687c2833b 0x1544d2802f098a 0x6043dd83cd02da))) (q (q (w 0x76c0db86a483b7 0x5b44fb419d833a 0x5b45b741b7879a 0xc1c3bd82f5079a) (w 0x230a0edc1b70302 0x1eec2a187c30be2 0xf340b686111142 0x9460c081db0cfe)) (q (w 0x1a940eb826305d5 0x76c12880870112 0x6dc5e4822284a3 0x9443a883cd02da) (w 0x6de0ed82eb049a 0x76e04488ab1bc9 0x4ac1e6816d02dd 0x5b458f41b7836e))))))) (q (q (q (q (q (q (w 0x17c42e24251879a 0x6042eb83cd02da 0x9460c0825084c7 0x17c4309836f11a5) (w 0x14c4484858285ab 0x3a407786eb048a 0x14ec0c387c9036e 0xb5404282510d96)) (q (w 0xb843bd8d010ea2 0x184c0068795060e 0x100c2f884c70f86 0x6de13187bb03ae) (w 0x6dc1758bbd1d39 0x243ca82630f76 0x26820dbc1d7001a 0x2bac0eb81b704ba))) (q (q (w 0x12ac0ce41b783ae 0x91657581b7033b 0x1eea0edc1db0d49 0x6041e6816d1536) (w 0xf8c2b08c7484a3 0x35cc128836f09c2 0x1f0c26381db010e 0x184c2f785f1005e)) (q (w 0x3a320dbc1b7048a 0x2baa0edc9651142 0x76c122c3c70bde 0x1a92128c1b7010e) (w 0x20c41e38b830806 0x1a92131c251036e 0x3a3404481c51646 0x944131896503b6)))) (q (q (q (w 0x75c0ce41b7836e 0x2d9c559419d836e 0x6743d288a1078e 0x6de02a813f009a) (w 0x1dec17a88ff1089 0x3a340148cef0de2 0x60430681b71062 0x1a940808446836f)) (q (w 0x20c474682651842 0x1a9412b8c208203 0x6dc08081c51646 0x12ec1e341b7833a) (w 0x36d417541b7836e 0x9140db81c504ae 0x39cc41841d7836e 0x6ea0dbc1b703ae))) (q (q (w 0x60432f41d79c22 0x91642c865e83b7 0x6dc29f8d8f0c21 0x2be40f5819d0f4a) (w 0x250c5c542518302 0x2be42f082510f92 0x339a128c12b03d6 0x1e54128823d060e)) (q (w 0x1bac0778a0684a3 0x49618f8b11024a 0x3644131cb410ef5 0x99409284e484cb) (w 0x1b2c099819d0f4a 0x1d4418f85f11826 0x49612b81eb04de 0x7ac0ce825f15f5))))) (q (q (q (q (w 0x204012801d024a 0x33467386a5042e 0x4ac3ca806705be 0x2aba00ec26d009a) (w 0x6743ca85f909ae 0x7ac00e82ed04da 0x4f4128401d8be2 0x13400e80810d4a)) (q (w 0x2184128401d84da 0x9613687950102 0x17e4557823f04c5 0x19c00e80250d96) (w 0x7ac095819d0f2a 0x1d4200ec0bf04da 0x9618f8af90052 0x496040807d0d49))) (q (q (w 0x4c08085c1137d 0x1e540db81d903d2 0x17e43d2801d0f86 0x10bc01281d70122) (w 0x6045334091803a 0x75e59183c68203 0x75c2f785c104d1 0x1e940db81d90432)) (q (w 0x1b2c092801d0f86 0x10bc01286110122 0x2460c0801d1c22 0x67410c803503ad) (w 0x24404380890d4a 0x6de01a8090824b 0x1f0c5e88a2b0f75 0x21640ce8219004a)))) (q (q (q (w 0x6dc26381250122 0x2e8a00ec181003a 0xc2c06e815b1872 0x17340bd4025827a) (w 0x1dca012c177004a 0x140a048cc1f031e 0x7b405141258302 0x1e9c0d6875a82f7)) (q (w 0x1b620ebcb71036f 0x375c72a42178316 0x8f4241425182ee 0x9160c0824484c7) (w 0x25da132c0bf1559 0x2fc4ce42d5849e 0x9960c0826485bf 0xba170c1811165))) (q (q (w 0x60455e430f9112 0x17b426082388667 0xd0603c87808473 0x2a521b3c2471695) (w 0x96c01744038302 0x97e12f802e84b7 0xba20ac59f005d 0x17b401744478b22)) (q (w 0x12ee260802e8907 0x131a260c56d0b49 0x161401744c78ada 0xcbe0c0832e89a7) (w 0x1092194c1810651 0x60425a44258ada 0x12c60c084b0896b 0xba26bc1810b7d)))))) (q (q (q (q (q (w 0x108c017441f883e 0x140e2bd802e8847 0x12ca294c1810bf5 0x60425744b38302) (w 0x15ee2b685f2895f 0xcaa2bfc59d005d 0x60442b432b8302 0x16462b688828b0b)) (q (w 0xba262c56d0989 0x15b4570459392e6 0x167e541802e8b3b 0xba2d2c1811aa1) (w 0x15b457a41ff83fe 0x17060c086a08b7f 0xba2e2cb47005d 0x6045bc45e1966a))) (q (q (w 0x17b6546802e8bcb 0x32b22f7cb89005d 0x6046d945f38ada 0x17f66ad802e8bf7) (w 0xba2ffc9b7005d 0x6045b04601945e 0x18365b3802e8c07 0x385a218c1810861)) (q (w 0x388c01746118302 0x18660c08a988c2f 0x3a3230dc1810cf5 0x15b44a7461d8ada) (w 0x18ee2b68ea68c4b 0x39122e4c56d0b91 0x60466f46458ada 0x197e2b6883e8c9f)))) (q (q (q (w 0x147a147c56d051d 0x15b41b6451f8ada 0x3960c080e486db 0xf1a33dc18111e9) (w 0x60460743c78ada 0x8e011802e8d1b 0xba0a4c1810291 0x15b41234695967a)) (q (w 0x16ce0c085b2848f 0xc5205ac1810169 0x15b463343158302 0x1a9647e802e8d43) (w 0x188a35fc181100d 0x116401746238302 0x1b262b68de088b3 0xba369c56d17f5))) (q (q (w 0x15b441d41ef83de 0x1bc62b68c0a8dd3 0xba37cc56d1371 0x454017456f8ade) (w 0xd601a802e822b 0xba382c1811c35 0x6041c2471d918a 0x1c9e0c089ac870b)) (q (w 0xba0a7c56d029d 0x60413c401f803e 0xcb6196802e84f3 0x562134c269005d) (w 0x60411641598ada 0x13b6276802e845b 0x5f2054c1810151 0x60432b417d8302))))) (q (q (q (q (w 0x13c60c084f08caf 0xba2acc1810ab1 0x13f4017436986d2 0x6060c08bba89fb) (w 0xba0b3c167005d 0x15b419a41f183e2 0x9662b68258866b 0xba14cc299005d)) (q (w 0x8e401746978d2e 0x8e62b68366805f 0x1d8a1b3c61d003d 0x16b40dd456d903a) (w 0x1d0611f80368e6f 0x6ea3a7cc170961 0x13cc1bd47658b5e 0xabc195476b9a86))) (q (q (w 0x1e2641786ec8ef3 0x1d823c7c3e70965 0x6ea3c8c75b0a8a 0x4043a247938d92) (w 0x1ebe0298dd08f47 0xdec3dcc16d0375 0x149461e47c18c76 0x34923e3c1d90bae)) (q (w 0x1f360038029047e 0x144c3e0837b0f8d 0x38f40ed47c18bae 0x100a3e3c5d706f6) (w 0x1f1a3e7c0bf0bae 0x1f0a3e0c5130f82 0x131c3a58d1b0f9e 0x9d40bc8ca08f8f)))) (q (q (q (w 0xaa415080e901fe 0x36820bcc0290f3e 0x355c3e38179036a 0xb8c17381e9017a) (w 0x15ec4c08535017e 0x1e7c3e081d900a6 0x71426a41798a26 0xaa606e81628543)) (q (w 0x6443ba82b11741 0x2fa427487c30b2e 0x1f1429a84c709c6 0xb9c150874b0b5e) (w 0x1e2c0bc81f503ee 0x162a3e3c5130f82 0x1f0c2cb82a90536 0x84c0e3801308d6))) (q (q (w 0x14d43e283c90f8e 0xba417189810a6e 0x175c0bc81f703ea 0x144c3c587c10a4a) (w 0x2fa4109846a82f3 0xc0618084e28f8f 0x58a3e7c5130af5 0x4043ad40e781ce)) (q (w 0x1fa623f81048fbf 0x6ea3fac5d70375 0xf1c05f80bd1aae 0x1f0426385d71a36) (w 0x144c3e7853503d2 0x16342288ab89007 0x163627989cd0586 0x183e30785470179)))))))) (q (q (q (q (q (q (q (w 0x1fd2403c0bf0179 0x20264038bdb0c1e 0x183c4048c3d0b91 0x14d440180290b1a) (w 0x14942eb87cf03d2 0x1f0428984c703b2 0xf1c3fa458d82f2 0xd6417382a10f8e)) (q (w 0x14d43e084c703ea 0x144c2c681f70a6e 0x165c5998ba08f9f 0x1f3c2208545085e) (w 0xa843e383c702f2 0xc041ac84e905ce 0x14d43e084c703ea 0x144c2c681f70a6e))) (q (q (w 0x10bc2cb838482f3 0xcec15581bb0882 0xf1c1e085d702f2 0x157417382a10f8e) (w 0x131c0fa830106b2 0xb8c29b85350f82 0x2fc289858d03ee 0x1d6c3c88c3c82f3)) (q (w 0x35e465c42a18ec2 0xc0610081c5031e 0x9046938a6f142d 0x14d41808cbd044a) (w 0x260413a87af0542 0x11540fb81f304e6 0x14940ec851302f2 0x21bc37b43018bae)))) (q (q (q (w 0x4021c2c7750ede 0x126c14d86fb029a 0xe1409485290937 0x9d43d782a10602) (w 0x7dc05f82731302 0x764289817908aa 0x1222180c5d70a4a 0x105c17ccaa705f2)) (q (w 0x126c64284db088e 0xa43e6823f07e2 0x14942eb82a10602 0x9dc05f853503b2) (w 0x260413a87af04d6 0x144c0f9827303ee 0x142a150c17908aa 0x11043e287a718fa))) (q (q (w 0x76429285d70542 0x96c62742a18a26 0x11540f98299197a 0x1d2a12dc5130a6a) (w 0x1aac3b743018f46 0xe166aa81010f4e 0x2fc1c287df0ec1 0x2ad461e8866870b)) (q (w 0x1aac74243f18c16 0x3a12244c225047e 0x1b7c17a82fb1782 0xa5422980ef1a2a) (w 0x1e440ec85d7036a 0x126c2448cb88937 0x2fc29a81f30202 0x5e422084550f22))))) (q (q (q (q (w 0x12240f9449b8a26 0x110422a87910a6a 0x1dd2244c51302f2 0x1b9417a82fb1782) (w 0xa5409d80ef1a2a 0x126c2448c85036a 0x6ec18087910882 0x76429285d707e2)) (q (w 0x144c0fb853503e6 0xa8412d8455017e 0x4043ba429582f2 0x4044fc44899666) (w 0xa6c17c449b8fbe 0x111c20b849b0ec2 0x136c6c8827b061a 0x7646428c0d039e))) (q (q (w 0x7dc003853503e6 0x115405f82f50a26 0x221c11f85d702f2 0x7cc18082b10912) (w 0x115405f85130a6a 0x5e414a82ab04b6 0x76429285d707e2 0xa54155825b0a26)) (q (w 0xaac150429582f2 0x4040c6875104b6 0xa543d287c30ece 0x115405f85130a6a) (w 0x12fc2b7425b82f2 0xe22150c459052b 0xbe62798cd515ce 0x2e5c1128d650d69)))) (q (q (q (w 0x1f340e7873f1972 0x1d1443786f305f2 0x26040c687530e96 0x13c0248053000e) (w 0x7cc150841503ee 0x5e429a825b08aa 0xb3c14140498a26 0x11ac66a84670482)) (q (w 0x12443b87690d2a 0x11540f982a1082a 0x144c0bc853504b6 0x89415583848093) (w 0x13cc2358cd51a0e 0x14d412d8049082a 0xa0e289817908aa 0x8942ae8b0b0709))) (q (q (w 0xa0c3e681cf1972 0x10540fb80070092 0x96c22a81f30542 0x12628981790a6a) (w 0x940dd8bb11d69 0x26041e6816d0552 0x4c04280670792 0x135428282e305d2)) (q (w 0x85450582e70432 0x7dc22a81f507c2 0x184c1dd83ff09d6 0x144c024853706b2) (w 0x1154263865d0bae 0xffc27581f703ea 0x12428986130a6e 0x582012c5130a6a)))))) (q (q (q (q (q (w 0x1d8a024c0c3028e 0x5fc38041618bee 0x5d603b817482f3 0x12c20f9c64d0d21) (w 0x46c053425b88ce 0xb9e0bf86f28507 0xb9c0c58b9f0e7d 0xb9c0c286d485cf)) (q (w 0xc060bb896085f3 0x1d4a1c2c3cd0f71 0xe2610482ab1af6 0x12ca1e4c18d1c91) (w 0x12641c743f197be 0x111e68b81ba871f 0x2c00780111b2d 0x12266658bf888d7))) (q (q (w 0x126e005800f1b2d 0x1a72275c0111425 0x624354450b82fe 0xc7e18f87648a27) (w 0xa4684852f0375 0x14de1f384b48a5f 0x16363a982f91b99 0x1d8a2ebc24109b1)) (q (w 0xf3c4fd45f78a7e 0x193629f874c879f 0xa4e1ab84ff0525 0xc5227fcc1f031d) (w 0x13245ce465d81d2 0xc5c3d2406b80d6 0x1aa62c78ce6862f 0x1df2355c7d50ef9)))) (q (q (q (w 0xf6a3b2c129126a 0x4ec46d43db872e 0x115400f86148f47 0x1ee625482b68f5f) (w 0x214a081c1031599 0x65c5a647c18592 0x2fe403f8d96832f 0x255c4e486f08f9b)) (q (w 0xb1c408895c8f9f 0x203c1ef42c78956 0x12ac1f247d580fe 0x21740c1895e8fbf) (w 0x5b43ef806700fe 0xa406580e9079a 0x60e07f844b0c7e 0x18fc0658351103d))) (q (q (w 0x2fe40ab47f58896 0xf340b687f5017a 0x19c0c1802901d2 0x199a0abc4ab07ca) (w 0x1b0c2a5895b0e6e 0x2cec33f83cd02da 0xf340b686650956 0x5b433241838052)) (q (w 0x3a40148bf9079a 0x1bc44be83688ccb 0x1b4c52986ca86d3 0x256c33382eb05ea) (w 0xa7c59d829d0d5a 0x15c02a866506d2 0xf340b681831346 0xf8c0148bf906a2))))) (q (q (q (q (w 0x112c31f80ff02ae 0x60e25580e90196 0x1d7c2d6856f1c8d 0xa45fc898d040a) (w 0x174c07242058cfe 0x81433386f9053f 0xa7425f83e318f2 0x15c02a88a10446)) (q (w 0x18fc1a880130746 0x60c05e80cb0896 0x3a4255815702da 0x11d40724205879a) (w 0x228414e82051056 0xe8c02b80550446 0x18240c180bd0026 0x55c1a883cd02da))) (q (q (w 0x32c255844b0c7e 0x1443fe885c8307 0x3a45fc818300ce 0x112c31f80290196) (w 0x16b4054418382ae 0x18fc1a88012840b 0x1d7a23ac0cb0896 0x392102c763040a)) (q (w 0x10141b4843912ae 0xd441f1880f080e 0xa74225863f0956 0x11d402a818300fe) (w 0x13ec14f429d82ae 0xa7c3e78624853f 0x10e4225863f0956 0x101c202841f098e)))) (q (q (q (w 0x12ac1a883e3101e 0xe8c0c1807f053a 0x5ca0abc15700aa 0x55c00941839ada) (w 0x32c1a8844b0c7e 0x12c02a815c82af 0xa7e0cc8a04853b 0x1d520abc45702ad)) (q (w 0x1dea094c7650252 0x1e3c15243698fca 0x101660b84b2854b 0x3a22152c4970549) (w 0x10e6259816f092e 0x11d630a823f197d 0x11d40d38bad11e5 0x38140748133028e))) (q (q (w 0x32c0828021000e 0x3814074895a8267 0x234409980bd13a2 0x414010865b07ca) (w 0x32c0ab83cd02da 0x167421b843b06c2 0x12ac22584570486 0x51e0cd815c8267)) (q (w 0x2f431087e310bd 0xf340b684cb12b6 0x27dc1f2419b8956 0x132e1f3862888eb) (w 0xf940268045028d 0x2fe470385130746 0x3a409980fd0336 0x167421b843b0196))))))) (q (q (q (q (q (q (w 0x12ac22584570486 0x1361a88d46808b 0x5b40b782a51d11 0x4144e880e9079a) (w 0x12ac0658157009a 0x93c3fd87688267 0x2f459c81bd052e 0x2fac28c8de517a2)) (q (w 0x1b241e6816d0be2 0x1b5a0a3c3910b5e 0x51c30a419b830a 0x134082802107ca) (w 0x4cc0ab82f90196 0x115c2ce8361153a 0x105c12184ab0896 0x12ac022893901d2))) (q (q (w 0x1b04540404588ae 0x2a5c361404d8d8e 0x25b44be831a8267 0x115c2258443153a) (w 0x1afa0a3c4ab06a2 0xcdc6b941bd8b2e 0x12ac5ea850f010e 0xcdc5c842a5898e)) (q (w 0x227c15281d1010e 0x2f540e842a58956 0x18946a4886c83a3 0x110e01381d10e4a) (w 0x23cc693823d1ae5 0x15414f81d10886 0x234403f83e500ae 0x9c0828a7b054a)))) (q (q (q (w 0x3a41e6816d113e 0x131c06586f902ae 0x10dc21d8361008a 0x12ac22584570b3a) (w 0x5dc14e8d26804f 0x21c19b822280ab 0x15c22380bc80af 0x115c42c83cd02da)) (q (w 0x9c5e885050956 0x15e0ab8045098e 0x1a0c42f84b91239 0x12ac50841d18d4e) (w 0xa940e88868854b 0x216420b8057074e 0x115c2ce83610196 0x2f4428284ab0896))) (q (q (w 0x55c02284c7004e 0xf340b6847480af 0x16741b083a701d2 0x114255844b08ae) (w 0xc2404e833e83a3 0xf7c7028e551c9a 0x4c0bb802101fa 0x32c1a883a703a2)) (q (w 0x167421b843b06c2 0x114255844b08ae 0x345c1c2409d80ae 0x15c04e8725017a) (w 0x131c0138bd10a0a 0x21640ab83cd02da 0xd601a8027808a 0x16c0cc8dc70985))))) (q (q (q (q (w 0xd44407807f0faa 0xf340b6818280af 0x10e204ec4ab01d2 0x2741f383cd02da) (w 0xd622b80e9006a 0x62404ec1810d89 0x2e3c070829c8307 0x7440c180bc83a3)) (q (w 0xf340b6880f1c0e 0x107c02288590956 0x4141a88457004e 0xd40bb80cb000e) (w 0x244404e418382ae 0x74405e8133009a 0xf340b681771c0e 0x12c6e38362809b))) (q (q (w 0x12e03f87d5073e 0x3a40c184a7009a 0x11442c844b0956 0x115c013841f058e) (w 0x32c003810506a2 0x55c01a82f902ee 0x15c1cf84a4809b 0x1ada02bc3510faa)) (q (w 0x124402b81891432 0x9c20f8417009a 0x55c003810508ae 0x1c72026c0350196) (w 0x2fe47038309027e 0x12e407804a80af 0x185204ec1d510ed 0x177c16885d10a06)))) (q (q (q (w 0x2fe402b804d0b56 0xd40bb82f90096 0x32c1a88007020a 0x115c22584ab02ae) (w 0x3812025c027083e 0x5ca026c51301fa 0x1341e6816d12f2 0x115c25580cb01d2)) (q (w 0x2b7a026c04b008a 0xd44026880f08ae 0x2d8a02bc027083e 0x77c095885f08aa) (w 0x1a0c285831d0cc6 0x8454587cd0d4e 0x5b405e805700ce 0x11406580e9079a))) (q (q (w 0x9c20f804b028e 0x860ab803505f2 0x134010808511a5 0x115c25580450096) (w 0xb2c11e83388043 0x114423c880c804f 0x2e7c08240358956 0x8a022c029000e)) (q (w 0x1361b0804b884a 0x149402bc4970b15 0x4ce5ba84b08197 0x43a0a3c18d0b49) (w 0x1d61d8810d00ea 0x218c2b383bb0fe5 0x841aa410d894e 0x16bc00f4021938e)))))) (q (q (q (q (q (w 0x5b6586802082af 0xc2c354418393c2 0x75617d897e83a3 0x1fea14ec2cd0e81) (w 0x1cca152c349068e 0x17bc51242c78956 0x12ac24184bb0042 0x2241b8880c8673)) (q (w 0xd260448b6a868f 0x16f2152c2a50f2d 0x1f644314355892e 0x19fc15243858042) (w 0x7fc1e08af2854b 0x29dc59843b18976 0x3b4255876f09e2 0x1c443b8898d01d6))) (q (q (w 0xa943aa8e4d0db2 0x1cfc2d680908777 0x5c2048c157003e 0x30fa0abc0730272) (w 0x1a621efc2a501d6 0xf7c0b78173026a 0x1b6472684f102ae 0xa9403287110ee2)) (q (w 0x10e61858d6680cb 0x10ee22a85f1098d 0x18e2221c1510ec5 0x22a223c2270452) (w 0x24cc431828f080e 0x108406d428f8956 0x128c21b838281b7 0x10de49686dc8707)))) (q (q (q (w 0x112e05f89130375 0x1d343e481d50ec5 0x78a0eac7cb0eee 0x76a178c2f10872) (w 0x67c131445186f6 0x98e1e789aa833f 0x184c5ce890d1789 0x11d659686fe879f)) (q (w 0x141409d812f0ebe 0xf3c05e44a38256 0x13141e6854d06f6 0x2e7c69a40bd817e) (w 0x42c09d84731672 0x1d7c12788e3092e 0x1b243a483cd017a 0x12965cd8932817b))) (q (q (w 0x1dda253c36f1401 0x11fc31244c38316 0x2fc0b844fb8042 0x142e15789d28a07) (w 0x2ba28cc82b03b5 0x1de22b7c3e7044a 0x12e43df45d3817e 0x17be12188cc8bbf)) (q (w 0xf840df839d1055 0x198e1218d428c7f 0x3563b182fb01a9 0x16bc3b1824f1289) (w 0x1a662bd86148ccb 0x17142338029146d 0x2fc0b745c5803e 0x55c03483fc82df))))) (q (q (q (q (w 0x12b43388d890cfa 0xff615280bf0926 0x18fc3f588170375 0x275c1fc87a10d8e) (w 0x1c6c25a83e707fa 0x19c1d580e90f5a 0x443f98171017e 0x7c21180e908be)) (q (w 0x393c0b780ef0dce 0x2fc2e2874d0f92 0x1fb42db41718962 0x30c0118b431352) (w 0x1f2c4b785c51c9e 0x1fcc0c486c700c2 0x7c21180f908be 0x1c0c0c286e70022))) (q (q (w 0x2fc0b8817702fe 0x5fc3bb8703061a 0x117a061c1710316 0x119c3f3817181f2) (w 0x30e211801f0186 0x5c20ddc0bf0685 0x30c0dd86e708fe 0x17143a6801f0846)) (q (w 0x5c605f820a8187 0xcba0ddc0bf0421 0x2fc194420b817e 0x5ce05f81728423) (w 0xa5a194c0bf0655 0x2fc46c4297817e 0xcbe05f8ca48657 0x4021a1c0bf1001)))) (q (q (q (w 0x2fc5474101817e 0x1615280048757 0x18da1fcc2a50c69 0xa944394423854a) (w 0x171615286768b6f 0x18ba315c2a50c55 0xa942e0462f854a 0x6e615281b88b83)) (q (w 0x13ba31ac0bf1201 0xa9434d44ef817e 0x18fe1528da28c6f 0x325a338c2a51b11) (w 0xa942184677817e 0x19f605f89c08863 0x186a34dc0bf1981 0x2fc162461b817e))) (q (q (w 0x155605f8554858b 0x2d20a4c0bf0291 0x2fc20540b5854a 0x1ab61528a1c8817) (w 0x358235fc0bf108d 0xa9432546c1817e 0x188e15286228c97 0x100a03dc2a500f5)) (q (w 0xa9413c4403817e 0x8b6152822c84f3 0x155a054c0bf0151 0xa942784557817e) (w 0x154605f855089e3 0x75a1cdc0bf0735 0x2fc0c041d7817e 0x12b615284ac8303))))))))) (q (q (q (q (q (q (q (q (w 0x25ea0a5c2a50295 0x2fc39b46f1817e 0x1c7605f87928dff 0x23a20bac0bf02e9) (w 0x2fc18b4733817e 0x81605f8204862f 0x55a03ac2a500e9 0x2fc0ea4157817e)) (q (w 0x756074816e817f 0x188a152c0870d1d 0xa0404e45eb8bd6 0x9a622a8268813b) (w 0x11227fc02909fd 0xa041e44045801a 0x188e21d8c128793 0x19f208ac4ab0229))) (q (q (w 0x150c37f467d8312 0xaee0bf82ba8e6f 0x1b02287c4ab0a1d 0x184c56d41898312) (w 0x17ae0bf85ea8e83 0x1ab23b2c54503b5 0x1de63fb84b3092a 0x26a23c9c2ab0415)) (q (w 0x76a374c0210dd2 0x1b0436647979a2e 0x2ae416183948d83 0x1f5630e81da8f9f) (w 0x30323f1ca4f0ea9 0x1f0a3f2cc851966 0x1d2c3ba87611b0e 0x22640ed47e78f8a)))) (q (q (q (w 0x1fd614681da8fdb 0x1df23fbc0e902e5 0x18c43fdc6ed173e 0x16da3fec1850316) (w 0x15340ed48018c56 0x202622081da9007 0x1bfa408c18b0ef9 0x71420448138d92)) (q (w 0x1f4415086b28813 0x7c240ac7bd0b52 0x218c1ff85330a42 0xe74241801f07fe) (w 0x1486095850283e3 0xa8a40bc0670a05 0x14fc3e542a383aa 0x207e71a81da903b))) (q (q (w 0x1bb2410c2250415 0x15240ed48239412 0x20b66ab81da904b 0x238a41ac6c91005) (w 0xc4347483794de 0x664091812701ae 0x20e60748296824f 0xabe15780ef0cc9)) (q (w 0x792332ca450cc9 0x236c3b1483b8076 0x49c363483f8fb6 0x19c423f803900d2) (w 0x1c6c281816f01d2 0xaac15687f10c66 0x1f6c140871b0f5a 0x15b417b82af0dce))))) (q (q (q (q (w 0x49e3b1883f0646 0x12d400a813900e9 0x43c0b7884b0962 0x5623880ef030a) (w 0x1b7a03ac94d0ee9 0x201a087c7a50566 0x334c40342ad9006 0x1a3a191c54d055f)) (q (w 0x17fa2b6c8b10a7e 0x23546cb45ff8976 0xb2319ca2d080e 0x365c01881c701fa) (w 0x61410b836f0c42 0x18cc2618541100e 0x130c2a08b450912 0x306a10bc4890c66))) (q (q (w 0x298c6cb40818102 0x122429f84c30482 0x85c696854d100e 0x201c26182410826) (w 0x85c696854d0a7e 0xb8417c42178912 0xddc29884ff0827 0x11e4210846109fa)) (q (w 0x17741e6800901f2 0x18ce726835f1022 0x156c29184df0439 0x13f4298824f0c26) (w 0x3e423c842108c2 0x130c1208d391c9a 0x65409d82f917f2 0x34e4403881105f6)))) (q (q (q (w 0x14fc2a2854d1a6a 0x341e683a50a92 0xe966d48b7f06c2 0x2ac056805b1b2d) (w 0x2046938e4d02ee 0x7ac5e540ad97f2 0x17f424181f689bf 0x56417041f78026)) (q (w 0x1e02291c01310be 0x86429185451266 0xd3c1a684c909ce 0x156e0fc86a70026) (w 0x146a2fec83910f9 0x165c2fe86130196 0x15b4521879510b6 0x156c0da82191266))) (q (q (w 0x93c5e584e70a46 0xd3426482810b5e 0x4c0ac885f069e 0x3fc21b898c8197) (w 0x56601488af01d2 0x209c0fc8bcf0c26 0xd3426480cb0e86 0x7dc42f8013069e)) (q (w 0x4bc47082a28197 0x17c4014805d0282 0x209c0fa80cb04ae 0x1a7400984c9069a) (w 0x384160827e80bb 0x10dc5b2895e8283 0x1e54260885b0282 0x2bcc014835b1486)))))) (q (q (q (q (q (w 0x7d412b805d0616 0xd3426481ef104e 0x32c0098359069e 0x644367829280bb) (w 0x1e5448d81bc8283 0x6f4277857c837b 0x134400f85af0282 0x97c12941418d4e)) (q (w 0x16bc08041bd88aa 0x50415f88b1037a 0x1a9c27482190426 0x137c5e586bb09ce) (w 0x4c1a683510992 0x216c02e88690196 0x32e5e781f880bb 0x76a080c5d903b5))) (q (q (w 0x152c40941418cfe 0x6f602e8683100e 0x7d6241845503f1 0x4c40383cd0681) (w 0x32c0f78869063a 0x6f40fa84c9069e 0x4c02e8683100e 0x25415f41f783b2)) (q (w 0x32c0f7886903b2 0x6f4264834f03ea 0x1e04403805d0d06 0x6f400f801303ee) (w 0x32e2898b30812b 0x7c15f808500ce 0x6f642f80950026 0x5dc0c385cd0ed9)))) (q (q (q (w 0x3a443e41878d7a 0x6f40c381f582e6 0xafc0338215010a 0x2540098781003e) (w 0x163c39b86a6830f 0x216c2ec80cb0eb2 0x21402e8683030e 0x1f7c04a80130f02)) (q (w 0x4c3c0834f069a 0x61e03387de8197 0xd3c1a687810196 0x152437f40cb8026) (w 0x7de2a48812837b 0x7e602e86830196 0x23da12fc5a510bd 0x57a149cabb0b1e))) (q (q (w 0x2efc17282dd0226 0xd440118253107a 0x13c436e819908aa 0x264c1cd869d0846) (w 0x19ac2c786a7072e 0xa4c1e684c90cf2 0x32c02e8013012a 0x1a0c065854904be)) (q (w 0x4c04a829300ba 0x7bc0748e928333 0x6642d8874310fa 0x1cc35e81f9003e) (w 0x174341806d00ee 0x5aa0ccc0130196 0x17424d8029047a 0x1b435e8013012a))))) (q (q (q (q (w 0x19c06580130332 0xb747318d9682d7 0x94c35e878d03ea 0x26f44c2801f08aa) (w 0xd44264850d0972 0x264c34e81d90a92 0x1743418293072e 0x163c353816b0196)) (q (w 0x1d0a0ccc0950026 0x16b42d8801f02b2 0x66442f81db0d06 0x17434180cb0a92) (w 0x17600980950526 0x25626a8c210022 0x2520acc5a703b5 0x14b40f6819984d6))) (q (q (w 0x27920f7c865038a 0xeea0fac4d9161a 0x2ff419d816105f6 0x119c2ca827b05ae) (w 0xdc2ea85cf10a6 0x11cc3b741618956 0x39920fcc2fb0276 0x1aa40fc82538bee)) (q (w 0x201c6a182f50676 0x136c43d425f9bfe 0x36420842a3879e 0xed436f876f08fe) (w 0x36c40e381ed02d6 0x1d14110821f0aa6 0x11cc03380e90f42 0x94c09d8b31131a)))) (q (q (q (w 0x58427b825f0546 0x350c6ff88070a5a 0x3662fa84ab006e 0x231c3a281d91585) (w 0x184c48741618276 0x584625883282d7 0x1a7c09d84730f02 0x37c4403816b173a)) (q (w 0x7c06c837b098a 0x1e9a06cc5f50956 0xdc06c8161903a 0x12ac06c88e30956) (w 0x323c427869e81b3 0x238c0b582cd173a 0xdec2628df1100e 0x1e3c4c4425f8556))) (q (q (w 0x12ac00f80d904be 0x1d1451986de84bf 0x1aa4129813b08e6 0x182c1618273059e) (w 0x37fc4038d430556 0x12ac00f80d904be 0x12ac28a40d98bea 0x36412fc497103a)) (q (w 0xb0624b88e28547 0xdc521827703e9 0x36425582a30582 0x3662a68514806f) (w 0x7d624b881d0a29 0x7ac609825b0ba1 0x97c6a1861305ae 0xa8e2558dff100e))))))) (q (q (q (q (q (q (w 0x8f43b78a6f0f4d 0x4ec23984b3182a 0xb766ff8807044a 0x97c16e82a304a5) (w 0x97e01b85f50956 0x2c542e882d706f5 0xa8e255825f04b6 0x12ac11f876f0f26)) (q (w 0xb5e12f8037044a 0x13cc55c85c30e89 0x1b7c68288071be2 0xb5c40380031be2) (w 0x97c2fa84ab08e6 0x33546f8880685af 0x2a7c17782710546 0x184c255825f11c2))) (q (q (w 0xdec18583348547 0x9040f585590ed6 0xa8c575854d100e 0x184c16b812b025e) (w 0xdc12f84ab003e 0x97c12d8b148547 0x8fc2398e7c84b7 0x1a7c403813b11c6)) (q (w 0x12ac151825b1be2 0x97c01b82250bea 0x138410684c6806f 0x2c542268b0d09ca) (w 0x13cc521801f0c26 0x36625580d8841b 0x364403820d0581 0xde255825f006e)))) (q (q (q (w 0x12ac27c80ff0c9d 0x245c16d40d9806e 0x16042ba824f0e26 0x11ca12dc50300ce) (w 0x96c3b7825f8d26 0x20dc647425b8276 0x12ac00f825b01b2 0x13e206cc0370bea)) (q (w 0x36212dc1c517ee 0x366112823f0482 0xa8e3b78b330415 0xa8c16bc1f508e5) (w 0x36409d8225047a 0xb6e25585f5006e 0x1b7c5cf86030df5 0x1e943a2824f1242))) (q (q (w 0xb6c1258c1505ae 0xdc30585f5003e 0xb5e25580d90276 0x13e4130c2611d21) (w 0xb5c01481c51812 0x12ac06c87d71a86 0x15340db40d9806e 0xb5e1278920836f)) (q (w 0x1e9470584ff0e8a 0xc2a68df10dbe 0x7c06c82db900e 0x36601b860b0956) (w 0xb6e30582db003d 0x1b7c72c82b90471 0x1dbc3d2860b05bb 0x5ec1bd42e58052))))) (q (q (q (q (w 0x2fb4110821f038a 0x7c3c0876f05ca 0x12ac01b80d905b6 0xb04239417b8052) (w 0x71440b822085cb 0x36416d817b05ca 0x4ec25585f5006e 0xb963fd870882f7)) (q (w 0x55c4eb86710959 0xc7624b87210f66 0xb9419ac2b1128a 0x125c305824f05ae) (w 0x17d409d84730932 0x125c3a98dc1003e 0xdc0bd813b08e6 0xa4411042e58bea))) (q (q (w 0x1d14599850300ce 0x106423688008523 0x12c425983ad007a 0x140c4c88c7b007b) (w 0x2e7c37d43598932 0x262c07980f106b2 0x1d1416b86df0522 0xb943cd87150f4a)) (q (w 0x36416d817b0276 0xdc30584ab003e 0x1bec4d382ee81b3 0xf4245417b953e) (w 0x9740bd8499091a 0xdec0f489bf0196 0x3c448c821f098e 0x140c0b7806701e6)))) (q (q (q (w 0x1e6c2fa801f0c26 0x12ac01b87a50e2a 0x78a01ec0d91cca 0x301417789bf04ba) (w 0x74418584c706f6 0x184c095812f0df6 0x32e255801f0f02 0x7140f482570129)) (q (w 0x5ac5ce429190ca 0xa440b5c37b098a 0x7c065803d0e8a 0xf606c8e650956) (w 0xae417a833b0edd 0x91c11c8bfd0556 0xc36f8e590f4e 0x12ac00f87a5007a))) (q (q (w 0x9b201ec0370c16 0x153440384730256 0x153440381d1182e 0xa6c15d87008197) (w 0x11ca0e8c5450616 0xbbc0958861071e 0x74460281e304ba 0x32c263878b137e)) (q (w 0x201c2a285f50c26 0x12ac00f803d0a9a 0x201c255801f02d6 0x1b5a065c03d0a9a) (w 0x5ae3b38e5f1756 0x16dc1e9867102e5 0x11b423485b30966 0x2e7c1798b4b0473)))))) (q (q (q (q (q (w 0x1d74387860b02d6 0x11cc09c873d0ece 0x91c2cb8e88848f 0x1da2123c76708e6) (w 0x91c21e4291892e 0x1e440f7829108e6 0x153440380cb0d3e 0x17d4255801f007a)) (q (w 0x1a3201ec0d9006e 0x201c12086b70522 0x32e129875b0a9a 0x15640e889bf05e1) (w 0x2bac0f584c70f16 0x151400f86130482 0x4ac2a688070576 0x36406585f508e6))) (q (q (w 0x350a0e8c03d0956 0x7c05e81d104da 0x12ac06c803d0196 0x4ac2a688070a92) (w 0x11d205ec5f508e6 0x4ac05e844303a2 0x152423982bb100e 0x32c2fa853f0a9a)) (q (w 0x2f625580d9007a 0x30840bd8aab0f4d 0x32c00f861304ae 0xdc3d280d9007a) (w 0x5ee25580290ede 0x7c0bd800305b9 0x1dbc01b87a50c16 0x5ee25580bd0052)))) (q (q (q (w 0xbd43a286750f49 0x744183876e83a3 0x201c11e84bc83a3 0x7be255803d1bfe) (w 0x3c400b803900f5 0x65c281894500d6 0x7bc599876f0496 0xbb45d4812b049a)) (q (w 0x201c0f581d10ffe 0x1f5c6a18dff0f42 0xf4065860b0c26 0x1d1438a803701b2) (w 0x1ae25580bd02f6 0xf4112823f0545 0x5ec2558037017a 0x43c00a406b80d6))) (q (q (w 0x1d1403580030dbe 0x1e6c38a87a502f6 0xde01b84ab017a 0x7ac5758ba50a41) (w 0x2dd42a68807092e 0x36406580370482 0x151430984ab007a 0x12ac0fa854d100e)) (q (w 0x12ac01b8515006e 0xf631d81da806f 0x7c31d820d0b91 0xdc2fa81db0956) (w 0x1ee2fa81da80d7 0x131c12d40bd806e 0x7c31d85af0e8a 0x9845e340cb8956))))) (q (q (q (q (w 0x714065825b0586 0x16bc2e487450052 0x2f4255801f0c76 0xad4105406b80d6) (w 0x1e6c17b8b770366 0x16bc3a286190e2a 0xc36f875b03b6 0x201c00f85f5006e)) (q (w 0x1e82065c4ab00d6 0x1614112822f1312 0x18fc065877907ce 0x1c543cd80eb07be) (w 0x1d1430c85c90c76 0x1b7c3ad81db0b5e 0x7c2fa80370006 0x1ac40380710956))) (q (q (w 0x2cc4255845302de 0xa22065c4ab0eb6 0xb0c4b489490392 0x174206cc0cb0956) (w 0x22c467a8c51089e 0x32c4b489490392 0x1a8c19440cb8956 0x186406c80cb0556)) (q (w 0x32e255806b100e 0x32c06cc8130f39 0x32e2558037003e 0x186406585c9062d) (w 0x201c01b85f5003e 0x1d12035c4ab00d6 0x12ac00f806b063e 0x108a035c0370bea)))) (q (q (q (w 0x5cc0b78077026a 0x1c343a384f107be 0x113c2f140cb82ae 0xf5c1d784b2821f) (w 0x4d4315417b87d2 0x5cc0b78077032f 0x2ae20e4c15707be 0x1f440e8c4f31a0a)) (q (w 0x7c2d385ad0f7a 0x7be05e882f0f96 0x83628180770d21 0x7be035887f03dd) (w 0x125435686690609 0xca411984b3092e 0x2cc40b981090416 0xc12119c3ed0d36))) (q (q (w 0xed41058109131a 0x108c09a816e8417 0x19a410581b107be 0x125c24c84950d5a) (w 0x12cc119807700e6 0x52c0b741b187da 0x128c25984950417 0x89411081c50e2e)) (q (w 0x1cc03b88070362 0xfb4119806700f2 0x1cc10541b18b5a 0x65a105c3d9092a) (w 0x19bc1a2820b0272 0x5ca0cbc46f095a 0x16b40cb807701da 0x7c01b806b017a)))))))) (q (q (q (q (q (q (w 0x12cc24b872103de 0x55c1ef816e832f 0x7bc0cb83e90d5a 0x1dc0b9420b80d6) (w 0x4e409a83df0846 0x65c1f486ad0416 0x1c7a09ac1ef00d6 0x4d438d871703a2)) (q (w 0xa404881ef0362 0x2f42d385ad00d6 0x37b44a84135803e 0x1ac5aa8646832f) (w 0x4d41e3858d032e 0x7c05e85ad0b5e 0x7140878bc6826b 0x133402b87b2821f))) (q (q (w 0x4d62fa8135099e 0x43e00182c9021d 0x1bb473d81d10dcd 0x43e09a806b021e) (w 0x1b4a0cbc8130dc5 0x11fc4a384610eae 0x3fc164881910a6 0x7c08781970006)) (q (w 0x43e09a80370956 0x76a0cbc13b0ea9 0x43c01b85f506ce 0xc07f84f88363) (w 0x56437541b18362 0x7c2fa8037021e 0x832087c1b1026a 0x6c60b7850307fa)))) (q (q (q (w 0x19020e8c31f0da9 0x2cc44c680770c5e 0x16bc5aa41ef82ae 0x43c05e84b3003e) (w 0x1d4c2ca8056817b 0x14942fa82cf10da 0x1d4a105c74d0ace 0x149410587510e72)) (q (w 0x74400182410ace 0x7c2fa8037026a 0x1d341f383ef0d6a 0x43c03580bd07da) (w 0xfac1f681b080d7 0x74c11d40bd87d2 0x19d4189871305ee 0x7c18f806a821f))) (q (q (w 0x201a01bc0370bea 0x2cc177406b97ea 0x5dc3098a9104ba 0x2ffa059c0370012) (w 0x1fcc01680610426 0x47c0908c13089a 0x126c07080fd0062 0x2a440408d271b2e)) (q (w 0xdc0bb86130912 0x349a016c0b30006 0x5dc0168dc51522 0x3aba016c003006e) (w 0x5dc19f8081847a 0x3f401881208167 0x62c04881da823f 0x17d412084c30a7e))))) (q (q (q (q (w 0x2cc5fc84ab1a5a 0xd8a090c0370006 0x48c56a8277088a 0x57c03080cf0fe6) (w 0xb40bb8049008e 0x1db469380e117f2 0xdc00180b30b42 0x2dfc1d28632826b)) (q (w 0x130c29f86f082bf 0x27c40af836314d2 0x47c56a8d970ffa 0x2fe469681770bea) (w 0x4ec69380e10242 0xbe412785a10122 0x12ac00f876d0146 0xb400180b316fe))) (q (q (w 0xb601b818b026a 0x2df4051c2650985 0x2443b68135005a 0x2cc69685f50316) (w 0x48401b84ab0006 0xcc0718362805b 0x2ffc0ad86d1077e 0x16c03e8845015a)) (q (w 0x484016800f001a 0x5dc0598d2717f2 0x1ff2016c003006e 0xbe2048c72d10e2) (w 0x20418040ad91b6 0x36ac39640038006 0x9ec139886d0ffa 0x7c016800305ea)))) (q (q (q (w 0x1e8c36b4003806e 0x1ea016c2f50612 0x94400f8029078e 0x7e00180371c9a) (w 0x7c03dc32304cd 0x5dc25581850dbe 0xe01b80031c9a 0x1b8a00fc5af0e39)) (q (w 0x183c2a586e50672 0x2a44034037900e 0x2ce0c285988103 0xa403d80370dbd) (w 0x1bac2d5817703b6 0x2cc01482f904a2 0x39541868c5f030a 0x1b24016852e80f7))) (q (q (w 0x94437585ab00f6 0xbe40bb8e051caa 0xbe2016c1850052 0xcbc3b4407b803e) (w 0xc41e40b38ece 0x1c242a887028243 0x57e0018614826b 0xb20c2c0fd13e5)) (q (w 0x6d414b41b1973e 0xb41658e3283a3 0x35d409a81448417 0x4d617a863102fe) (w 0x5e2106c17f0e05 0x5340c081350906 0x9ec318886d0aa2 0x83401682cb0052)))))) (q (q (q (q (q (w 0xc0411e88070416 0xb2c19e81b102fe 0x92209ac177005a 0x30bc0d8813502fe) (w 0x3abc01681770596 0xd4010402d805a 0x2740ed4035837e 0x5e60168e4c826b)) (q (w 0x5dc0bc811f17f1 0x9cc0b2411f805a 0x1840bb80e1030a 0x2fe4693800b0fe6) (w 0x18f4026802d023e 0x29c04180090006 0x1fcc03081770062 0xb45fc8d270016))) (q (q (w 0x1360168e4d023e 0xb424480311c99 0x5e66a181da8063 0x5dc716417f8d92) (w 0xc41398d271c9a 0xc60168e4d01fa 0xec469c839715a1 0xdd42328417084a)) (q (w 0x1ff42ee82c51a6a 0x11fc39680fd0012 0xc34484c31016 0x2fe423c880f1a5a) (w 0x1fcc1e181770062 0x47c693804d0016 0xc4024802d1c9a 0x47c3ec87f30786)))) (q (q (q (w 0x2c0268e4d1a4e 0x260168177000e 0x22da018c0e1053d 0x1262a683d90ade) (w 0x121a026c4670041 0x2d4c21240fd85f6 0x47e1b083bf0786 0x2104071829f1b2d)) (q (w 0xc08f83630706 0x2fe4693800902ee 0x6060168e4d01fe 0x14c450868b100d) (w 0x6040678d970a72 0xf9c55f8d390486 0xddc1a683651a5a 0x112401683810012))) (q (q (w 0x61655f8d388303 0xb41b28a211a59 0x90c2d380a28363 0x1a2439681b11a72) (w 0x60422f847908fe 0x2fe4726800301fe 0x6061a6802d1a5a 0x2afc69c84870485)) (q (w 0x39341f3847f0e5a 0xb440883651a5a 0x90c20b88fa8363 0x82e2d5800308be) (w 0x3f4106c4830bfd 0xbe45bf820b08ae 0x28a07ec02d1022 0x8342d7895109e6))))) (q (q (q (q (w 0x3f43968d2d08ae 0xbe440882fb0362 0x241bb8b7f0302 0x1092051c02d0702) (w 0xd8408fc11f019e 0x117c1218b15081a 0xc07e872d0146 0xddc6938e4d02ee)) (q (w 0xbec0d883810012 0x2dfc0c082f91022 0x34b41f38185005a 0x130a051c365005a) (w 0xc23240fd8a7e 0x11fc201872c8303 0x201a0d8c02d1c9a 0x149c68e820b89f2))) (q (q (w 0x20441218d39072e 0x34d40d882f9005a 0x11fc39684c3058a 0x60408f802d1c9a) (w 0x2fe43448d2702ee 0xb472687f308f2 0x8441128bfe823f 0x57415882f50a72)) (q (w 0x3e408982f9008e 0x5dc08f811901fe 0x28c6968b7f1a4e 0xf0c3ec847f0e5a) (w 0x3f40168e4d0fe6 0x11e46968bf90d12 0x34e207ec02d1c9a 0x15242a28d35042e)))) (q (q (w 0x47e0168d2d0006 0x836001841f08b5 0x832108c0030e15 0x11ac3448213803e) (w 0x2fe4726821105f2 0x352464d4233805a 0xc3c69c40a18142 0x123c10d8397039e)) (q (w 0x5741e0812b00a6 0x2940198111081a 0x39340bb807d0142 0x2fe4693805b1a5a) (w 0x143 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,223),(2,1805962143481282566),(4,1105953),(10,4464562456590465384473),(14,1116995523670302840),(15,7718420535),(16,15503917263),(17,14832746610),(18,16846266539),(19,869290945887281297),(20,1581239),(22,1581089),(23,136904970133618),(24,8117274542246364061835),(26,127007485796494),(27,62568626563609795765329944),(30,8486430082507559780430),(33,4766938247725361725835215040094342),(34,106113409409163),(35,66497856892333821558685842),(36,3245544581513081584834207688212494),(37,995412080043081874),(38,15503843417),(42,8117481728719608438817),(43,68727664967788),(44,8191291231262745960587),(46,94018043199622),(50,105563317461056),(53,95662813478938),(55,66498484090637877469454481),(58,8633941019883402027051),(61,100063276548129),(64,95665699864689),(72,9150449814916485840929),(73,65288783350142316842197135),(74,6752310067930112245898),(76,1080990367291924544),(78,126456320417847),(79,66497783100853927093108882),(80,12505458017252776366630086261991247394973717438495035803451425),(81,63173975029741331329589281),(84,67078129066031),(86,6715132789776732921882),(89,1116994969887686714),(90,272377034186566954412335693838),(94,284756435169856183506527584282),(95,74962256118055784667807776),(97,1080944732324888602),(100,1035946674974253203),(101,819698566514868249),(104,563016481593196636),(106,72542411928684700870565913),(108,1035941171711295566),(109,7859114700806605160595),(114,9150621010532305682566),(115,8117526762517462990988),(123,126452159619183),(125,1040432681274515591),(126,537329151024862262639412650017),(128,68727396524142),(129,12282355847),(133,1035913683047768114),(134,596756922592927268598225174681),(135,164715276810077115542453311495442549440528),(138,1040445325658185842),(143,113259496464417),(144,1769667),(146,37783433368469535524880410),(147,594267438150850188057619390496),(148,105565599793213),(152,16712106137),(153,128649974710304),(154,1035930177064779831),(155,14315123796898765725730),(160,966766),(161,131956831387759),(162,1125968633970262075),(163,1085434587788042295),(164,619028659444811953929548398624),(165,247614909260620715815583432710),(166,1116992773615968284),(167,36876480542149558088843290),(168,1080966727188471920),(170,74960263689511699854344224),(171,5301862411),(172,67078330409070),(175,250),(176,131955220775023),(179,1121528813869990002),(180,136903090692231),(181,74960263689514451116441655),(182,1121523314701467842),(183,2147696662),(184,495422350444281894),(185,2147663886),(186,43432454307847),(188,1080992567254794358),(189,495439394887696398),(190,4612194975767178207264),(191,1080992567254761587),(192,14094483606),(193,1121528813870244034),(194,8633940961610292576289),(195,113813011087375),(196,3154329617),(198,132499137585207),(199,127005874454574),(200,8892384591956231446653),(201,8389279803),(202,1058472918306521134),(203,105565599039515),(204,6826119562223087304842),(205,102264782405665),(206,9150517408498885935224),(207,1121502421832638609),(209,12349530259),(210,9187564043225978699970),(214,562985691509022752),(215,15704121379),(216,977348196731117601),(217,1819509227992186914),(219,7600896288926283980832),(220,31133529415584817518624778),(221,495421800352890894),(222,67077927657551),(223,127007485771918),(224,10847144912192706764806),(225,74962034928262032564641824),(228,15091188595982451605529),(229,100615448510528),(232,752166012648308758),(234,10133700634),(235,7600896263636308459546),(237,8188248174),(238,450647957179637375412354629649),(241,7158178969948368552070),(242,32040223775792190040899594),(243,10994736881380184383498),(247,23878461896402697650896914),(248,8892389103253648261234),(249,299616249814139136454980485126),(250,131955220668509),(251,7718363215),(252,4178651785110763061819982135910432),(254,8486502194534202065096),(255,1062978720179503218),(257,62871780292669494613074056),(258,72544035516888265494315055),(259,1080977173152145472),(260,1121528813870317752),(261,127005875159086),(262,118761551609970),(263,1080966170586767418),(264,118760544854169),(265,972894630788841527),(267,71032915298026198018154529),(278,33249149680976860799041553),(280,4612167939325604216858),(281,8892303535959769464865),(283,131957033328807),(284,20106825031328674347890591112190230538),(289,1925234),(290,15704440942),(298,1378164161762451474),(300,1040432126954569774),(303,58032940846999179159142426),(305,563010982222880794),(306,67078129066063),(308,124257364500594),(316,15053106169081903046688),(321,537328847096122236276697055372),(322,32040223789304088434638858),(323,35967941457989171128123424),(325,594269252683394874094970593312),(326,1523835),(327,72846303959899646807064691),(329,7195018398955125915771),(330,1121524965512241266),(332,1040432681274695794),(334,1121528813870129327),(336,1121528814071373938),(338,72543186917134474973069424),(340,8117414155484147114124),(342,95665699864655),(343,132504104468526),(347,1035949972367917177),(350,6751864151085607673888),(351,122059683815566),(352,126457662529629),(354,67078330392679),(355,584378731421040985658298343599),(362,4612203968122623287322),(363,4464643553819619680281),(364,7600923351755667136544),(367,43432856993809),(368,549502383840256055),(371,100065826226209),(377,9150449853955188408377),(380,12214255649),(392,616566985867709920896671506464),(393,544971292731113504),(394,453131393155261185790444830734),(396,70728875764892618084179994),(397,69823657391990495759581326),(398,4464530944037457494039),(400,1085497266461483153),(402,4612231018861204144216),(403,37783433350432045056516122),(404,35738154893344),(405,8389574766),(406,1053956124540297330),(407,68727597850734),(408,75264229494202588986794137),(409,64878904459323),(410,299617156250190875904600064032),(411,8634076139426088837262),(412,8671010159969080557682),(416,113262784274447),(417,5301813265),(419,8191331766408305827975),(420,113811198754951),(421,68726658031675),(426,4612235524106743152672),(428,20106906160957113287206934625778810886),(436,1116998273187381270),(437,1121523315976560841),(438,69521425910033900995919987),(443,1035941177416278150),(445,128658297176175),(447,596758131518787415624314798233),(449,122060623413398),(450,1040453023850643650),(451,1080983221607956624),(452,5050916748231637384730914582872096),(453,1035941174194331672),(454,1080992565912526906),(455,1053955572972249181),(457,16711606425),(458,1121523863920246935),(460,247613398214211335395356065798),(461,67075175612435),(464,9150422813657874776121),(467,128656552321162),(468,128656686538890),(469,72846488431799445993488416),(474,35738154827808),(478,13624279181),(483,136351656632435),(484,1117025211222253623),(490,36876296137767463120281626),(493,58829174259759),(494,122059751022787),(495,1841990940970115082),(504,837755297967063072),(508,1823976541990764550),(514,10469638176),(516,1121528813870047407),(517,69822624243666292723646496),(521,6715164345214117044257),(522,16712114290),(526,1522279351851835410),(527,14295916658),(529,1841990940500246534),(530,116562393710707),(534,927847086019141696),(535,1117021364273741935),(536,20771662175346898966231294447360548936),(537,36574396877382818128584736),(540,1126002721717174419),(541,16846184635),(542,12483526683),(543,102265050628118),(544,128656685891695),(546,73752592536779443454320793),(547,15089887047994566893602),(549,8855473085557649621050),(552,1053968770467315830),(553,113262180548635),(554,16845856882),(556,1121528813870047346),(558,8191300236812263563411),(565,13087801377),(569,4501505504126605459482),(576,1121515617918664857),(577,16846250098),(580,1179681),(589,107215269806113),(590,136904768544919),(592,596754201993319784273983955086),(594,70730683843130790551601290),(595,9150666051479267909839),(596,8634008573885799587975),(598,213311967436872),(599,6174736464),(600,6174736416),(601,6174670880),(602,5906235424),(605,129208120270962),(607,15705358563),(609,131954281152545),(610,15436898419),(611,15705333875),(612,124804368777350),(613,14026776608),(617,138003944464498),(619,545000433883349080),(629,7526992244335807979656),(630,1058472916428152946),(632,1837523628850413593),(636,127005875363990),(637,8855477611153214087283),(638,117108257243250),(641,2147696654),(642,126456051982451),(644,549497983914860603),(645,517949695235383321),(647,8892371099300633428145),(650,13825187918),(651,8855473083360102768672),(652,1080992568865407094),(654,6862873411290910900256),(655,113809520910451),(660,563017030879117372),(661,1085495067505336465),(662,1040432681274704047),(664,122060086124691),(667,14026473504),(668,102264984453263),(681,37783433377478933802876977),(682,36876591438802726049742880),(683,58035302214913487538683952),(687,4612235524110098636859),(689,95662813700128),(692,15772401778),(694,8855364977177434046575),(696,1053968769527701568),(697,83018429882400),(698,927841588460568591),(699,8191291231262275493920),(700,8485961676806473244704),(701,138004414283891),(703,136905641074802),(704,1117005966950203407),(705,8892384612848361922736),(706,292766965087731744),(707,75264524655602621618708605),(708,1121502422705086609),(709,563017031416119388),(710,14564114486),(712,1116998268691046464),(713,1017928977057505394),(717,1085463728873414795),(718,999917878760751219),(719,9187564043225643262066),(722,67078129041467),(732,37783396511001936975593504),(733,9187559539074045165721),(734,37783433413497283649437728),(735,1040453574210429043),(736,20771662185251023817211120256314605640),(738,1837523629186318408),(740,1117005965272440910),(745,292766964819165209),(747,9187564043224904753297),(749,6862837382493355065376),(751,8855491060922825105507),(752,136903694671986),(754,63229301415995),(757,54979541090333),(758,74962256311735308865028210),(759,131953073209455),(761,136903090839667),(763,1080966172600033338),(764,113259563843727),(765,64878568890427),(768,1126036811208384626),(772,999912930488664206),(774,1058472919582457970),(775,11677851755),(776,67075376939034),(779,1080988716816547951),(781,67078330368103),(782,136354877857907),(783,1040455772629549230),(784,8670969627573507973259),(785,124807120625834),(786,9150666051479267827827),(787,4462667441652123926058495919726737),(788,8389263392),(790,563012083009683516),(794,69823804902845401987997718),(795,33853944816845430664527916),(796,1842027226129039394),(797,1035941171979771982),(799,1823983689890152463),(801,3318039),(802,12483256435),(803,62128581632032),(804,4612235521361185693788),(805,36271464338120168576712728),(806,1080963973576777782),(808,3186983),(809,3350823),(810,3186987),(811,302093943761135730210118164512),(812,127007485026336),(813,118761216139399),(814,453119302236781511120410304526),(815,1053968769527734336),(817,131955220693103),(818,4868350295743324740861199970140215),(819,14899699826),(822,508942495175229478),(825,4206317070399232958482),(826,544971293066715168),(827,237590),(829,571983612963129057768741756960),(830,5301780497),(831,123),(833,1035908187906162790),(835,43433863626774),(836,1085484072456175761),(837,43985767284783),(839,1080944184179867760),(842,1121528813870317682),(843,136903694426226),(844,128657760141427),(845,237582),(847,1035941176476033082),(848,569519521424211857348624973939),(849,927827290380312637),(850,136903694753906),(853,7084252352374509142076),(854,1837523629521862681),(855,549710664971540758177021583410),(856,1035913683047817277),(857,126456052023415),(863,544971291791458321),(864,648586519216652314),(868,1007731),(872,8117432186925086769185),(877,113811735560327),(880,8191291231262276436107),(884,1040445323443585139),(892,134704335569011),(895,67077927714919),(898,927827294809686048),(905,544971292731129894),(910,7919788142),(913,119309226336310),(914,8486434621845811880075),(915,549504032906371119),(916,4612231019407604146208),(917,72544183090809514660061227),(918,136352327729185),(919,999912929817378960),(920,79172421263441),(921,4058765613814977445902),(922,797195961876471822),(924,68727597850732),(925,4612231017211802542168),(928,1130522263792877594),(935,10469703712),(946,67078129016911),(959,69517404051404735983771680),(961,4362559502),(962,1080992558731542542),(964,83568789553176),(967,14026506272),(968,1053955574985515066),(971,1053968764830138415),(983,1532018),(988,579425459811472525947106091129),(992,136904768413849),(995,75264524655623515695079595),(998,7637816817918155997217),(999,136904768544951),(1001,1080969473349263407),(1002,1117019159613300846),(1003,131956832059503),(1004,121510599205058),(1005,131953878499355),(1006,8670969628123867521163),(1008,1117019161626460249),(1009,58035302350015978734583834),(1010,72846414604324297063653515),(1011,74962034757126900153139232),(1012,9187455929892188864646),(1013,8670969627573977489550),(1014,128655343665262),(1015,8486475147094625820822),(1016,9150666030035837517881),(1017,119310703411353),(1018,12483215470),(1019,10133700622),(1020,126456320278555),(1025,67078128787503),(1026,55312857545690234961002522),(1027,1425454),(1028,1053955570824855670),(1029,119311240405195),(1030,8191331766408306016398),(1031,954878033860771985),(1032,12885917729),(1034,8892384612292968243314),(1035,9596829722),(1037,508942495779250208),(1039,1053968764964388982),(1040,97311141593120),(1041,5608359673300330627096),(1042,67078128984143),(1043,1040455772025577647),(1044,999911280751091847),(1045,131957100691567),(1046,1053955570690605103),(1047,8389328928),(1048,136354878374007),(1049,873799495061684358),(1050,64878904205359),(1053,32040223775792190040899599),(1054,14899937475),(1055,8855274888140710969399),(1056,999917878827737235),(1061,3691192334),(1063,68723839295544),(1066,67078129041473),(1068,1917051),(1069,80273610948732),(1070,864771402066083904),(1071,837749804301860922),(1073,127007553347786),(1075,1117005969500332110),(1077,1040432131183337622),(1078,136905573728409),(1080,563016481593065532),(1082,1080977173152391232),(1083,1035930181091385402),(1084,102265050628110),(1086,14899765398),(1087,62128313196576),(1090,1116998272918937664),(1091,1085473625686343855),(1095,7600923345158597246998),(1097,9150449851752139046976),(1099,1035941176207663182),(1100,15704998011),(1103,999917877820973194),(1104,1040432130981970062),(1106,113262180917326),(1107,1053928081825734717),(1108,927847088032440384),(1110,15503745190),(1114,932347939015483531),(1115,495422350444249102),(1117,62128312811537),(1118,1117025214578606256),(1119,131957099716711),(1123,1035927981665935530),(1124,132505715417264),(1125,72543740508641409404895374),(1126,131957100232815),(1127,72544220182542367950495883),(1129,8634076139426088599690),(1130,8523395675534191108231),(1133,517946946456313882),(1137,126457662636143),(1139,8486502191785020342472),(1142,3549773293393632533466952254095386),(1154,1116998272919207993),(1156,1085484072456282306),(1158,1126029114626760843),(1161,1080990366889271354),(1167,531460493849018393),(1169,7785075503138874343474),(1176,999917878425231510),(1177,127007486197902),(1179,1116994970424639603),(1184,138003206168711),(1186,531455546046693398),(1192,16712007896),(1193,481918149437243418),(1196,7084234306636160098336),(1198,72845971941027068830597314),(1203,78619443912729),(1204,102816686727334),(1210,101167351906451),(1217,9003002016999626956948),(1220,1121528813870252208),(1221,32437740716054),(1222,3959685142),(1224,6174621755),(1226,1085496168627806416),(1236,127007687565462),(1237,8389214234),(1241,127007485812883),(1245,752161614132011022),(1247,127008761045127),(1254,1121528813870399686),(1256,15772401851),(1259,66525755678752),(1262,616567892008640794358029500486),(1267,1117024664419237999),(1268,2048207),(1271,869297544769020057),(1272,517946946456272922),(1280,9150666051479267909830),(1284,563017027993165874),(1287,109408588267599),(1292,6174687291),(1293,8892384612848294699153),(1297,74961592125354319019557047),(1300,1080977167783157775),(1302,8892389111500119351435),(1306,9150666051479267770566),(1308,58827831918639),(1310,109408990912586),(1312,1121528814205984976),(1313,136905372786883),(1314,127007485706263),(1318,1818747),(1320,66526359715872),(1322,1040450825162973326),(1326,1121508470824648888),(1327,50583440990240),(1329,1058442681200550027),(1330,9150670554527931367600),(1335,562985691509030944),(1343,123617277192009961460531234),(1346,68726658031645),(1347,62127709175825),(1364,4612194984015327404091),(1367,7158129430352400441490),(1370,1117021362663121002),(1376,1117024664487215270),(1378,1117019164310954048),(1379,136903694680181),(1380,8389279773),(1381,8634112134683976319087),(1385,8191327228718113062986),(1386,65289410557456870878118033),(1394,127558852821199),(1395,16712007869),(1397,137451504222362),(1399,62127708831773),(1400,107212048482320),(1410,12282282134),(1412,119311173279886),(1414,136903761952962),(1415,14563278913),(1416,136355549880537),(1418,136905372786904),(1419,136905372664009),(1429,7969714102104837218440),(1432,3959685134),(1441,121510599155912),(1445,545000433883217976),(1448,75264524655613069059784898),(1451,1053955574717079606),(1453,1117006520397512823),(1458,68727597170713),(1460,579423041480217957366827696266),(1466,15704342621),(1467,14905419607257471377442),(1469,8670969627573977735313),(1471,105565598990369),(1475,927841586246377526),(1477,1085463728873414798),(1480,8486322025257252274310),(1481,896312544523829383),(1483,1085463728604979342),(1486,8670987641421523443850),(1487,12953297049),(1498,1126029112546640046),(1499,1121528264047395016),(1502,873796744135131270),(1503,8486502188486216564870),(1504,1085473625686270105),(1507,1040432681274695830),(1512,127008761307302),(1514,8523413689381267292294),(1515,563008782595235866),(1516,1130512370671730834),(1518,127558852665510),(1519,102265051127866),(1521,127008760782983),(1530,43433863675930),(1532,12886081569),(1539,1053968768856678506),(1540,9150666051479267631279),(1542,132506856521904),(1544,68726658031642),(1547,1278045),(1552,100617260753031),(1553,68727664689178),(1557,7181295633),(1561,68727396483131),(1570,9261310487122358526118),(1588,131957033476281),(1598,128651182596171),(1600,999917874935152787),(1606,1080977172481056822),(1612,68723436568605),(1614,927841582420713487),(1615,105565599522880),(1616,43433863675926),(1620,869298093920854161),(1628,1053944579198673062),(1630,1117025214444388528),(1642,1121530463808970936),(1643,101167352037523),(1645,1085496168627699853),(1648,819740354534367366),(1653,842273747042017419),(1657,10133921824),(1664,1040432681274720431),(1669,8855473063568490938479),(1670,37783433413509929845137437),(1674,549472143847800858),(1675,128658296397871),(1677,9187564043226314096814),(1678,486447588594638895),(1681,58830046748731),(1683,12886179873),(1686,113262583201825),(1687,8633913996085943459883),(1690,126456722931745),(1692,128655746220065),(1695,3959808017),(1697,131957100494959),(1699,106662896787594),(1702,43434669105174),(1707,128656685785135),(1713,9597050912),(1717,13623853115),(1719,70729761370772379223457818),(1720,842269899086766219),(1722,102265050841121),(1725,562985691509096480),(1731,4612230989720387510304),(1733,15704481907),(1734,132504104444049),(1736,132504104624303),(1739,864771402066083873),(1740,4612194960923368480800),(1742,105563586011200),(1746,851243555451494426),(1749,68727597850684),(1752,32439284269081),(1755,43434669105184),(1757,1053944575707963435),(1758,864793391291850816),(1760,16643981405),(1764,8855491048276226433056),(1765,932341891634348167),(1766,14563647520),(1769,1080993118353318063),(1773,13624123418),(1784,126457662529583),(1790,136904768495769),(1791,131955220668463),(1793,9664438288),(1798,995410430440046736),(1811,102266795638811),(1812,66498483964537087903039633),(1815,8855491099955487432747),(1816,136351656673399),(1818,128658296504431),(1819,927843781712404495),(1820,101167352037529),(1822,1053968764628787306),(1827,1117019163908300858),(1828,1116994974384054330),(1830,12886147105),(1831,1117024661198004336),(1833,102266796204086),(1836,1117005967486820430),(1838,136351925075995),(1843,136349643407449),(1844,72846488427326089379152024),(1850,927843780974084118),(1853,68727060684832),(1858,1053955575388168256),(1860,12483264539),(1864,124806851911818),(1872,1080990362393010288),(1881,1053968769125048378),(1882,1053968767111782428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577354 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201a052c11f03b5 0x16ac3968d4d0142 0x34b42ce804b014a 0x8cc726821105f2) (w 0x2dfc0048d97023e 0x116c20b846301d2 0xc016846b01fa 0xbe408f82130146)) (q (w 0x28c23580fd0422 0x118a050c02d1c9a 0x28c07e80a101f2 0xb42358e4d0006) (w 0xefc640815c8143 0x2cac56a809b06c6 0x35c07c81770006 0x1f8c345818e8137))) (q (q (w 0x28c27681848147 0xf9c004836506ee 0x11f405081971a5a 0x1f640b282f502ba) (w 0x5dc23587f30786 0xb46938e4d01ae 0xf0c0ae80cf08ca 0x35c04d87f30fb2)) (q (w 0x39340bb800301f2 0xb42358bf91a4e 0x28e2c882648137 0x2960168e4d08fe) (w 0x34d207ec5ed1add 0x99208fc72d058a 0x3f420b8a23110a 0x65c00180a5023e)))) (q (q (q (w 0x34b405086890eee 0x393423f847d17f2 0x612052c02d08d6 0x28c69680fd83fe) (w 0xf04052836506ee 0x11f423f880b0fe6 0x1ddc6968e4d07ce 0x2842358bf90d12)) (q (w 0x104a051c02d0012 0xc212845f01fe 0x3f401687770a7e 0xddc1b183b70782) (w 0x39341f383650702 0x1a240508d2d16fe 0x2404d846b17f2 0x204204dc0a3005a))) (q (q (w 0x105c0168b7f0326 0x26c00180a308b6 0x340fe80468137 0xb469381770006) (w 0x365c210845c8147 0x8443f182f50146 0x65c004800306ee 0x38c23c836106be)) (q (w 0x28e0168d271c9a 0x106c23681750731 0x1234257872d01d2 0x124458a83831432) (w 0x1f8a052c02d0006 0x286420b845f01fe 0xb45bf8e4d0006 0x3f424b881081fb))))) (q (q (q (q (w 0x65c0bb804705ea 0x2dfc052802d1a4e 0xb40cb87710e22 0x3f610b8e84814b) (w 0xc05185310149 0x11e421383611a5a 0xb46938e4d01c6 0x15fc442832a8147)) (q (w 0x111447380ff01fa 0x107c27e85311022 0x11e420680a30046 0x28404d835f06c2) (w 0xb40018e4d1a4e 0x14f4195409b87ce 0xb9c07f84fc8143 0x2042051c5b10b5a))) (q (q (w 0x34d405184c30142 0x2860168e4d0042 0x282051c53d03b5 0x1004203880f0fe6) (w 0xb47268bf908d6 0x214403409b8136 0x201c1208a648143 0x76c29e854b0986)) (q (w 0x1cb42d4809b0912 0x365a052c02d1a6a 0xd74019820309d6 0xb40bb8d27014a) (w 0x393404d84890012 0x7dc69a40a5805a 0x16a4412411f9a5a 0x34b40168d350e5a)))) (q (q (q (w 0x1a5a052c02d014a 0xb4726817588fe 0x35c1678122830b 0x4c20c9c47f01f2) (w 0x1f7402c8b510b46 0x17cc5db81931b2e 0x2fe469380090006 0x5dc726847f08d6)) (q (w 0x1ea02cc185005a 0x13ac03dc36d01fe 0x7f42a4835d0066 0xc0c280591a5a) (w 0x34d45fc8d270012 0xb40bb8e4d08fe 0x24001807a80b3 0x2efc56a86a080f7))) (q (q (w 0x1ec07c80d70a62 0x240018d2d0a92 0x11fc69a8bf91a4e 0x38a203dc02d1c9a) (w 0x14c422f8363019e 0x4c600180f901ae 0x118c37c836513b9 0x6162d6800308be)) (q (w 0x444436827b008d 0x150c25c8185022e 0x365c3ee82031a72 0xc03d85f30262) (w 0x11ac5fc8d270012 0x164726847f1a6a 0x26c052802d02ee 0xb4726847f0d2e)))))) (q (q (q (q (q (w 0x9cc0ad4059814a 0xc22f8123019e 0x1ee06b80f902ee 0x14fc04782410985) (w 0x4740ed80af014e 0x135a047cd2d02ee 0x169c233856b09d2 0x2be29f81b0814b)) (q (w 0x2bc26182410149 0xe146968bc705f2 0xb439688110b2e 0x201c2a6832e814b) (w 0x1cb42d3808f014a 0x34b4011807b08fe 0x1841e283b9070a 0x2401683631022))) (q (q (w 0x3e400680110136 0x1ee00180590a62 0x19ca047c47d15a9 0x123424785070856) (w 0x15141cb83cb0a4a 0x13442768d390752 0x34b409580b1001a 0x149439c8810815f)) (q (w 0x15341ea40b1805a 0x201c43580ac8223 0x2c41e583910222 0x11946968365015e) (w 0x26cc17a8b7f0e5a 0x11fc09580cf019a 0x184098815d02ca 0x5dc047836300f6)))) (q (q (q (w 0x3e4008809b005a 0x35c00180590a62 0xb4693802d17f2 0x23e2cd880680f7) (w 0xb242ea82371609 0x236c17c80ff0422 0x12445bf8091034a 0x20f401080230b7e)) (q (w 0x4ec01680590006 0xb44088b7f05f6 0xb42c881da8123 0x25441988412815b) (w 0x8c04880fd015a 0xb45bf800300f6 0x48a048c0590042 0x117c21280e3013e))) (q (q (w 0x349c0bb800301fe 0x27e048802d00f6 0x574023812b1b49 0x16c5bf817701c2) (w 0x349c004807b1b2e 0xbe4048802d17f2 0x260c106409f813e 0x2be1208806815b)) (q (w 0x2c629285351a3a 0x48c05683630796 0x34e41cb827b04e6 0x29c055860d0066) (w 0x154023853900a6 0x20f404d817702ba 0x846968b7f0006 0x1ec6cb805b00b2))))) (q (q (q (q (w 0xb45fc8d270012 0x349c070809f0122 0x14e41414033805a 0x349c0bb86d102ca) (w 0x294156404797f2 0xf145fc8119023a 0xe14696847906c6 0x169c235847d1686)) (q (w 0x14e016847f0e5a 0x1a1c0f980190091 0xbec1b28711032e 0x3444388465099a) (w 0x14e4403815b0226 0x14c053806700fa 0x204469680230096 0x11c2488b43070a))) (q (q (w 0x16404d81770006 0x11ac5bf847d08f2 0x365c02d847f0e5a 0x2fe4693800900f6) (w 0x2042023c02d0066 0x349c018849110e2 0x1cd469c403197f2 0xc4011860d0c4e)) (q (w 0x13c03e8539100e 0x26c03387cd00a2 0x11f41b18b7f00b2 0x11fc396846b08f2) (w 0x349c004807b1b2e 0xbd4016803317f2 0xe5c0584049808e 0x90c02a8d390796)))) (q (q (q (w 0x2fe4693805b0046 0x1ce2025c02d1a5a 0x1541e5404f8a4a 0x1465fc8d2700b6) (w 0x13c02881530061 0x2ac08d88110096 0xbd4024831b014e 0xd8c396805b008e)) (q (w 0x2fe45bf846b1b2e 0x11e423e847f1a4e 0x5dc001807b0066 0x16404d8009005a) (w 0xc6146802d1c9a 0xce070830b02b5 0x39340188177027e 0xca023c02d1a4e))) (q (q (w 0x5dc0238d97027a 0x349c72680310012 0x97406d4033805a 0x3e406b8ad506c6) (w 0x1846cb87f3027a 0x2fe4235803300b6 0x240168e4d1a4e 0x2c2423240098062)) (q (w 0x2da2016c00308c6 0xc600388d506e6 0x119c6ab80211a2d 0x16bc0ba8ab48067) (w 0x1d82023c0290e96 0x2b2450c870113de 0xdf41d9864b0852 0x1eac41786290b16))))))) (q (q (q (q (q (q (w 0x21645ba81070012 0x21b42ca85b50f8a 0x644403404985a2 0x13e02381da8097) (w 0x165435740519b16 0x1560c887c480a7 0x262c07980f106b1 0x1c0402a8761025a)) (q (w 0x20ac02ac807173e 0x243d587191a2e 0x1243e180290e96 0x1546a1405980a2) (w 0x14402c80211aae 0x1d2c00487ab0e32 0x14602487c30052 0x119c02ac0090265))) (q (q (w 0x9445e405180a2 0x201c11f89e9118e 0x1540ed803306f6 0x216402480470052) (w 0x22fc02382448067 0xd2019c0330f6a 0xcc0048d431ac6 0x8fc69f8806808f)) (q (w 0x1fcc36283ff0b06 0xcc3c580211436 0x11cc5cf838e8067 0x4ec02380330f3e) (w 0x21643b08009009e 0xce00180510cce 0x1f0c11f85870f89 0x12cc0e484ac808f)))) (q (q (q (w 0x1c643cf83ed09e2 0x1efc23780090f56 0xcc3728471008e 0x8428c404980aa) (w 0x119c23880470092 0x216401986e500aa 0x1ebc6d88760808f 0x1d2c00480470b5e)) (q (w 0x11e01986e50052 0x182403380ef02e5 0x243c5836f02da 0xcc37280290e96) (w 0x345c12240498006 0x1246038047100e 0x2465040498052 0x1243cf8047100e))) (q (q (w 0x1b94014874b01de 0x1c6400a40478066 0xa43a582b30f56 0xcc37280470f86) (w 0xfc020850c8067 0x12617d85d28083 0x22a2027c149100d 0x1bca028c807036e)) (q (w 0x154c1da4055950a 0x16e09e843880b3 0x1f0a030cb870e91 0x1d2a03dc7bb0a86) (w 0x6a40dd407d8a86 0x14f43a440918356 0x14ec3e2409b8e9a 0x2640ed409f8f96))))) (q (q (q (q (w 0x29e10f8806814b 0x2ae40382431aad 0x2b60dd872b116d 0x1c3439e85eb0de5) (w 0xf4424640b18e8e 0x43c38340cd8966 0x126412786ef0dfa 0x1b240668d9d17be)) (q (w 0x140c16f84f90162 0x2fd40b7880701d2 0x34621e8d270a9e 0xa6415581290651) (w 0x1c0206bc201031e 0x124c24c841d0a12 0x14066868117be 0x3c40d7850302ae))) (q (q (w 0x349c44c816f01e6 0x34412180b1087a 0x1406b806a800b 0x16693843d01a2) (w 0x2cc40338b970b01 0x1d9c2b183cd038a 0x2c62d383c70e5a 0x5bc068c0e909f1)) (q (w 0x125c18e875281af 0x140c0b780cd1b82 0x1b2405881da81b7 0x1adc1208cb88163) (w 0x71412187611856 0x3861e4813b1c4e 0x1adc2818067172d 0x38e72481c50686)))) (q (q (q (w 0x22143a887291c61 0x1b147018d2281f3 0x140c033806d172e 0x38c07c81c50486) (w 0x3861e480b101c2 0x2b4c35b806f0fe5 0x90c3b083971856 0x147401182f501fe)) (q (w 0x1d643b384970b72 0x65c09d8e271d12 0xc30283cd0256 0x38440380790a06) (w 0x1fd405880050792 0x5643b340058012 0x1d4416a87d08047 0x3a433d406f8ef6))) (q (q (w 0x14b40cc821c8163 0x3860e2824114c6 0x38435b80d10cf9 0x370423940e18ec2) (w 0x263407040e38c0e 0x3442a2854d100e 0x8e2068c54d100e 0x125c2398b4b0272)) (q (w 0x1cf417987690b2e 0x181c3ae870f0ece 0x93c19a40e18c16 0x181c23984970ea6) (w 0x11ca07cc13b0c16 0x3e412f40fd892e 0x344070813b01c6 0x34600480050c0e)))))) (q (q (q (q (q (w 0x2c617d80b11319 0x1102037c13b00dd 0x63c12187910162 0x3f43a940e1900e) (w 0x90c3f340e38c0e 0x15342a283cd01c2 0x1600480d1000a 0x201a068c0671489)) (q (w 0x1dbc22980d703ae 0x373401040e1800a 0x76c2d387d101f3 0x38607081078d92) (w 0x1e943a28d870f4d 0x2ca087c76f0eb6 0x14070810f0cb2 0x1fcc07786ea8167))) (q (q (w 0x1d12070c79502de 0x14417d80b111b6 0x1dbc3ad84530f4e 0x3e607c87688223) (w 0x44e00280b30222 0x45e0d680b1100d 0x13e208cc4070d81 0xdbc41386211d22)) (q (w 0x4642bb411b8006 0x4ec08d8807035a 0x26a208cc00306de 0x1ae420b8a2d0396) (w 0x9643be8d3f1846 0xc09d86c90232 0x2cc08881130d32 0x1bb208cc003000a)))) (q (q (q (w 0x46e001879906fe 0xb543b6837f0db1 0xdbc39182d70236 0x476001860b0042) (w 0x13a438983250ef9 0x93c5e88ae5036a 0x4742338723098e 0x44c09d806f0042)) (q (w 0x2cc30581110232 0x101c397406f800a 0x1e9a059c00307ba 0x43c3b78111822e) (w 0x2282002c0050eb6 0x209c2648087066e 0x15da087c0030952 0x26a2089c00306de))) (q (q (w 0x44c484841f03aa 0x37343b441198276 0x1403780210232 0x1d646b182be80df) (w 0x16001800500de 0x1be1b78115021d 0x35a002c0090009 0x4ec035810f8276)) (q (w 0x4666ff865680d7 0x2a2040c10f0101 0x35c403410f8b92 0x5f43d340d797ea) (w 0x1d8a08ec7a10a2a 0xf1c3ad812384ca 0x1d1416a87a68253 0x1d9c2d38122825b))))) (q (q (q (q (w 0x48e36480050eb6 0x446091806b0221 0x4ec3a682d50f95 0x1436481110252) (w 0x1b2408883c704ca 0x444094813b025a 0x10a088c6c9000a 0x155415583a101f6)) (q (w 0x15041c68807009a 0x169c3b187590046 0x44436480050ece 0xc40b88ca8047) (w 0x8c32c81108087 0x3ee08b87ca8047 0x1d8c3f88d630cc9 0x8c08880050e9a))) (q (q (w 0x196417985548247 0x444364802108ce 0x8e0918023078e 0x8a088c07f0d1d) (w 0x9943b740238012 0x19643aa41238d92 0x1ddc00481230253 0x8e00280230b22)) (q (w 0x1e843ed80d7017d 0x134c30a40bf800a 0xc0e2886b1582 0x48c07f81548247) (w 0x1d9c1f68119100e 0x82a08cc6050eb6 0x462091c0e91b6e 0x48e08c8123131a)))) (q (q (q (w 0x2e412a83f90cc1 0x13e440380711472 0x5c07482430f3e 0x48c38a8b31131a) (w 0x3922038c2810232 0x107428440b9931a 0x124c03984230d0a 0x1f0c1cb899107ae)) (q (w 0x2e412180f301e2 0x1814305871f0ea2 0x2e6724886707da 0x3a42338a3d08c5) (w 0xe5c43f8003131a 0x2e42d582430e96 0x1c603888671c92 0x99405cc2431131))) (q (q (w 0x8c05f80710046 0x198c0ed40f1800a 0x2fc03880f1114a 0x1e9a038c0050046) (w 0x1e043ad840b05f6 0x19c074802c817f 0x1f6c1b78b3102de 0x20c42f402d8ec6)) (q (w 0xfec1f186e10d6e 0x1bc403865707ce 0xdbc08a8a010976 0x182c33f87670042) (w 0x8c12140838006 0x3ce253802081e3 0x20c1b480d10f05 0x140118071005a)))))))) (q (q (q (q (q (q (q (w 0x201c1f3843281a3 0x3c4068806f0226 0x8c002802d0106 0x3ec3b1408380e2) (w 0x3ee1c681da81a3 0x34412180810cfe 0x20c33f8023000a 0x129400681048103)) (q (w 0x21401881bf006a 0x2d6c02140318006 0x10cc0708750806b 0x201c08983e70802) (w 0x2d6c72780350062 0x280425d813b0042 0x147248b5b0042 0x8e04080710046))) (q (q (w 0x2264011800501f5 0x1964038402381e2 0x22415240238046 0x224c0cb80d6806b) (w 0x1ddc64f876f0a7e 0x4a2002c0050046 0x1600480050046 0x8e1f4849f0965)) (q (w 0x18e4021c6ad04f1 0x19140ed40718046 0x70401f81ba8103 0x20e3268744807f) (w 0x201a068c8710ea5 0x11a413c40d7904e 0x38601189d70b8a 0x3c60e28cd70025)))) (q (q (q (w 0x1f52089c6c908a1 0x3acc0ed41198d92 0x1ec2fd87c28247 0x143ea412d8c3a) (w 0x4ce00187b88263 0x112a03ec07d0e91 0x40c15b41398c3a 0x1b2409841498006)) (q (w 0x187449b81da8263 0x36e09d80da82a7 0x2cc403382fb11d9 0x1d9c3e886450276) (w 0x143dd854b100e 0x153c21884b282ab 0x125c5a5846d08d2 0x1d7430e814905e6))) (q (q (w 0x1d7c2a588070b2e 0x140432280050ed2 0x20ea0acc13102aa 0x2cc4389814f03a6) (w 0xc4c46d82f7049e 0x152c40381490ea6 0x143de8e890f66 0x4c40aa85010c8a)) (q (w 0x554322855f02b2 0x4e2098c1590262 0x28c3e541398c8a 0x28e322861d0f7a) (w 0x142af89e702a5 0x191400281390146 0x187409140a38262 0x187440f41238c8a))))) (q (q (q (q (w 0x4c600280a30c8a 0x14051812d0245 0x345c0998806825b 0x4e60ed813386f6) (w 0x76c0a7cd8700f9 0x1874098812d0272 0x1405181230c8a 0xee01d82848147)) (q (w 0x18740518dbd03b5 0x28c3be4123800a 0x4c60518196825b 0x12c41d9837d0c6d) (w 0xbf420c80570966 0x1cfc12789f10916 0x36f43aa84970292 0x201c29e85430b2e))) (q (q (w 0x4b409887730a96 0x1405181230ef6 0x1472381da80af 0x48e02b82428147) (w 0x15a444c412d9132 0x28e09680a28263 0x4b600185690385 0x4b409cc83103b5)) (q (w 0x4b60518057000a 0x1ef20a4c349100d 0x2e4002812d0c36 0x4ec40240b980ae) (w 0x2e414680a305f6 0x28e002828d0272 0x1475980570ad1 0x38d205cc0030146)))) (q (q (q (w 0x1402b80a30486 0x120c17d814480af 0x1fcc4988362825b 0x4cc0a7413989fa) (w 0x28c002812300f6 0x2cc202bc0b900ae 0x76a051c76f019a 0x2b1464f81230ae2)) (q (w 0x15e004800500ae 0x29042998b0d1629 0x3a241a140b99486 0x2542066c7a70d9a) (w 0x13cc05c83e7161e 0x2e6001869900ae 0x155a091cc1714bd 0x89420a85cf0556))) (q (q (w 0x33423f84f31312 0x59a099c0570d2a 0x2e410482ab1042 0x4cc1f38b0f00ae) (w 0x63464e41338172 0x58c09585031c6e 0x265466d812303b6 0x105457385cf04ea)) (q (w 0x904233880708b2 0x13cc14689890d2a 0x4cc02b80b9005e 0x1a2423b859e805f) (w 0x290c05c8133005e 0x16bc42a402f80ae 0x48e04880b48173 0x1e8438d87ad0179)))))) (q (q (q (q (q (w 0x2c42b140bd8fb6 0x2c61f687cb0ec6 0x2c405fc0bf0f41 0x4ce31487688163) (w 0x1ae05880bf00d6 0x1d6c3d3824f1411 0x2c664680bd07da 0x2c431480b90ea5)) (q (w 0x2c6017828d00d6 0x1aa05cc20f0eb5 0xf444d5406b805e 0x4ec1f687cb0f06) (w 0x1d2a05ec0b9023a 0xbec24b862d0486 0x118a05fc7530e9a 0x1f14376847f141e))) (q (q (w 0x2634074824301de 0x18a43d380030c52 0x2c405e8133017e 0xbe0358057005e) (w 0x1d7c3b485ad0655 0x2f616181a280d7 0xa343d381bd0f79 0x15ec5318832817f)) (q (w 0x1b0c40386150206 0xd0c03c82250556 0x18ec5378d7b0f0e 0x2fc5988c330b5a) (w 0x1ae001806b0276 0x2fe3b48dcd0bc1 0x169400185691029 0x4b4150411d851a)))) (q (q (q (w 0xbc03580bf023a 0x2e4099406b80ae 0x192c1bc83768173 0x3a400b814b08c6) (w 0x18440ab84670926 0x12d4259898d1662 0x1f2c3d9872107da 0x4ec14685b50206)) (q (w 0x191c75040178006 0x201c00b849703b6 0x36405c828d1b6e 0x90c0358057005e) (w 0xe6c0a581ee802f 0x1cc03b898d10fe 0xfb44c883d7092a 0x31f43e587b30e42))) (q (q (w 0x1cc24b8dc880e7 0x1ce05c8281051a 0x1e843d385151551 0x5c05c80730f3e) (w 0x942b3401780d6 0x1ce28281da80d7 0x1de00b802f051a 0xa3405fc87703b5)) (q (w 0xc03b856881b3 0x225c60888148207 0x76c06c813b180e 0xd2c35940d9851a) (w 0xa3442a8c07112e 0x40c03b80d90172 0x2c5a00bc017005e 0x16341c4402f88f6))))) (q (q (q (q (w 0x21f43f4883c80ef 0x366001800b0022 0x1a92081c30d1951 0x1e2208ec7691b9a) (w 0x3bc352846708fe 0x201a08ec11d131a 0x5343658079004e 0xe5c5778a8707ae)) (q (w 0x90c07787c30dd6 0x393c72e83ed02de 0xa41e485ab10ce 0x4c40ed4027823a) (w 0x36a013c003004e 0x1b542ba8807033e 0x1cf40658b3117ea 0x32e72987451c4e))) (q (q (w 0x7e00f8029004e 0x7e00f80290195 0xb4423f805310d9 0xa3407480ef0dbe) (w 0xc3ad824f0b5e 0x19c59886d6804f 0x3bc01081bf08fe 0x11dc18d405381d2)) (q (w 0x32e00182bf0042 0x7a06dc58d0041 0x3e400f411d8cb2 0x14c0b9401f823a) (w 0x4762fb875a80a7 0x182c30389231351 0x218c0428386825b 0x2f72098c0211266)))) (q (q (q (w 0x4b40748b1103a2 0x189439184b7049e 0x7c30580290042 0x1d8c39d8768825b) (w 0x7c0968767009a 0x232c0618034809b 0xcc018813b0a76 0xdbc07984bb0c2e)) (q (w 0x13400f80290042 0x15a41c640358006 0xc00f804d006a 0x13629b8582806b) (w 0x8423384c70a1e 0x144419040f38052 0x345ea808b12ba 0x26a4374851f086a))) (q (q (w 0xdbc0108029037e 0xacc08d400d8006 0x26444a28dc1092e 0x10fc022828f0722) (w 0x182c059800d01d2 0x1c8c12780f306de 0xd400f80290042 0x242408684848117)) (q (w 0x23244d4887d086a 0x33cc079c0030042 0x22e01a808b047e 0x10fc0b580451a8d) (w 0x343b480e90b2e 0xd4305860f0066 0x7c01480210e46 0x3604587670eb2))))))) (q (q (q (q (q (q (w 0x2e7c36b82b30029 0x3cc07486770dea 0x1c3c3b3800d047e 0x84391808b0eba) (w 0x3601a801f0052 0xa430783390065 0x8fc2b4804c802b 0x340108467002a)) (q (w 0x36001801f006a 0xa43a28e2701c5 0x98c3764015803e 0x4ec4c580ef0dbe) (w 0xd45cf874e806b 0x399c09d80fc806b 0x1d02022c6071cb2 0x10f460b898b01d2))) (q (q (w 0xd42338045173e 0x3400a801f0c2a 0x2e7c21e40358006 0x125c2cb847302d6) (w 0xd43b3875b0ed2 0x7c3058607002a 0x15a46a14015801a 0x1165b286de806b)) (q (w 0x2e7c37d82ff0249 0x4ec2a28497008a 0x10bc3c880330882 0x181c00680150ad2) (w 0x28d2006c003003e 0x561a98357069a 0x32a022c0030d31 0x3e400685f31ac6)))) (q (q (q (w 0x11cc013816e809b 0xa4041860703ea 0x3400f804d0276 0x9e00f804d023a) (w 0x1b7a041ca430305 0x1d1473a80ef1bfa 0x201a045c0290a9a 0x13cc026808b053a)) (q (w 0x9e006801f004e 0x1a3a026c01f0bde 0xd1c043853b0186 0x8423b8a55008e) (w 0x1342b4838d0276 0xc013800d003e 0xc013801f006a 0x11e0068083006b))) (q (q (w 0x11c055823f02cd 0x7c0068027006a 0x7e2f48032801b 0xcca006c0090019) (w 0x162441840278a0a 0x14a40ed86b505ea 0x125c29383190312 0x7c006882b0ea6)) (q (w 0x1d3471388070066 0x3441581350052 0x2e4c5c84035803e 0x1462023c00307ca) (w 0x145a026c01f001a 0x3417f86f30206 0xa401a804d0ea6 0x149c24b801f0a52))))) (q (q (q (q (w 0xa43a680330ea6 0x7c006882b026a 0xd64158134803f 0x9a00fc009003d) (w 0x7c2b4800d0052 0x36c4371404d8006 0x22e29e810b173e 0x26c0778b9f0dcd)) (q (w 0x3264381816f0052 0x26c127808b0f96 0x34026813b0052 0x120c4f487d68117) (w 0x7c006804d0116 0x172c45e401f8012 0xbd40e788871282 0x7640128d150aca))) (q (q (w 0x19c10f82210c2a 0x3411f80290a06 0x13600f813b0006 0x1282045c0291c4d) (w 0x2160018407010a 0x201c006809d0e4d 0x2ae0068134813b 0x1ad2045c09d0115)) (q (w 0xf82061c8071a7e 0x19c64e84071bb6 0x1d4c0618b310006 0x134403809d0116) (w 0xce00f80290066 0x152c3718b9f0215 0x201c077824f05c2 0x4ec0b7800d009a)))) (q (q (q (w 0x7c409c80368117 0x3a407780ab1be2 0x2ed4403800d0052 0x1344c680030906) (w 0x7e00f80330116 0x9e3a4854b004d 0x13400f8569100e 0xc0198029001a)) (q (w 0x7e0018a4d0012 0xa400688770895 0x3405f4033803e 0x21e201bc01f0052) (w 0x1cf407786d7173e 0xfc2026c01f0052 0x13403384a107ce 0x1cf407786d7173e))) (q (q (w 0x152c403869f047e 0xcc006875f006e 0x136001801f0052 0x19c25083e70265) (w 0x201c11f804d02e6 0x1d7c01b854b0d3e 0xcc00f8029001a 0x2e7c0cd400d8006)) (q (w 0x293400f800d1aea 0x221c403400d8006 0xce73d87bc803f 0x1d4a01bc5af0101) (w 0x843f0404d8c52 0x17cc065408188ce 0x27614681348117 0x118a055c8990269)))))) (q (q (q (q (q (w 0xc1f040bf8006 0x38e001845e8187 0x20a207cc0030a61 0xc40641038006) (w 0x436001859c8217 0x274208dc00316f5 0xc44f412d8006 0x4d600187ea8267)) (q (w 0x233a09cc003056d 0xc07241458006 0x52e0018a2c81cb 0x21020a6c00311a5) (w 0xc15f414f8006 0xe001833682a7 0x201a0aac1ed100d 0x224403415783d6))) (q (q (w 0x5660e388068113 0x201a0aec21d100d 0x8fc40341658442 0x5ae111880682cf) (w 0x201a0bac1e9100d 0x8644034183838a 0x21e0438806830b 0x201a0c4c215100d)) (q (w 0x804466418d916a 0x64e10081cc8323 0x201a08dc11b100d 0x2e744034199955e) (w 0x67e61088068337 0x201a0d2cb8b100d 0x364440341a99142 0x6be100888e8357)))) (q (q (q (w 0x201a0d8cc09100d 0x51440341b7858e 0x6f61008d1a828b 0x201a0dfc9bf100d) (w 0x231c4034095812a 0x71610085ba8387 0x201a0e3cbc1100d 0x3404403415182a2)) (q (w 0x72e6b888068393 0x201a0e6c2010c3d 0x8043f741d1972e 0x756392880683a7) (w 0x201a0ebcdd3100d 0x7440341d99b96 0x6760ce8806803b 0x201a0f1c1e3100d))) (q (q (w 0x1f1c40341e98bae 0x7b63f2880683d7 0x1420f7c409100d 0xa4c40340518402) (w 0x2ce10080b283e3 0x201a042c085100d 0x3c440340318062 0x4c6098880681e3)) (q (w 0x201a023c047100d 0x179439e406f80de 0x15a04dc09b0e92 0x3405241f3801a) (w 0x7de489809c814b 0x1ef20fec28d05c1 0x7fe00680991af6 0x7fc29e884f0f95))))) (q (q (q (q (w 0x274006809903ee 0xbec24b805883ff 0x49c07b800d0132 0x3404e809903fe) (w 0x90c00481f7051a 0x40e1b8810281ef 0x11a093c0f910be 0x11e1d1808702aa)) (q (w 0x56a050c0a103a1 0x33840508063034e 0x10842e880e304e6 0x73c42f80dd0b46) (w 0x3bc21f84cb0cb6 0x2c341b181270dae 0x1da400687590502 0xe740db85668143))) (q (q (w 0x28206ec53307fe 0x374140802f008e 0x3dc04e875f0a96 0x142c41140a183e6) (w 0x3e4081801281df 0x3bc006895881f3 0xd8c07c824f051a 0x37405080d9005e)) (q (w 0xa0402381f301ee 0x152c2bc877281df 0x27400680a101de 0x2bc04240a18486) (w 0x1da42a5832a810b 0x2405040ef8ebe 0x152c0d687728143 0x1d5434f801681ef)))) (q (q (q (w 0x125c0514103801a 0x28e00681970efa 0x28c1708a0911c5 0x2841468103049e) (w 0x90c050800d023e 0x1600680050143 0x2c402980670115 0x14e00280a1001a)) (q (w 0x2dfc00680170ea9 0xd3c09840a3801a 0x2c6050800502da 0x20fa081c1fd0171) (w 0x21d40fa81f900b2 0xa34006810302c2 0x40e05880598172 0x2c40fe811d0145))) (q (q (w 0x28c0c588748147 0x28e00680b10206 0x8443184670a6d 0x2fe4051839d0142) (w 0x28e051800d0236 0x166051800900b1 0x1d543b1854100a5 0x6b43e54053801a)) (q (w 0x14c01b85410eee 0xde02c8009001a 0x14e05080050106 0x1662798dcd12a1) (w 0x1da401b80050142 0x3f2058c1fd0147 0x343be876f032e 0x12040f480cc81fb))))))))) (q (q (q (q (q (q (q (q (w 0x16bc48f86ed162a 0x93c05080371486 0x14c05880fd0146 0xc42066c005051a) (w 0x28240664103892e 0x14c14680b101fa 0x2c52051c0a3049e 0x2fe472681e90902)) (q (w 0xdc00680a31486 0x1e9a051c0050142 0x28c2d7828d1006 0x14050805900a6) (w 0x1f2a002c009006e 0x90a01bc1ad0152 0x177c3db4005800a 0x119c1b280be80a7))) (q (q (w 0x1ddc29d877480b3 0x28e00280fa8143 0x28c00285e70ec1 0x42c4b386d68147) (w 0x841b7847f08ee 0x392400687550172 0x2414080a310ee 0x346a180168147)) (q (w 0x2c623f80208153 0x3400280a10155 0x2e605889588143 0x2e43b781971821) (w 0x1dd40f980a30142 0x24006877d000a 0x1444c80348143 0x226404f81da806b)))) (q (q (q (w 0x143f6409f800a 0x2c402486e48173 0x27c05c853b1a86 0x28c0f980a1006a) (w 0x2c40f94049800a 0x1405c8d43006a 0x33606a86e68173 0x12404f80a10172)) (q (w 0x1cc46b588628093 0xc423384b507ce 0x3400b836f0042 0x182c01a80a1000a) (w 0xc605180490502 0x5c04fc0b10199 0x12430580310f96 0x2840f9800d006a))) (q (q (w 0xc40c880aa8063 0x36ec1434035800a 0xc4050822f000a 0x28c1178a6f0092) (w 0x7ca018c0310142 0x2a43e580a1013e 0x1405080350062 0x3416c40318012)) (q (w 0x12603581c2806b 0x8d40f280690f05 0x4ec68a8a6f03f6 0xbec44c87ab0d8a) (w 0x342b88eb31c6a 0x345c140837b010a 0x1a60188005013a 0x150c3fc84970249))))) (q (q (q (q (w 0x38d417d889900d2 0x1404e85711d66 0xdec0428489001a 0x14140809d1a2e) (w 0x51c3aa40698062 0x1444c8031001a 0x34041801680d7 0x7cc034803100d6)) (q (w 0x20c0f9406b8012 0x1e4204ec0690062 0x2742208e850206 0x1a40188005001a) (w 0x1600481f300d6 0x1d343a9849702f9 0x14006873f0e7a 0x1a600280da8063))) (q (q (w 0x1a0a035c0050135 0x2762d6809b817a 0x263415580e912e9 0x2640a18d0b1af6) (w 0x3404e87f51226 0x1ac0f9814502d2 0x1ac41587f480d7 0xa3424b85288133)) (q (w 0x1d7c3de82fb0a4e 0x3a842d6800d0ee6 0x1ae03580991c7a 0x7cc03582950486) (w 0x1406d806b8062 0x27616180f08133 0x60c45681a902aa 0x27c043809c813f)))) (q (q (q (w 0x2640c188ad02d2 0x27602281f300d6 0x27e0b6835d0195 0x1ac04c824300dd) (w 0x35ea035c009013a 0x3e452f86d50212 0xbc1b1898d092e 0x1d0c03580570ea6)) (q (w 0x14006873f0e7a 0x1a4023806b01ba 0x1d4c71381dc808f 0x1cfc03580850d6a) (w 0x143a5873d001a 0xbc52e4047808e 0x374034c2c300af 0x1be023806b0eb2))) (q (q (w 0xbc586814f06c5 0x1be03781f2805f 0x358c06e815300d1 0x1bc035804703e6) (w 0x90c1504045808a 0x11c035804503e6 0x1ac0f781f2808b 0x1160048047008a)) (q (w 0x9a023c00d00e9 0x114121858d0042 0x254a013c0050e7a 0x1cfc3a982fb1c4e) (w 0x114697873d001a 0x9e00280270e96 0x1a6022828d0409 0x343b985ad0149)))))) (q (q (q (q (q (w 0xda037c28d00d7 0x1dfa01bc045051a 0x11401b8ea10b5a 0x48a01bc06900de) (w 0x1d8c117875d00ce 0x1a6022800d0eaa 0x4a2037c0370485 0x1a40454075801a)) (q (w 0x7cc02287630a82 0x1964037406980de 0x12ec300406980d2 0x9c03780690906) (w 0x6ca034c00903e6 0x1ccc0b8863f0456 0x2ec50c406f8372 0x65c0b7800d0eaa))) (q (q (w 0x14a417e806f001a 0xe43be8527092e 0x1dd4023832d10ba 0x1c443b887770ee6) (w 0x5a4146800d0eaa 0xdc022819103e6 0x12c2023c02700d2 0x12cc1fb83f30b82)) (q (w 0x1d8c3b48527092e 0xa342da875d0ec2 0x29bc3e2408b83e6 0x2761648e388133) (w 0x27437680eb02dd 0xe4336806f036a 0xbdc0ef87b30e42 0x8bc0f98e890b0a)))) (q (q (q (w 0x341458d99008a 0x1140c881f302d2 0x8bc04c877f065a 0xdc023808b008a) (w 0x1f2a01cc02700d2 0x38bc3df87db0462 0x114023808b0072 0x27a01bc03700d2)) (q (w 0x1d401b403980ce 0x6d403380ac808f 0x131c1b58bd10196 0x11c022819103e6) (w 0x217a034c069006e 0x176c08a809f00fe 0x9c0b487590ed2 0x1be034803703e6))) (q (q (w 0x3a2203ac817013d 0xa2c00780751b32 0x1140f98169001a 0x9c01b804700de) (w 0x1a401b8027022a 0xb60048037005a 0x1143af85ad01dd 0x4d4017885a806f)) (q (w 0x2cc436680670296 0x1ecc3de854b045a 0x5a4006877d0e42 0xb402280b3004e) (w 0x1bfc3b9402f83e6 0x6b40224047801a 0xdc01780f7008e 0xbe1468045001a))))) (q (q (q (q (w 0x1140178d170fe9 0x1ef43fc8326806f 0xdc2d68e3d0ebe 0x1140178d17008e) (w 0x7cc0168083051a 0x9c1508243005f 0x24017802d03e6 0xb61cf80c2804f)) (q (w 0xc4322819500d5 0x9c0068016805f 0x1f5a022c02f006f 0x1140b0811d022e) (w 0x90c0138031005e 0x1a2c0748058805f 0x1dbc0d7803190fe 0x1ddc1038027001a))) (q (q (w 0x5c013802f001a 0x9c0178dff001a 0x11673d877c805f 0x3400b87770ede) (w 0x5e013802f1a86 0xd2017c1d3054d 0x2400b4047804e 0x341c9873e802f)) (q (w 0x140304059800a 0x16401b8393004e 0x11fc017405983e6 0x1943b7402f8592) (w 0x186006802700b2 0x34543cd82b50075 0x4ec2398d7b14de 0x238c17d82c11662)))) (q (q (q (w 0xdec34f838b0a02 0xa340138061006e 0xdc023403b80b2 0xee013803b1be2) (w 0x5c00281ef0e79 0x340c7873e808f 0x7bc03b4059800a 0x5c002804700b2)) (q (w 0x5e0118042800b 0x7cc01d80350009 0x14401b4035804e 0x9c0068005006a) (w 0x16004803b03e6 0x974002400d85a6 0xd61838004804f 0x1201bc30b0009))) (q (q (w 0x55c002403b8be2 0x14609f8004808f 0x1202cc2e90009 0xbbc0024061827a) (w 0x1a6175800480cb 0x12006c00d03cd 0xb8c002406b88aa 0x1d60ba800480df)) (q (w 0x1203bc18d0009 0x1ebc002408b8b26 0x27609680048133 0x12050cbd90009) (w 0x311400240a38336 0x2a612b8004814b 0x12055c6230009 0x13c00240ad99d6))))))) (q (q (q (q (q (q (w 0x2c60a88004809f 0x12059c9690009 0x72c00240b995d6 0x32e13480048177) (w 0x12025c04b0009 0x75c00240cd83aa 0x7600e800481ab 0x1206dc19d0009)) (q (w 0x16c00240dd83c6 0x1621d800480b7 0x1ea075c0890db5 0xac0a640ef8272) (w 0x1462015c08903b2 0x3234026408981aa 0x32c0a480dc809b 0x243405140cb9a8e))) (q (q (w 0x131404440d58076 0x22604c85050d92 0x202039c6c900e5 0x2b2a040c6e50a86) (w 0x53402d80f186e2 0x242202dccbd0312 0x38c1d580dd0842 0x351c02d80250a3e)) (q (w 0x20840e1405b80f6 0x119c238808100b6 0xac46868b4b1d6a 0x12c2cb84970ae2) (w 0x2164066807b1c6a 0x216404481db1062 0x91202dc831013a 0x20c404e805b00fa)))) (q (q (q (w 0x1f6418814080b7 0x12fc23880cb0101 0xac4417804f00f6 0x1ec71a804b0ae2) (w 0x33404e808900fa 0x29fa027c05b00d6 0x11a42de85c50d7e 0x18a41fa873f08da)) (q (w 0x1ad4025882f092e 0x1c343a387510ea6 0x21640448085009e 0xd400f404b813a) (w 0x1240af401f859a 0x13e03080688093 0x38d424b878f0091 0xdc15480f080b7))) (q (q (w 0xee4095812f1d6a 0xe441d383bd1356 0x1ae0c4814d0186 0x196c56580c9009d) (w 0x208402d404f8be6 0x3ad202dc01f0ae2 0x19c13f869b006e 0x24240b285a301be)) (q (w 0x12456581cf004e 0x1aa015c0cd0056 0x13c75a4049819a 0x1241da82f50606) (w 0xac11284b307ce 0x334233805b0556 0x7c2b88099010a 0x38d44178e35092e))))) (q (q (q (q (w 0x224025809900e6 0xabc5fc401f813a 0x224042801f02ee 0xdec0398098803f) (w 0x36a00fc09d003e 0x392015c0eb0272 0xac05180d5000e 0x26400f84c5008e)) (q (w 0x3ac0778244800f 0xae30e801f000e 0x4a024c0a9033d 0x1142025c05100c2) (w 0x1c42c861d0056 0x1ac41da40078132 0x37403b80ad044a 0x1dcc0b480bd0026))) (q (q (w 0x1b240ed85ad0052 0xb2015c09d1056 0x21c161805707fe 0x27405e8acb005b) (w 0xac36481db02d2 0x13e00f80070012 0x2f40b4802d0d05 0x24015804f0b5a)) (q (w 0x44a015c01f000e 0xcc31d402d813a 0x1b2405881db0b5a 0x7c04e802b06f6) (w 0x2bc05d809a8067 0x38f40248c2b0d86 0xcc01685ad0c76 0xac00f8007013a)))) (q (q (q (w 0x57a003c0990012 0x2f5c3be401f80b2 0xae3ba876f0dee 0xb6281806702d5) (w 0x1a019c3c70489 0xca024c4c70c4a 0x27402440339a86 0x264019c09d0066)) (q (w 0x18c1c280e68093 0x39a41ff8909074e 0x1d40238007010a 0x1012027c065004a) (w 0x58a02bc3e71b1a 0x6842078e0d0786 0x942b3804f00ae 0x6ac03284f504ea))) (q (q (w 0xd4606833b038e 0x12400382af02ce 0x19d4355404f808e 0x2f440c2800280af) (w 0x11c263804706de 0x10bc0ed4003800e 0x16402b80d080b3 0xdc6c583c7182e)) (q (w 0xc027806505ea 0x36ac3be405b808e 0x1d4a032c67500c7 0x362c031806506aa) (w 0x1df4742832a80c7 0x362c1e3880880cb 0x132c1d5406b808e 0x9403282b100d6)))))) (q (q (q (q (q (w 0x13c001804900b6 0x76a012c3c7008e 0x11c6c583c716ae 0x13c0128058809f) (w 0x11c0018d8b078e 0x1d4c02a8744804b 0x1d94351404f8e96 0x6fc06e4055914e)) (q (w 0x131c0038025004e 0x2e2012c009008e 0x18d202dc0250076 0x3cc3f980e9120a) (w 0x160c2c6803507fe 0x36c1b780210a1e 0x18a032c007098e 0xf1c032805905ea))) (q (q (w 0x12403480351b16 0x12201ac05b004a 0x2ef407940598356 0x1c0df850f00ee) (w 0x196216877480c7 0x7b405080e91289 0x1ad2035c2b11042 0x1ac3a587451856)) (q (w 0x1b2a032c08f00ca 0x1943e187a51856 0x9c009808f078e 0x57c03181bf049a) (w 0xd4003802500b2 0x24024805b098e 0xd600f80258132 0x12606380cf0301)))) (q (q (q (w 0xd40958817014d 0x1c019850f004a 0x14aa02cc09d098e 0x15a02dc2af012e) (w 0x137402d802b00aa 0x5746c5812b0092 0x1c0cc8061014e 0x7403085f9009e)) (q (w 0xd401280a70332 0x16404e8033078e 0x1e945eb87068093 0xac18987d10f86) (w 0x564016402b809e 0xac03080510026 0x164024822502ce 0x4ac0038033013a))) (q (q (w 0x2640048035004a 0xae002815e804b 0xb600380250362 0x60c03a80a90129) (w 0xeaa019c007004a 0x2ac27185610aba 0x2bc0e48bf90556 0x6a40ae80a9003a)) (q (w 0x60c0c780290066 0x760038025005a 0x6042e380c504fd 0x131c2708027017e) (w 0x740af806f008e 0x11240694025800e 0x13742e785d504fa 0x1c00e8027004a))))) (q (q (q (q (w 0x13842e3810c804b 0x1c02384c70b46 0x13741ca402d803a 0x94060827f005a) (w 0x1c0af806f004e 0x31a405f4025803a 0x11244a8402d89c2 0xb6069802d09ba)) (q (w 0xce2708c690265 0xb401984dd0939 0x9c03a802504ea 0x740038047098e) (w 0x212c3c286de804b 0x13a016c047009a 0x24c01640338b5e 0x19c00e85d104fa))) (q (q (w 0x12623f802c806b 0x1d401a8d470059 0xb3c016403580ce 0x19c0468049006a) (w 0x94273816506ca 0x131c06e80750006 0xe003801d008e 0xc0c4809f0039)) (q (w 0x11c0bf4003800e 0x942d7804c804b 0xb60198178804b 0x1a001c0030049) (w 0x9602384c7037e 0x7c01280090005 0x1ba427d81048007 0x1c05c8005003f)))) (q (q (q (w 0x119c3a740058006 0xdc139827b0ba2 0x74002802700d2 0x124425840058006) (w 0x4c586805f02c6 0x9ac00e85d108ce 0x1a4013826f04e2 0x5fa009c003006e)) (q (w 0x4c01980b90076 0xc00280b90076 0x131c4d9801e800b 0x4e0028007013a) (w 0x4c04e804b0059 0x2f8a002c0050d92 0x4e0ac816b0056 0xc00980090009))) (q (q (w 0x3352001c099000e 0x1c12002c27104d6 0x1a402580830912 0x2c540578467000a) (w 0x7ac0ac8ae7181a 0x2740af84c7014a 0x74001809909e6 0xb0c0594003800e)) (q (w 0x1c0018183003a 0xc04e87968007 0xa002c6c90a0a 0x20b400140079942) (w 0x4e04e8d8b0b5e 0xc04e84c70399 0x200a009c0050026 0x1d1426381bd078e)))))))) (q (q (q (q (q (w 0x27402687530bb2 0x8400980050006 0x1600280130b1a 0x4e1f680311941) (w 0x8bc03c865d1941 0x2d422380e0803b 0x4c3b7401f8f92 0x9600e810e8027)) (q (w 0x37fc00e80290089 0x119c5638648804f 0x206c155882f0a2a 0xa43b787a71b16) (w 0x14013879f0006 0x4a013c09d0006 0x362c6ff8029004a 0x2740018005004e))) (q (q (w 0x1f0426e80b28027 0x119c37380bf0592 0x963d682790d5a 0x1ab401280ff0dcd) (w 0x29fc01187ad04f2 0x1e8438d87ad0652 0xa43bb82290f96 0x137405f40238006)) (q (w 0x9623f87c101fe 0x2cc01280710dcd 0x89c11480230556 0x1e8438d87ad0006) (w 0x48c01487770f96 0x1ddc3d680031bfe 0xf7c02140238052 0x5cc5fa86e70082)))) (q (q (q (w 0x8c02981c502f6 0x1eb46c580031bfe 0x1efc3e587a10e36 0x1e843e58777003e) (w 0x4c3d6871b1452 0xc6ff80050052 0x1fdc18a4013813a 0x13cc3e789cc803f)) (q (w 0x4c002809d098e 0x8e014865e8027 0xf7c0e081e10375 0x8a400b80ed0ca6) (w 0x7c00bc0791942 0x1ef42b9802f0dc6 0x38f42d687170f52 0x27414080790e3a))) (q (q (w 0x355c6c58023007a 0x140018013013a 0xfe4328803e8027 0x2441148b77026e) (w 0x9641a80028047 0x400c800d0375 0x2dc09b80230caa 0x140c00f854d044e)) (q (w 0x134414085011942 0x164400180790a9a 0x169c3d8871f0052 0x3d400d83da8003) (w 0x134400b8b770c86 0x1f0c3d8871f0fa2 0x2dc00182810a9a 0xaf400180790a06))))) (q (q (q (q (w 0x169c2c88001000e 0x140098029004a 0x355c08040018006 0x4c2e48003013a) (w 0x462000c0010f4e 0x400980031be2 0x217403f86b88003 0x119c63481a31176)) (q (w 0x8404f8ae50eee 0x5a401487730106 0x26ec5e840078b5a 0x8bc00f400d8006) (w 0x1e26380070006 0x31a43e981a30221 0x8404f8ae5001a 0x5a40148003000e))) (q (q (w 0x2740a08039098e 0x404180050002 0xb0c0c980b2800f 0x40b48003000e) (w 0x2740c84005800a 0x404180050006 0x1c04e8d16800f 0x41c002c003000a)) (q (w 0x19fc00287d50002 0x13a423384d6800f 0x1f1457280210b2e 0x2742638d170f86) (w 0x151c30580050002 0x2640048003000e 0xe2338a508003 0x2002c00b0001)))) (q (q (q (w 0xd34000400786a2 0x3600780008017 0x2007c0110001 0x3c02e4011869e) (w 0x52009c00d000a 0xac00080d701b2 0xc3ca40158016 0xa0400480d90242)) (q (w 0x1db2001c00107da 0x1d0c014849b003a 0x15b434787810006 0x14006800f0002) (w 0x1d0a00ac0150007 0x1c2d685b10116 0x200bc0010056 0x34007800503e2))) (q (q (w 0x1e1c00b856d03b6 0x340008003002a 0x2bc2001c00f000a 0x3a40c0400d834a) (w 0x2c003800902e6 0x19c036800c800f 0x1400080030f02 0xd0400340038026)) (q (w 0xc00340018002 0x61c00340018002 0x8800b0002 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h45 h48 h79 h84 h86 h90 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1129,Z2041,(R u63 Z3234 63)⟩,⟨Z332,Z1341,Z2265,Z3703⟩,⟨(R u107 Z554 107),Z1515,Z2700,Z3956⟩,⟨(R u15 Z782 15),(R u98 Z1826 98),Z2947,Z4080⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1180 u95 95) u119 119),(R u107 Z2094 107),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z398,(R (R Z1389 u95 95) u123 123),(R u48 Z2345 48),Z3848⟩,⟨Z613,(R u63 (R u15 Z1573 15) 63),(R Z2750 u119 119),(R Z4015 u126 126)⟩,⟨(R (R Z825 u79 79) u112 112),Z1888,(R u90 Z3001 90),Z4110⟩⟩,⟨⟨(R u1 Z212 1),Z1218,(R u98 Z2160 98),Z3424⟩,⟨(R u65 Z434 65),(R u90 Z1423 90),Z2525,Z3910⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1657 u95 95) u128 128),(R u63 Z2815 63),Z4036⟩,⟨Z941,(R u98 Z1943 98),(R Z3093 u188 188),Z4159⟩⟩,⟨⟨Z288,(R u90 Z1271 90),(R (R u107 Z2220 107) u123 123),Z3560⟩,⟨(R u90 Z497 90),Z1480,(R (R Z2641 u119 119) u123 123),Z3932⟩,⟨Z721,(R u98 Z1739 98),Z2904,Z4060⟩,⟨Z1039,(R Z2008 u119 119),(R u63 Z3135 63),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1150 u151 151),Z2053,(R u63 Z3240 63)⟩,⟨Z345,Z1351,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3726⟩,⟨Z575,Z1529,(R Z2722 u181 181),(R Z3960 u126 126)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z1837 98),Z2958,Z4093⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R u34 Z2119 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3866⟩,⟨Z617,(R Z1628 u160 160),Z2756,Z4020⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1904 u109 109),(R u63 Z3023 63),Z4141⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1231 u84 84) u86 86),(R u107 Z2198 107),Z3491⟩,⟨(R u65 Z446 65),Z1430,(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R u63 Z2823 63),Z4044⟩,⟨Z963,(R u98 Z1950 98),Z3113,Z4163⟩⟩,⟨⟨(R u15 Z302 15),Z1280,(R u48 Z2235 48),Z3604⟩,⟨Z512,Z1493,Z2647,Z3937⟩,⟨(R u15 Z727 15),(R u107 Z1777 107),(R (R Z2910 u119 119) u128 128),(R Z4064 u126 126)⟩,⟨Z1063,(R u48 Z2013 48),(R u63 Z3139 63),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1155 u151 151),(R Z2061 u112 112),(R (R u63 (R Z3247 u47 47) 63) u191 191)⟩,⟨Z353,(R Z1363 u155 155),Z2329,Z3773⟩,⟨Z593,(R u63 Z1557 63),Z2732,Z3987⟩,⟨(R u48 Z793 48),Z1852,(R Z2962 u123 123),Z4098⟩⟩,⟨⟨Z172,Z1192,(R u34 Z2132 34),Z3321⟩,⟨Z406,Z1401,(R (R u48 (R Z2458 u47 47) 48) u176 176),Z3898⟩,⟨(R u45 Z628 45),Z1643,Z2776,Z4028⟩,⟨(R u18 Z886 18),(R u34 Z1916 34),(R u63 Z3036 63),Z4149⟩⟩,⟨⟨(R u65 Z233 65),Z1251,(R u107 Z2205 107),Z3498⟩,⟨(R u65 Z452 65),Z1439,Z2594,Z3920⟩,⟨Z701,(R u98 (R u65 Z1694 65) 98),Z2862,Z4048⟩,⟨(R Z969 u81 81),Z1962,(R (R Z3120 u123 123) u128 128),(R Z4167 u126 126)⟩⟩,⟨⟨(R u15 Z314 15),(R u90 (R u82 Z1323 82) 90),(R u48 Z2242 48),Z3635⟩,⟨(R u15 Z524 15),(R Z1497 u95 95),Z2673,Z3943⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u107 Z1790 107),(R Z2933 u185 185),Z4071⟩,⟨(R (R Z1070 u81 81) u86 86),Z2021,(R u127 Z3165 127),(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1167,(R u45 Z2070 45),(R u63 Z3266 63)⟩,⟨Z391,Z1369,(R u48 (R u45 Z2333 45) 48),Z3813⟩,⟨Z600,(R u63 Z1568 63),Z2746,Z4007⟩,⟨Z814,(R u45 Z1867 45),(R Z2989 u26 26),(R Z4102 u126 126)⟩⟩,⟨⟨Z194,Z1202,(R u98 Z2151 98),Z3328⟩,⟨(R u1 Z420 1),Z1413,Z2499,Z3903⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z1653 u95 95),(R (R (R Z2805 u86 86) u114 114) u126 126),Z4032⟩,⟨Z924,(R u98 Z1936 98),Z3075,Z4155⟩⟩,⟨⟨Z244,(R u90 Z1264 90),(R u107 Z2214 107),Z3525⟩,⟨(R u90 Z488 90),(R Z1471 u157 157),(R Z2620 u179 179),Z3925⟩,⟨Z713,(R u98 Z1731 98),Z2875,Z4052⟩,⟨Z1023,(R (R Z1983 u47 47) u167 167),(R u63 Z3125 63),Z1023⟩⟩,⟨⟨(R u15 Z320 15),(R u90 (R u82 Z1331 82) 90),(R u107 Z2253 107),Z3642⟩,⟨(R u107 Z542 107),Z1503,Z2690,Z3948⟩,⟨(R u15 Z778 15),Z1799,Z2943,Z4076⟩,⟨(R Z1075 u81 81),(R u48 Z2029 48),(R Z3200 u190 190),(R Z1075 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1132,Z2043,(R u63 Z3236 63)⟩,⟨Z333,Z1344,Z2269,Z3704⟩,⟨(R u107 Z558 107),Z1516,Z2703,Z3957⟩,⟨(R u15 Z783 15),(R u98 Z1827 98),Z2955,Z4089⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1181 u95 95) u119 119),(R u107 Z2106 107),(R u63 Z3271 63)⟩,⟨Z399,(R (R Z1390 u95 95) u123 123),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3849⟩,⟨Z614,Z1606,(R Z2752 u119 119),Z4017⟩,⟨(R (R Z826 u79 79) u112 112),Z1894,(R u90 Z3007 90),Z4111⟩⟩,⟨⟨(R u1 Z213 1),Z1228,(R u98 Z2163 98),Z3428⟩,⟨(R u65 Z437 65),(R u90 Z1424 90),(R (R Z2537 u81 81) u114 114),Z3912⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1658 u128 128),(R u63 Z2817 63),Z4037⟩,⟨Z960,(R u98 Z1944 98),(R Z3094 u188 188),Z4160⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1273,(R (R u107 Z2221 107) u123 123),Z3561⟩,⟨Z498,Z1482,(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨Z722,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2906 u119 119) u128 128),Z4061⟩,⟨Z1044,(R Z2009 u119 119),(R u63 (R u45 Z3136 45) 63),Z1044⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1151 u151 151),Z2056,(R u63 Z3241 63)⟩,⟨(R Z347 u79 79),Z1356,(R (R (R u45 Z2299 45) u47 47) u173 173),Z3729⟩,⟨(R Z587 u140 140),(R u90 Z1532 90),(R Z2724 u181 181),Z3981⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z1838 98),(R Z2959 u123 123),Z4094⟩⟩,⟨⟨(R u65 Z130 65),Z1189,(R u34 Z2122 34),Z3317⟩,⟨Z403,Z1394,(R u127 (R u107 Z2425 107) 127),Z3868⟩,⟨Z618,(R Z1629 u160 160),Z2761,Z4021⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R u63 Z3025 63),Z4143⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1234 u84 84) u86 86),(R u107 Z2200 107),Z3493⟩,⟨(R u65 Z447 65),(R u90 Z1432 90),(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨Z681,(R u34 (R u1 Z1669 1) 34),(R u63 Z2824 63),Z4045⟩,⟨(R (R Z964 u81 81) u84 84),Z1955,Z3117,(R Z4164 u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R u90 (R u82 Z1316 82) 90),(R u48 Z2236 48),Z3613⟩,⟨(R u15 Z513 15),(R Z1494 u95 95),Z2652,Z3938⟩,⟨(R u15 Z735 15),Z1778,(R Z2911 u128 128),Z4065⟩,⟨Z1064,(R u48 Z2016 48),(R u63 (R u45 Z3140 45) 63),Z1064⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1156,(R Z2062 u112 112),(R u127 Z3255 127)⟩,⟨Z384,(R Z1364 u155 155),(R u48 (R u45 Z2330 45) 48),Z3774⟩,⟨Z595,(R u63 Z1560 63),Z2735,Z3990⟩,⟨(R u48 Z795 48),(R u45 Z1854 45),(R Z2964 u123 123),Z4099⟩⟩,⟨⟨Z185,Z1197,(R u34 Z2135 34),Z3323⟩,⟨(R u1 Z408 1),Z1404,(R (R u48 (R Z2459 u47 47) 48) u176 176),Z3900⟩,⟨(R u15 Z630 15),Z1644,Z2782,Z4029⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 Z1917 34),(R Z3042 u43 43),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1256 u26 26),(R u107 Z2207 107),Z3506⟩,⟨Z455,Z1447,(R Z2615 u179 179),Z3922⟩,⟨Z707,(R u98 (R u65 Z1695 65) 98),Z2863,(R Z4049 u126 126)⟩,⟨(R u18 Z971 18),Z1968,(R Z3121 u123 123),(R u18 Z971 18)⟩⟩,⟨⟨(R u15 Z315 15),(R u90 (R u82 Z1325 82) 90),Z2243,Z3637⟩,⟨(R u15 Z529 15),(R Z1499 u95 95),Z2678,Z3944⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),Z1791,(R Z2934 u185 185),Z4073⟩,⟨(R (R Z1071 u81 81) u86 86),(R u48 Z2025 48),(R (R Z3175 u109 109) u126 126),(R (R Z1071 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1176 u95 95),(R u45 Z2083 45),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z392,Z1370,(R u45 Z2339 45),Z3816⟩,⟨Z606,(R u63 (R u15 Z1569 15) 63),(R Z2747 u119 119),Z4009⟩,⟨Z815,Z1875,(R Z2990 u26 26),Z4106⟩⟩,⟨⟨(R u1 Z206 1),Z1205,(R u98 Z2152 98),Z3357⟩,⟨(R u1 Z421 1),Z1414,Z2511,Z3904⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1654 u95 95) u128 128),(R u63 Z2808 63),(R Z4033 u126 126)⟩,⟨Z934,(R u98 Z1937 98),Z3081,Z4156⟩⟩,⟨⟨Z275,(R u90 Z1265 90),(R (R u107 Z2217 107) u123 123),Z3546⟩,⟨Z489,(R Z1473 u157 157),Z2624,Z3926⟩,⟨Z718,(R u98 Z1732 98),Z2897,Z4053⟩,⟨Z1027,(R (R Z1984 u47 47) u167 167),(R u63 Z3126 63),Z1027⟩⟩,⟨⟨Z323,(R u90 (R u82 Z1332 82) 90),(R u107 Z2257 107),Z3670⟩,⟨Z546,Z1504,(R (R Z2696 u84 84) u114 114),Z3949⟩,⟨(R u15 Z779 15),(R u34 Z1802 34),Z2944,Z4077⟩,⟨(R u18 Z1077 18),(R u48 Z2031 48),(R Z3201 u190 190),(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1135,Z2044,(R u63 Z3237 63)⟩,⟨Z336,Z1349,(R Z2275 u112 112),Z3706⟩,⟨(R Z559 u79 79),(R Z1525 u26 26),Z2707,Z3958⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1828 98),Z2956,Z4091⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R Z2115 u109 109),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z400,(R Z1391 u123 123),(R (R Z2377 u109 109) u112 112),Z3850⟩,⟨Z615,Z1607,Z2753,Z4018⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1900 u109 109),(R (R Z3012 u114 114) u126 126),Z4112⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1229 u84 84) u86 86),Z2166,Z3488⟩,⟨(R u65 Z441 65),Z1426,(R (R Z2538 u81 81) u114 114),Z3913⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 (R u1 Z1663 1) 34),(R u63 Z2820 63),Z4038⟩,⟨Z961,(R u98 Z1948 98),(R Z3096 u188 188),(R Z4161 u126 126)⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1274,(R (R u107 Z2222 107) u123 123),Z3582⟩,⟨(R u90 Z501 90),Z1490,(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨Z723,Z1746,(R (R Z2907 u119 119) u128 128),Z4062⟩,⟨Z1046,(R Z2010 u119 119),(R u63 Z3137 63),Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1153 u151 151),(R Z2058 u112 112),(R u63 Z3243 63)⟩,⟨(R Z348 u79 79),Z1357,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3756⟩,⟨(R Z588 u140 140),(R u90 Z1538 90),(R Z2726 u181 181),Z3983⟩,⟨(R u48 Z790 48),(R u98 Z1839 98),(R Z2960 u123 123),Z4096⟩⟩,⟨⟨Z139,Z1190,(R u34 Z2125 34),Z3318⟩,⟨Z404,Z1399,(R u48 Z2450 48),Z3895⟩,⟨(R u15 Z621 15),(R Z1630 u160 160),Z2767,Z4022⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R u63 Z3029 63),Z4145⟩⟩,⟨⟨(R u65 Z231 65),Z1235,(R u107 Z2201 107),Z3495⟩,⟨(R u65 Z449 65),(R u90 Z1433 90),(R u34 (R u18 Z2560 18) 34),(R Z3917 u126 126)⟩,⟨(R Z694 u142 142),(R u98 (R u65 Z1689 65) 98),(R u63 Z2826 63),Z4046⟩,⟨(R (R Z966 u81 81) u84 84),Z1958,(R (R Z3118 u123 123) u128 128),Z4165⟩⟩,⟨⟨(R u15 Z309 15),(R u90 (R u82 Z1319 82) 90),(R u48 Z2240 48),Z3632⟩,⟨(R u15 Z517 15),(R Z1495 u95 95),Z2655,(R Z3939 u126 126)⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u107 Z1780 107),Z2912,Z4066⟩,⟨Z1065,(R u48 Z2019 48),(R u127 Z3161 127),Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1158,(R Z2063 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z387,(R Z1366 u155 155),(R u48 (R u45 Z2331 45) 48),Z3794⟩,⟨Z598,(R u63 Z1562 63),Z2743,Z3993⟩,⟨(R u48 Z796 48),Z1855,Z2965,Z4100⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1199,(R u98 Z2145 98),Z3325⟩,⟨(R u1 Z411 1),Z1411,(R (R u48 (R Z2460 u47 47) 48) u176 176),Z3901⟩,⟨(R u45 (R u15 Z631 15) 45),Z1646,(R (R (R Z2801 u86 86) u114 114) u126 126),Z4030⟩,⟨Z917,(R u34 Z1918 34),Z3071,Z4153⟩⟩,⟨⟨(R u65 Z238 65),(R Z1259 u26 26),(R u107 Z2209 107),Z3517⟩,⟨Z459,(R Z1469 u157 157),(R Z2616 u179 179),Z3923⟩,⟨Z710,(R u34 (R Z1729 u2 2) 34),Z2869,Z4050⟩,⟨(R u18 Z972 18),(R (R Z1979 u47 47) u167 167),(R (R Z3122 u123 123) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u90 (R u82 Z1328 82) 90),(R Z2247 u43 43),Z3639⟩,⟨(R Z536 u43 43),Z1500,Z2679,Z3945⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),(R u107 Z1792 107),(R Z2935 u185 185),Z4074⟩,⟨(R (R Z1072 u81 81) u86 86),(R u48 Z2026 48),(R Z3198 u190 190),(R (R Z1072 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1177 u95 95) u119 119),(R Z2088 u43 43),(R u63 Z3268 63)⟩,⟨Z395,Z1375,(R u48 Z2341 48),Z3823⟩,⟨Z611,(R u63 Z1571 63),(R Z2748 u119 119),Z4011⟩,⟨Z817,Z1881,Z2994,Z4108⟩⟩,⟨⟨(R u1 Z207 1),Z1216,(R u98 Z2154 98),Z3385⟩,⟨(R u1 Z424 1),(R Z1418 u26 26),Z2512,Z3905⟩,⟨Z650,(R (R Z1655 u95 95) u128 128),(R u63 Z2811 63),Z4034⟩,⟨Z935,(R u98 Z1938 98),Z3087,(R Z4157 u126 126)⟩⟩,⟨⟨Z277,(R u90 Z1267 90),(R u107 Z2218 107),Z3553⟩,⟨(R u90 Z491 90),Z1478,Z2630,Z3927⟩,⟨Z719,(R u98 Z1735 98),Z2898,Z4057⟩,⟨Z1032,(R Z2005 u119 119),(R u63 (R u45 Z3127 45) 63),Z1032⟩⟩,⟨⟨Z329,(R u90 (R u82 Z1334 82) 90),(R u107 Z2258 107),Z3691⟩,⟨(R u107 Z547 107),Z1509,(R (R Z2697 u84 84) u114 114),Z3953⟩,⟨(R u15 Z780 15),(R u34 Z1810 34),Z2945,(R Z4078 u126 126)⟩,⟨(R u18 Z1081 18),Z2034,(R u63 Z3232 63),(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1139,Z2047,(R u63 Z3238 63)⟩,⟨Z342,Z1350,(R u45 Z2283 45),Z3725⟩,⟨Z565,(R u90 Z1527 90),(R Z2721 u181 181),Z3959⟩,⟨(R u15 Z785 15),(R u98 Z1836 98),Z2957,Z4092⟩⟩,⟨⟨(R u65 Z128 65),Z1184,Z2117,(R u63 Z3273 63)⟩,⟨Z401,(R (R Z1392 u95 95) u123 123),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3854⟩,⟨Z616,Z1617,Z2755,Z4019⟩,⟨(R (R Z828 u79 79) u112 112),(R Z1903 u109 109),(R u63 Z3019 63),(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1230 u84 84) u86 86),(R u107 Z2197 107),Z3489⟩,⟨(R u65 Z443 65),Z1427,(R (R Z2539 u81 81) u114 114),Z3914⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R u1 Z1666 1) 34),(R u63 Z2821 63),Z4042⟩,⟨Z962,(R u98 Z1949 98),Z3111,Z4162⟩⟩,⟨⟨Z300,Z1277,Z2223,Z3602⟩,⟨(R u90 Z504 90),Z1491,(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨(R u15 Z726 15),(R Z1770 u43 43),(R (R Z2909 u119 119) u128 128),Z4063⟩,⟨Z1048,Z2011,(R u63 (R u45 Z3138 45) 63),Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1154 u151 151),(R Z2059 u112 112),(R u63 Z3245 63)⟩,⟨(R Z352 u79 79),Z1361,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3765⟩,⟨(R Z590 u140 140),(R (R Z1550 u86 86) u126 126),Z2731,Z3985⟩,⟨(R u48 Z792 48),(R u98 Z1841 98),(R Z2961 u123 123),Z4097⟩⟩,⟨⟨(R Z164 u2 2),Z1191,(R u34 Z2131 34),Z3319⟩,⟨Z405,Z1400,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3896⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z1631 u160 160),Z2768,Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R u63 Z3031 63),Z4147⟩⟩,⟨⟨(R u65 Z232 65),Z1248,(R u107 Z2203 107),Z3496⟩,⟨(R u65 Z450 65),(R u90 Z1436 90),(R u34 (R u18 Z2561 18) 34),Z3918⟩,⟨(R Z695 u142 142),(R u98 (R u65 Z1692 65) 98),Z2859,Z4047⟩,⟨(R (R Z967 u81 81) u84 84),Z1961,(R (R Z3119 u123 123) u128 128),(R Z4166 u126 126)⟩⟩,⟨⟨Z310,(R u90 (R u82 Z1322 82) 90),(R u48 Z2241 48),Z3633⟩,⟨(R u15 Z518 15),(R Z1496 u95 95),Z2656,Z3941⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),(R u107 Z1789 107),Z2922,Z4067⟩,⟨Z1069,(R u48 Z2020 48),(R u127 Z3163 127),Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,Z2064,(R u63 Z3265 63)⟩,⟨Z388,(R Z1367 u155 155),(R u48 (R u45 Z2332 45) 48),Z3799⟩,⟨Z599,(R u63 (R u15 Z1563 15) 63),Z2744,Z4005⟩,⟨(R u48 Z797 48),(R u45 Z1866 45),Z2966,(R Z4101 u126 126)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1200,(R u98 Z2148 98),Z3327⟩,⟨(R u1 Z417 1),Z1412,Z2488,Z3902⟩,⟨(R u15 Z632 15),Z1649,(R (R (R Z2804 u86 86) u114 114) u126 126),Z4031⟩,⟨Z922,(R u98 Z1932 98),Z3074,Z4154⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1262 90),(R u107 Z2211 107),Z3521⟩,⟨Z486,(R Z1470 u157 157),(R Z2619 u179 179),Z3924⟩,⟨Z711,(R u98 Z1730 98),Z2871,Z4051⟩,⟨(R u18 Z985 18),(R (R Z1982 u47 47) u167 167),Z3124,(R u18 Z985 18)⟩⟩,⟨⟨(R u15 Z318 15),(R u90 (R u82 Z1329 82) 90),(R u107 Z2252 107),Z3641⟩,⟨Z541,Z1502,Z2681,Z3946⟩,⟨Z777,Z1795,(R Z2938 u185 185),Z4075⟩,⟨(R (R Z1074 u81 81) u86 86),(R u48 Z2028 48),(R Z3199 u190 190),(R (R Z1074 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1179 u95 95) u119 119),(R u107 Z2093 107),(R u63 Z3269 63)⟩,⟨Z396,Z1381,(R u48 Z2343 48),Z3847⟩,⟨Z612,(R u63 (R u15 Z1572 15) 63),(R Z2749 u119 119),Z4013⟩,⟨Z820,Z1882,(R u90 Z2995 90),Z4109⟩⟩,⟨⟨(R u1 Z211 1),Z1217,(R u98 Z2157 98),Z3422⟩,⟨(R u1 Z426 1),(R u90 Z1421 90),Z2513,Z3906⟩,⟨Z652,(R (R Z1656 u95 95) u128 128),(R u63 Z2814 63),Z4035⟩,⟨Z936,(R u98 Z1942 98),(R Z3092 u188 188),Z4158⟩⟩,⟨⟨Z282,(R u90 Z1268 90),(R (R u107 Z2219 107) u123 123),Z3559⟩,⟨(R u90 Z495 90),Z1479,Z2636,Z3928⟩,⟨Z720,(R u98 Z1736 98),Z2901,Z4059⟩,⟨Z1038,(R Z2007 u119 119),(R u63 Z3128 63),Z1038⟩⟩,⟨⟨Z330,(R u90 Z1337 90),(R u107 Z2259 107),Z3697⟩,⟨(R u107 Z548 107),Z1510,(R (R Z2699 u84 84) u114 114),Z3955⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z1812 34),Z2946,Z4079⟩,⟨(R u18 Z1094 18),Z2040,(R u63 Z3233 63),(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
