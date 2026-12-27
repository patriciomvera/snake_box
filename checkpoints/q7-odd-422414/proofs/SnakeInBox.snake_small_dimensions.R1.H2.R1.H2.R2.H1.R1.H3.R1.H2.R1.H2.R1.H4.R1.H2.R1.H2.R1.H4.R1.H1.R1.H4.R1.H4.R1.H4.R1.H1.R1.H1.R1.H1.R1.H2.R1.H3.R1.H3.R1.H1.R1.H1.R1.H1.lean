import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2466210 : Store4 := (node (node (node (node (node (lf 286739) (lf 1581121) (lf 68727329235005) (lf 123159664394326)) (node (lf 12013723795) (lf 1712209) (lf 3227973) (lf 12013723795)) (node (lf 352291) (lf 14832787611) (lf 10939990040) (lf 352291)) (node (lf 1089973376418857106) (lf 1117024664621449416) (lf 1966243) (lf 1089973376418857106))) (node (node (lf 1543626759) (lf 1630403) (lf 3293443) (lf 1966309)) (node (lf 118209782161559) (lf 16309182611) (lf 3293533) (lf 118209782161559)) (node (lf 127005875298439) (lf 12839492372788570325020) (lf 10940022812) (lf 127005875298439)) (node (lf 1515577) (lf 1135039063399366860) (lf 117659958689846) (lf 1515577))) (node (node (lf 2885902347) (lf 5839069255) (lf 3440927) (lf 138555109113976)) (node (lf 17044376608779) (lf 1540279456911474758) (lf 3342709) (lf 17044376608779)) (node (lf 7315267629) (lf 193520556802128) (lf 1335326) (lf 7315267629)) (node (lf 136352328261784) (lf 134156727894226) (lf 126456320278586) (lf 136352328261784))) (node (node (lf 3154370575) (lf 1486229663507824650) (lf 3359031) (lf 3154370575)) (node (lf 121508719763613) (lf 53332287234073) (lf 10939924496) (lf 121508719763613)) (node (lf 35737416605713) (lf 1892455) (lf 11678277678) (lf 35737416605713)) (node (lf 1548349) (lf 1693419988130267224) (lf 14362001475) (lf 1548349)))) (node (node (node (lf 1335431) (lf 175926222979120) (lf 139104127525053) (lf 16107880534)) (node (lf 1237015) (lf 53331750395921) (lf 3342667) (lf 1237015)) (node (lf 1466531) (lf 14966939803) (lf 10201096216) (lf 1466531)) (node (lf 4094074901) (lf 16040878283) (lf 16644333688) (lf 4094074901))) (node (node (lf 11208302727) (lf 696397) (lf 3482023) (lf 16644874360)) (node (lf 963870385950048390) (lf 7852499029) (lf 3490145) (lf 963870385950048390)) (node (lf 3825606697) (lf 14832803997) (lf 10469531676) (lf 3825606697)) (node (lf 66524816023607) (lf 1958119) (lf 126456051843126) (lf 66524816023607))) (node (node (lf 11476885643) (lf 963880284776317062) (lf 3178789) (lf 11476885643)) (node (lf 10404224881745549475850) (lf 999917878962176198) (lf 3449251) (lf 10404224881745549475850)) (node (lf 1360113478899417102) (lf 1013431976714698912) (lf 12885426206) (lf 1360113478899417102)) (node (lf 4094124059) (lf 2007157) (lf 138550948364346) (lf 4094124059))) (node (node (lf 10035389090457605750796) (lf 7315529805) (lf 3211577) (lf 10035389090457605750796)) (node (lf 157232243359766) (lf 119311441764505) (lf 9664225296) (lf 157232243359766)) (node (lf 132504104607889) (lf 1612345298024710182) (lf 12483584058) (lf 132504104607889)) (node (lf 35738221977629) (lf 136905641238745) (lf 1876035) (lf 35738221977629)))) (node (node (node (lf 1597579) (lf 106115490054304) (lf 139104060407996) (lf 15369764960)) (node (lf 47832447000599) (lf 132506252353737) (lf 3162451) (lf 47832447000599)) (node (lf 1867938) (lf 120960373571738) (lf 15369175064) (lf 1867938)) (node (lf 1396146124410372118) (lf 130857723052202) (lf 11677491246) (lf 1396146124410372118))) (node (node (lf 11208417415) (lf 1745091) (lf 3457297) (lf 133056342933606)) (node (lf 101715631349911) (lf 14832804051) (lf 3457383) (lf 101715631349911)) (node (lf 1400875) (lf 139103322218653) (lf 10469810204) (lf 1400875)) (node (lf 66524816023593) (lf 1085498367919587504) (lf 138550679928886) (lf 66524816023593))) (node (node (lf 1171471) (lf 5973286921) (lf 3326245) (lf 1171471)) (node (lf 12550627475) (lf 53332287348821) (lf 3219847) (lf 12550627475)) (node (lf 1071953480082866342) (lf 1876069) (lf 15033171998) (lf 1071953480082866342)) (node (lf 103916399648939) (lf 112434528969722038816768052) (lf 123158187999296) (lf 103916399648939))) (node (node (lf 3422724115) (lf 14832738507) (lf 3375425) (lf 3422724115)) (node (lf 106113677893785) (lf 136903762026649) (lf 15369109520) (lf 106113677893785)) (node (lf 63225878470707) (lf 1071983720075411622) (lf 1335363) (lf 63225878470707)) (node (lf 68723839311901) (lf 136904768684216) (lf 1966147) (lf 68723839311901)))) (node (node (node (lf 1105927) (lf 581699) (lf 3187075) (lf 136354475212896)) (node (lf 47832447049751) (lf 1728595) (lf 3473751) (lf 47832447049751)) (node (lf 56628540203047) (lf 53332555767837) (lf 136349643374616) (lf 56628540203047)) (node (lf 101167352135846) (lf 16980517101) (lf 102266795671606) (lf 101167352135846))) (node (node (lf 1138699) (lf 1876173) (lf 3326235) (lf 16644964472)) (node (lf 6789122479188201341064) (lf 14564368533) (lf 3285391) (lf 6789122479188201341064)) (node (lf 12550758539) (lf 1843423) (lf 133051376877596) (lf 12550758539)) (node (lf 136902151184567) (lf 7852679251) (lf 117660227125306) (lf 136902151184567))) (node (node (lf 25840603750411) (lf 14564335817) (lf 3522863) (lf 25840603750411)) (node (lf 33537051025429) (lf 66526426882073) (lf 83572547584016) (lf 33537051025429)) (node (lf 1450033) (lf 1876195) (lf 1966110) (lf 1450033)) (node (lf 103366643826858) (lf 139104933028053) (lf 16107700288) (lf 103366643826858))) (node (node (lf 5570256915) (lf 183623811153990) (lf 3522881) (lf 5570256915)) (node (lf 123708011454609) (lf 14967087315) (lf 136349106503696) (lf 123708011454609)) (node (lf 133602945163411) (lf 132506789404873) (lf 15033720928) (lf 133602945163411)) (node (lf 139100906021021) (lf 2072701) (lf 16643981379) (lf 139100906021021))))) (node (node (node (node (lf 9518817198302440800262) (lf 35738222010417) (lf 14020088509751603462204) (lf 14362124374)) (node (lf 12013756563) (lf 6510223437) (lf 3260741) (lf 12013756563)) (node (lf 417827) (lf 14832722075) (lf 100065759117336) (lf 417827)) (node (lf 3825639475) (lf 16040960203) (lf 16241279011) (lf 3825639475))) (node (node (lf 2617368583) (lf 1663171) (lf 3326211) (lf 16241279077)) (node (lf 118209782145171) (lf 8929188018558074372242) (lf 3318163) (lf 118209782145171)) (node (lf 1035923583015338118) (lf 15101305037) (lf 100066027552796) (lf 1035923583015338118)) (node (lf 35737953558581) (lf 1974511) (lf 123157516910646) (lf 35737953558581))) (node (node (lf 11476770955) (lf 6912925767) (lf 3473695) (lf 11476770955)) (node (lf 32437673631771) (lf 1540279456911474710) (lf 3252619) (lf 32437673631771)) (node (lf 4094009357) (lf 193520556769360) (lf 11677319198) (lf 4094009357)) (node (lf 1531963) (lf 134156727894194) (lf 16107651130) (lf 1531963))) (node (node (lf 96216999387275) (lf 1679563) (lf 3424567) (lf 96216999387275)) (node (lf 8117414155484147122316) (lf 66526963769369) (lf 100065222246416) (lf 8117414155484147122316)) (node (lf 35737416572945) (lf 57731273252903) (lf 12214255651) (lf 35737416572945)) (node (lf 35738222026805) (lf 1693419988130267192) (lf 14362894422) (lf 35738222026805)))) (node (node (node (lf 1597575) (lf 106115557171377) (lf 139104597410012) (lf 133055269191766)) (node (lf 17044108140563) (lf 132506252353741) (lf 3359055) (lf 17044108140563)) (node (lf 1859747) (lf 122060556353738) (lf 13087473688) (lf 1859747)) (node (lf 1499191) (lf 15235375275) (lf 16912449571) (lf 1499191))) (node (node (lf 10134610055) (lf 11953940565911115726914) (lf 3514795) (lf 16912449637)) (node (lf 1253401) (lf 6241820693) (lf 3514795) (lf 1253401)) (node (lf 3288670217) (lf 16980353229) (lf 13087506460) (lf 3288670217)) (node (lf 66524279136281) (lf 1958063) (lf 16107618358) (lf 66524279136281))) (node (node (lf 13624369291) (lf 1035937878814244998) (lf 3195173) (lf 13624369291)) (node (lf 10537361555) (lf 999917878962176150) (lf 3506553) (lf 10537361555)) (node (lf 1360113478899384334) (lf 1859683) (lf 548894) (lf 1360113478899384334)) (node (lf 3959840795) (lf 68727597867123) (lf 12885450816) (lf 3959840795))) (node (node (lf 10035389090457605750792) (lf 5436448781) (lf 3391803) (lf 10035389090457605750792)) (node (lf 157232243359758) (lf 123709622509769) (lf 13087408144) (lf 157232243359758)) (node (lf 105564995960976) (lf 128108608643271) (lf 12885426211) (lf 105564995960976)) (node (lf 68723839311925) (lf 136905574121688) (lf 1876163) (lf 68723839311925)))) (node (node (node (lf 1335443) (lf 106115489988768) (lf 1958111) (lf 126458870415456)) (node (lf 47830836371475) (lf 123709085524113) (lf 3342675) (lf 47830836371475)) (node (lf 1368103) (lf 122059885199514) (lf 126454038577176) (lf 1368103)) (node (lf 101717107957927) (lf 129757540335786) (lf 13087653934) (lf 101717107957927))) (node (node (lf 13355901063) (lf 1745097) (lf 3490073) (lf 136354877866086)) (node (lf 119307817394327) (lf 16443416787) (lf 3211625) (lf 119307817394327)) (node (lf 102816082649227) (lf 139103053717661) (lf 15369207836) (lf 102816082649227)) (node (lf 66524816023577) (lf 1085498367919390896) (lf 105565599039546) (lf 66524816023577))) (node (node (lf 25840603766799) (lf 14027399367) (lf 3359023) (lf 25840603766799)) (node (lf 12550627467) (lf 53332287348809) (lf 3391869) (lf 12550627467)) (node (lf 1071953480082866318) (lf 860261) (lf 827422) (lf 1071953480082866318)) (node (lf 103916399648923) (lf 112434676543674628493180980) (lf 12885729344) (lf 103916399648923))) (node (node (lf 1812127763) (lf 15906480331) (lf 3408193) (lf 1812127763)) (node (lf 123708011454621) (lf 136903761928345) (lf 126453501706256) (lf 123708011454621)) (node (lf 92487031319405306755432466) (lf 1908841) (lf 1597603) (lf 92487031319405306755432466)) (node (lf 95509714816837451367415836) (lf 1024115) (lf 1966275) (lf 95509714816837451367415836)))) (node (node (node (lf 1006706695) (lf 614467) (lf 3227907) (lf 138553498501216)) (node (lf 100615582834835) (lf 47834460741651) (lf 3490135) (lf 100615582834835)) (node (lf 100617059360903) (lf 68725987057741) (lf 138548666662936) (lf 100617059360903)) (node (lf 101167352135830) (lf 16175177933) (lf 105565330604086) (lf 101167352135830))) (node (node (lf 1006739467) (lf 1876181) (lf 3391773) (lf 16913399932)) (node (lf 7969822190145161576584) (lf 16443482325) (lf 3482023) (lf 7969822190145161576584)) (node (lf 837765199679471754) (lf 1827031) (lf 136349911810076) (lf 837765199679471754)) (node (lf 136901614297241) (lf 7852679219) (lf 123157785346106) (lf 136901614297241))) (node (node (lf 2080497675) (lf 15638077641) (lf 3277107) (lf 2080497675)) (node (lf 51131384569883) (lf 66526963769429) (lf 85771570872336) (lf 51131384569883)) (node (lf 35737416622125) (lf 1908965) (lf 16241279006) (lf 35737416622125)) (node (lf 103366643826842) (lf 1117027414004498644) (lf 133053792796736) (lf 103366643826842))) (node (node (lf 5570453523) (lf 183623811153934) (lf 3547567) (lf 5570453523)) (node (lf 1008894837687255184) (lf 14967087307) (lf 138548129792016) (lf 1008894837687255184)) (node (lf 133603213598867) (lf 136904835915977) (lf 1876003) (lf 133603213598867)) (node (lf 139101174472861) (lf 8389566557) (lf 16644595832) (lf 139101174472861))))) (node (node (node (node (lf 1138823) (lf 175926223011896) (lf 139104664527037) (lf 15369683030)) (node (lf 14161436819) (lf 6510223433) (lf 3293509) (lf 14161436819)) (node (lf 1368227) (lf 14967005387) (lf 102264782405656) (lf 1368227)) (node (lf 7852171315) (lf 16040960171) (lf 16241680498) (lf 7852171315))) (node (node (lf 4764852231) (lf 1728707) (lf 3350935) (lf 16242221170)) (node (lf 118209782145159) (lf 1744981) (lf 3375457) (lf 118209782145159)) (node (lf 1035927981061849222) (lf 16980386013) (lf 102265050841116) (lf 1035927981061849222)) (node (lf 35737953558569) (lf 16175194343) (lf 12214640694) (lf 35737953558569))) (node (node (lf 10403045515) (lf 118210990497927) (lf 3490079) (lf 10403045515)) (node (lf 32437673615379) (lf 1540279456911376406) (lf 3375481) (lf 32437673615379)) (node (lf 1433647) (lf 1013431976714764496) (lf 12214255646) (lf 1433647)) (node (lf 4094124083) (lf 134156727763122) (lf 133053390143546) (lf 4094124083))) (node (node (lf 79174434898054) (lf 1663115) (lf 3506487) (lf 79174434898054)) (node (lf 17044242358287) (lf 123709622509781) (lf 102264245534736) (lf 17044242358287)) (node (lf 132504104607919) (lf 1612345848116297798) (lf 12215148598) (lf 132504104607919)) (node (lf 35738222026781) (lf 1693419988130136120) (lf 15033172035) (lf 35738222026781)))) (node (node (node (lf 1204363) (lf 106115557105825) (lf 139104597409980) (lf 136353804124246)) (node (lf 30238650343447) (lf 123709085556881) (lf 3457359) (lf 30238650343447)) (node (lf 434217) (lf 122060556353690) (lf 117657945423896) (lf 434217)) (node (lf 1396146674501828630) (lf 130857723248842) (lf 16912769148) (lf 1396146674501828630))) (node (node (lf 11208351879) (lf 1646787) (lf 3547567) (lf 16913309820)) (node (lf 10330573028832560988180) (lf 7852433429) (lf 3539297) (lf 10330573028832560988180)) (node (lf 3825541129) (lf 14832738461) (lf 117658213859356) (lf 3825541129)) (node (lf 35737953542169) (lf 132507057856689) (lf 133053121708086) (lf 35737953542169))) (node (node (lf 13624500363) (lf 5436416071) (lf 3260709) (lf 13624500363)) (node (lf 102814874558603) (lf 999917328870719638) (lf 3539321) (lf 102814874558603)) (node (lf 1360112928808026126) (lf 16309346531) (lf 1597470) (lf 1360112928808026126)) (node (lf 3959775259) (lf 66528306159701) (lf 13087801408) (lf 3959775259))) (node (node (lf 1204243) (lf 6241755149) (lf 3277117) (lf 1204243)) (node (lf 157232243326990) (lf 136903762043081) (lf 123154966773776) (lf 157232243326990)) (node (lf 131953275027600) (lf 1071984270166999238) (lf 12886237248) (lf 131953275027600)) (node (lf 35738221912093) (lf 136905574121656) (lf 15435874371) (lf 35738221912093)))) (node (node (node (lf 1597587) (lf 106115221553312) (lf 1949918) (lf 16107962464)) (node (lf 30238650327047) (lf 132505178546321) (lf 3359063) (lf 30238650327047)) (node (lf 30239724216359) (lf 1810525) (lf 16107372568) (lf 30239724216359)) (node (lf 101717107957911) (lf 130857051963562) (lf 15369355310) (lf 101717107957911))) (node (node (lf 13356032135) (lf 1876169) (lf 3522841) (lf 138553901154406)) (node (lf 101715631349909) (lf 14832836821) (lf 3309929) (lf 101715631349909)) (node (lf 12550791339) (lf 139103053652125) (lf 126454307012636) (lf 12550791339)) (node (lf 94300641405253634983526424) (lf 1085498367650955440) (lf 12482797626) (lf 94300641405253634983526424))) (node (node (lf 2080514063) (lf 14564270279) (lf 3457327) (lf 2080514063)) (node (lf 837755303000948874) (lf 66526963769431) (lf 3416479) (lf 837755303000948874)) (node (lf 1071953480082833550) (lf 893029) (lf 1875998) (lf 1071953480082833550)) (node (lf 103916399583387) (lf 139104933028083) (lf 15369502784) (lf 103916399583387))) (node (node (lf 5570224147) (lf 14832771277) (lf 3440961) (lf 5570224147)) (node (lf 106113677861009) (lf 8265118743802991411352) (lf 16107307024) (lf 106113677861009)) (node (lf 102816619585683) (lf 13282128667113555558440) (lf 14362001443) (lf 102816619585683)) (node (lf 106115557187741) (lf 1024059) (lf 16241279043) (lf 106115557187741)))) (node (node (node (lf 2617319431) (lf 680003) (lf 3260675) (lf 15436914790)) (node (lf 118207768879251) (lf 12470512450370236071954) (lf 3539287) (lf 118207768879251)) (node (lf 127005875364007) (lf 53332555702301) (lf 10469228572) (lf 127005875364007)) (node (lf 101167352037526) (lf 16980484301) (lf 12214362166) (lf 101167352037526))) (node (node (lf 1812062219) (lf 1026937276964864194) (lf 3359007) (lf 136355683172466)) (node (lf 1269787) (lf 1761367) (lf 3277173) (lf 1269787)) (node (lf 4094009387) (lf 1843297) (lf 138548935098396) (lf 4094009387)) (node (lf 136902151184537) (lf 7718199347) (lf 12483076154) (lf 136902151184537))) (node (node (lf 25840603750407) (lf 15638143177) (lf 3309875) (lf 25840603750407)) (node (lf 10478164998020038606860) (lf 53332287332377) (lf 9663922192) (lf 10478164998020038606860)) (node (lf 35737416622121) (lf 1941733) (lf 16643981342) (lf 35737416622121)) (node (lf 103366643761306) (lf 1135043461982748884) (lf 136352327729216) (lf 103366643761306))) (node (node (lf 12013707411) (lf 183623811121166) (lf 3178821) (lf 12013707411)) (node (lf 1008911880453062800) (lf 14967087259) (lf 85772107743256) (lf 1008911880453062800)) (node (lf 837769598262853778) (lf 136905372803273) (lf 1876131) (lf 837769598262853778)) (node (lf 105565801365660) (lf 8389566525) (lf 16912449603) (lf 105565801365660))))) (node (node (node (node (lf 1204359) (lf 175926223011888) (lf 139104664395965) (lf 126458199326806)) (node (lf 116558702747794) (lf 6510223377) (lf 3342661) (lf 116558702747794)) (node (lf 1400995) (lf 14967005339) (lf 105563317338136) (lf 1400995)) (node (lf 7852204085) (lf 15906463915) (lf 16643981347) (lf 7852204085))) (node (node (lf 2617434119) (lf 1859779) (lf 3449251) (lf 16643981413)) (node (lf 963853893275631750) (lf 6241820755) (lf 3440993) (lf 963853893275631750)) (node (lf 3825541159) (lf 16980353237) (lf 105563585773596) (lf 3825541159)) (node (lf 35737953558553) (lf 16175194287) (lf 15369420854) (lf 35737953558553))) (node (node (lf 11476787339) (lf 127007083520135) (lf 3522847) (lf 11476787339)) (node (lf 32437673615371) (lf 1540278906820018198) (lf 3424633) (lf 32437673615371)) (node (lf 11142049619144025096206) (lf 1013431976714764448) (lf 12482723870) (lf 11142049619144025096206)) (node (lf 4094124075) (lf 133605831098546) (lf 136351925076026) (lf 4094124075))) (node (node (lf 44533509398543) (lf 6241787981) (lf 3522871) (lf 44533509398543)) (node (lf 1288046537603203086) (lf 136903762043093) (lf 105562780467216) (lf 1288046537603203086)) (node (lf 132503030849681) (lf 1612345848116068390) (lf 12482723875) (lf 132503030849681)) (node (lf 68723839311931) (lf 1693419987324829752) (lf 15033983072) (lf 68723839311931)))) (node (node (node (lf 1335435) (lf 106115490054320) (lf 139104597278908) (lf 138552827412566)) (node (lf 47830836387863) (lf 132505178579089) (lf 3539279) (lf 47830836387863)) (node (lf 10773348927599370633250) (lf 122060556288154) (lf 123155503644696) (lf 10773348927599370633250)) (node (lf 1396146674501730326) (lf 130857723248810) (lf 100067235512366) (lf 1396146674501730326))) (node (node (lf 13355835527) (lf 1679555) (lf 3383707) (lf 16108011622)) (node (lf 10330573028832560988168) (lf 14564368595) (lf 3424615) (lf 10330573028832560988168)) (node (lf 7046897705) (lf 16980353181) (lf 123155772080156) (lf 7046897705)) (node (lf 66524816023605) (lf 1085498367919587536) (lf 136351656640566) (lf 66524816023605))) (node (node (lf 112159850864778) (lf 5436416009) (lf 3309861) (lf 112159850864778)) (node (lf 12550643867) (lf 1777753) (lf 3187075) (lf 12550643867)) (node (lf 96218744414351) (lf 8929260084949279064226) (lf 14362001438) (lf 96218744414351)) (node (lf 11584825526706189451290) (lf 68727597867061) (lf 117660629778496) (lf 11584825526706189451290))) (node (node (lf 1812111379) (lf 14027432139) (lf 3350935) (lf 1812111379)) (node (lf 88521223381137) (lf 119311441666201) (lf 9664503824) (lf 88521223381137)) (node (lf 1466419) (lf 1071984270166999206) (lf 1597475) (lf 1466419)) (node (lf 68723839311917) (lf 136905573990584) (lf 15436636262) (lf 68723839311917)))) (node (node (node (lf 873787397950750854) (lf 1597507) (lf 3162371) (lf 133055940280416)) (node (lf 47830836371463) (lf 1080978823225868432) (lf 3424599) (lf 47830836371463)) (node (lf 30239724199943) (lf 68725987057749) (lf 133051108442136) (lf 30239724199943)) (node (lf 100617327796375) (lf 1639370194458083372) (lf 16107552814) (lf 100617327796375))) (node (node (lf 110511187435657) (lf 1745101) (lf 3244315) (lf 16242311282)) (node (lf 119309428072601) (lf 16443449557) (lf 3309933) (lf 119309428072601)) (node (lf 11745452171) (lf 9298167940976408625308) (lf 16107405340) (lf 11745452171)) (node (lf 106115288719513) (lf 1990771) (lf 13087752250) (lf 106115288719513))) (node (node (lf 3154255887) (lf 15638012103) (lf 3506479) (lf 3154255887)) (node (lf 1286173) (lf 53332287348761) (lf 3383707) (lf 1286173)) (node (lf 1071952929991475342) (lf 958565) (lf 15435874334) (lf 1071952929991475342)) (node (lf 102816351084699) (lf 139104664576213) (lf 126456722931776) (lf 102816351084699))) (node (node (lf 3422773267) (lf 5436399631) (lf 3506497) (lf 3422773267)) (node (lf 123708011454617) (lf 9150593986187708924056) (lf 133050571571216) (lf 123708011454617)) (node (lf 133603213631667) (lf 136905372803303) (lf 14362632278) (lf 133603213631667)) (node (lf 139101174472891) (lf 942139) (lf 16241942642) (lf 139101174472891)))) (node (node (node (lf 4764803079) (lf 811075) (lf 3285391) (lf 1966181)) (node (lf 100615582834823) (lf 16309215443) (lf 3244381) (lf 100615582834823)) (node (lf 127005338427527) (lf 68725987057693) (lf 10469269532) (lf 127005338427527)) (node (lf 100617260679318) (lf 139104396091597) (lf 13087719478) (lf 100617260679318))) (node (node (lf 5033287691) (lf 1630279) (lf 3408159) (lf 138554706460786)) (node (lf 17044376608787) (lf 48934106488855) (lf 3309941) (lf 17044376608787)) (node (lf 4094042157) (lf 193520556802136) (lf 286750) (lf 4094042157)) (node (lf 136352328261814) (lf 134706483585203) (lf 15369453626) (lf 136352328261814))) (node (node (lf 2080497671) (lf 1663051) (lf 3326259) (lf 2080497671)) (node (lf 121506840682651) (lf 66526963769417) (lf 9663963152) (lf 121506840682651)) (node (lf 35737416622097) (lf 2007269) (lf 16912449566) (lf 35737416622097)) (node (lf 102816283967642) (lf 2039929) (lf 138551351017536) (lf 102816283967642))) (node (node (lf 10403111059) (lf 183623408467982) (lf 3195205) (lf 10403111059)) (node (lf 319523) (lf 14832787659) (lf 10200793112) (lf 319523)) (node (lf 1089971177395601554) (lf 1117020816129425608) (lf 1966115) (lf 1089971177395601554)) (node (lf 138551351550108) (lf 8389369917) (lf 16913031292) (lf 138551351550108))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f2321c29f0591 0x135c21e464584b2 0x11c2324c4710c8f 0xb8c28a464b89ae) (w 0x11e2326c6390c2a 0x10ac23b4479885a 0x76a327c4450412 0x13242634651817a)) (q (w 0x133232ac4750ca7 0x195e22383e5085a 0x8f232cc34d06d9 0x135c22942ef85de) (w 0x131c26484a68cb7 0x19761f28343098f 0x3b432fc6470949 0x198e26b84c48cc3))) (q (q (w 0x12c2332c4d70949 0x192c22944b18852 0x198e33184608c97 0xf92137c26f0c89) (w 0x12941a14667898e 0x111e21684468cd3 0x772335c13502ad 0x52405e866d8262)) (q (w 0x10bc21e845301d6 0x27c08d819c887b 0x115425d844288a7 0x88c113838c8cdf) (w 0x4240bd80168ce3 0x19ce33780ea82f7 0x3b2328c1e10ca1 0xe641d74675811a)))) (q (q (q (w 0xddc08e836e8cef 0xf541e24679874a 0x19f61cc838c8cf7 0x1926103864901d9) (w 0x12a21bec37d07d5 0x19fe23b84a98956 0x118a340c4bb0919 0x13542354427884e)) (q (w 0x16342ff801688c7 0x17342b6801688d7 0x15e42f380168adb 0x16dc2b480168af3) (w 0x8ac21284868ad3 0xba417745b788a2 0xbbe214845485d3 0xc2a214c57d002d))) (q (q (w 0x118222ac223044a 0x19541f2457d89ae 0x1a0e2be84708bff 0x102a342c42b08c9) (w 0x125a343c35d06be 0x1a2622084978992 0x135c24a468b858a 0x1102346c4c5092b)) (q (w 0x159400b468f884e 0x10b422c45658b3e 0x16840d4860c885b 0xcac11e44598b9e) (w 0x168416a85ae8d23 0x125425246938b46 0x134e26a84d28d2b 0x1862215c42b0889))))) (q (q (q (q (w 0x11162d185d10352 0x43c23484d10895 0x18b42c6811088d3 0x39a34bc1f70b1b) (w 0x107c22d40e78d16 0x44220fc44d02e6 0x8aa2bbc6050aee 0x4240ec469988fa)) (q (w 0xd7c206469b820e 0x1a6c088869d86ba 0x114234fc58d0d37 0xfba212c10f084a) (w 0xd7c088445187aa 0xf0a350c10507de 0x1240ec46a386be 0x19fc10346a583b6))) (q (q (w 0x1aa609a81508d4f 0x1aae11082250599 0x122a356c3d50785 0x135e252848b89ae) (w 0xddc31d46af84fa 0x1a0422146b18c6a 0x41408481988d67 0x1a2c07646b58222)) (q (w 0x1ae62aa86050d6f 0xfd42ad81770a8d 0x14f235dc55f07e6 0x171235ec1e703ca) (w 0x3b235fc53903ca 0x11a40da464f8c9e 0x5a234c627036b 0xf022c9c5610b26)))) (q (q (q (w 0x3b2360c35906be 0x48a361c14b0cde 0x96c1bf4123820a 0x14d21bfc3b30762) (w 0x1b162e085570186 0x1b1e1ad835f07d9 0x26e04d81750335 0x812364c15f0411)) (q (w 0x133c20b46cb88e2 0x43c00184490d9b 0xf8e1b983e28d9f 0xf921e6c3cd07c9) (w 0x5641d946d185c6 0x52432582068da7 0x106420b80028c97 0x10bc230818c882f))) (q (q (w 0x63c33183e68833 0x11c40f08204885f 0x6a428c466383b6 0x78433641a7834e) (w 0x1b560d583e48cdb 0xd3a368c1ab0da1 0x8221a7c10b06b2 0xe641c746d78352)) (q (w 0xf240f0840e8db3 0x1b761cc840a8db7 0x1b7e2e681a90bf5 0xf6a348c3270d21) (w 0x1a0c0c646e1856e 0xc040ee4683840a 0x88c11283128603 0x124626784908dc7)))))) (q (q (q (q (q (w 0x133e2cb815f09e9 0xc4a2cbc1ab0bb9 0x132425746e5853e 0xc8e191823c895f) (w 0x132601880350599 0x8f2373c2b50479 0xf92172c2e505d6 0x99418946e985b2)) (q (w 0x1bb617781488dd7 0x5a377c123033d 0x632280c50b0a02 0x1b3423e46f1884e) (w 0xf7223ec22b0006 0xa4411e46cd880e 0x1bce0bb819e8523 0x9be1a4826f068d))) (q (q (w 0x43a37ac17703bd 0xadc20545b78b6e 0x1a9e353833e8def 0xf0237cc29f0595) (w 0xb5c19f46fb8576 0x1bfe192840e8dfb 0x1c062c7805309c5 0x6141dd841f021d)) (q (w 0x3a434482c2883f 0x1c1632f833e8e07 0x1c1e18982710619 0xf1a384c08f01d1) (w 0xd341e0470b82ee 0x63434780ec8e1b 0x1c460f882048e1f 0x8121dfc3bf07b5)))) (q (q (q (w 0xddc1da45ff8bfe 0x1a541a147138826 0x3c41084715858a 0x9be209826e8e2f) (w 0xa4238cc3730769 0x197c1a1428b8516 0xa1c38dc0eb0523 0x30c074471d80aa)) (q (w 0x23c16b868a8e3f 0xe741c647218e12 0x1c960bb83c28e47 0x9e2393c2650729) (w 0x126a394c34309ae 0x772342c18d0d0a 0x1a3c0c6472b83c2 0x16542b081108d1f))) (q (q (w 0xb0c34480ec8ac3 0xa4614880e88b2b 0x264396c68b01d1 0x1cc609c86f48e5f) (w 0x1c5a399c2850685 0x121c115471783ea 0x3a239ac283090f 0xd41b74737817a)) (q (w 0xd2e1a583948e73 0x126a230c66508c1 0x92c164449b8956 0x12b423c87108ccb) (w 0x119e23d84668e77 0xce16480330595 0xb3c19f46658cca 0x66c01881228e7b))))) (q (q (q (q (w 0x264074473f8332 0x1d0e1d184148e83 0x8aa3a2c3a90829 0xd412444818902) (w 0x102a3a3c36d06de 0x97c1c8474987aa 0x1a443a4474b8262 0x1216242822a8e9b)) (q (w 0x8123a7c3dd0781 0x131c1f047518366 0x9ec26b83408ea7 0x3aa26bc28700aa) (w 0x123624684bb0886 0xc4a3aac05504fa 0x23c38a475781a6 0x1d6e04c818c8eb3))) (q (q (w 0xc2a3aec2810e51 0xc9c205475f8712 0x1cee39d833e8ec3 0x10523b1c1f503b5) (w 0x98c11e47658672 0x1da605e81de8ecf 0x3aa3b5c1b30bfd 0xc40cc476d80aa)) (q (w 0x89c1a7476f8336 0x1f603e8086869f 0xf6a043c1090301 0x884124418186be) (w 0x5fe084817e8493 0xa8a09dc1070275 0x41409242a3844a 0x92e110824a824b)))) (q (q (q (w 0xf720bec10902f9 0xd6c1c043db86be 0xe861ae83a08703 0x1b821eec33b0dc9) (w 0xd7c1df46e186be 0x1b3615d86cc877f 0xf4a1bac35306e9 0x86c13043d386ae)) (q (w 0xf461ab83d084c3 0xe5a0b9c10302e5 0x87414e439786aa 0x9be111826e853b) (w 0x107a234c58708d1 0x24088441f86ae 0x108621080028013 0xa211c4230005))) (q (q (w 0x1074001441b8836 0x1076224810e8007 0x43a224c44b021d 0x113c087444b889a) (w 0x113623f822a821f 0x10ea115c4830455 0x12ec218443b89aa 0x10ce25584328863)) (q (w 0x112221ac47b0869 0x1344226444989a2 0x106e261841a889b 0xa227c4c30901) (w 0x12e422540038972 0x8ae25c822a8897 0x108223dc4a30941 0x128c24244218946))))))) (q (q (q (q (q (q (w 0x10e6237843888ff 0x108a22fc46f08bd 0x41400b442388de 0x42e0858016820b) (w 0x5a083c107002d 0x15c400b41098212 0x12062a0801688df 0x5a241c585002d)) (q (w 0x148400b44858b02 0x128e2c480168943 0x44200bc4e1002d 0x4c088400f801e) (w 0x4462b981108027 0xefa214c5eb0851 0xd7c36643bf8566 0x42e113810a8957))) (q (q (w 0x442237c21708dd 0x153424041118bd6 0x120e2fb84828903 0x1282242c5f30909) (w 0x17ec25144a18a56 0x5e27580168947 0x107a25cc1f70d35 0x98c1c6441f8206)) (q (w 0x3c00481088977 0x13460f282048987 0xb0a26ac479040d 0xf9a270c3e50d1a) (w 0x632290c4410ca6 0xac437d452b88ce 0xf0c15983c68563 0x15c6246827e8a83)))) (q (q (q (w 0x108a2b9c3a50829 0x160607680970126 0xf9a2c2c1210339 0x5641b982090caa) (w 0x9ea2c4c3b3075e 0x23c381448d891a 0x17ce23c82048bd7 0x103a270c09109c1)) (q (w 0xb408242b38566 0x13860d584e08bef 0x195616c808f0b29 0x131410286db07c9) (w 0x1a3624e849508f2 0xe5e1cb847f096d 0x39e121805501cd 0x1c4225bc3a30ec9))) (q (q (w 0x5bc0ed46cd8342 0xbc16646e5817a 0x4be09783748df7 0xcce19983350479) (w 0xdb219ac2b50ded 0x94c1d746f786f2 0x96c1d8476584ae 0xea432c425b8766)) (q (w 0x1dc60b483b48cb3 0x1dce1d4834d0719 0xf841f3818707a5 0xfc0108422830f) (w 0xa72010c27d04f2 0x1dd616082c500ea 0x1d414e80210925 0xf9203ac2c1058a))))) (q (q (q (q (w 0xc82097c3e1025e 0x12ea227c44f093e 0xcec20a439b8736 0x9e401f8260893f) (w 0xe8c33b403f84fa 0x12ee33f833e84c3 0x17cc2564677840a 0x1bae06986ea8be7)) (q (w 0x8601f80210911 0xdc201fc3b90585 0xdba123c121048e 0x1042244c37104ae) (w 0xc7c19f47778732 0xf941fe82048ef3 0x1df60bf81de8ef7 0x96612c825d04c1))) (q (q (w 0x7723bfc33b0e85 0x5dc0cc4781819a 0x1b6e36d82048f07 0xca619683290479) (w 0x8f2196c1690765 0x8f2173c2ed05ce 0x1912176c2f305e2 0xfc213ac2b504ea)) (q (w 0x79c10242f1837a 0x1c8e13187228c8b 0x982389c2810e25 0xa841e3478586e6) (w 0x19fe33f83428f0f 0x16123c4c08d01d1 0x5dc0ed4585813e 0x1e360bb873e8f17)))) (q (q (q (w 0x8f2091c3770245 0x3042c0478f87b2 0x131c19f458181d6 0x1e4604c80ec898f) (w 0xf423c9c1b90421 0x1b9a1e8c47f097e 0x34c398479584e2 0xa8406883128e63)) (q (w 0x96419a823c8f2f 0x11fc25f43358732 0x1e6e16a83428f33 0x17fa3a9c7530685) (w 0x214151479d8796 0x102c1f483ae8f3f 0x4c40a443af873e 0x1cee18f873a87d3))) (q (q (w 0x1e860f8831f0d4d 0x77a3d1c1b30b5d 0xa1c1a047a5826a 0x1ea61fa85988f4f) (w 0x19de17181b30ced 0x10760ad815d0839 0x1eae0ad815d021d 0x169c009800f0ac9)) (q (w 0x1ebe14384e28f5b 0x1eb23d8c0cf03b9 0xabc1e047ad8012 0x4d40ee42af856e) (w 0xad615a83228f67 0x552191c08f0d6d 0x1e640c346b782ce 0x1e662d387ac830f)))))) (q (q (q (q (q (w 0x1eb60ee808303b1 0x12fc0b983f507a5 0xc3222ec18508ba 0x44c0a544bf8d22) (w 0xdcc089842e8f6b 0x422217c36d06e2 0x5f41e347b78102 0xb2c12a824a8f73)) (q (w 0xa7c1e3424b859a 0x41c08281568f77 0x1efe09d83948f7b 0xdc23e0c6c70c51) (w 0x12fa017c02d005e 0x1b8c11983270566 0xc9e14087188567 0xe4a25fc1ef0b6d))) (q (q (w 0x102c20682ff03a2 0xc06204830085ff 0xc3e1ca8413061d 0xe0e1c183050829) (w 0xc0420781d3061d 0x105417c840e8603 0xe0c180838503a2 0xf04042817d05fe)) (q (w 0xe5217fc3d50786 0x1372139c38f04e6 0x9f2180c05700c2 0x90c191430f8486) (w 0xe1604c82c28707 0x170c2ac80c30a6d 0x16ec1fa861a8817 0x1f0e04c870e8e33)))) (q (q (q (w 0xe3a3e2c29f0781 0x1522139c2730742 0x2424143a180c2 0x1f26312800f0f8f) (w 0x16fc00780090ad1 0x41c08281508f97 0x1f36088800f0012 0x54c0a880450bed)) (q (w 0x1f2e00987ca8bef 0x17da3e7c111020d 0x4c3e645f78f5a 0x17de2fb81dc8f9b) (w 0x1554004800f0901 0x15b23e8c5550026 0x1754004800f0026 0xf0c2a083da8adb))) (q (q (w 0x131e26383e48fa7 0xdc23eac4890491 0x90c2e747d7869a 0xd341b747d98bae) (w 0x1f7611f83708fb7 0xd0a3efc3990761 0xf2c27b47e1850e 0xeac33547e389f6)) (q (w 0x1f9609a83948cd7 0x54003817b0fa5 0x7fc0ee47e7801a 0xa34149823c8fd3) (w 0xac0188154851b 0x6740cc87b70826 0x1fae34884108527 0x83a3d8c1f90f61))))) (q (q (q (q (w 0xe941d847ed83ee 0xe8c12d43a586ee 0x1fc602580d48fdf 0x8f23f9c3990819) (w 0x33c18647f5852a 0x1fe61fa855e8fef 0x151a270c2d909c1 0x6e40cc47fb8ff2)) (q (w 0x171c16c85048ffb 0x184416a87c08fff 0xb5416c850e9003 0x146416b86189007) (w 0xb8c28648059006 0x90c1b348078c02 0x8cc11b829686cf 0x201c3064233868a))) (q (q (w 0x95c3324297900a 0x11c0a843458592 0x6640408086808f 0xeac20a4087833a) (w 0x11e0238154900b 0xa1c0a4874b04f5 0x5562a184dd0602 0x8ec1ad82f507d5)) (q (w 0x5b213dc23506be 0x3b2145c28b051a 0xbac15a42f580c2 0xbae19d8642856b) (w 0x1e621cdc3a30735 0x200c4034543836e 0x1d2e11187948c87 0x130a3b0c3d70ec1)))) (q (q (q (w 0xeec22e44c38026 0x1e561d187de88bb 0xf423a7c6c10e9d 0xb5c3ac43d186ae) (w 0x8ee11d82b28eb3 0x9f2159c1110985 0x130e121828700ae 0x1bea3e5c5bf0f95)) (q (w 0x1c06a46fb8056 0x1ce412440d5800a 0x158239cc659069a 0x1f7e1da835b0f9a) (w 0x136a401c28709f5 0xfd43074807850e 0xd6c1ae83b09013 0x202e12186348763))) (q (q (w 0x412406c3430aa1 0xa1c27a480f8222 0xdbc24483809023 0xe34026813a86df) (w 0x82c206404d871e 0x3c00987bc9027 0x205e08888158012 0x2400780130945)) (q (w 0x1f541b848198c52 0x206e12186308fab 0x54c022800b0901 0x4d40ee85f70f5a) (w 0x15a600a8568808b 0x1f4a3d6c07f03b5 0xf2c316481d82ee 0x1f2240fc6290c4a)))))))) (q (q (q (q (q (q (q (w 0x4c251846b0796 0x207e40f8009001e 0x2400780130215 0x4c082482186b2) (w 0x11b6225846c9047 0x108a019c29f0065 0x1202412c0c1017e 0x77a413c09b08a6)) (q (w 0x5dc0ec48298566 0x1e0c018819a9057 0xacc0cd482d82ee 0x1b9a418c031105f) (w 0xb2c16686ab04aa 0x55e08d81568d57 0x662051c0a30335 0xe2c18846e7823a))) (q (q (w 0x20ce140827c8717 0xfc203ac24300e9 0x5c40c6473d8e7a 0x3c0098500906b) (w 0x144628880090a22 0x9b40a1812d0b6d 0x1ac10382090682 0x10c423884a500d2)) (q (w 0x110c32382d305a2 0x154143876d0e3a 0x94416885b6906f 0xd041368143025a) (w 0x1ac10382090686 0x10c423884a500d2 0x41a034c4430c8e 0x444035c0130012)))) (q (q (q (w 0x50e41087d2825b 0x88c3df42518372 0xeb41f6426d8022 0x1b621d6c20f081a) (w 0x4c0078009020e 0xeb41af88210222 0xfdc3e543ad8746 0x1ab43e481f70863)) (q (w 0x1f0400988210566 0xfb21d6c3ad07be 0xa3c11e43ed87aa 0x1efe0fb81d88b6f) (w 0x41c36cc3a30db1 0x1b6241cc1111042 0x51441081c30276 0x1b660fb840c8277))) (q (q (w 0x241af813b0b7e 0x1e5209dc3991072 0x3c1af835b1026 0x4ee1d683990276) (w 0x4c1ad820b0f29 0xd7c20683ad0276 0x4ee1cc813b0026 0x5941d383b10f99)) (q (w 0x143209dc13b0ac2 0x15e21d6c099011a 0x16fe00780130012 0x14142a3808f0b71) (w 0x140c04785a09027 0x3c00b43ad875a 0x16fe30885be9073 0xc3241dc0130f91))))) (q (q (q (q (w 0xcec14f87070d56 0x95c12e82ea907b 0xbac1b5834484af 0x95c11e874b0562) (w 0xc3438386e307ba 0x9fa12bc29f0676 0xdae12182b180c2 0x1b0a371c099031d)) (q (w 0xfcc30b474b80c2 0x14c327483f8c36 0x117c260484182be 0xd7c1ad83ea88bf) (w 0x894118874e87d7 0x5dc1e244c1844e 0xe8c1cc832c9087 0x211618b847e865b))) (q (q (w 0x211e18d8317090d 0x2112399c2df0e65 0xbc12448458636 0x211a017c48906e2) (w 0x31c20b42498846 0xf8e1e483e2882f 0x1a42244c2db090d 0x492204c40904b6)) (q (w 0x191c075402d805a 0x191c0e580e8824b 0x11040e286f09093 0x11c2378c1c901d2) (w 0xfdc305484b9092 0x213e1cc83a4909b 0x1b72428c1fd081d 0xf5420748538792)))) (q (q (q (w 0x215e12d87ea90ab 0xd0425684470ed9 0x316062841690b3 0x1d3220bc8090b71) (w 0x202617982ed073a 0xf4a42dc34d05fd 0x1d842db485d8552 0xe8c2dbc3b304b6)) (q (w 0x164210485f8732 0xe8c1d9486180ba 0xeb42a743b38732 0x21961a687d490c7) (w 0x1fd2305c3f30c15 0x1ed40ce47f5851e 0x192423880890cb6 0x219e03087b5840e))) (q (q (w 0xcca023c0470525 0x11441f6885504ba 0xa4e18a86dc84bb 0xa561bc82950769) (w 0x6ec1bd82f307e1 0xde60bc87868667 0xdee08980890339 0x177c0af80570291)) (q (w 0x21a60d482048f0f 0x1e42435c5df0b62 0xfec2ff486d80aa 0x19a6143866887f7) (w 0x198a437c13502a5 0x1e443e1864702de 0x8140f080448cc7 0x1e643c885490352)))))) (q (q (q (q (q (w 0x1162568479088e 0x1f82290c3730a41 0x19a2022c051008a 0x21c63c886698c8e) (w 0x114439c5af0aba 0x584087404580a2 0x81410381a3034a 0x10940b1806882c3)) (q (w 0x21140b081ef03d6 0x12942388341108e 0xa1c0b0c7910c8e 0x161c2ee86410aba) (w 0xb4c34985f90c4e 0x21bc028804505aa 0x57c36b4045857a 0x81c336814882c7))) (q (q (w 0xd0c2568479085a 0x57c02981eb850e 0x1f820f7c59b0a8a 0x1522336c4770952) (w 0xc04336816310e2 0x1b5c06781ee8daf 0x1574029887283df 0x69425f41ef83de)) (q (w 0x193c32482890346 0x14c0d2c09902c2 0x1774320855d02be 0x1a4c2fc86270b0e) (w 0x7bc16a82d305a2 0x3f415e80450ac2 0x12b40f084d4808b 0xa1c09a834303ba)))) (q (q (q (w 0xa262cd80cf02b2 0x6a425fc66d0411 0x19b6330834289ab 0x152404c828700aa) (w 0xa260ac828909aa 0x151402980cf03d5 0xa242b086d70b36 0x15443941eb82b2)) (q (w 0x6920f5c1eb0aba 0x1774320855d00aa 0x1a4c2fc86270b0e 0x7ac16a82d305a2) (w 0x3f415e804502b2 0x46c21482b2808b 0x3b4044819b033a 0x44c0a341a58136))) (q (q (w 0x2240ee819d0262 0x3ac07681e1017a 0x11e42168447040e 0x15ec2f4841a828f) (w 0x4cc0648829086e 0x69404b80930072 0x35c0e180eb01da 0x1f8201cc669019e)) (q (w 0x15840af8147095a 0x209a01cc7d10072 0x15840a9813300aa 0xe601c80510602) (w 0x111c0768089105d 0x1541a181eb895a 0xe42ea8549050e 0x2c08d80468073))))) (q (q (q (q (w 0x4cc0668828808f 0xa260998780819b 0xa2441380550349 0x784103856c834b) (w 0x12b423c8447034a 0xe40b581590fc2 0x6961f985da8073 0x11c066c0cd0945)) (q (w 0xafc1ff8648808f 0x12b4143834104fa 0x57c0298147091e 0x157440080470ac2) (w 0x114c066404785aa 0x1904023816b0136 0xe416a88010bba 0x11e07e80450136))) (q (q (w 0xf941028401067d 0x194c23884a5019b 0x3320b5c4410c8e 0x15f42548471098a) (w 0xf3c0b940cd88ca 0x78422d879d0bfe 0x5bc03b81db0006 0x63405e803d0046)) (q (w 0x2643c887410dc6 0x6a40b580cd09ba 0x137c27481c309c6 0xe16a84e709f6) (w 0xf3e3c183f309ed 0x13c41e788311071 0x13e400183cf8136 0x13e2023c04709f6)))) (q (q (q (w 0x11602280038006 0x20843de87e70c49 0x4b6096879d0222 0x1bcc40f82870cb9) (w 0x53c099812c8803 0x46c0ed81df03c2 0x33c0d084010326 0x15840af84be825b)) (q (w 0x4b607e81a1025a 0x240078105033d 0x53e15981110026 0x4b616a812d0c5a) (w 0x114058856d1032 0x13c40a74193808e 0x11c05880450326 0xcfc06d8204808b))) (q (q (w 0x10ac25484710e82 0x632023c4650afa 0x5ac06687410dca 0x1f443cc80990352) (w 0x19aa0c9c2d503fe 0x7fc0ed419f8226 0x5641da863a8803 0x11c41f3820906e6)) (q (w 0x110432382810ca6 0xd0a214c0e90522 0x12a43c882c504ee 0x11c423b8647092a) (w 0x2f40ed81e110d6 0x11c0c6816f0852 0x14f42af81a90132 0xb540c9845b8b62))))))) (q (q (q (q (q (q (w 0x11407788190327 0xd34152874e897f 0x1f641f9829d0bb6 0xa6401288250926) (w 0x1d041c282c5017e 0x129422384950f22 0xc7c04c833f095a 0x1774293859b05aa)) (q (w 0x15ac2e585490bbe 0x3042104025857a 0x3b407580970126 0x43c2238061054b) (w 0x5740ad81af095a 0xc7c3d0873b067e 0x16942b1859d0a46 0x10dc064410f85aa))) (q (q (w 0x1de03b841b8836 0x14a428f811700b2 0x1b8c0c680ed01d2 0x2640b580cd0e76) (w 0x33616a810f0352 0x151428e81a90e75 0x1002066c2d5019a 0x10a40c680bd02de)) (q (w 0x116a023c099008e 0x3360e182d5019a 0x92087c0610f21 0x45e02280ef097e) (w 0x4cc15980d303bd 0x10de29984a10853 0x116e20081770f91 0x1440cd81d702a5)))) (q (q (q (w 0x2f407480eb0112 0x12fc0698826897f 0x12b422383f308b6 0xc7c3d0833f02b2) (w 0x10de229809b086e 0x10dc316842908d5 0x10a6229809b05aa 0x191c21bc0890e6d)) (q (w 0xacc238819b03be 0x18c0a98159040e 0x157425181f10266 0x10a431486410a76) (w 0x14e2031c09b08a6 0x116e0bb842987e6 0x19bc0a644bf8802 0x44c044813101da))) (q (q (w 0x13560cc819b03be 0x116e2b0806108b6 0x34c250882d0851 0x18c04d851d08b6) (w 0x5dc31282b288b7 0x1b5e09c84808cd3 0x1eaa372c6690801 0x160c31185f50842)) (q (w 0x224049819b02ee 0x3ac074805900ba 0x34c416848080bb 0x1b9405e805d0ab6) (w 0x6bc256844707e6 0xc7c3d0873b067e 0x18c2b0809b08b6 0xa64421405d85aa))))) (q (q (q (q (w 0x4e609c87e888b7 0x18b4372c2b30801 0x1ccc14286ae8de7 0x17437946af8482) (w 0x4841a783948de7 0x27c0cd819d03ae 0x34c184846b105a 0x17604d805d0de6)) (q (w 0x5dc090c06109a9 0xfcc31e44d58ac2 0x157403184d50de7 0x18e077805d0c82) (w 0x1e0c41680d30209 0x190403186f30bf6 0x17604d80ef00ba 0x1002031c1770349))) (q (q (w 0x111c031819b086e 0xc7c16a833f095a 0x6962ee85df0a4e 0x3bc08b805d0a92) (w 0x1cec25f4117808a 0x11e4329877a886f 0x12fe0d084ad094e 0xd0c02d82850491)) (q (w 0x25c04984bf067e 0x10dc05e80e901d6 0x14c428f851d037e 0x68439d816b0a52) (w 0xc1c421424985aa 0xf941e483cb0bb6 0xcfc20084a70ca6 0x149c012831f00c6)))) (q (q (q (w 0x18e16a81a10492 0x177c16a81a1008d 0x53c2d840478a7a 0x18c316855f008e) (w 0x9ac01d847c808f 0x37404b803b8126 0x100405e80e901d6 0xd040df86f302ee)) (q (w 0xb44323843b0952 0x11c4239847705a6 0x1c4418f81f10e76 0x1774320853b0aba) (w 0x11c2fc86270b0e 0x3bc08b81a10162 0x124a022c5bf008a 0x1e414e80c90872))) (q (q (w 0x86410e82c680c7 0x40c07f819080f3 0x3fe09a85608193 0x1584380815f0c95) (w 0x45e09884e3026a 0x1e440dfc30101fd 0x57c2b04249822e 0x3fa135c4ef026a)) (q (w 0x124414e80010f56 0xc5c12688450d32 0xe1416283430636 0x68c04c8079067e) (w 0x6103826b040a 0xd040a08269072d 0x56c07f41418806 0x9a4064842484d3)))))) (q (q (q (q (q (w 0xfbc1e48141108e 0x416782d305a2 0x81409481a304d6 0x11c42528079040e) (w 0x191c2698427092e 0x264124843f0882 0x76c0f083f3022e 0x1b1c159400183be)) (q (w 0x11407780010193 0x1d02000c7d1019e 0x106208bc0990d1e 0x8143cc84710132) (w 0x8e4027412983c2 0x77407180430566 0x1da021c16f0252 0x1e40118741007a))) (q (q (w 0x15f424a87910dc6 0x40c23880990c8e 0x78409482050f32 0x70c067804303b6) (w 0x68405a87d101ae 0x7ca000c0ef0002 0x42c6404388da 0x13e0dd80c88003)) (q (w 0x66c04f800f0f9d 0x1b1c067804f03be 0x402281bb0136 0x1de02986488003) (w 0x11205ac10b0729 0x7fc0ec40e38192 0x100c1aa81408253 0x42c363800883e7)))) (q (q (q (w 0xfcc3e441ff878e 0xc1c06881ff0473 0x38c094c1290092 0x38e2c68001008a) (w 0x45c0b78821078d 0x37401d8340822f 0x10ec25480e901d6 0x11c423984770c8e)) (q (w 0x1c4400c82d305a2 0x159418f81f10e76 0x16942b1859d0a46 0xc1c06881170033) (w 0x10a201dc0bd01a6 0x1d0432384710e22 0xec06980d10032 0x68400cc58d017a))) (q (q (w 0xee3e8800101c6 0x37622182030dd9 0xa0c16883d10281 0x81c1a0833f050a) (w 0x191c2698471094a 0xf240f940e3887e 0xb3c16982d107de 0x129403c8207067e)) (q (w 0x191c269849708e2 0x100208bc43f0882 0x114000803b0192 0x1c4429982b28283) (w 0x2640c6857d08e2 0x10043cc81f382de 0xec00081410342 0x3743c8403b8fa2))))) (q (q (q (q (w 0x37604c80610e1e 0x90416982850e29 0xee01d858c8283 0x10608980410299) (w 0x7fe29c882d0941 0x26c36381770f8d 0xc7c08b42418376 0x22404f848101d2)) (q (w 0x7fc0f882410336 0x6ec04d80bd01a6 0x6ec36386e507e6 0x27c069846a83ff) (w 0x7fc0dd809b0336 0x11ac2c2834e8483 0x75c0698309072a 0x6ec04d824102ee))) (q (q (w 0x6ec36386e503fe 0x602280010076 0x1541a0865f0f21 0x42b6403b850e) (w 0x1160af80768003 0x54a000c0010b7d 0xcfa03bc1dd041a 0xb5427c41d785aa)) (q (w 0x1e6a0ffc7a7067e 0x1e6a106c53b100e 0x83418f86411006 0xddc2d5420d83fe) (w 0xddc14384f28483 0xcfc16782f11022 0xd343ee42498682 0x9ae3e082b284d3)))) (q (q (q (w 0xd9a14ec1bd0191 0xb3c08c82f106e6 0x12bc252833f0492 0x9263c884410c8e) (w 0x16a411f82410cb1 0x129424584c304fa 0x138c3d785ad0682 0x1f7a120c3010492)) (q (w 0xd04140881102ca 0x1d040df87688493 0x4d43b442d38f22 0x111c16984e30eda) (w 0x9042b08249095a 0xec27d424187e6 0xdc2124c2410b62 0x8fc167834d0d42))) (q (q (w 0xc3c13e83430a6a 0x110c3238681094a 0x201c29c82d300aa 0xfcc18f852309b6) (w 0x3c414e82490b1a 0x9263e881bd01ea 0x6fc05e80770ac1 0x1e443a080510602)) (q (w 0x6fe2d382b280ef 0x21b427d429d80ee 0xd343e942d38b62 0x16b402a830f0b52) (w 0xa7403b84e30f5e 0x111c24582d307e6 0x1f4410684ad094a 0x1de07a80f10492))))))))) (q (q (q (q (q (q (q (q (w 0x1dc124c1b70191 0x2cc350429d8002 0x6dc14e819b0332 0x158214ec00100ee) (w 0xb4e0288053102e 0x1894106805503d5 0xbc60bb83f309ee 0x13ec16981eb0419)) (q (w 0x203a0f5c2f10c5a 0x2f42b081df0266 0x111c07680e90602 0x2240cc820d095a) (w 0x66c04f81338336 0x3d4078829d03d6 0x403b81b70136 0x4c41a540018fa2))) (q (q (w 0xdac0a6836904be 0x16fa14ec1190486 0xc5401d40018002 0x7bc07f403b8002) (w 0x77415e803b0d26 0x407e80e101be 0x11840c6403b8192 0x32401d800281ff)) (q (w 0x20640c980248007 0x1f4400180ef0192 0x38406f81da8007 0xec17e84008077) (w 0xe00080030077 0x82403384f10565 0x15f425484710682 0x2643e1818d08ca)))) (q (q (q (w 0xc542b6879902de 0x19e00181a10002 0x16343cc81f30ad9 0xc0d0806701de) (w 0xe3e880010076 0xb5401c4067809e 0xa2400b84a301bf 0x12b40ff401788a6)) (q (w 0x13e4029815f028e 0xe41e7419385aa 0x177201cc0ef0006 0xc5401c82d50326) (w 0x38407780170ac2 0x190200bc0010006 0xc00b84fb01be 0x5dc379401781de))) (q (q (w 0xcfc3f186668073 0xc5401c82d5025a 0x2c40d0800101de 0x5d40338177002e) (w 0x190201cc56d0006 0xe42ef84fb025a 0x3bc03380170162 0x69200bc00302ea)) (q (w 0x5c07e800300ba 0x1bcc320403980ce 0x2c406fc04700bb 0x5c00181770072) (w 0x5e000803b00ce 0xec00b86bb0005 0x7ac35d40018002 0x6dc07880f50492))))) (q (q (q (q (w 0x4ca001c00100ee 0x2cc04f87d10d42 0x26c001819b0332 0x3c407a8077036e) (w 0x1512000c5bf0002 0x1843e1400380c2 0x69c3d18502802f 0x69c2cb85068073)) (q (w 0xeb404884fe8077 0xfcc28d4067857a 0x3861f9851680ef 0x192410281ad0f55) (w 0x4b604782f481e3 0x1632099c0e10a35 0x3c035419387e6 0xfac159406b8222))) (q (q (w 0x69e1cc8638834b 0x131a0d6c6c10c49 0x103420883c9062a 0x7ae1f481d883bb) (w 0x2c00880150909 0xe641ce81a505da 0x7be209800106ba 0xf040f9c22705d9)) (q (w 0xcac0d286c103ff 0x9261ea874905f2 0x1a44144c2630621 0xbcc05b86c705da) (w 0x540688085034a 0x40f7824902fe 0x44417640858826 0x1ac0ec40b787de)))) (q (q (q (w 0x2da0d2c35d02ff 0x191c23882050342 0x10142d580610f22 0xe641ce81a503c2) (w 0x104c000856106ba 0xbf40ed4085810a 0x189441d41a58822 0x2084035838e83df)) (q (w 0xbec34342498826 0x2144108249071a 0x1f442b684130002 0x57c02b864a810b) (w 0xbc614083b285a7 0xb54143867f02c5 0xefc1c3831082c7 0x33c20781db0822))) (q (q (w 0xc5e3d8832f03f2 0x16ac3a081a90cad 0x156218dc2d50ab2 0x81423886470e82) (w 0x103c0f085ab0352 0x2f417e831b0792 0x6a400b85588637 0x5e0ed816f0b56)) (q (w 0x11c4323810f0ab1 0x16ac1a5c1a9040a 0x18e418d801703c2 0x191c08787d0802f) (w 0x43e0d4820508e2 0x5e2b08399002d 0xd5610283150975 0x6a40ee81e1021d)))))) (q (q (q (q (q (w 0x20643cc810f85aa 0xdd21b3c561002e 0xee41e98187021a 0x113425e84b3025e) (w 0xa9c12182830456 0xe141628343067e 0x191c3298497094a 0x1e4435782d50882)) (q (w 0xe842ee859b0132 0xd9c2e985cb0a92 0x692086c56107f2 0x11c410281e10732) (w 0x1e440b786470c2a 0x111403080990e1e 0x4342a885d10b46 0x15842098001010a))) (q (q (w 0x43615981da810b 0x662115c0b3029d 0xd9e004800f020a 0x26c36382b30222) (w 0x4321b5c0850376 0xe6424243718d3a 0x34c208882f013e 0xdc434e809b05fa)) (q (w 0x74c3b780b4870f 0x104c069830903aa 0x20841ae838e816b 0x74e0e88413029e) (w 0x1ae43ea82430c39 0xacc41080611002 0x65c15e84130fa2 0x74c044809f032f)))) (q (q (q (w 0x77c09086d6857b 0xe1c05a82bd0ede 0x26c20980010ac2 0x1a740a742bd810a) (w 0x1a1c16a8354872f 0x16fc0a788190ada 0x684058839703c2 0x4042836b057a)) (q (w 0x1ac0ef40858826 0x15da15ec2b30163 0x21604283558676 0x30404a828308f9) (w 0x3ac0768341017e 0xb6c16f86470952 0xc7c39d847108ee 0x116429680610e22))) (q (q (w 0x1684307854f0c1a 0x178430185750b9e 0x6bc09e8042817f 0x1b2410381490362) (w 0x11c2021c479085a 0x122209ec209087a 0x104c42b42db8506 0x182409e81590732)) (q (w 0x158403085e30c0a 0xc7418c848685bf 0xd0416d833e86d7 0x1ccc04a882506d6) (w 0x191c25480ed01d6 0x784102847108ee 0x153c296806105be 0x173c2d0860d08b2))))) (q (q (q (q (w 0x178430185750c02 0x13c09040958ac2 0x1294399836a809f 0x3ac0d88647084a) (w 0x7a40f680db027a 0xdaa09ec06103c2 0x1cc06080270846 0x12a4075814b0e66)) (q (w 0x11c423b86470cb6 0x18409e82070c92 0x191c2528732804f 0x36c3d580eb08fe) (w 0xc6418e806103d2 0x10e0af804280e7 0x16ec0f380990089 0x30630d85a309da))) (q (q (w 0x582034c1a300d1 0x172404c82870282 0x159c2da85bd09ca 0x71c022413d8b32) (w 0xfd417784fb0f0e 0xc0404c87910886 0xb6e1fa85b082c3 0x304180813d02c2)) (q (w 0x4f63fd80c18aee 0xa1c0af80691081 0x16f427280990f22 0x16642dd85670b6a) (w 0x71c0a440698602 0xb7e0af804502c3 0x13dc14e885b09e5 0x12bc177868105be)))) (q (q (q (w 0x1e44220844307ee 0xe7618084130132 0x16b41ea86dd0b55 0x1a4197839d07ee) (w 0x4f42bb80fd077f 0x4f604285610fa2 0x191c08b84710d99 0x18418f81f101da)) (q (w 0x151c2e485250132 0xa5439c41178b32 0x18ec14e86b10c6a 0x18fc25782ef0d02) (w 0xfdc220844302b2 0x1843c8864907ea 0x1fe414ac4130132 0x45e08b82db0d7a))) (q (q (w 0x17041b583770e79 0x45408c81a1084a 0x16d42b386c30c9e 0x1c4c2e041158b7a) (w 0x1b8c1b581190682 0x5640ae8203084a 0x7a40f685c3022a 0x5042de85b50ace)) (q (w 0x129422084270132 0x45603087910c8e 0xcfc1a082d10e69 0x5740d1842506d6) (w 0x454324820502b6 0x5043238471094a 0x149403080990f22 0x151c2b385b50b7a))))))) (q (q (q (q (q (q (w 0x71406e41158b32 0x104c14e40dd838e 0x1a041778441095e 0x46603087910886) (w 0xbfc228828f03e5 0x71631786310766 0x71442d884f0c6d 0x6843638119038b)) (q (w 0x374324820502b2 0x1e441fb864708e2 0x4663e8809900c2 0x7141d98281061d) (w 0x6842d585a707ee 0x81c0e2c20502b2 0x110c323868108e2 0x1840f280c301d6))) (q (q (w 0x45408c85450a46 0x7ce0778561022e 0x14bc08c81e50529 0x7cc2d185510b76) (w 0x15dc09e80ef0ac2 0x374434413d810a 0xbbc23882df09f2 0x2643c884430c8e)) (q (w 0x72416941f38602 0x138c349871d039a 0x15dc03481f30b46 0x13740b1855080d3) (w 0x158403485450aba 0x1a609e80850aee 0xf941c2807b083d 0x56c0ae8653092e)))) (q (q (q (w 0x1e4432787c30882 0x171c03082d50352 0x11c4435407b8132 0x1e441fa86470c82) (w 0x58e03d86bd00c2 0x18e40d385b70c79 0x6a436f87c105a3 0x11c40ac82050342)) (q (w 0xfdc06e86470c92 0x1ec0b180610f22 0x1b2a0b1c0990826 0x1843e186f11092) (w 0x2640b184450b76 0xb4e212836a82c7 0xcfc0d881af02b6 0x11c42528205040e))) (q (q (w 0x30c35780eb0c8e 0x1a4c291806103ca 0x16742d185990b5e 0x15dc0b185a50ac6) (w 0x12a4149833e82c7 0x157c23b83c90696 0x6a439d82050bfe 0x15142a381e505aa)) (q (w 0x58c28e855d0aa2 0x158409e806901de 0x175a034c0850aee 0x1a0409ec85b053a) (w 0x177c2ed84af05de 0xfd41fb84410886 0x15242cd84130f22 0x1e442a4429380ae))))) (q (q (q (q (w 0x15c1a184ad088e 0xa4c2ee82d5050e 0x139c2d9859b0ac2 0x21403485d10aee) (w 0x177c09e85da80af 0x104c1d083f507ee 0x1a041778441095e 0x166c06187410886)) (q (w 0x214c2ec413d8a92 0x11fc25a8243025e 0x99c12683150632 0xb543978291067e) (w 0x174c09e85dd004a 0x110432980990b96 0x30c3a08647094a 0x3bc2a4859b0a4e))) (q (q (w 0x1a42e885b300ae 0x9604285770ac2 0xdaa02bc0850f95 0x16041a1833f050a) (w 0x6d2034c42b0952 0x52c0f481ed024e 0x115c23b82070412 0x4f6159873e824f)) (q (w 0x6ec36383f106ee 0x9360e48836836b 0x1632149c3f509f5 0x188c126429d87ea) (w 0x215427b85830bea 0x1ed41fb81e103c6 0x2cc417424d8602 0xcbc12684cf036a)))) (q (q (q (w 0x15840dd86c701fa 0x15dc0128057053a 0xbe419581fe8167 0x1afc42a845107aa) (w 0x1843da83f703c2 0x11420dac1bb0d8e 0x6ec36386370456 0xc541d780b683ff)) (q (w 0xb3c1a1833f0502 0x1b1c209845107aa 0xc3c31840b78376 0xe641d983a50502) (w 0x191c34084a5016e 0x2c3a640b78886 0xfb41cc812305e6 0x22429c819d08a2))) (q (q (w 0x2dc07580ed0186 0x56403083f703fe 0xa7405980ef036a 0x1b1c04285770ac2) (w 0x1f4402b80250376 0x78412e86168017 0x3f40af87b507ee 0x15e2f386c709da)) (q (w 0x11441d9828f05d9 0x56430a83f70c2e 0x3bc29781e50f6a 0x1841fa861b00ae) (w 0x940dd86c70ac2 0x21400585bb0bce 0x492005c00b0aa2 0x81c3258471039a)))))) (q (q (q (q (q (w 0x3b40d0837a80af 0x10b422386c90296 0xa1c1a184ad08f2 0x1e8429280ef09ca) (w 0x111c15240b380c2 0x6bc25687ab016f 0x149418f873b067e 0x2cc0af84e501de)) (q (w 0xb542de85b50ace 0x10c25640b380c2 0x3f414380d70686 0x1842de856709ca) (w 0x224330833e8087 0x44c212819d06d6 0x7a40f681a10362 0x35e10382090296))) (q (q (w 0xed4121848b1065 0x12cc1b98375094a 0x1cc22483e7067e 0x1abc20981e90406) (w 0xb5403080690996 0x1ce0ae815b02b2 0xdac19f80b70959 0x8140d787ab084a)) (q (w 0x56c0ae85c300e6 0x1a423b845701ae 0x2cc02180ef0a4a 0x16f416a80610d5e) (w 0x15dc2e385670b6a 0x110c17781608087 0x1cc0e480ea80e7 0xc0402b830100e7)))) (q (q (q (w 0xdcc14087528167 0x1b743ca83b30792 0xb541fa84fb065e 0x5640af84cf09f2) (w 0x10c2bb80fd0166 0x2142b080250016 0x1ce03080728167 0x1ce039806100ad)) (q (w 0x72407585210f29 0x14ec29b82d500c2 0x56435e81e50406 0x35e1cc85b6816f) (w 0xe4412d87610ecd 0xfdc098863d034e 0x60c1fa81cf0c82 0x118c238820508d2))) (q (q (w 0x30c075843f0c8e 0x18a42fd853b0c72 0xb4c19f40fd8826 0x191c10284a5035e) (w 0x30c03480eb08ee 0x18ac2c5853d0d5e 0x14da091c2d50bfa 0x8643ba41258766)) (q (w 0x10743d5849108fe 0xd5c1a983e08297 0x40c06181ce82c3 0xc640b0814b0202) (w 0xa0413386af024a 0x81419f8343035e 0x194c24b8471094a 0x10fc220864708c6))))) (q (q (q (q (w 0x17ca080c2d502b2 0xa0420e8343035e 0x14c428f8125018a 0x3ac04b80c30a52) (w 0xfdc091810101da 0x18407e82d507ea 0x5640ad815d016e 0x10c05980ef00e6)) (q (w 0x2142bb85610156 0x10e00580250316 0x7240a4866f0ed9 0x14bc07784ed038e) (w 0x18402b806103ca 0x186c06b861680af 0x185427683f507ee 0x16ec02b815902be))) (q (q (w 0x104c02186110bce 0x552021c0850ac2 0x1564216848b0732 0xa1c1a184ad094a) (w 0x157426e87f905aa 0x2c02185470826 0x1e1202bc0850aee 0xd0c2ac81870502)) (q (w 0xc6432984a90e66 0xfdc23a8477063a 0xfd410386a70abe 0x152c2a981e505aa) (w 0x15c077851d0aba 0x15dc00580430a8e 0x217c2ad400b810a 0x15641fa855f07ee)))) (q (q (q (w 0x57c26e854d0aaa 0x15842a3800b02b2 0x10c2a88043010a 0x176c40484508017) (w 0x6ec1fa83f70bbe 0x16cc2e685d5004a 0x175a012c0850016 0x130c13e811304d2)) (q (w 0x176c216848b029a 0x7341fb84ad094a 0x104c143871d0686 0x1e142ec404385aa) (w 0xc7418c8281030e 0x194c252833f0686 0xfdc22086470bbe 0x149c06180eb07ea))) (q (q (w 0x1abc02184e701de 0x942ee82d50742 0x172c2e985770ac2 0x21400585b30ba2) (w 0x2e19d800b0a92 0x96113822106d9 0xfea021c3990491 0xae403e405787fe)) (q (w 0x5aa03ec0bb0172 0xaf2042c7910352 0x1e62059c6c7019e 0x6842bb80610cc6) (w 0x2ce06785610166 0x1e642c682d50109 0x211407140859032 0x161c32087ab07e6)))))))) (q (q (q (q (q (q (q (w 0x8140d481a30c4e 0x191c24b847100f2 0x1e440a086490882 0x21205cc0610132) (w 0x2cc18b856100c2 0x6ec02740858aee 0x18f2027c561019e 0x12b41f983ff03ae)) (q (w 0x2ce030814710ce 0x56415983b10c41 0x4840bb84130166 0xfcc31b40b38b1a) (w 0x5d411c858c818b 0xc5c0ed80e382ee 0x207c2ff40ef819e 0x206441082d5103a))) (q (q (w 0x2cc0d080ef03c2 0x15dc18b80cf0ac2 0x4a2027c085009e 0xe52042c3f90192) (w 0x75420980b39042 0x13c04283090d3e 0x62042c6c7057a 0x11c410281e10d36)) (q (w 0x6605e80eb0c8e 0x76c0b787c30f31 0x169c15e40c980c2 0x11c4323879101df) (w 0x6406481e1040a 0x158403080850342 0x190200cc355009e 0x33405c853b03e2)))) (q (q (q (w 0x43c40c40858826 0x2162b08085002e 0x9c14080170da5 0xcfc1a180cd0636) (w 0x167429186930b5e 0x129404285a50ac6 0x104c05e80eb0c8e 0x64027856100c2)) (q (w 0x5c04280ee802f 0x2fa00bc019009e 0x158400c8017012a 0xa403e4017809e) (w 0x6604f876f033a 0x12141f9867d08d5 0xc24085870b0906 0x26c209830701a6))) (q (q (w 0x8bc19b8310804f 0xa611282310446 0xaf203ec1390211 0x6ec3638019004e) (w 0x21600b804f0016 0x1902013c019004d 0x11aa04ac53b0e22 0xb54023816b013e)) (q (w 0x104c01381a1012a 0x191c23880d101a6 0xe1a013c0bd01d6 0x5fa023c0d1016a) (w 0x8140f08397032a 0x9c34380470342 0xbf4075864708e2 0x1584030800b017a))))) (q (q (q (q (w 0x6403e8120804f 0xa42b0800b0136 0x13c00b8085004e 0x5dc0ca80de8053) (w 0x9c20980290802 0xa60278017010a 0xe1c0e98089032d 0x11e2b080190242)) (q (w 0x14cc16a806908ed 0x8141a8857b0bd2 0xdc40f082bd1032 0x9c01480470342) (w 0x1584030800b010a 0x183a00bc017009e 0x5c2bb40278c16 0xa61fa85c2802f))) (q (q (w 0x2405440478c76 0xf6411e80370176 0xa5201bc2ed07de 0x89c136404f83ce) (w 0x1e62042c41300fb 0x3042c687cb009e 0x13e00b85770ac2 0x19ec3e583f70f91)) (q (w 0x256065830702fa 0xa2204fc8210d59 0xdc11b809f0546 0x4c197868702fa) (w 0x120a01bc32f0d0e 0x26438786ad02e2 0x4c159800f0012 0x6843e587991042)))) (q (q (q (w 0x1a1c1df8095006e 0x184042804f065e 0x5c2bb85610016 0x1b1c199813c806f) (w 0xbb41f7878f0376 0xd9a027c1bb0d8e 0x4c0dd86c70566 0x25614984e4810b)) (q (w 0x1f40dd86c70109 0xde00b8413006e 0x15dc2b081170181 0x1c7415f8754810b) (w 0x1ebc0f280c3008a 0x1161ce852309c6 0x1a0423881c5024d 0x3ac22186470856))) (q (q (w 0x158c29181e50186 0x45402281190b4a 0x1584055808500c2 0xdc1ef80170aee) (w 0x2161f985c4808b 0x104204fc29d0f95 0x13c195839f03fa 0x13c0088568809f)) (q (w 0xc5442840118b86 0x191c16784a5067e 0x18dc07583d508a2 0x1f402740a98816) (w 0x4403083f70152 0x1140dd8019013e 0x15840058413006e 0x1ec2cc400b802e)))))) (q (q (q (q (q (w 0x190406e886a8023 0x1e4432383f508e2 0x158400882db00c2 0x212c34140198aee) (w 0x18406e8648806f 0x17ec16840458132 0xdc102404f8826 0xfdc02781a90de2)) (q (w 0x7cc04c804502b2 0x4419786870f32 0x6600c85770ac2 0x1cc0f9815f09c5) (w 0x158400c81630022 0x10421040118aee 0x22404b8093033a 0x10b422380eb01da))) (q (q (w 0xdcc15483e08033 0xa0414183b508fe 0x12b4266833f0686 0x6840d787ab0032) (w 0x18435782d50826 0xc9c1a1403782b2 0x11dc32984a907ce 0xde01b820508ea)) (q (w 0x13a020c0730ac1 0xfd4320862907ee 0x15840af84f902b2 0x113a022c7cb0082) (w 0xcfa027c2830552 0x194c25283e510ba 0x72407584410c8e 0x18ac22584bd07ee)))) (q (q (q (w 0x3aa039c2d50b16 0x103c0e483c90cae 0x79c1018073065e 0xb540f080b703c6) (w 0x1ce030815d02b6 0x18ac2fe80370c75 0x56416a84130b16 0xb04121812e806f)) (q (w 0xdac19082a70552 0x13341a1833f0506 0x64259849d095a 0x1eac224842508f6) (w 0x56c16a81a1035e 0x6603086af02ba 0x1a41a1804f067d 0x8142ff84770952))) (q (q (w 0x18435782d50032 0x15fc06b85828033 0x104c2bd856f09be 0x17c41788728809f) (w 0x1d4a034c2190436 0xd5c1a9861f05e2 0xdc02780690032 0x57c03983f707ea)) (q (w 0x11416a804102b2 0x15dc00580110f96 0x2e19d8561002e 0x110c0b782ef03d5) (w 0x4604c87910e1e 0x2e3e8800b0b7d 0x5e245849500e9 0x3c00480130941))))) (q (q (q (q (w 0xde12185c08033 0x3c00480130909 0x116209804c8083 0x77a005c00b0ad9) (w 0xfd42d9404f8612 0x1ce06180ea80d3 0x11203ac2b30285 0x27c03dc3991042)) (q (w 0x24e1ae806a80fb 0x25e1fb83f50c7d 0x21604b80850b91 0x2084026835d0081) (w 0x2c203ec07d0826 0x1ac15983950612 0x104c0b483b11042 0x8540008354812f))) (q (q (w 0x8e2054c4b90826 0x6f434b80750026 0x84c000857680eb 0x2a403a833b0826) (w 0x1d620983b10972 0x642c6831f0481 0x1f4415985bf0aee 0x1b1c38b80970826)) (q (w 0x92200cc33b0276 0x1f40fb83990d3a 0x197c10640a98016 0x16fc19d85770f22) (w 0x6405487d10f32 0x1f404b83010e2e 0x15da00cc00b0ac2 0x150c3e8833b0022)))) (q (q (q (w 0xc0400c81a10416 0x158404b807502b2 0x1aa008c07d0016 0x12e441082730c42) (w 0x4403e800b0826 0x1141ae86b48023 0x440db80199042 0x30c26d40458016)) (q (w 0x74439f407589ca 0xd7424f8747071e 0x2084088823506b6 0x120203ec4130d6a) (w 0x22408985930e96 0x66c0cc876f0d4a 0x15dc34e8000812f 0x127c04b84130566))) (q (q (w 0x1f4108820f02b2 0x6dc20980450136 0x1ad2000c00b0022 0x1884020400b8d3a) (w 0x20641cc81dc8023 0x5140fb80188083 0x170c1fb8636808b 0x2e022800a80fb)) (q (w 0xc8c022c2430c5d 0x4204dc061012f 0x1ee0a281f700f6 0x18dc31783c90e19) (w 0xfdc14c82430dd2 0x11042f587210ca6 0x4b431c85c30816 0xcf40a280010a2a))))))) (q (q (q (q (q (w 0xa5c0d0869b0082 0x1ec19e81450002 0xcec2bb800b0372 0xe64008400b8fa2) (w 0x2c0fd832f0822 0x1ac3df400b8ada 0x14ea020c69d0566 0xb5c3f0407b863e)) (q (w 0x2c60b480108153 0x6203dc07b0c81 0xfcc3124019828a 0x1634410835f0e4a) (w 0x7ba00cc0190d6a 0x208440e80b587e6 0x640dc809f0b1a 0xcf4326833e8033))) (q (q (w 0x2c00c856c816f 0xc04408866c8017 0x208415986ac8033 0x80400587448173) (w 0x2ec3a1809a8177 0x26e100800b05ae 0x1361d183990099 0xe0a05fc573069e)) (q (w 0x1a7409e40c180c2 0x8ec3cf40c983ee 0x33c19787f703b6 0xa7c36082b28197) (w 0xb3401a824a819b 0x197c05b4035833a 0xc2c05e831501d2 0xaec18540b78626)))) (q (q (q (w 0x1f4c1e2838907b6 0xca43af82ae81a7 0x92c06a824505ee 0x65441e82cd0596) (w 0x1054260874501a6 0x105a069c29f0d82 0x26c3a2873f019a 0x3360a282010016)) (q (w 0x105c0dc833d01a5 0x2ac100800b019a 0x1d143c640cd8136 0x3560bb825101a7) (w 0x8040058145019a 0x35e05a858c819b 0x376100800b0e85 0x4f2062c0c50c75))) (q (q (w 0x35a06fc1b90d8e 0x2437740cd819a 0xa7c01a40ef8566 0x4440048822806b) (w 0x12c3db40fd801e 0x115439f80b7061a 0x29404480b9053e 0x129419f83150d0e)) (q (w 0x51430482f50c8e 0x29604482010016 0xa7c3dd8389016d 0x65404480ab0c12) (w 0x26c05580a50372 0x804005841501ba 0x3ba052c0bb019a 0x2940a2829f0d82))))) (q (q (q (q (w 0x26c06e80bb0c12 0xcf4228864c8137 0x6e440c40a5859e 0x2ac04d82e3014a) (w 0x7ba04dc0dd019a 0xfdc31e40a58862 0x26e04d80a48157 0x7dc415869d00d5)) (q (w 0x33425c809a816f 0x3363a185588137 0x26c077c2010016 0x14141fa851a8137) (w 0x4c08287fc8203 0x40e06e80468027 0x43e06e809b0a29 0x18e201ac0a10069))) (q (q (w 0x6dc3e087430172 0x40c100800b021e 0x3d405882148143 0x188415940198032) (w 0x6dc00c80890336 0x182200cc0dd021e 0x374050801905aa 0x640db80348033)) (q (w 0x2ec08782010016 0x2c0a280be8033 0x40c00c807d0402 0xd605585c68033) (w 0x3ba03ec0bf00f9 0x35407040198032 0x80400581450a36 0x1e32005c0190136)))) (q (q (q (w 0x2c0db80bb028a 0x51406f400b8032 0x37400580c48143 0x18433981488017) (w 0x1efc0ed8131017a 0x1a743f681590566 0x2e005801903ee 0x26c00581b70a21)) (q (w 0x15cc064400b8fa2 0x200c18f88068033 0xce19d80328137 0x19a055c35b04ad) (w 0x2043d640678316 0x2c61d8837e8103 0x1bea05dc1f90195 0xfdc2dd40bf853e))) (q (q (w 0x32e005883e8193 0x146c40583010645 0xfcc3a280dd8abe 0x4ca06fc0270c6e) (w 0x37c01380e185b2 0x15cc06e40df80ba 0x206a06ec0df07e6 0x145c02983230ae6)) (w 0x37c06e855b09ee 0x3dc02e802701c2 0x13c0cb01f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(1,100059182391311),(4,1867911),(5,106115153797167),(7,1867915),(8,240),(9,616563055494043406707371098246),(11,8376917447770183825685918350065698),(12,626470505850257866778543055022),(16,826968127563246703680042491922),(18,130857454854339),(19,5111781311527909900381284811939887),(20,16107651197),(22,126456052375695),(23,8781690634858845749391),(25,133605160050823),(26,136355683713144),(27,1035930174715650106),(28,1116992773347090489),(29,1116998270905163831),(31,12618099930801560543254),(32,139101174464699),(33,139104396017887),(34,131956831084615),(35,16913399994),(38,1139543212044009646),(39,1004414329884655786),(43,4612231005115496538168),(49,34457485285851971472023562),(51,83568722632727),(52,105565599539264),(53,1867947),(57,1288061931101593614),(58,6862891436128740794384),(59,138548666589208),(60,188022327369750),(61,9298275991627162722397),(62,1139543761531388078),(64,103366643605651),(66,16913416378),(67,1089973376754573478),(73,1941675),(74,138550948528144),(75,72544035075516254921105422),(77,9297861653862831333457),(79,2064570),(80,1121522764005957679),(81,968375087236792467),(82,1982650),(84,1585320400987037713),(85,133606300901530),(88,9150670558927857172656),(89,15973564586),(90,1982589),(91,1139544309341053111),(92,139104933011684),(93,9335142494467010289821),(95,1094496769671291015),(96,3800425643783286415385),(98,16913416432),(100,123157785501792),(102,1818654),(105,8966117521756805062830),(106,76171292753246693547761838),(107,2064626),(113,138551015956659),(115,31133086873863885886242833),(120,549949476092469864297625101024408415420430),(126,1867943),(127,1589801458478759958),(128,138550948593688),(130,873790146729820294),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,125356943564954),(136,195),(150,1288077325338140697),(151,113652309244507546731610184),(160,53332153016342),(167,15302320278),(171,8781474434036232470663),(176,206716307021912),(185,11289920815357093109778),(189,8965991420966902775942),(192,136355885498580),(201,2064499),(207,102816082411559),(210,9335115473417257050290),(214,15369650290),(223,12215279670),(247,1982578),(281,72543851211630997833162896),(291,8781690634857973473415),(292,15839559903),(296,9298253493974353764530),(300,139104395927753),(304,139104396050640),(309,12349497464),(311,72241730450702581410390176),(314,1026942225639678146),(317,1121522216330772632),(325,68917073707745065244696750),(326,8412728724089973784721),(328,3579064711049407315990),(331,1117015867252736089),(334,2064443),(344,1504242962169978911),(345,1867955),(346,8412728729038313152706),(370,8412728726839155589314),(371,9187505488733838868674),(372,8412692696941886718105),(373,133605160050886),(378,157233317142550),(384,9664061455),(391,1504258906229702670),(401,3247018808625449869326),(406,1139543210836107409),(410,9335137994166119268546),(418,70428415494743934782554306),(423,16242229475),(426,1826902),(437,123314123386407213708361757),(439,9150666055327894225062),(444,133605830877331),(446,1121530463808848073),(448,136355549880520),(453,1022438075786420378),(461,16175087821),(470,963870386016215063),(473,139104395854000),(486,13872496542212319518776),(489,13724936101522781667380),(494,133605092835482),(497,1693488165703065656),(516,626470506440711321816575484080),(517,131953878859803),(525,163425615864559321056148537350),(529,15089733908562725388294),(531,3449143),(533,3514655),(535,4827785482278861670450123736801302),(536,1523827),(537,3514649),(538,3547417),(547,3547423),(553,828762948495417479),(557,1099011912292032595),(558,1819518576525467666),(559,3055923),(563,3547447),(567,80273610948675),(572,3547457),(574,2028448957264014187361744988487686),(575,14942313105852063088706),(579,15052993570294320398402),(581,3383631),(582,360328654200455182),(586,3383639),(587,3449175),(589,3514711),(591,1949911),(596,3514721),(597,136355885326525),(600,3481959),(603,1974497),(604,16980123835),(608,138555110088899),(611,4464634536726975152184),(612,999917328870465671),(616,1441187618846343197),(619,436899746356125713),(624,4464634531228745654297),(640,684627416971264024),(648,1245208),(661,1950089428668399638),(672,133605831123122),(688,1425454),(690,819735405792378934),(694,1572928),(696,333304857412976654),(697,16175128798),(699,1753174),(700,1008886590141939808),(708,596759038729620380977033912376),(710,2064508),(714,3247018815222519611406),(735,1835104),(757,3247018815222519644185),(763,71938244450550581296488618),(801,1008923974476701785),(802,1441220604597854264),(803,3383583),(808,102816283074587),(809,3449209),(810,4464503924087350042638),(814,4464634536726706651192),(818,69521425955105635693035714),(820,102816619585650),(821,102816082608270),(824,15973843139),(826,1288059732078305294),(827,4464548965583463874585),(828,9187564043226314105007),(830,1139543212849643722),(832,3481935),(834,1544765462205054998),(835,16980418780),(836,2810143),(837,1292581477405999126),(838,103674724075314193145274424),(839,1292563883072307222),(840,1139536064882999490),(842,2892119),(846,16980418748),(849,133606032556210),(852,1071959527463968934),(853,68916963067816319242567830),(857,2744607),(858,15302328503),(859,8892402596457726746766),(866,1035930179346415643),(867,16711983288),(871,2028404384168011861222355525255174),(872,13872496542762679066649),(874,13872496542762075086873),(876,1139544861982597307),(877,11807055738833969094712),(878,139104597450972),(880,136355885498585),(883,1040432681274720431),(884,13872496542762007986201),(885,122059885076619),(890,1094477526070542490),(891,8892402627248079315142),(892,1094496769738989718),(894,1585320401323089945),(895,139104597319868),(897,3247018815222519644182),(898,157786428899416),(899,122059885224090),(900,1288077324264357913),(901,1094498968359362743),(902,134156727935186),(903,2066283061724846407694),(906,3579064714900986707990),(908,138553499009120),(909,3579064711049407315982),(910,436897544447148049),(911,1288061931101593622),(912,3579060201952221806617),(913,139104194674893),(914,1099011914909311159),(915,130857051701387),(917,102815746965565),(918,3247018808625449877526),(919,3247018808627060531226),(920,133603213631627),(925,4612122915974116999197),(928,1288077325875011610),(929,1974494),(930,1892574),(934,76473745663678469782438082),(936,1441218405574606873),(939,999914579554689163),(940,3579060207452397232153),(941,11437373169657520209951),(942,941305654340567110),(943,1076485120411271378),(944,139104530301141),(945,869297544366366874),(946,1085498367919333575),(947,1026937276897755330),(949,4464634531777360658457),(952,8892402627796627103889),(953,133606502359242),(955,139104395952316),(956,1585335794821431325),(958,8929066404872709161106),(959,1974487),(961,1094477526137757862),(964,1288059732078313497),(965,1094478076094898330),(968,1288077325875011598),(969,1121502422705299616),(971,1094496768799236243),(972,1490998),(973,1585333595798167632),(978,102816284008602),(980,102266796220470),(985,103366643802266),(988,8966135548799832473746),(989,133605831139506),(992,15369437304),(993,3209985700644520189966),(994,134156727894231),(997,1523770),(998,130857185968303),(1000,30),(1001,1135043461848514738),(1003,1094505566838505638),(1004,1035945574924869696),(1005,1094505566905884838),(1008,193520556769297),(1010,1071980969685639343),(1013,9335115476166841483452),(1015,132506990485680),(1016,914332989407846546),(1017,139104597450940),(1018,8892357580805304238225),(1019,999920077649698973),(1021,16912957470),(1023,9150422813659485626426),(1026,1818799),(1029,1135033558256771143),(1030,1585390220042960926),(1032,131951059804241),(1033,963872585039691799),(1034,1071982068660297870),(1035,130857185960078),(1036,2031736),(1040,227),(1042,123615100178952994481725446),(1044,125356876316826),(1045,1094478076094898346),(1046,1094477526137757831),(1047,125356675096726),(1050,11437499272096421175318),(1054,1094500068206264470),(1057,1099011913835569335),(1058,122408351372412926619615298),(1060,1860019085119840278),(1062,133055268962363),(1065,139104395952245),(1068,3579082725447916797969),(1072,122406174417886809864421391),(1073,963870386016665623),(1074,8966189603542111928454),(1076,1441218405574606903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466210,get4 s2466210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x185202ec0cf0ec5 0xda065c00b0e86 0xb1440583f501aa 0xc040768441092e) (w 0x37620a81450752 0x146c1fa80d51025 0xb6428d40df811e 0x3543ff83f50c82)) (q (w 0x1f440a280df01ba 0x9c06580f901ee 0xfd406a85b881bb 0x9c0a280dd0c1e) (w 0x3561fb8546804f 0x185205dc0bb01f5 0x51405d81b70032 0x143a00cc0270016))) (q (q (w 0x6407a82970182 0x180406687450c26 0x2c30b80c90016 0x1b8411981808033) (w 0x7dc3a183250dfe 0x6600c80f9004e 0x1f205dc3f709c9 0x6601381450032)) (q (w 0xc3418581790fe1 0x14c03a407d878e 0x14e16c85eb0caa 0xc94185838900f9) (w 0x90c31940758532 0x125c03a8053058e 0x145404782f50882 0x1d0c3a280b70c12)))) (q (q (q (w 0x32c07980f901ee 0x9c0668019082a 0x9e047871e8033 0x663a280a10031) (w 0xf02029c681061d 0x3c0094075844a 0xf7c088826b0012 0x21a004c1b90d8e)) (q (w 0x32430b400f81fa 0x21e0fb80a48027 0xc941a386e1081d 0x35c00580410026) (w 0x10606b80870032 0x1b1c3c981f7001d 0x6406b80410372 0x27c0bb8250801f))) (q (q (w 0x3c00c82110083 0x1e603c85e0810f 0x21c10580d3008d 0x852023c00f028a) (w 0x3c00c80470082 0xc941a440418e86 0x1bfc1af83d70516 0x2c10985bf0222)) (q (w 0x514020800f0032 0x21e1928686808f 0x1014255826f0725 0x1ac15985410786) (w 0x11c41085bf010e 0x10400784150016 0xb542dd400f8032 0x20142b040198b72))))) (q (q (q (q (w 0x3b44064041801e 0x133426584470952 0x28c3988104808f 0x1304128882d0f06) (w 0xa402080c502ee 0xa7c18540298c76 0xa63a180288083 0x28605280878972)) (q (w 0x1f614f832500f9 0x20841ae82b30785 0x208403e40a3881a 0x3c00585bf01e6) (w 0xa405080870ac2 0xc943af807c816f 0x1584007807d853e 0x5b4088828c818b))) (q (q (w 0x16fc06283310692 0x84c051835f07ae 0x28405b84150016 0x28e01480870ac2) (w 0x28c0fd807d0b7d 0x2c00780a1082a 0x3e04380290ac2 0x62014c3f70b8d)) (q (w 0x4c01a82d5109a 0x1d0c402800e8027 0xeac09b8726801f 0x4d40ba81de806b) (w 0xe54111810880fb 0x1f603e813503be 0xde40583f5006d 0x21e11282210591)))) (q (q (q (w 0xb22033c06710c5 0x543dc40a184a6 0x166a00ac227044a 0x6ac217403b8076) (w 0x2de14388588147 0x14aa062c3990fdd 0x1acc33a40cb9092 0x5640f085f6819b)) (q (w 0x20aa069c209040a 0x55a024c78b0092 0x89c03a40d78056 0xeb4033854480eb) (w 0x37634482c680cf 0x181c2ab87c30b51 0x38602a80ec81bf 0x3be16e82e1090d))) (q (q (w 0x3ce155806f08f9 0x22c056806f01d1 0x11c436d86e880df 0x6cc22086470ca6) (w 0xf4c22f81728117 0x5d403f81de81eb 0x116a07bc1750336 0xe401d40f98792)) (q (w 0x3ee1d186708077 0x17442dd84d10a5d 0xe6433887ea8207 0xb6404782c28213) (w 0x8143288708821f 0x382088c479088e 0x208ac4fd011e 0xb40a841178672)))))) (q (q (q (q (q (w 0xeac069402d82a6 0xb5c1a140d3826a 0x4861fb85988233 0xb04114829b0041) (w 0x12942458495002e 0x1b3a00bc2430686 0x4ac00d813f0312 0x2bc104806f015a)) (q (w 0x1f32010c20501da 0xfc37441238826 0x49e1e484c6824b 0x4a61dd83bd09c1) (w 0x1e42095c2f50ac1 0x1f9206ec09901ba 0xb5c26c41318756 0xbd435982b08267))) (q (q (w 0x4e64088614826f 0x9ea09dc0bd0e55 0xaca09ec6c70376 0x158209fc1f70d3a) (w 0x38a005c5bf0016 0x1c9405a40e3827e 0xd7436c862d06b2 0x4fe35a80b586be)) (q (w 0x48c035820b03b1 0x4fc07180b50016 0x38e209849e816b 0xa5c35a81a1024d) (w 0xc5435a81b701c6 0x38e34e840d0822 0x101c41082f90781 0x1f3410586b48247)))) (q (q (q (w 0x48c05241278826 0x2d407181270d0e 0x1f340b2801081c7 0x2064071835d0826) (w 0x6e409e86b481c7 0x48c071809e8247 0x2c19d85bf016a 0x2d604882c48017)) (q (w 0x208435140e385ae 0x48e0bb86f500d6 0x41c08582250e15 0xfa040c82b0102) (w 0x124040403f892a 0x20602a84f88093 0x29e150829f014d 0x3642b385b50835))) (q (q (w 0x2b40e4803d0036 0x814076806f015e 0x127423c8447086a 0x36604787030586) (w 0x1f6a020c33b0081 0x21c33241078752 0x21e0438344824f 0x205203ec3ab00f9)) (q (w 0xf43c8413d8746 0x1c407a413f8836 0x2b40c68185055a 0xb6404881ab0daa) (w 0x131424e8467086a 0x1a341614071892a 0x50e16a84c681eb 0x3a06cc2d901b1))))) (q (q (q (q (w 0xce4007400b8016 0x192004c0090016 0x13b2003c007001a 0x24c1ca400b81c2) (w 0xef4161400d871a 0x24e3d485b0801f 0x51634883590f89 0x1a743e081bd03f9)) (q (w 0xcbc348814504f6 0xf5403a83df064a 0x2e40524075814a 0x16f203ac075046a) (w 0x27a0a2c62b07ea 0x1a1c05c407580ea 0x1d60528075013e 0xa1c02a80530885))) (q (q (w 0x67c2d9405381c2 0xf420d409f80a2 0x1bc0c788350046 0x10d4233867501d2) (w 0x1de41f284cd088e 0xa0413085df0796 0xb8c2b585cb0686 0x20d404f40a5811a)) (q (w 0x111c2338675031e 0x2942ec409f811a 0x12b426683e706e6 0x166c2ee82e3013e) (w 0x176204fc5070076 0xf2c1b985df04c2 0xb8c26686d107ce 0x93c07940a58502)))) (q (q (q (w 0x63c01180590173 0x19d407480af015a 0x294223843508ce 0x174c1a1833f04ce) (w 0x234171856b0b96 0xf34430845c8047 0x19d4037818d0da2 0x111c21a84670ca6)) (q (w 0x158401184ad094e 0x15ac2e5808d013e 0x166c2ee850705c6 0xea43eb40238076) (w 0x27e19d80be80b3 0xb02052c17b0f49 0x190c3b540bf85aa 0x51e11f80e281e7))) (q (q (w 0x49a08fc11f06dd 0xeac40b40a18142 0x52616a8778824f 0x2343c481ab0d1d) (w 0x90c16a82c48297 0xc4015866a829b 0xc60d5818e8057 0x1b7205ac2d90169)) (q (w 0x31408441538812 0x4260dd819a818b 0x15b2031c03d00c5 0xacc37341558012) (w 0x56e1d4886482af 0x7ba09fc13f01d1 0x57611f805980b2 0x4c20afc7bb03dd))))))) (q (q (q (q (q (q (w 0x1c520b1c2270446 0xaca0b4c243050e 0xf1c0f7416b86be 0x9601285ee82db) (w 0x5ce09a86291051 0x394412814106d5 0x104c40b40e580be 0x43c07c86e88283)) (q (w 0x5dc088849d099a 0xa7c0f740f983de 0x4461e181ee821f 0x7ba0bac3c103dd) (w 0xd340f74177878a 0x5f61ea81ee82f7 0x7ba0bfc3d703dd 0x5e40f741818542))) (q (q (w 0x60e1ee81ee82f3 0x7ba0c2c3b7069d 0x1d840f741878e16 0x62e3b981ee8313) (w 0x7ba0cac2eb03dd 0xedc3be41978f2e 0x6763e981ee8333 0x7ba019c03303dd)) (q (w 0x210c0f7419f905a 0x69e3a681ee8347 0x7ba055c0ab03dd 0x1c340f741af907a) (w 0x2161db80848363 0x4a0dac37903dd 0x1040f74013876e 0x5600a81ee8083)))) (q (q (q (w 0x7ba0dbc6f503dd 0x1e2c0f74107820e 0x48e09181ee8373 0x7ba024c04903dd) (w 0x2940f740a7814e 0x6f639881ee814b 0x7ba0e2c6f903dd 0x56c0f7409f813e)) (q (w 0x3161d180c482b7 0x862cd803b0041 0x71e2cd803b0c89 0x4320e6c2630081) (w 0x1d9437b410d83ea 0x136410804c839f 0x16c20afc1bf02bd 0x16ac25283350ef2))) (q (q (w 0xac2c782f50c8e 0x1fdc29182cf0112 0x168c08785450676 0x167c2d381cd05ca) (w 0xc2b8402b8066 0xb3411f866b0b1e 0x10412f85450056 0x132404f830d017a)) (q (w 0x24a015c33b021e 0x167c13185ab066a 0xac01980410b4e 0x95415b87668057) (w 0x20c16681c502ee 0x12c015856500fe 0x169c2cf8041061a 0x24a015c10f0676))))) (q (q (q (q (w 0x3a404486ab0656 0x43c19d80bd0a8a 0x168c19f84ad088e 0xb3c2cf85a7056a) (w 0x16c2020c02b062a 0x138c1978771038e 0xc5438f84d70a46 0x97c17382e90a8a)) (q (w 0x6bc0c187070112 0xcec2cc80410156 0x111c23c8275021e 0xad42d1833f095a) (w 0xc54167859f0b4e 0x1062d583a30056 0xf427187710041 0x140c07484d701da))) (q (q (w 0x6bc17382e90112 0x97c18182710156 0x9d42ce85630b4a 0x12b421a844708f2) (w 0x169c15a85a3067e 0xac18a82cf0b3e 0x862d583a30a8a 0x138c00186b70b1d)) (q (w 0x2dc075809f0992 0x65c3ab80bd0216 0x1042a280210306 0x43c19d85ab0746) (w 0xcfc256844702be 0x167c2d382b50b46 0xe0158315059e 0xfd42d882610b55)))) (q (q (q (w 0x1fc2b286eb0b32 0x28404381c50066 0xcec001815f02f6 0x108c0774021821e) (w 0xcfc141805f00b6 0x1a04252827904fe 0x24a020c4430c8e 0x166438f8523065e)) (q (w 0x10417a858f014a 0xc542ce85630b4a 0x654044823f0056 0x274281806d04be) (w 0x9940af810b0a8a 0x7142cf80210306 0x10600180330676 0x4dc2c780a50125))) (q (q (w 0x151402085a3064a 0x840c1825f04ca 0x8fc019802b0b3e 0xc0e28089032a) (w 0xe8c2d540038676 0x6240e7823c8043 0xae0bd839b0732 0x69c0be825906f9)) (q (w 0xac04940338732 0x169c2cf82430b52 0xe00180210aee 0x104c11683810049) (w 0x9609984ec8043 0x3436e82fb0e85 0xd7c1ac81930746 0x3418287428083)))))) (q (q (q (q (q (w 0x188402081ad0746 0x12e11e804186b2 0x20ba036c0410565 0x1040a740838082) (w 0x2760208248810f 0x1aa021c0410085 0x10409e406b8082 0x28602087f4813f)) (q (w 0x3f2052c041102d 0x10409340ab8082 0x3ae020815281d3 0x312077c0410281) (w 0x1040ab40c58082 0x42e020810c81fb 0xca015c0410055 0x24401840338082))) (q (q (w 0x1061e481768063 0x99c05680b9015d 0x374028809e815b 0x85c10c833b0bc2) (w 0x334284409f843a 0x164400080610562 0xce410d8219013e 0x5640f080c4813f)) (q (w 0x2e60d4820910d2 0x27e2a5809f0e85 0x5640b282090b95 0xf9c1408373076a) (w 0x11e425284c50686 0xb54160849d092a 0x17f2062c21d0432 0x19ac13085b507ea)))) (q (q (q (w 0x44c028828106e6 0x9fc13c836906ca 0x86424c86810962 0x2fa066c21f0436) (w 0x17c205fc21d0432 0x1d0c2f8409f813e 0x17c2086c33901bb 0x1ac059410f8efe)) (q (w 0x4da093c4130167 0x164408b8509011e 0x19e208bc21b0432 0x5e4237413382f6) (w 0x14240dd810908a6 0xb0403c82d70112 0x49c2f68265019a 0x45c10e82190266))) (q (q (w 0x179404f859d01ba 0x17842a585f1021a 0xe9c0624109821e 0x3f406685ec818b) (w 0x2fc2f880c50342 0x4342f2810f0bc2 0x1642062c09f0b3a 0x126434080c50562)) (q (w 0x178410d8219017e 0x4342f2854b021e 0x2fc08485f8817f 0xcec0668078817f) (w 0x167203cc5f10bda 0x1e4044809f010e 0xcec08b85e080f3 0x37403c80c58a96))))) (q (q (q (q (w 0x17c435b84e880f3 0x9e413f828700a2 0x81a066c21b0432 0x56423c85710276) (w 0x19ac0a8848f00a2 0x86408e8135019a 0x242e5854b0436 0x16d403c83a90bca)) (q (w 0x27c2ce80bf07ee 0x3142b985f0813f 0x17c425b8079013e 0x1f4068810480f3) (w 0x1f608d803502c6 0x15ca04fc05101dd 0x3fa04ec399013a 0x234263833f0776))) (q (q (w 0x1aa205fc2e30356 0x5ec0ce40c58826 0x41c1f18110819b 0x63c0b7811302f6) (w 0x3462138653031a 0x2c206ec3390b7d 0x2c620983990056 0x6040ba816b02d9)) (q (w 0x8401a836f020a 0x104c1b0817b023e 0x1b1416a871a8043 0x1e6c40c40ef8c66) (w 0x3ba07ec48b094a 0x5c39640ef861e 0x136c16a82430186 0x20427984e509be)))) (q (q (q (w 0x3fe03c80ef00aa 0x4e419d857701fa 0x5c0b441058672 0x157429f84dd05aa) (w 0xcec2bb81050aae 0x8403c83390272 0x5e06e83390002 0x4c205871d09e9)) (q (w 0xce406e833b01aa 0xe640c54013802e 0x3bc246825f0052 0xa1c05b80fd00f6) (w 0x14ec27c80810186 0xcec2bb85c70aba 0x16200bc01301ba 0xe11f8003023a))) (q (q (w 0x9f4001809d0109 0x12b4223879101de 0xb541a184a50916 0x25401580fe8007) (w 0xc02a84eb0176 0xb541a184a50916 0xce400084130fa2 0x15dc00b80dd0026)) (q (w 0x10c04a40038676 0x4c06e8003050e 0x45428e400380ea 0x38403988128027) (w 0x2a427f401780aa 0x6cc08140218aa2 0x10437440298ba2 0x52c0d5816f02e2)))))))) (q (q (q (q (q (q (q (w 0xa6401480090b46 0x191c2ca804708e2 0x2c30c80550186 0xa5c08c85bb0a5e) (w 0xc010808f00ea 0x2e19d85770672 0x184c38c80c90055 0x16ec29780c301ce)) (q (w 0x4e42bb808f0bce 0x104c010800b050e 0xc03a82970aee 0x1f42005c33b0672) (w 0x12b42238013002e 0x4e19d80030aee 0x4c00587e10a1d 0xce419d8075052e))) (q (q (w 0x214c097400b8006 0xa142bb84f9029a 0x11fc25a80750522 0xcfc18a809b0632) (w 0xa0c3298497094a 0x11043238139050a 0x30c04780270522 0x139426e84ef09b6)) (q (w 0x2c276802509b2 0xcec2bb83390006 0x27c2b0400380f2 0x144074400b80c2) (w 0x11439040138f22 0x86255838a802f 0x106a012c0791089 0x1e409f402780f2)))) (q (q (q (w 0x10603c80e48053 0x6da023c0790159 0xb5c0604055819e 0xce01980b080b3) (w 0x66a039c1ab008d 0x126334819f0092 0xa2029c09900a5 0x2bc03782c5003e)) (q (w 0x1194219842b0936 0x9a00fc08d0eb6 0xf4057806f0036 0x90c16b83228037) (w 0x145402280b4804f 0xf6067810a8053 0x462037c1670ac1 0x15da03cc2810952))) (q (q (w 0x16fc19d851105ae 0x111c095408d8672 0xcfc0f084ad0f66 0x25618a82fd0cee) (w 0x5ca04cc0430c71 0x4b43848561017a 0x26604c858c8137 0x9dc32e409d87e6)) (q (w 0x3d407682c50772 0x163404a808b0d1a 0x1292045c1b307e6 0xfe37e8143007e) (w 0x3cc0f087770ab1 0xfc18a80f50772 0x1634046833b0116 0x49201fc1b307e6))))) (q (q (q (q (w 0x1582045c653092e 0x179c2a880d3025a 0x22c2208475007e 0x10c401fc08d0366) (w 0x1a2a045c155013a 0x171c319809b0486 0x70404140958aba 0xd5404580890012)) (q (w 0x125c007818c8107 0x12e4220803b084e 0x15742e385af0136 0x3e1fb80670aee) (w 0x7c0a580410e1d 0x16f409480bf0356 0x32409080d50ace 0x8c2a4404187ee))) (q (q (w 0x10425c803f0ba2 0x19c1f9858d001e 0xcec04680830aee 0x8e023833e801f) (w 0x2e42c4807908ed 0x7a01fc4130732 0x2ac0ad401f82de 0x1d42002c0050676)) (q (w 0x4640f084ad08f2 0x11e0d980f88083 0x104c03cc02b0c71 0xca044c5fb0107) (w 0x2042b0863902ce 0x224319802700b2 0xcec306855d0bf6 0x171c14e800f004f)))) (q (q (q (w 0x78400580f08067 0x33c09a81b90ac2 0xa1403d802500aa 0x11c42528119067e) (w 0x161c313809b0c8e 0x157404780090bba 0x9c2c6833b0c1a 0x2e007808d0066)) (q (w 0x3b40e480db00c5 0x133415384470e12 0xf241f280f3098e 0x6cc06c82990362) (w 0x5543e88025811e 0x1b72013c08d0676 0x197400183c9065e 0x6242c482810142))) (q (q (w 0xe209839901f6 0x102c162832f0d19 0x23c0d98045002e 0x6cc0018027002f) (w 0x234007800b06aa 0x2340d980030ab2 0x242b6800f0016 0x19dc1fe8142804f)) (q (w 0x1a4019c1b300ae 0x2404680270b1a 0x102013c3550016 0xe642c481a50502) (w 0xcc023858d0ab2 0x15b433484130366 0x24007808d004e 0x12a005c3550016)))))) (q (q (q (q (q (w 0x1c8c0bf8579048e 0x5ec00281b1036a 0x14ba002c5e70826 0x1cb434680c3065e) (w 0x154419d8601058a 0x90c0028612804f 0x1c6406c8299004e 0x154404780470b76)) (q (w 0xcec300800f011a 0x2c2e886190366 0x72c34240058012 0x110411f874101c6) (w 0x104c0bd80d10146 0x1312005c1ab0122 0x132013c4cd0196 0x5ec217404182ca))) (q (q (w 0xcfc00e8072808f 0x119c25280af031e 0x127424a80c7086a 0x76071872f0eb2) (w 0x38a023c413008d 0x67411f816f0d0a 0x6ac048817b008e 0x9400180168097)) (q (w 0x3c04680390126 0x15142d7833b0aee 0xac2d54003800a 0x16aa026c0150826) (w 0x1d642718281065a 0x16a202ac24302d2 0xc2cd8055009a 0x19c0498545001e)))) (q (q (q (w 0x234002833b0aee 0x171c1fa80988007 0xcec0128016809b 0x234019858d007e) (w 0xcc2c6803f0ab2 0x3c0468039009a 0xc002833b0aee 0xfd4041858c802f)) (q (w 0xa041968638804b 0x90c0b4875909f2 0xfd42c680250c66 0x962ee85c70aba) (w 0x2c0238071028d 0x1f6400e400b8356 0x6ac2b585d30b66 0x1c40a685c0809b))) (q (q (w 0x1fcc02080ea80ab 0x1142bf801c8083 0x5841e480410356 0x13402a80270daa) (w 0x6ac19d84130016 0x6a00ec7d107f2 0xc8c0a4849d086a 0x110425380e30e5e)) (q (w 0x6ac02380d1047e 0x1294011401b87ea 0x125402d805f086a 0x1cbc1918759093a) (w 0x159c00d803701c6 0x16343fd814507ea 0x5c01281ab003a 0xcec0338577011a))))) (q (q (q (q (w 0xc002800f002a 0x5600287988007 0xfe400585fb00f1 0x161c00f400b8826) (w 0x163402580cd0e76 0xa200bc1c30016 0xcc2c68071007e 0x23401c8017012a)) (q (w 0xcec0338577001e 0x5400181c3000a 0x3c046800a802f 0x1419d80670aee) (w 0x44c0ae400b802a 0x109c24b819101c6 0x33404d816f0882 0x3c046800b0096))) (q (q (w 0x1419d80670aee 0x38a005c0150006 0xfe425c80710fb2 0x109c018401b8386) (w 0x4c0a884410226 0x76209813502ca 0x129402e81490a69 0x16406f864702de)) (q (w 0x7e2bb8061025a 0x3a400e8051012d 0x6ac2b6801f0ac2 0xcec2bb801b0b1a) (w 0x23400b800b012a 0xcec0338577001e 0x5400181c3000a 0x4c09540038fa2)))) (q (q (q (w 0x2d41b186128017 0x125c06883e70062 0x4e0d58653084e 0x4c220800b0aa1) (w 0x19c00185a30c32 0x142bb800f011a 0x1452001c3390676 0x1dc002c0030086)) (q (w 0x1bc1d9400f8006 0xa04223851505ea 0x5a438a849d09b2 0x1452009c243029a) (w 0x4e00985130056 0x1434285808d0826 0xce428785190676 0x8407b40158006))) (q (q (w 0x14040c381a300fe 0x67c024819b014e 0x5e0de86690006 0x144c19f86950299) (w 0x5c0d080cd00ae 0x542c681010cd2 0xcec2868519011a 0xc19c850f09fe)) (q (w 0x142c0094015801e 0x15c382800a8027 0x140c01d80130b1a 0x234209800f002a) (w 0x13fc19d850d0a32 0xc28383390a1e 0x4e0018076801f 0x4c0d080170201))))))) (q (q (q (q (w 0x56001833b00ce 0x13f408080cf0245 0x163400980150e76 0x143c0078067000a) (w 0x141c19d808d0672 0xf427e400f8006 0x2c32384a50292 0x2428185190202)) (q (w 0x143c03384ff0a36 0x2419d850d0672 0xe0018005001e 0x1b4035804f0019) (w 0xc03a84131042 0x2084055802e8007 0x419d8413014a 0x19433540058006))) (q (q (w 0x4d403e808701ae 0x2601a84130f96 0x17042cc805309c9 0x3a400381988017) (w 0x1e09a81310612 0xd5400481850016 0xfdc0018001030a 0x24003400b800a)) (q (w 0xc00085bb000f 0x14005818507ee 0xecc12f875c8013 0x6412180850cfa) (w 0xd5420985c10b8e 0xb2005c1850676 0x104c09a80c500fa 0x2c2dd400d82ce)))) (q (q (w 0x6140b3800d07ee 0x240018001000a 0x1e92004c0750022 0x24098830900da) (w 0x140c280030002 0x1a005c0d50013 0x4005800d0386 0x156400281850006)) (q (w 0x5b2000c3390012 0x208403680b3060a 0x443a180010826 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h39 h55 h56 h59 h61 h79 h84 h86 h90 h95 h109 h117 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2466210 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1606,Z3196,Z4115⟩,⟨(R u65 Z446 65),Z2011,Z3635,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2309 109),Z3921,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1286 u90 90),(R Z2699 u84 84),(R Z4010 u56 56),(R Z1286 u90 90)⟩⟩,⟨⟨(R u1 Z99 1),(R u98 (R u65 Z1689 65) 98),Z3325,(R Z4146 u56 56)⟩,⟨Z548,(R u109 Z2109 109),Z3747,Z548⟩,⟨Z963,(R Z2354 u45 45),Z3942,Z963⟩,⟨Z1394,(R Z2805 u86 86),Z4039,Z1394⟩⟩,⟨⟨(R u1 Z211 1),(R u39 Z1751 39),Z3463,Z4167⟩,⟨Z620,(R (R Z2191 u47 47) u59 59),Z3849,Z620⟩,⟨(R u18 Z1089 18),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3962 u79 79),(R u18 Z1089 18)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z2959 u123 123) u125 125),Z4059,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1877 u45 45) u53 53),Z3572,(R u39 Z320 39)⟩,⟨Z713,Z2241,Z3899,Z713⟩,⟨Z1196,Z2594,Z3982,Z1196⟩,⟨Z1500,(R (R Z3092 u59 59) u64 64),Z4081,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3223,(R Z4120 u56 56)⟩,⟨Z512,Z2026,Z3670,Z512⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2317 109),Z3926,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1305 18),(R u117 Z2738 117),Z4014,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z117 65),(R u34 Z1723 34),Z3335,Z4150⟩,⟨(R Z564 u79 79),(R u34 Z2134 34),Z3762,(R Z564 u79 79)⟩,⟨(R u18 Z981 18),(R u109 Z2362 109),Z3947,(R u18 Z981 18)⟩,⟨Z1401,(R u127 (R u117 Z2843 117) 127),Z4044,Z1401⟩⟩,⟨⟨(R u65 Z237 65),(R Z1794 u103 103),Z3488,(R u65 Z237 65)⟩,⟨(R Z643 u45 45),(R Z2217 u123 123),Z3861,(R Z643 u45 45)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2485 u128 128),(R Z3966 u79 79),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u61 Z1457 61),Z2965,Z4064,(R u61 Z1457 61)⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1917 34),Z3582,(R Z377 u16 16)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2253,Z3904,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1228,(R (R Z2620 u55 55) u59 59),Z3986,Z1228⟩,⟨Z1512,Z3111,Z4088,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1655 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z4134⟩,⟨Z522,Z2054,Z3697,Z522⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R (R u109 Z2327 109) u125 125),Z3933,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R u117 Z2750 117) u125 125),Z4020,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1732 98),Z3395,Z4155⟩,⟨Z597,(R u98 Z2148 98),Z3789,Z597⟩,⟨Z1023,Z2371,Z3953,Z1023⟩,⟨Z1412,(R Z2907 u128 128),Z4049,Z1412⟩⟩,⟨⟨Z300,(R u34 Z1814 34),Z3496,Z300⟩,⟨(R u109 Z663 109),Z2224,Z3868,(R u109 Z663 109)⟩,⟨(R Z1177 u95 95),Z2541,(R Z3972 u79 79),(R Z1177 u95 95)⟩,⟨Z1478,Z2989,Z4070,Z1478⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1936 98),Z3614,(R u1 Z414 1)⟩,⟨Z815,Z2265,Z3911,Z815⟩,⟨Z1248,(R Z2646 u123 123),Z3991,Z1248⟩,⟨Z1516,(R (R Z3122 u123 123) u128 128),(R Z4095 u56 56),Z1516⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R u1 Z1663 1) 34),Z3318,Z4139⟩,⟨Z531,Z2064,Z3721,Z531⟩,⟨Z935,Z2342,Z3938,Z935⟩,⟨(R (R Z1389 u95 95) u123 123),(R u117 Z2781 117),Z4034,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R u98 Z1740 98),Z3449,(R Z4163 u56 56)⟩,⟨Z612,(R u98 Z2158 98),Z3823,Z612⟩,⟨(R u117 Z1069 117),(R u127 (R u109 Z2411 109) 127),Z3958,(R u117 Z1069 117)⟩,⟨Z1427,(R u61 Z2918 61),Z4054,Z1427⟩⟩,⟨⟨Z314,(R u98 Z1836 98),Z3543,Z314⟩,⟨Z677,Z2233,Z3895,Z677⟩,⟨Z1182,(R u98 (R u82 Z2577 82) 98),(R (R Z3977 u56 56) u79 79),Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),Z3003,(R Z4075 u56 56),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3619,(R u1 Z424 1)⟩,⟨Z823,(R u109 Z2303 109),Z3916,Z823⟩,⟨Z1277,Z2679,Z4000,Z1277⟩,⟨Z1536,Z3177,Z4099,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1617,(R Z3203 u64 64),Z4116⟩,⟨(R u65 Z449 65),(R u39 Z2013 39),Z3637,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2311 109),Z3923,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1290 18),(R u117 Z2729 117),Z4011,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z100 1),(R u98 (R u65 Z1692 65) 98),Z3327,Z4147⟩,⟨Z554,Z2114,Z3756,Z554⟩,⟨(R Z966 u84 84),(R u109 Z2357 109),Z3944,(R Z966 u84 84)⟩,⟨Z1395,(R u127 (R u117 Z2834 117) 127),Z4041,Z1395⟩⟩,⟨⟨(R u65 Z226 65),(R u39 Z1763 39),Z3464,(R u65 Z226 65)⟩,⟨Z621,(R (R Z2193 u47 47) u59 59),Z3854,Z621⟩,⟨(R u18 Z1093 18),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3963 u79 79),(R u18 Z1093 18)⟩,⟨Z1447,(R (R Z2960 u123 123) u125 125),(R Z4061 u56 56),Z1447⟩⟩,⟨⟨Z329,(R u117 (R u109 Z1886 109) 117),Z3575,Z329⟩,⟨Z722,Z2242,Z3901,Z722⟩,⟨Z1199,Z2604,Z3983,Z1199⟩,⟨Z1501,(R (R Z3093 u59 59) u64 64),Z4082,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1643,(R (R Z3224 u125 125) u128 128),Z4121⟩,⟨Z513,Z2051,Z3680,Z513⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u109 Z2323 109) u125 125),Z3927,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1341,(R u117 Z2745 117),Z4015,Z1341⟩⟩,⟨⟨(R u65 Z125 65),(R u34 (R Z1729 u2 2) 34),Z3337,Z4151⟩,⟨Z565,(R u34 Z2135 34),Z3763,Z565⟩,⟨(R u18 Z982 18),(R u109 Z2363 109),Z3948,(R u18 Z982 18)⟩,⟨Z1404,(R u127 (R u117 Z2847 117) 127),(R Z4046 u56 56),Z1404⟩⟩,⟨⟨(R u65 Z238 65),(R Z1795 u103 103),Z3489,(R u65 Z238 65)⟩,⟨(R u109 Z651 109),(R Z2219 u123 123),Z3863,(R u109 Z651 109)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2488,(R Z3967 u79 79),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u61 Z1466 61),Z2966,Z4065,(R u61 Z1466 61)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1918 34),Z3591,(R Z378 u16 16)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2254,Z3905,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2623,Z3987,(R (R Z1229 u84 84) u86 86)⟩,⟨Z1513,(R (R Z3118 u123 123) u128 128),Z4090,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1656 u95 95) u128 128),(R u127 Z3260 127),Z4135⟩,⟨Z525,Z2055,Z3706,Z525⟩,⟨Z917,(R (R u109 Z2328 109) u125 125),Z3934,Z917⟩,⟨Z1369,(R (R u117 Z2751 117) u125 125),Z4021,Z1369⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1736 98),Z3437,Z4156⟩,⟨Z598,(R u98 Z2151 98),Z3794,Z598⟩,⟨Z1063,Z2374,Z3954,Z1063⟩,⟨Z1413,(R Z2909 u128 128),Z4050,Z1413⟩⟩,⟨⟨Z308,(R u98 Z1826 98),Z3536,Z308⟩,⟨(R u109 Z664 109),Z2228,Z3874,(R u109 Z664 109)⟩,⟨(R Z1179 u95 95),(R u34 (R u18 Z2557 18) 34),(R Z3973 u79 79),(R Z1179 u95 95)⟩,⟨Z1479,Z2990,Z4071,Z1479⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1937 98),Z3615,(R u1 Z417 1)⟩,⟨Z819,Z2269,Z3912,Z819⟩,⟨Z1260,Z2647,Z3992,Z1260⟩,⟨Z1525,(R u63 (R u61 Z3125 61) 63),(R Z4096 u56 56),Z1525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u34 (R u1 Z1666 1) 34),Z3321,Z4140⟩,⟨Z541,Z2068,Z3722,Z541⟩,⟨Z960,Z2343,Z3939,Z960⟩,⟨(R (R Z1390 u95 95) u123 123),(R u117 Z2782 117),Z4035,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1742 98),Z3452,(R Z4164 u56 56)⟩,⟨Z616,(R u98 Z2160 98),Z3830,Z616⟩,⟨(R Z1070 u86 86),(R u127 (R u109 Z2420 109) 127),Z3959,(R Z1070 u86 86)⟩,⟨Z1430,(R u61 Z2919 61),Z4056,Z1430⟩⟩,⟨⟨(R u39 Z315 39),(R u98 Z1837 98),Z3559,(R u39 Z315 39)⟩,⟨Z681,Z2235,Z3896,Z681⟩,⟨Z1184,(R u98 (R u82 Z2583 82) 98),(R Z3978 u79 79),Z1184⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3015 u90 90),Z4076,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3620,(R u1 Z426 1)⟩,⟨(R Z825 u79 79),(R u109 Z2304 109),Z3917,(R Z825 u79 79)⟩,⟨Z1280,Z2681,Z4002,Z1280⟩,⟨Z1542,(R u61 Z3183 61),Z4100,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3221,Z4117⟩,⟨(R u65 Z452 65),(R u39 Z2016 39),Z3639,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2313 109),Z3924,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1297 18),(R u117 Z2730 117),Z4012,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z101 1),(R u98 (R u65 Z1694 65) 98),Z3328,Z4148⟩,⟨Z558,Z2117,Z3758,Z558⟩,⟨(R Z967 u84 84),(R u109 Z2358 109),Z3945,(R Z967 u84 84)⟩,⟨Z1399,(R u127 Z2837 127),Z4042,Z1399⟩⟩,⟨⟨(R u65 Z231 65),Z1781,Z3465,(R u65 Z231 65)⟩,⟨Z630,(R (R Z2195 u47 47) u59 59),Z3858,Z630⟩,⟨Z1129,(R Z2482 u128 128),(R Z3964 u79 79),Z1129⟩,⟨(R u61 Z1454 61),(R (R Z2961 u123 123) u125 125),Z4062,(R u61 Z1454 61)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u117 (R u109 Z1898 109) 117),Z3578,(R (R Z348 u79 79) u103 103)⟩,⟨Z735,Z2250,Z3902,Z735⟩,⟨Z1217,(R (R Z2615 u55 55) u59 59),Z3984,Z1217⟩,⟨Z1503,(R (R Z3094 u59 59) u64 64),Z4085,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1646,(R (R Z3225 u125 125) u128 128),Z4122⟩,⟨Z518,Z2052,Z3684,Z518⟩,⟨(R u18 Z891 18),(R (R u109 Z2325 109) u125 125),Z3929,(R u18 Z891 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u117 Z2747 117) u125 125),Z4016,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1730 98),Z3339,Z4152⟩,⟨(R Z588 u16 16),(R u34 Z2137 34),Z3764,(R Z588 u16 16)⟩,⟨(R u18 Z984 18),(R u109 Z2364 109),Z3950,(R u18 Z984 18)⟩,⟨Z1406,Z2898,Z4047,Z1406⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1800 34),Z3493,(R u65 Z239 65)⟩,⟨Z652,(R Z2222 u123 123),Z3864,Z652⟩,⟨(R (R Z1155 u31 31) u55 55),(R u117 Z2525 117),(R Z3968 u79 79),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u61 Z1467 61),Z2968,Z4066,(R u61 Z1467 61)⟩⟩,⟨⟨Z406,(R u34 Z1923 34),Z3602,Z406⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2257,Z3909,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2641 u123 123),Z3988,(R (R Z1231 u84 84) u86 86)⟩,⟨Z1514,(R (R Z3119 u123 123) u128 128),Z4091,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1657 u95 95) u128 128),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4137 u56 56)⟩,⟨Z529,Z2056,Z3716,Z529⟩,⟨Z922,Z2329,(R Z3936 u56 56),Z922⟩,⟨Z1370,(R (R u117 Z2752 117) u125 125),Z4027,Z1370⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1737 98),Z3439,Z4157⟩,⟨Z603,(R u98 Z2154 98),Z3799,Z603⟩,⟨(R u117 Z1064 117),Z2375,Z3955,(R u117 Z1064 117)⟩,⟨Z1418,(R Z2910 u128 128),Z4051,Z1418⟩⟩,⟨⟨(R u39 Z309 39),(R u98 Z1827 98),Z3540,(R u39 Z309 39)⟩,⟨(R Z665 u79 79),Z2229,Z3875,(R Z665 u79 79)⟩,⟨(R Z1180 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3974 u79 79),(R Z1180 u95 95)⟩,⟨Z1481,Z2992,Z4072,Z1481⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1942 98),Z3616,(R u1 Z421 1)⟩,⟨Z820,Z2271,(R Z3914 u56 56),Z820⟩,⟨Z1273,(R Z2670 u56 56),Z3995,Z1273⟩,⟨Z1529,(R u63 (R u61 Z3128 61) 63),Z4097,Z1529⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u34 (R u1 Z1668 1) 34),Z3323,Z4142⟩,⟨Z542,(R Z2089 u45 45),Z3724,Z542⟩,⟨Z961,Z2344,(R Z3940 u79 79),Z961⟩,⟨(R (R Z1392 u95 95) u123 123),(R u117 Z2787 117),Z4036,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R Z1745 u66 66) 98),Z3460,Z4165⟩,⟨Z618,Z2170,Z3847,Z618⟩,⟨(R u18 Z1081 18),Z2435,Z3960,(R u18 Z1081 18)⟩,⟨Z1439,(R u61 Z2931 61),Z4057,Z1439⟩⟩,⟨⟨Z317,(R u98 Z1839 98),Z3560,Z317⟩,⟨(R Z695 u16 16),Z2236,(R Z3897 u79 79),(R Z695 u16 16)⟩,⟨Z1187,(R u98 (R u82 Z2586 82) 98),(R Z3979 u79 79),Z1187⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3017 u90 90),Z4077,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3632,(R u65 Z440 65)⟩,⟨(R Z827 u79 79),(R u109 Z2306 109),Z3918,(R Z827 u79 79)⟩,⟨(R Z1282 u90 90),Z2690,Z4004,(R Z1282 u90 90)⟩,⟨(R (R Z1547 u86 86) u90 90),(R u61 Z3184 61),Z4101,(R (R Z1547 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3222,Z4118⟩,⟨(R (R Z510 u66 66) u90 90),(R u39 Z2020 39),Z3641,(R (R Z510 u66 66) u90 90)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2315 109),Z3925,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1303 18),(R u117 Z2736 117),Z4013,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z102 1),(R u98 (R u65 Z1695 65) 98),Z3333,Z4149⟩,⟨(R Z560 u79 79),(R u34 Z2122 34),Z3760,(R Z560 u79 79)⟩,⟨(R u18 Z972 18),(R u109 Z2361 109),Z3946,(R u18 Z972 18)⟩,⟨Z1400,(R u127 Z2841 127),Z4043,Z1400⟩⟩,⟨⟨(R u65 Z232 65),Z1782,Z3467,(R u65 Z232 65)⟩,⟨Z632,(R (R Z2196 u47 47) u59 59),Z3860,Z632⟩,⟨(R Z1150 u31 31),(R Z2484 u128 128),(R Z3965 u79 79),(R Z1150 u31 31)⟩,⟨(R u61 Z1456 61),(R (R Z2964 u123 123) u125 125),Z4063,(R u61 Z1456 61)⟩⟩,⟨⟨Z363,(R u34 Z1916 34),Z3579,Z363⟩,⟨(R (R Z746 u16 16) u47 47),Z2252,Z3903,(R (R Z746 u16 16) u47 47)⟩,⟨Z1218,(R (R Z2619 u55 55) u59 59),Z3985,Z1218⟩,⟨Z1504,(R (R Z3096 u59 59) u64 64),Z4086,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1654 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),Z4123⟩,⟨Z519,Z2053,Z3688,Z519⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R u109 Z2326 109) u125 125),Z3931,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R u117 Z2748 117) u125 125),Z4017,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1731 98),Z3341,(R Z4154 u56 56)⟩,⟨(R Z590 u16 16),(R u98 Z2145 98),Z3787,(R Z590 u16 16)⟩,⟨(R u18 Z985 18),(R u109 Z2365 109),Z3952,(R u18 Z985 18)⟩,⟨Z1407,(R Z2906 u128 128),Z4048,Z1407⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1812 34),Z3495,(R (R Z296 u66 66) u86 86)⟩,⟨(R u109 Z654 109),Z2223,Z3866,(R u109 Z654 109)⟩,⟨Z1167,Z2538,(R Z3970 u79 79),Z1167⟩,⟨(R Z1468 u31 31),Z2978,Z4068,(R Z1468 u31 31)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1932 98),Z3613,(R u1 Z411 1)⟩,⟨Z814,Z2258,Z3910,Z814⟩,⟨Z1235,(R Z2642 u123 123),Z3990,Z1235⟩,⟨Z1515,(R (R Z3120 u123 123) u128 128),Z4092,Z1515⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1659,Z3317,Z4138⟩,⟨Z530,(R Z2060 u103 103),Z3719,Z530⟩,⟨Z934,Z2341,Z3937,Z934⟩,⟨Z1381,(R (R Z2776 u53 53) u56 56),(R Z4030 u56 56),Z1381⟩⟩,⟨⟨Z185,(R u98 Z1739 98),Z3445,(R Z4162 u56 56)⟩,⟨Z610,(R u98 Z2157 98),Z3816,Z610⟩,⟨(R u117 Z1065 117),Z2381,(R Z3957 u56 56),(R u117 Z1065 117)⟩,⟨Z1426,Z2912,Z4052,Z1426⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1828 98),Z3542,(R u39 Z310 39)⟩,⟨Z671,Z2230,Z3881,Z671⟩,⟨(R Z1181 u95 95),(R u34 (R u18 Z2561 18) 34),(R Z3975 u79 79),(R Z1181 u95 95)⟩,⟨Z1490,Z2997,Z4073,Z1490⟩⟩,⟨⟨(R u1 Z423 1),(R u39 Z1965 39),Z3618,(R u1 Z423 1)⟩,⟨Z822,Z2275,Z3915,Z822⟩,⟨Z1274,Z2678,Z3996,Z1274⟩,⟨Z1530,(R u63 (R u61 Z3137 61) 63),Z4098,Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u34 (R u1 Z1669 1) 34),Z3324,(R Z4145 u56 56)⟩,⟨Z546,(R u109 Z2102 109),Z3745,Z546⟩,⟨Z962,Z2345,Z3941,Z962⟩,⟨(R (R Z1393 u95 95) u123 123),Z2793,Z4037,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),Z1746,Z3462,Z4166⟩,⟨Z619,Z2179,Z3848,Z619⟩,⟨(R u18 Z1087 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3961 u79 79),(R u18 Z1087 18)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2948,Z4058,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u39 Z318 39),Z1852,Z3561,(R u39 Z318 39)⟩,⟨Z701,Z2240,Z3898,Z701⟩,⟨Z1190,(R u98 (R u82 Z2587 82) 98),(R Z3980 u79 79),Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),Z3071,Z4078,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3633,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2307 109),(R Z3919 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1285 u90 90),(R Z2697 u84 84),(R Z4009 u56 56),(R Z1285 u90 90)⟩,⟨(R (R Z1552 u86 86) u90 90),(R u61 Z3187 61),Z4102,(R (R Z1552 u86 86) u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
