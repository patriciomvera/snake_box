import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 1646665) (lf 1666395641519816754)) (node (node (lf 95118293082253) (lf 1597603) (lf 95118293082253) (lf 95118293082253)) (lf 1360112928808026126) (lf 16309182611) (lf 8658067569)) (node (node (lf 1677910023) (lf 123158187999296) (lf 1677910023) (lf 1677910023)) (lf 31339772796967) (lf 136903762043081) (lf 3440943)) (node (node (lf 10478164998020038606868) (lf 16643981418) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 95507501207548606221221916) (lf 106994141370980030466244642) (lf 3440993))) (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 1486229663507824650) (lf 112434528969722038816768052)) (node (node (lf 1140957193) (lf 16644333688) (lf 1140957193) (lf 1140957193)) (lf 91882494582086001678942224) (lf 14832836821) (lf 3293443)) (node (node (lf 118207768879239) (lf 835651) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558569) (lf 14161633435) (lf 3277113)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 1612345848116068390) (lf 3441003))) (node (node (node (lf 13745036271623) (lf 10201464856) (lf 13745036271623) (lf 13745036271623)) (lf 58827026554891) (lf 15906611405) (lf 66528305946681)) (node (node (lf 1812127763) (lf 16643981358) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 119311441748119) (lf 3178773)) (node (node (lf 84122774184073) (lf 14362165334) (lf 84122774184073) (lf 84122774184073)) (lf 33539064487979) (lf 15101305037) (lf 3506497)) (node (lf 106113677893777) (lf 12953551008) (lf 128108407095464) (lf 3424627))) (node (node (node (lf 2885902347) (lf 10469818396) (lf 2885902347) (lf 2885902347)) (lf 12684992683) (lf 1513271053890715720) (lf 68726792364093)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 66526426882121) (lf 3473695)) (node (node (lf 3959644171) (lf 1876074) (lf 3959644171) (lf 3959644171)) (lf 35738222026805) (lf 794719) (lf 3178833)) (node (lf 1368227) (lf 1679561) (lf 110016824868412175078228012) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 729161) (lf 134156727894226)) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 6241820755) (lf 8658034785)) (node (node (lf 47832447000599) (lf 12885770304) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828630) (lf 123709622493337) (lf 3211569)) (node (node (lf 88521223397517) (lf 16912449648) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187757) (lf 860261) (lf 3162467))) (node (node (node (lf 4765048839) (lf 10200924184) (lf 4765048839) (lf 4765048839)) (lf 11879653543) (lf 1663115) (lf 136905641320661)) (node (node (lf 97316511015053) (lf 12482723886) (lf 97316511015053) (lf 97316511015053)) (lf 97318323159184) (lf 14832803989) (lf 3449251)) (node (node (lf 819738705199775878) (lf 917571) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136297) (lf 14765605018) (lf 3391803)) (node (lf 6375563287) (lf 9298023808193998979228) (lf 62129454243913) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 10469269532) (lf 110511187370119) (lf 110511187370119)) (lf 90068884532266470469812234) (lf 1663175) (lf 13872528070710125068344)) (node (node (lf 5570256915) (lf 12214362166) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 972895731106496662) (lf 3375385)) (node (node (lf 119307817394325) (lf 138552827412566) (lf 119307817394325) (lf 119307817394325)) (lf 11584825526706189451290) (lf 14832803997) (lf 3195205)) (node (lf 123705863905425) (lf 581699) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 10403029131) (lf 136349911810076) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 63227757764691) (lf 14020102025498287898684)) (node (node (lf 46732801187861) (lf 123157785346106) (lf 46732801187861) (lf 46732801187861)) (lf 3825639445) (lf 66526426865689) (lf 3195173)) (node (node (lf 102814874558603) (lf 16242221170) (lf 102814874558603) (lf 102814874558603)) (lf 33539064504349) (lf 12987084341976450695256) (lf 3162451)) (node (lf 10773348927599370633250) (lf 1876181) (lf 130307430383788) (lf 3473789)))) (node (node (node (node (lf 1597579) (lf 123154966773776) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 14564270279) (lf 2007157)) (node (node (lf 3154239499) (lf 1335398) (lf 3154239499) (lf 3154239499)) (lf 35737416622097) (lf 7852499029) (lf 8657838145)) (node (node (lf 3691175943) (lf 138551351017536) (lf 3691175943) (lf 3691175943)) (lf 100617260679318) (lf 136904298930329) (lf 3309875)) (node (lf 103914386186381) (lf 139100906021045) (lf 1908965) (lf 3408231))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 7315497035) (lf 139104933028053)) (node (node (lf 720655664502898824) (lf 14362001454) (lf 720655664502898824) (lf 720655664502898824)) (lf 32439284441139) (lf 48934106587159) (lf 3383707)) (node (node (lf 963870385950048390) (lf 16643981379) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279119897) (lf 53332555767837) (lf 3522875)) (node (lf 1288081172219478030) (lf 70922862534705) (lf 66528037642313) (lf 3375473))) (node (node (node (lf 900812294115631238) (lf 102265050841116) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 13557612686) (lf 16712106200)) (node (node (lf 10403094675) (lf 12214640694) (lf 10403094675) (lf 10403094675)) (lf 133603213631667) (lf 118211594469526) (lf 3244315)) (node (node (lf 972865490711134344) (lf 15033253984) (lf 972865490711134344) (lf 972865490711134344)) (lf 1414162721943142426) (lf 139103322218709) (lf 3342661)) (node (lf 1008894837687255184) (lf 1630403) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 11476787339) (lf 12214255651) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 12470512450370236071954) (lf 139104597409980)) (node (node (lf 99516339658901) (lf 12483117114) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 66526426767385) (lf 3326245)) (node (node (lf 12550627467) (lf 16913309820) (lf 12550627467) (lf 12550627467)) (lf 68723570860061) (lf 123709823844512) (lf 3424599)) (node (lf 1876137) (lf 56630687883271) (lf 7584194609) (lf 3441023)))) (node (node (node (node (lf 1105927) (lf 9664544784) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 14564270217) (lf 68727329415253)) (node (node (lf 9731956871) (lf 1335408) (lf 9731956871) (lf 9731956871)) (lf 62126769446957) (lf 14564368595) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 15033983072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3473719)) (node (lf 121506572181645) (lf 106115557138589) (lf 57731273482279) (lf 3211625))) (node (node (node (lf 11208417415) (lf 10201374744) (lf 11208417415) (lf 11208417415)) (lf 58827026571307) (lf 7315628109) (lf 9298276040562678857908)) (node (node (lf 792721505079361672) (lf 835630) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284424723) (lf 12617996333166656897046) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 123159664394326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524279021593) (lf 68725718556701) (lf 3375425)) (node (lf 1288081172219478030) (lf 1441222253865271344) (lf 108807751488355205353373736) (lf 3482023))) (node (node (node (lf 5033271307) (lf 117658213859356) (lf 5033271307) (lf 5033271307)) (lf 4094042157) (lf 7584096329) (lf 2072701)) (node (node (lf 12013723795) (lf 12214730806) (lf 12013723795) (lf 12013723795)) (lf 8929061901273753084066) (lf 48934106603545) (lf 3490077)) (node (node (lf 1946378251) (lf 138553498501216) (lf 1946378251) (lf 1946378251)) (lf 103366643826842) (lf 139103053717661) (lf 3162443)) (node (lf 319523) (lf 696393) (lf 68727060930637) (lf 3473785))) (node (node (node (lf 7453250302387237781643) (lf 12885426211) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 25841409253391) (lf 16309199059) (lf 1139544861982818492)) (node (node (lf 954862087519248530) (lf 138550948364346) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443220149) (lf 119311441764505) (lf 3244331)) (node (node (lf 51131384569883) (lf 16643981414) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311917) (lf 1859683) (lf 3244381)) (node (lf 1026919682631073954) (lf 13490512007) (lf 64329148555347) (lf 3309953))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664053264) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 598087) (lf 1666395641519685682)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 8929188018558074372242) (lf 8658067553)) (node (node (lf 3691192343) (lf 12885729344) (lf 3691192343) (lf 3691192343)) (lf 31339772796951) (lf 119311441666201) (lf 3457327)) (node (node (lf 10478164998020038606860) (lf 16912449642) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 95509714830349899919687724) (lf 125359560868002) (lf 3490145))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 1679563) (lf 112434676543674628493180980)) (node (node (lf 3288473609) (lf 16912449571) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 16443449557) (lf 3326211)) (node (node (lf 118209782161559) (lf 1597542) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 14765670602) (lf 3309881)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 1612345298024710182) (lf 3457387))) (node (node (node (lf 40133852274697) (lf 133051108442136) (lf 40133852274697) (lf 40133852274697)) (lf 58827831861259) (lf 14832738445) (lf 66527500640313)) (node (node (lf 3422740499) (lf 16912449582) (lf 3422740499) (lf 3422740499)) (lf 92487031301390908245950482) (lf 119311441649815) (lf 3277077)) (node (node (lf 119307280507029) (lf 14362214486) (lf 119307280507029) (lf 119307280507029)) (lf 33539064487963) (lf 16980386013) (lf 3522881)) (node (lf 123705863938193) (lf 106115489988768) (lf 59930565173291) (lf 3473779))) (node (node (node (lf 5033385995) (lf 10469851164) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 1513262256455483408) (lf 14020102025498824900700)) (node (node (lf 15944596496403) (lf 12482797626) (lf 15944596496403) (lf 15944596496403)) (lf 4094074931) (lf 66526426882073) (lf 3490079)) (node (node (lf 10404224881745549475850) (lf 917605) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 35738222026797) (lf 778327) (lf 3211601)) (node (lf 1400995) (lf 1745097) (lf 110016824881924623227781164) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 88858040197222780681601030) (lf 860233) (lf 134156727894194)) (node (node (lf 1140973579) (lf 1876003) (lf 1140973579) (lf 1140973579)) (lf 35737416622121) (lf 7852433491) (lf 8658034753)) (node (node (lf 3691175955) (lf 12885819456) (lf 3691175955) (lf 3691175955)) (lf 1396146674501730326) (lf 136903762026649) (lf 3244337)) (node (node (lf 103914654638235) (lf 136355683172466) (lf 103914654638235) (lf 103914654638235)) (lf 106115557187741) (lf 893029) (lf 3309923))) (node (node (node (lf 9597689991) (lf 100065759117336) (lf 9597689991) (lf 9597689991)) (lf 11342766217) (lf 1679437) (lf 136905641320629)) (node (node (lf 97317584773263) (lf 12885426222) (lf 97317584773263) (lf 97317584773263)) (lf 105564995944592) (lf 16443416725) (lf 3482023)) (node (node (lf 963853893275631750) (lf 1597552) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279136281) (lf 14094516378) (lf 3440955)) (node (lf 6375563279) (lf 1581121) (lf 62129454243881) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 10940022812) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431499) (lf 13624729743) (lf 13872528070709319761976)) (node (node (lf 5570453523) (lf 13087719478) (lf 5570453523) (lf 5570453523)) (lf 102816485367955) (lf 118761685926038) (lf 3424537)) (node (node (lf 720660063086346376) (lf 15033213024) (lf 720660063086346376) (lf 720660063086346376)) (lf 1414163272303001642) (lf 16980353229) (lf 3227973)) (node (lf 123708011454617) (lf 614467) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 11476770955) (lf 138548935098396) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 63227623530515) (lf 139104664395965)) (node (node (lf 10182981059645284720658) (lf 12483076154) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852204085) (lf 66526963769417) (lf 3227941)) (node (node (lf 10537361547) (lf 16643981413) (lf 10537361547) (lf 10537361547)) (lf 68723570860085) (lf 123709890961569) (lf 3342675)) (node (lf 1384611) (lf 1026937276964864194) (lf 70926084186217) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 9664503824) (lf 1335443) (lf 1335443)) (lf 100066833784994) (lf 15638012103) (lf 68727597867123)) (node (node (lf 3154239495) (lf 868387) (lf 3154239495) (lf 3154239495)) (lf 62126769446959) (lf 6241820693) (lf 116061638501487749844697152)) (node (node (lf 5838659591) (lf 14362001475) (lf 5838659591) (lf 5838659591)) (lf 12282380454) (lf 136903761928345) (lf 3359031)) (node (lf 121508719730843) (lf 103916399599773) (lf 1941733) (lf 3424615))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 761933) (lf 139104933028021)) (node (node (lf 792713258540826760) (lf 15033172014) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225610018867) (lf 48934106488855) (lf 3391755)) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 68725987057741) (lf 3277117)) (node (lf 157236471218198) (lf 11806492703664571351088) (lf 66528037642281) (lf 3408241))) (node (node (node (lf 900812294652502150) (lf 105563585773596) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 7584096333) (lf 136905574121688)) (node (node (lf 12013707411) (lf 15369420854) (lf 12013707411) (lf 12013707411)) (lf 133602945163411) (lf 1777753) (lf 3326235)) (node (node (lf 972865490711117960) (lf 15033303136) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399648939) (lf 139103322218701) (lf 3162439)) (node (lf 1008911880453062808) (lf 1663171) (lf 62129722712141) (lf 3408249))) (node (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (lf 26941189349415) (lf 14430150867) (lf 139104597278908)) (node (node (lf 117108525703317) (lf 12483166266) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3162407)) (node (node (lf 837755303000948874) (lf 868454) (lf 837755303000948874) (lf 837755303000948874)) (lf 35738221977629) (lf 15101296800) (lf 3490135)) (node (lf 1482925) (lf 12027664485213765386246) (lf 7584161841) (lf 3473791)))) (node (node (node (node (lf 1006706695) (lf 9664593936) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 15638012041) (lf 68727329415221)) (node (node (lf 79174434898054) (lf 16241279011) (lf 79174434898054) (lf 79174434898054)) (lf 35737416572945) (lf 14832804051) (lf 3227907)) (node (node (lf 100615582834835) (lf 1876035) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558581) (lf 14832787659) (lf 3506487)) (node (lf 121508719730837) (lf 139101174472885) (lf 56631493189671) (lf 3342697))) (node (node (node (lf 13355901063) (lf 15369175064) (lf 13355901063) (lf 13355901063)) (lf 58827831877675) (lf 14832738507) (lf 2039929)) (node (node (lf 1204243) (lf 868398) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 12617996333166656798742) (lf 3457297)) (node (node (lf 10330573028832560988180) (lf 14362124374) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 94298575369917379513745432) (lf 12839366271999003951132) (lf 3408193)) (node (lf 88521223381137) (lf 106115557105825) (lf 136904835670185) (lf 3539313))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 6510157841) (lf 70926889558077)) (node (node (lf 14161207443) (lf 133053121708086) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 53332287348809) (lf 3359007)) (node (node (lf 3959660571) (lf 835685) (lf 3959660571) (lf 3959660571)) (lf 103366643761306) (lf 139103053652125) (lf 3195211)) (node (lf 352291) (lf 11953940565911115726914) (lf 68727060930605) (lf 3539321))) (node (node (node (lf 15944059559947) (lf 12886237248) (lf 15944059559947) (lf 15944059559947)) (lf 1360113478899417126) (lf 16309215443) (lf 1056863)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 123709622509769) (lf 3309867)) (node (node (lf 51131384569877) (lf 16912449638) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311901) (lf 63229100089443) (lf 3342685)) (node (lf 1368103) (lf 118210990497927) (lf 64329148555315) (lf 83572547584016))))) (node (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 5973286983) (lf 1666395090623021106)) (node (node (lf 918828891648401546) (lf 14362632278) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622125) (lf 1744981) (lf 8658067521)) (node (node (lf 5838675991) (lf 15369502784) (lf 5838675991) (lf 5838675991)) (lf 31339772698647) (lf 136903762043033) (lf 3506479)) (node (node (lf 10478164998020038557708) (lf 16241279088) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 95509714816837451367415836) (lf 1876069) (lf 3514795))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 13758980235) (lf 112434676557187076642734132)) (node (node (lf 10035244958226898321416) (lf 16912769148) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 106114751733905) (lf 14564368533) (lf 3350935)) (node (node (lf 118209782145171) (lf 868419) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023607) (lf 120960373571738) (lf 3326265)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 1908841) (lf 3539307))) (node (node (node (lf 84122371432583) (lf 136349643374616) (lf 84122371432583) (lf 84122371432583)) (lf 90067113590792198824411146) (lf 15906480269) (lf 13872528070710125199448)) (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3326229)) (node (node (lf 88520954929289) (lf 133055269191766) (lf 88520954929289) (lf 88520954929289)) (lf 33539064422427) (lf 15101304989) (lf 3547567)) (node (lf 123708011454621) (lf 12953452704) (lf 58830516477995) (lf 3506547))) (node (node (node (lf 5033517067) (lf 10469900316) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 1513271052548505616) (lf 14020102025498824900668)) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (lf 7852171315) (lf 66526963769429) (lf 3522847)) (node (node (lf 102814874558611) (lf 1876080) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 1843297) (lf 3244369)) (node (lf 1466531) (lf 1876169) (lf 139104127393965) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 13087408144) (lf 1204363) (lf 1204363)) (lf 88859811084653856798556166) (lf 598025) (lf 134156727763122)) (node (node (lf 1140973575) (lf 1335397) (lf 1140973575) (lf 1140973575)) (lf 26941189333009) (lf 6241853525) (lf 8657969249)) (node (node (lf 5838659603) (lf 133053792796736) (lf 5838659603) (lf 5838659603)) (lf 1396146124410372118) (lf 136904298930377) (lf 3162419)) (node (node (lf 121506840682651) (lf 138554706460786) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472891) (lf 958565) (lf 3342691))) (node (node (node (lf 10134560903) (lf 102264782405656) (lf 10134560903) (lf 10134560903)) (lf 15637749927) (lf 630859) (lf 139104664576213)) (node (node (lf 97317584773261) (lf 548910) (lf 97317584773261) (lf 97317584773261)) (lf 105564995911824) (lf 1761367) (lf 3514795)) (node (node (lf 963870386017198226) (lf 16241279043) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953542169) (lf 1810525) (lf 3473723)) (node (lf 6375530511) (lf 35738222010417) (lf 66527500755017) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 10469359644) (lf 110511187435657) (lf 110511187435657)) (lf 102266125508770) (lf 1663119) (lf 136905574121688)) (node (node (lf 82814444134824463330082835) (lf 117659958689846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 133603213615283) (lf 972895731106496662) (lf 3490073)) (node (node (lf 972865490711134356) (lf 15369764960) (lf 972865490711134356) (lf 972865490711134356)) (lf 1414163272303001626) (lf 14832738461) (lf 3260741)) (node (lf 123708011454609) (lf 680003) (lf 1630361895557480490) (lf 3342709))) (node (node (node (lf 13624254603) (lf 376867) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 63227757748243) (lf 139104127525053)) (node (node (lf 10182981059645553156114) (lf 15369453626) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094074901) (lf 53332287234073) (lf 3260709)) (node (node (lf 12550643867) (lf 16644874360) (lf 12550643867) (lf 12550643867)) (lf 33539064438813) (lf 15101296856) (lf 3539285)) (node (lf 1417385) (lf 1630279) (lf 7584194665) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 15369109520) (lf 1597587) (lf 1597587)) (lf 92370185240710) (lf 13490512009) (lf 66528306159701)) (node (node (lf 9961448974183116652550) (lf 1335402) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 62125695688721) (lf 7852433429) (lf 3162371)) (node (node (lf 5838921751) (lf 14362894422) (lf 5838921751) (lf 5838921751)) (lf 12282380438) (lf 8265118743802991411352) (lf 3408183)) (node (lf 121506840682645) (lf 139100906021037) (lf 2007269) (lf 3457383))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 893005) (lf 9150688575524852891828)) (node (node (lf 792721505079378060) (lf 827438) (lf 792721505079378060) (lf 792721505079378060)) (lf 63225878454323) (lf 47834326425623) (lf 3244303)) (node (node (lf 31337759301653) (lf 16912449603) (lf 31337759301653) (lf 31337759301653)) (lf 66524816023593) (lf 53332555702301) (lf 3326269)) (node (lf 157236471218190) (lf 1441222253865304120) (lf 108807456308923179341512744) (lf 3441009))) (node (node (node (lf 1138699) (lf 10469531676) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 6510190609) (lf 16712007896)) (node (node (lf 14161191059) (lf 12214648886) (lf 14161191059) (lf 14161191059)) (lf 133603213598867) (lf 53332287348821) (lf 3391773)) (node (node (lf 1269787) (lf 133055940280416) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 123709890863261) (lf 3211591)) (node (lf 1008911880453062800) (lf 1728707) (lf 62129722712109) (lf 3424633))) (node (node (node (lf 13624369291) (lf 12482723875) (lf 13624369291) (lf 13624369291)) (lf 26941189349391) (lf 133605092925651) (lf 139104060407996)) (node (node (lf 954848893111279762) (lf 133053390143546) (lf 954848893111279762) (lf 954848893111279762)) (lf 16443154611) (lf 123709622509781) (lf 3211559)) (node (node (lf 1286173) (lf 917606) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 15101264032) (lf 3539287)) (node (lf 1876141) (lf 12027736542807803314182) (lf 13577380161132188991536) (lf 3506559)))) (node (node (node (node (lf 2617319431) (lf 133050571571216) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 1044953874296258696) (lf 68727597867093)) (node (node (lf 1187857) (lf 16241680498) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 16443416787) (lf 3260675)) (node (node (lf 118207768879251) (lf 1597541) (lf 118207768879251) (lf 118207768879251)) (lf 31339772813337) (lf 14832787611) (lf 3522871)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 1612345848116297798) (lf 3359083))) (node (node (node (lf 13356032135) (lf 10201382936) (lf 13356032135) (lf 13356032135)) (lf 32438747488267) (lf 15906480331) (lf 66528306077785)) (node (node (lf 1543675923) (lf 917550) (lf 1543675923) (lf 1543675923)) (lf 63225610002451) (lf 12617996332616565440534) (lf 3424531)) (node (node (lf 10330573028832560988168) (lf 15369683030) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 94300641436780481642561560) (lf 12839492372788570325020) (lf 3440961)) (node (lf 106113677893785) (lf 106115489988768) (lf 136355080077512) (lf 3359091))) (node (node (node (lf 2885804043) (lf 10469810204) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 7583899665) (lf 68727329366077)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3408159)) (node (node (lf 32437539397643) (lf 1876070) (lf 32437539397643) (lf 32437539397643)) (lf 102816283967642) (lf 9298167940976408625308) (lf 3244363)) (node (lf 417827) (lf 1646787) (lf 68726792233005) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 1597475) (lf 24740957921293) (lf 24740957921293)) (lf 1360113478899417102) (lf 14430134419) (lf 25636634718)) (node (node (lf 1677910035) (lf 13087801408) (lf 1677910035) (lf 1677910035)) (lf 1098981675319574676) (lf 136904298930391) (lf 3359023)) (node (node (lf 10478020865789331144716) (lf 917610) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 30239724216359) (lf 14430036103) (lf 64329148424243) (lf 85771570872336))))) (node (node (node (node (node (lf 1204359) (lf 102264245534736) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 7047028807) (lf 134706483585203)) (node (node (lf 918828892453707914) (lf 15033172003) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189365777) (lf 5973385299) (lf 8658034801)) (node (node (lf 30238247673863) (lf 12885737536) (lf 30238247673863) (lf 30238247673863)) (lf 1396146674501828646) (lf 136904298930389) (lf 3522863)) (node (node (lf 88521223397525) (lf 16643981424) (lf 88521223397525) (lf 88521223397525)) (lf 106115557187765) (lf 827491) (lf 3539297))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 7046766601) (lf 13758980235) (lf 139104933028083)) (node (node (lf 79724190736521) (lf 12214255662) (lf 79724190736521) (lf 79724190736521)) (lf 105564995944616) (lf 16443482325) (lf 3416479)) (node (node (lf 118209782145159) (lf 1597546) (lf 118209782145159) (lf 118209782145159)) (lf 31339772715033) (lf 14765670554) (lf 3359035)) (node (lf 1812127759) (lf 9298010295745849426076) (lf 66528037642343) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 138548666662936) (lf 110510650499207) (lf 110510650499207)) (lf 90068884478223274941366282) (lf 1062970472097464460) (lf 13872528070710125199416)) (node (node (lf 3422773267) (lf 105565330604086) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 118761685926086) (lf 3277079)) (node (node (lf 119307817394327) (lf 136353804124246) (lf 119307817394327) (lf 119307817394327)) (lf 32439015923739) (lf 16980353237) (lf 3178821)) (node (lf 106113677861009) (lf 1597507) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 80396297311661228071944203) (lf 133051376877596) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12685025453) (lf 1728595) (lf 14020102025498824769596)) (node (node (lf 46731190542357) (lf 117660227125306) (lf 46731190542357) (lf 46731190542357)) (lf 4094107701) (lf 53332287332377) (lf 3178789)) (node (node (lf 10537361555) (lf 16241279077) (lf 10537361555) (lf 10537361555)) (lf 68723839311931) (lf 6510321753) (lf 3342673)) (node (lf 1859747) (lf 1745101) (lf 138554371768524) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 117657408552976) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 7047159881) (lf 133605831098546)) (node (node (lf 3154255887) (lf 835619) (lf 3154255887) (lf 3154255887)) (lf 62125695688745) (lf 7852466261) (lf 8657969217)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 123709622395033) (lf 3277107)) (node (node (lf 121506572230805) (lf 138555109113976) (lf 121506572230805) (lf 121506572230805)) (lf 103916399665309) (lf 1876195) (lf 3359079))) (node (node (node (lf 11208302727) (lf 105563317338136) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 6241755211) (lf 139104664576181)) (node (node (lf 6493974569610265067656) (lf 1597486) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 48934106587207) (lf 3547567)) (node (node (lf 963870386017198214) (lf 16241942642) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023605) (lf 68725987057749) (lf 3506491)) (node (lf 157231907782670) (lf 70922862567481) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 756688309946753158) (lf 100066027552796) (lf 756688309946753158) (lf 756688309946753158)) (lf 94569476931722) (lf 1630351) (lf 16712106216)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 102816619585683) (lf 118761685827734) (lf 3522841)) (node (node (lf 972861642219094152) (lf 15033221216) (lf 972861642219094152) (lf 972861642219094152)) (lf 1414163272302936090) (lf 16980353181) (lf 3293509)) (node (lf 864779649611399312) (lf 811075) (lf 1941613) (lf 3252619))) (node (node (node (lf 10403045515) (lf 1335342) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 12470386349580669698066) (lf 139104597410012)) (node (node (lf 86321931657363) (lf 12483084346) (lf 86321931657363) (lf 86321931657363)) (lf 7852236853) (lf 66526963769369) (lf 3309861)) (node (node (lf 12550627475) (lf 16912449637) (lf 12550627475) (lf 12550627475)) (lf 68723570860077) (lf 123709823844512) (lf 3359063)) (node (lf 1482921) (lf 56630687899719) (lf 62129722695729) (lf 3408255)))) (node (node (node (node (lf 873787397950750854) (lf 9664512016) (lf 873787397950750854) (lf 873787397950750854)) (lf 100066766635142) (lf 15638143177) (lf 66528306159669)) (node (node (lf 9731956875) (lf 917539) (lf 9731956875) (lf 9731956875)) (lf 35737416605713) (lf 102762974726248130400632852) (lf 3187075)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 12282282134) (lf 9150562459341049888920) (lf 3424567)) (node (lf 121508719763613) (lf 139100906021021) (lf 57731273482311) (lf 3539303))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 32438747504683) (lf 630797) (lf 9298262528114529304756)) (node (node (lf 792721505079378056) (lf 1876014) (lf 792721505079378056) (lf 792721505079378056)) (lf 63225475784723) (lf 12617996333166656897094) (lf 3326223)) (node (node (lf 31337759301641) (lf 16913031292) (lf 31337759301641) (lf 31337759301641)) (lf 66524816023577) (lf 68725987057693) (lf 3350935)) (node (lf 157236471185422) (lf 1441222253865304112) (lf 108807751456828358694338600) (lf 3457393))) (node (node (node (lf 1006739467) (lf 13087506460) (lf 1006739467) (lf 1006739467)) (lf 7315234859) (lf 7583932433) (lf 136905574121688)) (node (node (lf 10403111059) (lf 12214681654) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 66526426882133) (lf 3440925)) (node (node (lf 1946378259) (lf 136354475212896) (lf 1946378259) (lf 1946378259)) (lf 103366643826858) (lf 139103322218653) (lf 3342663)) (node (lf 1335331) (lf 1859779) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (lf 26941189316623) (lf 118211795902611) (lf 1139544861982818492)) (node (node (lf 954862087250813074) (lf 136351925076026) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058197) (lf 136903762043093) (lf 3162411)) (node (node (lf 51129237069845) (lf 16241279078) (lf 51129237069845) (lf 51129237069845)) (lf 35738221912093) (lf 123709823844512) (lf 3211609)) (node (lf 1876149) (lf 14430052551) (lf 1990771) (lf 3539327)))) (node (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 1663051) (lf 68727597867061)) (node (node (lf 1140973577) (lf 16643981347) (lf 1140973577) (lf 1140973577)) (lf 62126769446929) (lf 14295916693) (lf 3285391)) (node (node (lf 100615582834823) (lf 1876163) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136309) (lf 14832722075) (lf 3211577)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 1612345848116297766) (lf 3391851))) (node (node (node (lf 7305658333200028598407) (lf 10201415704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831894059) (lf 13758980237) (lf 66528306077753)) (node (node (lf 1812111379) (lf 16241279022) (lf 1812111379) (lf 1812111379)) (lf 63225878437907) (lf 119311441748167) (lf 3490067)) (node (node (lf 10330573028832560971784) (lf 14362132566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1531963) (lf 15101305045) (lf 3473729)) (node (lf 123705863938201) (lf 12953551024) (lf 136355080077480) (lf 3391859))) (node (node (node (lf 5033287691) (lf 15369207836) (lf 5033287691) (lf 5033287691)) (lf 11879686315) (lf 7584096273) (lf 68727329235005)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 53332287348761) (lf 3440927)) (node (node (lf 3959644179) (lf 868453) (lf 3959644179) (lf 3959644179)) (lf 1548349) (lf 6510338135) (lf 3342667)) (node (lf 811043) (lf 1745091) (lf 110016382146554406048989228) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 1335363) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 133605092909203) (lf 8658067577)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 123709622509721) (lf 3408175)) (node (node (lf 10478164980977407000588) (lf 16241279082) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 68723570745373) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 56628003282983) (lf 963880284776317062) (lf 1666395641519816786) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ca4c8c47b098d 0x17824c9c811052a 0xa7c45545e18b16 0xa4c4044995852a) (w 0x16724cac9951006 0x167a4cbc3c9079e 0x9f24ccc1d903be 0x1fb43c7499b811e)) (q (w 0x1b6e3f686da933b 0x26860d9899f8e72 0x255a4d1c7d70e01 0x20f24d2c94f0b4e) (w 0x1fb439c49a789de 0x254c27788409353 0x1c404d49ab930e 0x1d0e3578742935b))) (q (q (w 0x269c4a749af8772 0x1ab43a049a792f2 0xd624d8c6e30772 0x1f5c3ea49b382aa) (w 0x1ed24dbc73d136b 0x1f6a4dcc7d50fae 0x26ee37286490d5e 0x1bf2281c50307d5)) (q (w 0x1b6c3e849bd8fda 0x1f543eb8780937f 0x270e2d386449383 0x19f24e2c6db0efd) (w 0x1f424e3c6b10fd6 0x1fb43f549c98fda 0x273633e877f1397 0x1c9a4e7c99d0fa1)))) (q (q (q (w 0x117c40b49d18fda 0x1df437749d392ea 0x27561ed81e90e9e 0x168c4ebc6ab0f29) (w 0x272e4e587d093b3 0x27764e189db8cfa 0x1c4a4efc9a90df9 0x109400b49c99392)) (q (w 0x27861fb83fd07d6 0x1ec24f1c45f1031 0x279e3f589e58fda 0x9ea372c6af0dc9) (w 0x117c40f49e9840a 0x27b64c3895713d7 0x1ec24f7c2d10629 0xb441ab49f1937a))) (q (q (w 0x27d614983b893e7 0x1ab44fbc7f50cf9 0x1ee437049f98dc6 0xd9443249fb8e06) (w 0x27fe07d831493fb 0x168c500c1fb0631 0x281622f88089407 0x5a503c23f04f9)) (q (w 0x1c32504c1e505aa 0xb0c373870d8fba 0xc941834a0b83d2 0x283e1b383b2941b) (w 0x19fc30f836b0cc9 0xa3c2d985f49423 0x285601780529427 0x17d24f2c9e50f1d))))) (q (q (q (q (w 0x17442d3864b1372 0x27ec0da4a178cfe 0x286e08181b69433 0x287613082650ce1) (w 0x9fa50fc9d10e71 0x6fc4804a218e02 0x150c4884a23837a 0x1f3c3a54a259202)) (q (w 0x289e29d83db0ef2 0x1832514c5050ca9 0x267c0db4a2b8c4e 0x143c2ba499f876e) (w 0x24544428016945b 0x28c635887e0945f 0x1d043c1c7850f05 0x25b428886568e83))) (q (q (w 0x1c5a519c5910b2a 0x1f9439d4a358d52 0x5ac00b4a378fc6 0x1f943944a3982ce) (w 0x28e251ec6dd1477 0x28e60b688e510ee 0x28fe4528937002d 0x290647e887b002d)) (q (w 0x22264448919002d 0x21de4728877002d 0xf041e28267074d 0x1fc63f8867c9487) (w 0x14241f585530ae5 0xfaa522c5750a1e 0x14a22a8c5530aa2 0x29262a58a478846)))) (q (q (q (w 0x15ca27cc4f90a05 0x1aac38145038a86 0x1cfc526c27f1497 0x1ac437e827e949f) (w 0x294e2b1894894a3 0x2956008801502e5 0x148a52bc56311fd 0x1c4a52cc3d307aa)) (q (w 0x27241854a5b8fda 0x297e52d873894bb 0x162c2e34a618616 0x26ec0d74a638b0e) (w 0x2996356871a9377 0x19ba533c6e30616 0x1dc2534c5930b2a 0x29ae36f87718fae))) (q (q (w 0x1fb43b74a6d8976 0x1b7a537c7d10edf 0x21cc00b4a71946a 0x1ee43f948739196) (w 0x9fc539c67d0e06 0x1c1e357870694eb 0xc944a34a7784fe 0xfaa53cc8ff119a)) (q (w 0x137446e4a7b8a96 0x1f8a53ec8cf119a 0x1ab43714a7f8fca 0x1b8e28286508d5b) (w 0x255a540c22d03f1 0x2a0e4678901064a 0x7a438f87df0dd1 0xb1434f870e950b)))))) (q (q (q (q (q (w 0x22140fc469f8dda 0x1d1c1ed4885927a 0x164c2ca8670950f 0x25c445281f89513) (w 0x7a435286f0914b 0x1bc621485288d4b 0x1444545c6270ca1 0xefc12f8356951b)) (q (w 0x18ac5404a8f8712 0x78432886550b2a 0x163c2ca860a8c57 0x2a461c683589503) (w 0x132a3a0c741076d 0x79418c4a9388fa 0xf542684a9583c2 0x28ec38a4a9787a2))) (q (q (w 0x2a6e186834d1533 0xeda54ec6270c15 0x29c40d74a9f949e 0x2a8e313864c9543) (w 0x2a96343868f121d 0x2a9e341867f12ad 0x2aa6343868d12ad 0x7e24d1c9a30e2d)) (q (w 0x194432a82f90462 0x13f432a4aab84ce 0x7840f28312955b 0x18ec2888a331556) (w 0x28ce0e583c1078a 0xbdc254819b01f1 0xbde2b188b08337 0x24f21ffc3d107fd)))) (q (q (q (w 0x1b840db4aab8ac6 0xc4a381c7030d56 0x29b40db4aaf85e2 0x2ace067819a9563) (w 0x245255ac4290a45 0xd944354ab78ac6 0x26a43f54ab986ce 0xdec3f5c67d076e)) (q (w 0x23bc1b288609353 0x21341bd88c29577 0x218c1bd8982957b 0x2b062d385a0957f) (w 0x6da561c563128d 0x22bc00b49b19362 0x2a5400b486f90de 0x63c07c4a95952e))) (q (q (w 0x24e20c7c0d10952 0x253a562c5630ac2 0x15ec4a84ac78ac2 0x2b2e2b089551593) (w 0x2532566c2f301f1 0x16543044acf8ac2 0x1c0c13f4ad18b1e 0x8560f0821495a7)) (q (w 0x2b56477815b10c1 0x6da3fac7850fe9 0x1a244c34ad793f2 0xd5a554caa912a6) (w 0x193a56cc387058e 0xc5256dc5910b2a 0x2b7e08d8add859e 0x2302570c6ab0f6d))))) (q (q (q (q (w 0x1e72571c8b109ba 0x2b963e8879d8fda 0xdc4573c23f069d 0x2bae14883b895d3) (w 0x19ec1488a4f0771 0x27c64f885f495db 0x742577c7d70f81 0x1fb43de4af182da)) (q (w 0x2bce1fe803e8fdb 0x2bd61e883d50991 0x1c52576c20515d9 0xd5a57bc7bf0fca) (w 0x1ef257cc235055e 0x28c633387bd9462 0xed257dc7d10c95 0x268c1404afd8e72))) (q (q (w 0x2c063ee869495ff 0x2c0e0f480030dce 0x2542582c2390482 0x13bc3244b078ac2) (w 0x1efe3f287be9613 0x2c2e4c083251211 0xeda586c41f0b8d 0xd9c587c27d13be)) (q (w 0xc42588c67b0522 0x1a540014b13855e 0x97c1df46958d2e 0x1ac438983088d2f) (w 0x1eca58ac7d1055e 0x184c3014b1794fe 0xc2c4e4864a9633 0x2c6e3f286fe9393)))) (q (q (q (w 0x126c2ae4b1d8e52 0xc8c1928844963f 0x287e50f834e9643 0x2302591c1e10425) (w 0x22aa592c8f7047e 0x5a593c8a7064a 0xd42594c03301ae 0x8141404b2b8576)) (q (w 0x1abe3578730965b 0x2c22398c6130ccd 0x8142d14b098656 0x2cc64e887e0965f) (w 0x23a2599c5370cc5 0xc941dc4b3586ba 0x2bee2d38afa966f 0x1cfa59cc5a70c95))) (q (q (w 0x18443374b3b8d56 0xee459d87b6967b 0x2cee22f88408f6f 0x233a59fc561106d) (w 0x117c4074b418ac2 0x29ee2a38a7a9687 0x27c413e4b458a46 0x2d1e33d88b31326)) (q (w 0x18d25a4c5611111 0x2a841844b4b8946 0x19ca550c32b0206 0x173c59e4b4d85ea) (w 0x22ca5a7c5ff167b 0x18443394b518ac2 0x5bc2934b538a5a 0x2d5e1fb8a7a96ab))))))) (q (q (q (q (q (q (w 0x1e8a5acca990695 0x2d763968b5b8f72 0x1e7a5afc2bb0699 0x2d742e44b618fca) (w 0x12742414b5d869e 0x2d962bd85cc96c7 0x1e825b3c5cf0ce9 0xd2a3e0c7c10fae)) (q (w 0x2c6c3cf4b698d5e 0x2c6e2e6827d0f3f 0x14aa5b5c45f1309 0x1da25b6c3d307aa) (w 0x1f743ac47698fba 0xf6c21087470eb3 0x2dc62a1856c96df 0x19ca5b9c4190171))) (q (q (w 0xa4440d4b75871a 0x2de61498b77917a 0x2ce25bbc99516ed 0x17443344b398cf6) (w 0x2df6195890e96f7 0x132c1fb84f507d5 0x5c23e8b7f89a2 0x241447e84290846)) (q (w 0x10a45204b8190f6 0x2e0652b8b81024a 0x13ec5c1c3f7099d 0x126424d856c970b) (w 0x2e145bf83eb170f 0x15845c089009713 0x2e2e21183ea9703 0x133c268849909f6)))) (q (q (q (w 0x2e0401c8a57007a 0x24025c0c90511fa 0x2e065c08b8d8ac2 0x2e3e01e803508a2) (w 0x1e4a5c8c47b0a55 0x27c413f47938fae 0x2e4e2a0856c93e3 0xfdc25f8b9587d6)) (q (w 0x13ec20e4b9788e6 0x1504116822b07d6 0x11cc5cb8529042a 0x114425f856c972f) (w 0x29045cb851d00de 0x2e5e48288fd08fa 0x150422883f707d5 0x2e662958ab500de))) (q (q (w 0x15b25cdc54107d5 0x148a5cec4f50a7e 0x5c0928b7f0a82 0x24045cb8b9d1732) (w 0x23f45c08b8f0ac2 0x2e0652b887b120a 0x13425c7c37110a5 0xfaa5cbc039007a)) (q (w 0x21ec10b4b998942 0xf422842179702 0x2e8610b8b9f806a 0x24042118b9d07d5) (w 0x241447e83f70ac2 0x243a5cecba114ae 0x2e8e30886130c9a 0x9ec2cf85c30be9))))) (q (q (q (q (w 0x1bf43c787b5174b 0x1f443ea86b10d52 0xcac2d389951672 0x10fc417890f0166) (w 0x24045c484ff09fa 0x242426982290ac2 0x133c48382131216 0x241447e867b1156)) (q (w 0x231c52b81fb10f6 0xd45ce8ba11702 0x84e10b802f0072 0x85e27a84fb07d5) (w 0x1e3e1958317118d 0x2bca3eac3fd09a1 0xfac52084cf0832 0x23f4239847d13c2))) (q (q (w 0x108c214887b120a 0x27845bf8b8c93c3 0x108c109890511fa 0x268e4d1827a93c3) (w 0x295a5c0c50d07d5 0x85c26449e193c2 0x241447e851b14ae 0x112e21189e10896)) (q (w 0x112c2b6821714ad 0x2e3448288fd0846 0x132610b856c8897 0x23824f0c44b08a1) (w 0x5b413e8b89847e 0x1ac40e789950dfa 0x2ce452087d10132 0x1e3c485890900de)))) (q (q (q (w 0x15cc48388ab0a52 0x20bc269847d0426 0x13f44f08089121e 0x148c22584cf09fe) (w 0x84e5c68a570896 0x240437ec541042d 0x241447e84cf0ac2 0x295a109ca570426)) (q (w 0x14fc2a083eb170a 0x17224f0c90511fa 0x1e8c2fa827b0b32 0x1a9c35587b10dfe) (w 0x1c9c394872d0d62 0x19ec1b885d1069e 0x12fc52b46a7847e 0x112c4f0856d0a46))) (q (q (w 0x14fc5cd42138426 0x1c9e53b87da8897 0xaae15681ed0555 0x2882109c2131719) (w 0x1694102859f0f26 0x514091841d118e 0x5c04b81cf132a 0x15d448589090af6)) (q (w 0x22ac48380890066 0x146c23d8451121a 0x21ec1fb84c701b6 0x14fc1f585450426) (w 0x24145c68541042e 0xabc1ae42ad91fa 0x241c2bd89088e53 0xdc451886028f47)))))) (q (q (q (q (q (w 0xc224f0c67b0576 0x108c2284a779532 0xec2638217173b 0x23f459480d71482) (w 0x132243dc87b120a 0x23f443d85250846 0xab45c68213120a 0x149421384c890f7)) (q (w 0xab45c6890511fa 0x1d429144c990f6 0x1326156887b0992 0x1304156856d1719) (w 0x171a109c4c90426 0x13042b642ad969e 0x21ee308864c8993 0x17d43318b298b4a))) (q (q (w 0x2d3e33d87b10fc2 0x1ec438087951749 0x1c6435886a90d56 0x169c18587130e2e) (w 0x1aa6102867b0656 0x1aa2355c2310ca9 0xcc22846b1852a 0x1c5e2cc85f48e27)) (q (w 0x2ce2109c21314ad 0x5a393c2050e4e 0x29da3cac833104e 0x1d1a413cb2b0576) (w 0x1d1e1ed80031602 0x39c07180430082 0xf02021c13b027a 0xae45814a5785e2)))) (q (q (q (w 0xbe431c4a778562 0x7ac00b4b018cd6 0x2e3611f8b5c83d7 0x2caa5d0c5a50c9d) (w 0xb441ae4b2b963a 0x2e9e1c4835a974b 0x2ea61e282670781 0xc325d5c4a30cdd)) (q (w 0xbe41d449a39346 0x163c2c14bad8cd6 0x1d063a085688b07 0x18225d7c47b0995) (w 0x11e42938bb1894e 0x2ed62a186729767 0x2ede26884110995 0x297e1848a5f0771))) (q (q (w 0x229c5dcc08f1009 0x1a7e34f81e89777 0x15a25dec4430165 0x55429681b3138a) (w 0x2efe23d8b910a46 0x2f06295843b0a4d 0x2f0e06e835502e5 0x2f162b181050365)) (q (w 0x15ca5e3c2d10c1d 0x272c3244bc9839a 0x2f2e30989cb8cfa 0xd3a5e6c9cd0ad1) (w 0x13f42654bcf947a 0xc2453881b697a3 0xbd4303863497a7 0x17341a3860497ab))))) (q (q (q (q (w 0x2f5e2e885c6868f 0x2f66018841500a5 0xfaa5edc1bd0781 0x2e025eec50f0a12) (w 0xbe41ab4b818a0e 0x56c0d94bdf85ea 0x2d4015805297c3 0xacc4ea402b8172)) (q (w 0xb443054be388d2 0x2996532877297cb 0x27e40d94be78612 0x2fae1af835a97d3) (w 0x6da5f6ca710611 0x6ca5f7c4b914d6 0x15a2536c11514da 0xa941e24bf189de))) (q (q (w 0x2fd62968bcc97e7 0xf025fbc2290429 0x1fbc33e4bf98742 0x2ff63f187e517f7) (w 0x1dca5ffc08915ad 0x12ec3fac67d0fea 0x300e29b8bcc9803 0xc5a602cbfd0cc5)) (q (w 0xe2c5ed4c078422 0x1f8c3f287ee9813 0x1d463a883da8fc7 0x29123f7c1151801) (w 0x1e143b94c018396 0x19f43f186688ee7 0x128c253856c8fc7 0x30360e485749817)))) (q (q (q (w 0xd44607c6af0fed 0x1d1438e4c118cfa 0x19f418487f70e3b 0x3056084832b1827) (w 0x305e263803b0995 0x15b260cc1cb0781 0x1c741864c1b89a6 0x307e2698654983b)) (q (w 0x15b2610c4d3098d 0xe410a4c2389fa 0x19f2612c313062a 0x4540d947f38fe6) (w 0x30a6220856c984f 0x19f24edc9db0c95 0x184432849e793ce 0x30b62d3859c9857))) (q (q (w 0x12e2617c4990ca1 0xc523c0c7810ee2 0x1d2c1ed4c3181b6 0x30ce08a83088e97) (w 0xd6261acb170cc5 0x72c4144c3785f2 0x2c9e4538b270656 0x133261cc6270cdd)) (q (w 0x154461c4c3b87da 0x1a0434688c31166 0x170261ec8af116e 0x310618b8c3f845a) (w 0xf6a621c5ed0b39 0xbd431c474f8e9e 0x20a2622c6090c1e 0x134c27784cb023a)))))))) (q (q (q (q (q (q (q (w 0x31262698650988f 0x19f2625c1710a55 0x2e043284c0f981e 0x22e44ee88bc989b) (w 0x303e607834c989f 0x31462b984a10ae9 0x19ba629c38b06b1 0xc8c1dc4c558aa2)) (q (w 0x316662788c098af 0x30f661e86871181 0x2b3250ac22b1429 0x79c2c14acd81a6) (w 0xb760f282dc8b07 0x18da31ac5950c69 0x79416d46378b2a 0x9360f1824c85b7))) (q (q (w 0x120a127c1e3049d 0x79416c448387aa 0xb5e0f282d685b3 0x17a231cc5950c71) (w 0x16442df45e98b26 0x16f62c885bc8b7f 0x179a2e0c5910b81 0xeac5bb45e78b26)) (q (w 0x2d8e1ea8b6296ef 0x2f525a5c5951695 0x129c5804bd58b2a 0x91e0ed82469603) (w 0x16d24e1c6871385 0x163431145b58b12 0x10861e584208c47 0x16da124c1db0491)))) (q (q (q (w 0x16242dc45b78b12 0x18962c686248b73 0xb12310c58d0c41 0x77416142c583ba) (w 0xb060ee82c08587 0x178a105c1d90415 0x162c2ef45e38b16 0x11c61e684708bbf)) (q (w 0x912237c3cd08dd 0x764107424583b6 0x8360ec820c841f 0xfca1fac3c907e9) (w 0x77c2bf43f38792 0x15f60ef857c8aff 0x286a2c0c1df0b01 0x1a245844a1b8ac2))) (q (q (w 0x301e08f8c069613 0x282a509c6871425 0xcdc3c74a0b83ba 0x2dfe54b8b7e8f1f) (w 0x1d02582c1db1609 0x1a144d447418d22 0x2f8e1e68be29353 0xa350c6a10005)) (q (w 0x1a6400146a38d46 0x1a6e34d80028d33 0x19a001c69d0005 0x1afc06640678d66) (w 0x33635e80cc8d3b 0x7a2359c6e703d1 0x1bac0f446bd8dd2 0x1b9e37681e88d7f))))) (q (q (q (q (w 0xf6a0f4c6ef03d1 0x1d341ed46e98e92 0x125e3b6849687b7 0x1a4a33ec7f70cf9) (w 0x1f9436a46938ff2 0x19e3f280668dab 0x332365c7d70d95 0x1ee435d40cd8fae)) (q (w 0x1b363c286cc8d77 0x1a7236cc7850db1 0x1d14367469d8f0a 0x1bae3ee87888d9f) (w 0x1bca376c7dd0ea5 0x1f7437b46ef8fba 0x1bde3ef875a8de7 0x1af234cc7df0d31))) (q (q (w 0x1f7c37446bd8fbe 0x1a6e3e7869a8dd3 0x1d2a35fc7cf0d7d 0x1ebc00147458f9e) (w 0x1b9e3d786e68007 0x1a821edc7af07b5 0x1df43a746a18efa 0x1ade39b86b68e93)) (q (w 0x1b4a362c7370d89 0x1cdc39246d38e6e 0x1cd639b87348e4b 0x5a351c7370d45) (w 0x79c00b41e183c2 0x75e0eb801683cf 0x5a0f1c1e3002d 0x21fc00b41e583ca)))) (q (q (q (w 0x1d2e44680168e6f 0x5a3a6c891002d 0x226400b474f913a 0x1d6e42580168ea7) (w 0x5a3b6c8a1002d 0x200400b477d912a 0x2600481f8802f 0x7e2007c00f03f1)) (q (w 0x22040fc40138026 0x15fe1e7857e83f3 0x16022bec3cf0af9 0x161c2bf4581879e) (w 0x15f62c3857c8aff 0x160a2c0c5870b01 0x12745ea478587ae 0x1ebe2ca8b008f13))) (q (q (w 0x75a0f3c3d703cd 0xf1c39b41d790fa 0x1cde48e874a878f 0x1d320fcc91f03f1) (w 0x24bc3a7474b9246 0x1d3e49587528e9b 0x1db23a9c8570eb5 0x249c3be475b9266)) (q (w 0x5e40680168edb 0x309a3bec685141d 0x158c3f747b98ac6 0x1f5e0ee8be28f9f) (w 0x1f7627084d70e91 0x302c45785830c11 0x1f7e45788b707d6 0x19943f2c3ad0c8d)))))) (q (q (q (q (q (w 0x2b8453f87d10bea 0x1fbe3f98bfb138e 0x22dc1f58b870fbd 0x2cc433247df915e) (w 0x1fe601782148fef 0x2006007800903c9 0x2752425c52d0ae5 0x16bc4ea487f8812)) (q (w 0x1cc12748818b5a 0xd64130824e911b 0x37c44ac35d1123 0x271c39c4899801a) (w 0x22861f68450913b 0x22f248fc743076d 0x1c42491c8c10d0e 0x1ab45e24a0f8d42))) (q (q (w 0x108c2914b0193ee 0x109c2944b878a82 0x4545f384b897ab 0x15cc2b68b2709a6) (w 0x150415782d1114e 0x11ec45884670fbe 0x29bc25c4be39182 0x229c59381150c92)) (q (w 0x134c28b8147062a 0x182c30885730ada 0xf9c457858317c6 0x11ec45884670a82) (w 0xbdc46087df170e 0x29be3ef8b8708f6 0xd94593c15b0699 0x6fc455884d17c7)))) (q (q (q (w 0x15cc2b685170396 0x22bc2c1860b055e 0x2fec51d854107ce 0x2e1c23d8a6f1152) (w 0x134c62745178fbe 0x150428b86110ada 0x11ec17b88c10fbe 0x12e228bc7df170e)) (q (w 0xb4445381090fea 0x2f9e08284b894df 0x144441482f70fea 0x22c428b8b9309a6) (w 0x1f7c5c3846708f6 0x22f23fac9230a2f 0x2e1e291843d187a 0x15045e28155148d))) (q (q (w 0x119c5f387750dca 0x14444588829170e 0x1fd42b68c2309a6 0x1f7c2a085170cf6) (w 0x1dd624d8bb08a2f 0x1f7e305849d0c1d 0x22f45eb8b5b0fe5 0x9bc2f447f59176)) (q (w 0x4343514a478ce6 0x1a925c3c1b70226 0x70c2b94b9386f2 0x19925f3c5551763) (w 0x22741dc4b17962e 0xee44db864a9817 0x309e351876a936f 0x275261ec0890369))))) (q (q (q (q (w 0x17443f14c5b8476 0x19d23f1c8bb117a 0x1bc04d4c5d871a 0x318621e867498bf) (w 0x318e092812710dd 0x149a632c2290625 0x319e25c815508ce 0x1ab43b98105178a)) (q (w 0x22445d24c6993ee 0x1504611489185a2 0x22dc29f83ea98d7 0x22741da4c6d915e) (w 0x31c614183c498df 0x19ca639cc6d0ad9 0xa0c1df4c75893a 0x31e615789fe98ef))) (q (q (w 0x2fba63dc6110bfd 0x16d25f7c4e3020a 0x2f5a63ec6bd0f32 0x184c2bd89c315ca) (w 0x35c03a886e95cb 0x132c60b85230a4e 0x149c0aa8b0098ff 0x126428488b11052)) (q (w 0x22dc1f58c7309ea 0xbda284cc6d115e 0xfac284856d09ea 0x13d663688af116e) (w 0x14262ed85d913a9 0xf141e082670551 0x31ce1af83c098db 0xfd2640c10515ad)))) (q (q (q (w 0x19ba1fac6a30eae 0x18c63188a47948e 0x107c641c1550a51 0x30c60708c30990b) (w 0xd62643c2f90c69 0xa0c1e14c89855e 0xde01b84d09917 0x321e3378c870ce9)) (q (w 0xfaa646c57b0b8d 0x1eb22acc5590ab6 0x12845d54c8f8d4a 0x32465e688b29757) (w 0x2eac6434c9389a6 0x325653f86629757 0x177a64bc5d10cc5 0x3266331866704ba))) (q (q (w 0x188a2efc7a90bbd 0x182264dc64b05d6 0x1912316c62d08ea 0x48c2674c9b9936) (w 0x327e317860a993b 0x11c2650c1bb1051 0x328e25b84bb018a 0x14f2652c3030581)) (q (w 0x182229ec7450ef2 0x11ba3bcc4b908ce 0x11be30085ff0196 0x10be21c842f0b8d) (w 0x1e6a63fc47b18fd 0x1eac64c4ca78d4a 0x32c61347ab8e92 0x8242ff860108de))))))) (q (q (q (q (q (q (w 0x16742d180550c7a 0x48c1f6886f114e 0x311c26584c7182e 0x1374269886d115a) (w 0x309e277882909ca 0x53a623c613192d 0xe541274c99959a 0xe341ad4ca986ba)) (q (w 0x1e063c085689957 0xb6a656c5370ad1 0xd741ad8caf85e2 0x32ce1fd83ea9963) (w 0xc2265ac3550ce9 0x1ce41dc4cb7855e 0x14a406f84829973 0x32f60e285729977))) (q (q (w 0x199a65fc3670fd5 0x38444c4cc18c82 0x330e12f888c9133 0x2acc0a94cc586b2) (w 0x180a559c3c102a2 0xc4a663c2af08ce 0x119c5374cc985a2 0x332e35287cc94df)) (q (w 0x33362a6854907d5 0x1be635f86f9048d 0x14a4233841f0559 0x13dc1f542ad8a4e) (w 0x142c1f544f78a02 0x18dc3284ccf8a26 0x32ee65d852299a3 0x149a669c3670769)))) (q (q (q (w 0xd9c1db4cd582ce 0x33661d0867499af 0x19ca66dc6330c9d 0xb6a66ec6330722) (w 0x337e1ab835b01ba 0x91635986f30489 0x33863f88aef0bfd 0x18da266c4670999)) (q (w 0x5545f44ce385f2 0x339e025815099cb 0x33a61f183e709e9 0x18da675c52d0ad9) (w 0x183a676c5c103de 0x9bc3394cef8902 0x33ce08181b299e3 0x33d6220843d0a45))) (q (q (w 0x13da67bc54b1871 0xd6267cc47b19ea 0x33e467b4cfb85a2 0xdd41da4cf789ee) (w 0x33f61c483be99f3 0x170267fc2d11849 0x1945b74d018462 0x198c2e486191a07)) (q (w 0x341e2118cba9a0b 0x34261f6857b0b39 0x1c2615086bd0e11 0x21ba685c5a50ca9) (w 0x1892686c099012e 0x343e2ff860505ca 0x341a318c63107d5 0x17446824d1187ce))))) (q (q (q (q (w 0x1f8445688b50fea 0x22ec5fd8b61138e 0x123c5e64d05917a 0x119c3aa85ff0dd2) (w 0xfb401484c707e6 0x22b445a859d0b3e 0x1fc457787931162 0x131c5ab85229a27)) (q (w 0x184420f85ff08ce 0x16942f6864d0b8e 0x116468288c31a26 0x2bbc5b088bd08a6) (w 0x22ec2bd87f117f6 0x22fc45b88af1162 0x345620986549a27 0x2b5a682c42d1a09))) (q (q (w 0x11440448bcd0966 0x8043eb44b387da 0x18041578313114e 0x175432886110bfe) (w 0x12cc20f85c70ba6 0x16742cf83ef03f6 0x1e4c2bd88b50b4a 0x2fec5b087f115de)) (q (w 0x22ec45e8655117e 0x324c45988b91a26 0xc6018814e8967 0x14a23ebc1551879) (w 0xacc3004c3d999a 0x10d43d54c938c36 0x27042b447ab8cc6 0x1d5422986e89383)))) (q (q (q (w 0x167c01483f3117a 0x119c2ff863d0b3a 0x2f3427584e5184e 0x1e4c2bd88ad116a) (w 0x230445c87f115de 0x1722613c4ad117e 0x7a42ea85f504a6 0x192c2cf8749043a)) (q (w 0x116422986150c2e 0x22d445e8c4f0b4e 0x1ec42bd886d115a 0x1fc43c989c70fa2) (w 0x344e45c8bfb16c2 0x22ec4608c2715c6 0x1ba43aa4c27917e 0x12cc61388b29a2f))) (q (q (w 0xa6414e86a48967 0x16bc100859e984f 0x346e1c683569a33 0x282a68ec115036d) (w 0x7041e04d1f85c2 0x1d243e586209a43 0x349621d8b989a47 0x3ec6318429177d)) (q (w 0x318e06e8526977f 0x1de2693c38d0781 0x313c4fb86110ee6 0xbbc2478d228ef3) (w 0x19a433184531a53 0x4942654d2b88b2 0x18a43044d2d88fe 0x198a698c4751a5f)))))) (q (q (q (q (q (w 0x34aa694c6691a52 0x22ec2e889c70fc2 0x22cc45688b51186 0x324445e84b30bee) (w 0x189c6248c909a57 0x34ae46084b31a56 0xfcc0138023036d 0x7a43aa821b0b42)) (q (w 0x96430f87490dd2 0x1e4c2fa866308a6 0x1f8c3d887e10d5a 0x17444e389f70fe2) (w 0x22b445a88c31176 0x139426e84eb10da 0x22cc64888b90b4e 0x31fa699cd2b117a))) (q (q (w 0x22dc457899116ae 0x34ac31d8ae31a66 0x12cc4598c9109a6 0x2d5e17882d68967) (w 0x1812160c70f0581 0x1d243e5470f855e 0x134c5458ae29923 0x172422c8d0295c7)) (q (w 0x15ec5fd87f516c2 0x22f42e888ad116a 0x14cc29788b91176 0x230c45f88b30966) (w 0x34ae07d8be89a07 0x5540b3886f0faa 0x14b423d8ab50a4e 0x230c6818537109a)))) (q (q (q (w 0x3352699c8b30966 0x328405b4cd58902 0xfac25c8047020a 0x22bc2938bb308ce) (w 0x17404a4ca1916e 0xa0c6508155036a 0x172c43785970bea 0x107c21484230fea)) (q (w 0x328c1f683f108a2 0x2a1c68686b70ed2 0x117c22c88030ea2 0x22b445a88bd0ba2) (w 0x33542fb85330a5e 0x160c2968537109a 0x1dcc35687b1115e 0x271c5fd8b6113ee))) (q (q (w 0x230c2598d031176 0x22cc69988b11172 0xfc625988b30ace 0x191235bc5671165) (w 0x1dcc3e2486f8fa2 0x1a8c12188a89943 0x11bc455846d071a 0xd7c3088029076e)) (q (w 0x19d4337859d0b3e 0x171c2e785f10bda 0x2a1c20f87690b9a 0x119c24485230ea2) (w 0x14b443688ad116a 0x343a121c57b085e 0x90c2ff84911922 0x1e4c2178d1308b2))))) (q (q (q (q (w 0x1fc439c8b610f7e 0x22f42bd89c717f6 0x22cc45688b51176 0x22e41f886590966) (w 0x90e25986b7117e 0x11be308862718b1 0x19442608c410c9d 0x1da61f385e88d6f)) (q (w 0x1ce432585f30771 0x21b63f889c7136a 0x229c0d989bf1611 0xfdc26880fb177e) (w 0x18b430485190c22 0x55427c88290b06 0x148c29388c10846 0x31fc23d84d319ee))) (q (q (w 0x14b445988b7115e 0x26fe1f882430966 0x5541aa8c0f1151 0x9bc15785e91492) (w 0x19bc339860b06be 0x2b8c237c58308de 0x22bc1f88243137e 0x90e259852d1166)) (q (w 0x131a1f8c613189d 0x2bea259c3f708fe 0x27e43eb49bf938e 0x13f42a08cba8faf) (w 0xfc446049f99702 0x22dc45784d313f2 0x1fd420f824319d2 0x22ec45c88bf0af6)))) (q (q (q (w 0x100468243f19186 0x15b4296854109ea 0x22fc2bd87f507e2 0x230c45d88b90486) (w 0x20a4082877887e3 0x13ec28788c11162 0x22bc2c184d30a1a 0x1de612183f10a2e)) (q (w 0x1fd623d83f7098d 0x22d431d84571a51 0x2302571c401115a 0x200c5378ae309c6) (w 0x734304860b1052 0x22ac45486110396 0x29fc55e83710cc6 0x1fd44588bfb0fc6))) (q (q (w 0x15b42968545109a 0x17dc28b87790aea 0x160c45e85d107e2 0x22bc12188c31176) (w 0x160e157831287e3 0x7cc13786351769 0x150c5c08c870bd2 0x12fc3eb84508ef3)) (q (w 0x108c5248cbb0a46 0xfc42a1856d0ef2 0x90c45788b719d2 0x150c2b684d308de) (w 0x90e457824307e2 0x15421f8c6330ca1 0x11be2ba85730a1a 0xd3a3bcc10317a5))))))))) (q (q (q (q (q (q (q (q (w 0x1c7418547d78d5e 0x200e07084828fc7 0x22f2537c6811179 0x145c6834abd8d1a) (w 0x2e0427e85070a86 0x230c55e88b30a1a 0x90c45b88af14de 0x230a28bc2431246)) (q (w 0x22cc2b6854314de 0x90e1218517157a 0x18da28bc26b0ce1 0x22ce32788af8946) (w 0x1d4245bc2f90c9d 0x2a0c323492388a6 0xe406d81e094df 0x2b8e1fe84ce957b))) (q (q (w 0x92257dc45f119d 0x20125dfc6b30de6 0x2bec46c4c4188be 0x313e19b88dc95f7) (w 0x31662d885b30a11 0x233c620cc4111b1 0x57c0b086a298ff 0x33a61978cf89947)) (q (w 0x33e6142828b0d65 0x287e1b38a1f19ad 0x340e1b0832d0769 0x3416142828b03d1) (w 0x344e1ad82f106b9 0x234c009800f10e5 0x34d619a86a49a67 0x34ca69bc16d06b5)))) (q (q (q (w 0x12643044d338012 0xbc43394d398946 0x2e6e2508b9a9a77 0x34f629480df0a45) (w 0x326a558c1051561 0x234c6994c919922 0x34fe1cc83c09a67 0x2f726a0c2d506b1)) (q (w 0x1a444fb4d4397ce 0x2d41178bd89a8b 0x169c4db4bd98162 0x273c2d049b78526) (w 0x9ac33a49cf8c96 0x26d44e14d4784ce 0x26404b88729a93 0x21cc5048cee9a97))) (q (q (w 0x3741ab4d4d9196 0x9b40424d4f86b6 0x2d22042c19f0342 0x141441b4d5180de) (w 0x2d026a9c3231506 0xc645a04d559626 0x18141028d549aaf 0x1ec438387ed04fe)) (q (w 0xd7c1a74d558f76 0x2e361b88b8c9ab3 0x1c4e1fe87130fa9 0xdc45748b3116f5) (w 0x19cc5778c7a9663 0x114263dc35f0f42 0x149a6adc3fd0132 0x7ec13f4d5d94f6))))) (q (q (q (q (w 0x81452e8b389abf 0x2d2252ecac716a2 0x35865628125024e 0xab65b087bf0559) (w 0x358e3d087930b3d 0x14ac228871318bd 0x1954676865098bf 0x357e3838d5e99db)) (q (w 0x1d726b2c2f505b5 0x1ca43024d678d7e 0x2bde57b830a9ad3 0x2af62638abd099d) (w 0x23a40b8816f1691 0x14b4666885b1662 0x14ac291895902aa 0x1f541fb8449168a))) (q (q (w 0x2b14567867b09a2 0x2d442b089531232 0x1c4c5a44d6b960e 0x2b1428f80d702e2) (w 0xcac52e4d6d9ad6 0x13e452ec957167e 0x131c5a084d309ee 0x14ac21484491ac2)) (q (w 0x24645628acf1782 0x35ac07d856112a6 0x35c604b8b489adf 0x130c62f84510e26) (w 0x147c6b580d7158a 0x2cc44ac47139ade 0xfdc6668a7b10b6 0x35b44748713098e)))) (q (q (q (w 0x2b14567867b0a5a 0x2d442b089531232 0x1c4e6b78155160e 0x48426984f714b9) (w 0x2d242118b41182e 0x1c4c55a85231ac2 0x35ac07d8d6f01ae 0x24645628acf12a6)) (q (w 0x2eac4ac47138ac2 0x17d252ec5cf0ba2 0x356c04489931aaa 0x269452e8451173e) (w 0x15844aa84670cf6 0x2d4429084c1097e 0x1c4c23d8acb160e 0x17d262fcac7158a))) (q (q (w 0x2244c98d551742 0x173c2288b9f1ab6 0x2554233867b0cde 0x2d4429084c1097e) (w 0x2b1c389847b1596 0x2e865628c5f0ac2 0x39c07e82b70d39 0x216c3a286bf0d36)) (q (w 0x23a4210816d0eba 0x172411f82410472 0x221c4a589170b8e 0x5542b0895508ce) (w 0x11ec5658b0716a2 0x1f145638ac50e26 0x84a34ec7c316b6 0xd7c33d838d076e)))))) (q (q (q (q (q (w 0x1f1457388e88f8b 0x173c2f7867506be 0x15842d585a90d3a 0x2c1c5a88ac702aa) (w 0x1f163e386af0e86 0x7ec10283171681 0x1f0c4eb87c50b3e 0x119c5d086110bfe)) (q (w 0x2b2c5a884c112aa 0x64563871308f6 0x246456784f70856 0x317c2828b3f0ac2) (w 0x9cc2e447c5958a 0x275c5ad85f50b3e 0x355a573c67b15c2 0x2d4456381fb040a))) (q (q (w 0x17d46ad89929743 0x2e842cf899d0f62 0x2b9c3e18605055e 0x15844aa84670cf6) (w 0x11ec5658b0716a2 0x35565638ac50e26 0x8e42e4879f04f5 0x2e843a886a50512)) (q (w 0x17fc15782e50c32 0x16ac2d4869d0c0a 0x1f144ac85d11aaa 0x13dc282842b167e) (w 0x245c567801918be 0x119c443894b1232 0x1484260856112aa 0x11ec5658b0716a2)))) (q (q (q (w 0x1a765638ac50e26 0x1a745a4806f08a1 0x148456284bf08fa 0x1134294469d8e26) (w 0x7ec6b1479f8d3a 0x269452e803f0b8e 0xfac27b8b490832 0x14a420f84230852)) (q (w 0x2c1c5638acb0f3e 0x158448c8acf0d3a 0x12fc239847b08fa 0x254c3898ac50982) (w 0xcc6a8469d8ac2 0xfdc267879f88a2 0x1f16562871308fa 0x1c4c23e84c50f3d))) (q (q (w 0x31ec4ac479f958a 0x8fc5c685c916ba 0x111c474885b0b9e 0x2d24034817102d6) (w 0x119c3cf84cf07fa 0x5545a8895508fa 0x11ec56587c507d6 0x1a742948ac7160e)) (q (w 0x2b3c562871308e6 0x25623cfc5611232 0x2d8415687c597ae 0x2b2c102859f0f22) (w 0x16944a98ac716a2 0x35840168b41083a 0xfac5a483f7099e 0x108c2148521160e))))) (q (q (q (q (w 0x2b3c34e879f083e 0x2554239847d1232 0x1584562871308f6 0x8fc65888e8855b) (w 0x11ec23e856116a2 0x1c4c156851d158a 0x13dc326469d846a 0x167c30885a5134a)) (q (w 0x1c043df87930bfe 0x11440448b2d0dfe 0x2b3c5248a7b07ee 0x11ec4aa84671232) (w 0x8142b089530a3a 0xab428d8ac716a2 0x22823cfcac50e26 0x1e4c14085a30112))) (q (q (w 0x17243d287a10e0e 0x1a743cf89590ba2 0x8142b0895305fe 0xab428d8ac716a2) (w 0x1a762b089510e26 0x16944d284f70ca9 0x2b3c389851d1492 0x254c56282ad1232)) (q (w 0xabc59a479f8ac2 0xa043028235047e 0x1e5c3c887070f7e 0x14744aa84670b3e) (w 0x15845658b07055a 0x2b1c562871308f6 0x264c50388e894bb 0x3584038809706ba)))) (q (q (q (w 0x1efc30282af1742 0x119c3cb87910e0e 0x2c1c156851d12aa 0x2b14389847b1596) (w 0x15844a98089158e 0x247c3e3479196a2 0xd7c1c686050426 0x1a9434c835b056e)) (q (w 0x8e4120827311d2 0x245c33d8235047e 0x255423388871296 0x11ec5658b070a3a) (w 0x15841568ac50e26 0x1e5e563820703fe 0x1c4c23e80991ae1 0x3a40bf491f958a))) (q (q (w 0x1a9436a806300b2 0x175437f84210dd2 0x2d1c13e8b1b0862 0x1bdc3cb891f1326) (w 0x16741f987550eae 0x29740ff82070f22 0x2244a98b510f3e 0x10041fb885b08a2)) (q (w 0x158c5678a7b0a9e 0x14b4443894b122e 0x2b2c34e8b41160e 0x2b1c23d85611232) (w 0x2b1438982ad0a36 0x1f0c6b488e880b3 0x2d1c5738235047e 0xab428e895508ce))))))) (q (q (q (q (q (q (w 0x11ec2b08acb160e 0x2d445638ac50e26 0x1ada074c91f0112 0x2e7c10a81ef0c6e) (w 0x19542608501062e 0x2b3c07485a5134a 0x2b2c34e8b4108e6 0x25642e88ac708f6)) (q (w 0xab428d8b0700b2 0x254c2b08713158a 0x2b9c3f440e98ac2 0x26942e88c470d3b) (w 0x12fc676895312ae 0x2d44074845107ee 0x14b44aa84730cf6 0x2b1c23d8acb160e))) (q (q (w 0x2b1438982ad0a36 0x1662b0805912b2 0x3a6294844300f1 0x99c156c2f10751) (w 0x1c4e1918a5e8d6f 0x7923c8ca610771 0x175c332479781b2 0x247e23d860e8f3f)) (q (w 0x11ec30482f50c1d 0x297e12a8b0294bb 0x11ec52e82d70c1d 0x1c4e33d8712958b) (w 0xd3a3c8c3230f21 0x8fc4a84ac7963a 0x2b3e6a988ce9597 0xff43ea8499099d)))) (q (q (q (w 0x2b2e56588e8960f 0xd6c1ae838705b5 0x2c76595827c9637 0x8540f782dd0629) (w 0x7fc5814b2b862e 0x15ec2ff4b35840e 0x2d0614a8806967f 0x9ec18682350e51)) (q (w 0x184458b85f48e53 0x2c5e32a86510b4a 0x1aca5a3cadb12d9 0x345c1f94b498de6) (w 0x1efc3014b518792 0x2e36383827a96bb 0x315a5d0c2bb060d 0x277c13d4c578526))) (q (q (w 0xf3c2c38b0293bf 0x105c20984ce98bf 0x345e3358ce298f7 0x3546132827100f1) (w 0x354e5958035062d 0x191a6aacc7b0ca9 0x31ec2de4d578c26 0x262411f8b108b7b)) (q (w 0x23cc40d88bd12fa 0x358611a80789623 0x14a2654cca906b1 0x358e62584830936) (w 0x160a6b4c52d0a51 0x1abc13d834b03f6 0x126c24145838e0e 0x35b6102894e9ad7))))) (q (q (q (q (w 0x35726b7c3371069 0x35726b8c3eb08f2 0x2db41f1854718ea 0x35ce0fd827a98eb) (w 0xd2a6bac4a30c9d 0x1626bbc2b106d6 0x1d8c2304d798aea 0x179433a4d7b8dd2)) (q (w 0x8fc2bd85c89afb 0x36062b980589aff 0xffa589c1fb1625 0x17443324d838826) (w 0x361e20883fe9b0b 0x362603d807d1605 0xa026c5c57b0c01 0x29cc14047038e06))) (q (q (w 0x29d61028a749b1b 0x12e26b6cd6d119d 0x1a3c62b4d8f822a 0x23cc0ad886498af) (w 0x364e08a8bd29b23 0x19f26cac68f1311 0x365e1b38b6996d2 0x25a400780090e99)) (q (w 0x3c00488769b33 0x18d26cdc01311da 0x367633a8671094e 0x24026cfc0131481) (w 0x3c6cf4da188be 0x19226cfc9050012 0x368440449c19382 0x368e1ca8cde9b43)))) (q (q (q (w 0x19ba6d2ca1d049d 0x117c3fe4cf199e2 0x117c4034da790ca 0x1e342bf4da991e6) (w 0x117c4be478d8d4a 0x11de23b83ea9b57 0x25fa4f5c9eb130d 0x184c40e4dad8c26)) (q (w 0xb6c1ae4daf9042 0x36ce31386709b63 0x1fea6dac57b11a9 0xe1c1e04db788be) (w 0x19cc22085e89b73 0x305c0944dbb8ce2 0x105c61f4dbd8996 0x19526dfc64f0ca2))) (q (q (w 0x18dc25183e3187e 0x10cc43f4c3f9b7e 0x198c12c821f05ce 0x21fe34085f50cca) (w 0xa4c6e0c5a70be9 0x37160e685749b87 0x329269bc3971a6d 0xefa652c2e10186)) (q (w 0x1bb43594dc7871a 0x372e03a81729b93 0x1646e6c6911799 0xa0c4d74dcf8aca) (w 0x37460b68526935f 0x274413e805b069d 0x17226e9c23f137a 0x1a244c74dd5847e)))))) (q (q (q (q (q (w 0x302a553caa712b2 0x1fca6ebc6910646 0x20b24ecc57b13b2 0x20aa6ecc8f709c6) (w 0x2d1a6edc8dd09c6 0x20da6eec94d09ba 0x255a6efc4dd09c6 0x377e6ef884509be)) (q (w 0x378649c84ef1069 0xbd430380e105b9 0x3796512856c9bc7 0x37866ef8de1128d) (w 0x19442658de30629 0x2a5654a8a2e9bcf 0x109e2a084270a49 0x37a64a884df107d))) (q (q (w 0x37ae42184df12a9 0xefa6f6c7850c1d 0x36416e4def873e 0x15d26f8c3170626) (w 0x34542634df397ba 0x36ae6d588189a2b 0x149a59dcb3b0ff5 0x1b40434df58a5a)) (q (w 0x37e60ad884e9bef 0x37ca6fdc5450ae5 0x3c40a94dfd8aaa 0x345a700cccf1bff) (w 0x6f469f4d17894e 0x38160e38bf29c07 0x335a692c3d31a49 0x4c4004cd78d0a)))) (q (q (q (w 0x1cc633f87309003 0x363a5bdc68116f5 0x1641214d8f8ac6 0x33a633f8ce89c0f) (w 0x2b3a68ec5631a39 0x15846a24acf8756 0x317e0ef8c5e9a8b 0x34526e1c6871b85)) (q (w 0x2b446224d158a02 0x348e2c68d22988b 0x31d2598c6811661 0x2b6c6df4c7587d2) (w 0x277634389dc9b7f 0x2f2a700c1f71c01 0x158c5f74bcb8cfe 0x14262c5850897df))) (q (q (w 0x2cd262cc58918b1 0x16244404b3583b2 0x2ac62b18ab09103 0x2c025c3c563170d) (w 0x141c4fc4b018ac6 0x1fbe33f87ee93f3 0x4ba58bc681162d 0x2002096c12d000e)) (q (w 0x1a1c623412f83f2 0x287e3428a1e9003 0x365a623c685197d 0x1a3c4db4d978d0a) (w 0x38261b287ea936f 0x252705c2650bd1 0x366a04ac69b0d6a 0x18e430546b591da))))) (q (q (q (q (w 0xcc01b47df8fbe 0x140038172806f 0x2c041fb88e69b37 0x2c060e4882d02aa) (w 0x1a142b6854311f1 0x10440e688e11602 0x383612e89d49603 0x852707c57b0b3d)) (q (w 0xc5a708c2dd000e 0x7e40f04e138066 0x1c7c19d4e15801e 0x169c4c7471f8d7a) (w 0x29ec5ea4e1792f6 0x82a5eac0111ae2 0x329c2db4d718dea 0x329e1148df08b6f))) (q (q (w 0x262a61acc350be9 0x260270cc9770b4e 0x1d6a70dc9730b4e 0x25b4004800f0026) (w 0x251430989489c3b 0x3886037835a9c3f 0xd62711c0d706b1 0x7cc56c888d911a)) (q (w 0x48c18a4ad9870e 0x389e3c287de9c4b 0xf02714c555042d 0x212c3334e2b839a) (w 0x38be22e85089c5b 0x3322718c37f03d1 0x25c2719ccff0452 0x38d64b689690c26)))) (q (q (q (w 0x1d6c51f86131b31 0x38d4004800f0026 0x117622e87489c6f 0x24007801303cd) (w 0xb1c0974e398b1e 0x38f600981e09c77 0x18da71fc1f9001e 0x1ef43024e41893a)) (q (w 0x2612721cb7b0af6 0x912722c9890c26 0x1b9c399424584aa 0x39265c0856c9c8f) (w 0x184c46e4e4b8846 0x376c4664e4d91b6 0x39462538cec9c9f 0x183a729c5a70c8d))) (q (q (w 0x11ec3044e5581be 0x396623d8c169caf 0x396e0ac81570d45 0xf0272ec16d0a51) (w 0xe4c71d4e5f838e 0x38ea730c35d06b6 0xd72731c2a3054a 0xec18b4e6581ae)) (q (w 0x332401c83149ccf 0x38ec18a4e6985a2 0x19ca735c0390422 0x2e62736c7890a3a) (w 0x132c2688a970822 0x39be1af83569733 0x36ec6ce87690c69 0x39c667a85e88ed3)))))))) (q (q (q (q (q (q (q (w 0x114201ac0351c25 0x32843014e1387f2 0x13f4288812a9943 0xb4416386369ce7) (w 0x39de16783569ceb 0x39e63b4826b1b39 0x1af46b84e7b9b8e 0x39fe20f852a9cfb)) (q (w 0x37d2740c1250629 0x13045e34e8388ce 0x1ef63de87309d0b 0x2ff633f8bfd0e61) (w 0xc5a459c8b30ca9 0x8bc5594e87824e 0x2ace0e583c50ae2 0x142462c84e10c89))) (q (q (w 0x1a7433244e18cfe 0x174434086130b4e 0x3a2e0e583c49d13 0xcac27181091391) (w 0x3a3615d83089393 0x2f92747c39106b1 0x1dc5c84c37986e 0x158c41a4e9180e6)) (q (w 0x20042d3869c9d27 0x2cfa34ec5d10af6 0x2d3c62687ed0c22 0x1fec14a869d108a) (w 0x11440198795012e 0x119c06d851b0ba2 0x2e1426388411052 0xfdc4c88843107e)))) (q (q (q (w 0xfac4238e93042e 0x20ec29f85410a86 0x20f402c852d1066 0x3a5652783b28d3b) (w 0x20ec00780130f29 0x1db274bc83b0012 0x2584009800f0012 0x4c00481e29d33)) (q (w 0x37543e086009d37 0x218a3e0c2bb0af6 0xd2c1a6823f02b6 0x189c3274e9d9476) (w 0x3a861c686709d3f 0x20d2751c2bb11e1 0x235a752c1150206 0x2222753c8c5047e))) (q (q (w 0x3aa600780130012 0x3aae416810511cd 0x3a9441581051199 0x814081883c9d5b) (w 0x5e00780169d5f 0x1d2a754c94d1d51 0x257400780130012 0x3ace1cd83c09d63)) (q (w 0x172a6ccc0131b31 0x206275ac5cf083e 0x3ae611f8eb7811e 0x25e25c6cb8d0cf9) (w 0x149a75dc8dd040a 0x3af623d8bc11732 0x3afe20984171321 0x183406c842903c9))))) (q (q (q (q (w 0xfac69284a71cb2 0x2db475e8b911d7e 0x3afe23d85271782 0xc2a760c6810fe5) (w 0x17452f4ec3822a 0x33ca762c27f04f6 0x1edc6e14ec782b6 0x277c1d947b78526)) (q (w 0x277e11a827a8767 0xed2764c293076d 0xae41864ecb8646 0x87417581e89d9b) (w 0x4840f14ecf8b1a 0x103c2da4ed1823a 0x16d604886a0881f 0x26c6148808f1361))) (q (q (w 0x252442c854f0ce5 0x16542c8864c9da7 0x2de44ca890a9dab 0x235c10289729daf) (w 0x261a76cc27f140e 0x375276dc68f0d16 0xc946054edd8ba2 0xf541ef8c449817)) (q (w 0xb4430643df87ae 0x3b8606c84ca9dbf 0x6d2771c2a30785 0x14bc3a44ee5811e) (w 0x2e4e1ba8b929dcf 0x922774cc270f99 0x14bc3a84eeb80ba 0x3ba43104eed8a66)))) (q (q (q (w 0x3bac13f4ee985d6 0x14cc7734eeb84f6 0x3bbe08f83169dcf 0x180a778c5f71be1) (w 0x11647764ef39912 0x9f4010820e9deb 0xb2c1ac420f84f6 0x836012820c9def)) (q (w 0x17d422982570bc1 0xd8c1b08d349df3 0x34d614983b713ea 0x3bee194831f0d49) (w 0x1164299852f16dd 0xedc39d8a7f16f6 0x5960b28a2e96df 0x3bf635986ef041d))) (q (q (w 0x2f3410784911385 0x1acc38384e50dde 0x34d41b1867d0ea2 0xcd419783b7047e) (w 0x309c491420f93ea 0x34d65ad85c89247 0x271c3f08cc11799 0x1732660c9c715fa)) (q (w 0x27443ce834f190a 0x3bfe0b08694990b 0x177a780c5110ca1 0x3ec56b45df8d7e) (w 0x3c160ad88589e07 0x3c1e2e88d351d81 0x15ca3ebc7d70cf9 0x15846374f09837e)))))) (q (q (q (q (q (w 0x3a340d4834c9e17 0x350e6a185748353 0xaec52d89d10351 0x2fa20d4cc6f15fa) (w 0x2212637cc0f0606 0x6f41e24f0d873a 0x3c462a28cbc9e1f 0x3602789c15b10b2)) (q (w 0x3c5602c8545038a 0x3c5e1f385411a0d 0x2dea786c3991e19 0x28f40dc4f199096) (w 0x44434a4f1b869e 0x7c20487469e3b 0x10dc02b8495017a 0x6d40d985690cce))) (q (q (w 0x1e0c3f081830302 0x1cbc4e886d90d5a 0xdc40ad8537069a 0xf1202bc6830ac2) (w 0x3ab418440bd8382 0x117c5228938892b 0x250c4078915127a 0x54c07781308db3)) (q (w 0x1a447044f1f82a2 0x3c8e5ee856c9e43 0x1922784c5571e11 0x6fc5224f259836) (w 0x189624586249e4f 0x15b2377c6ef0d65 0xed402c8a790a22 0x274439c8a3b17f6)))) (q (q (q (w 0x251415d815b069a 0x3ca647f8365119a 0x1622bbc1bf0aed 0x2a3453c4f2b8a86) (w 0x3cb63138672951b 0x20d2797c2bb181d 0x3cc619583c10396 0x2212799c6871ca5)) (q (w 0x7045a14f35873e 0x24c08881b69687 0x1ab40af81610d2a 0x1fac6a28c6f19f2) (w 0xc6c7854c6f9e16 0xa4c6234c6f98de 0x3cde11f89409a8b 0x81449f4f3984f6))) (q (q (w 0x1ce44de8f391e77 0xa4c4a14f3999ae 0x23344738f391e7b 0x3ce647f89491162) (w 0x167c2d184070b71 0x2d665ac83069e7f 0x3d0619481fd060d 0xa0c04780bd101d)) (q (w 0x24fc102827b0502 0x8fc1a7815b10b2 0x322c13d4f439282 0x30427a2c35f047e) (w 0x20d27a3c15f0572 0x281c50d82831e1e 0x19f438389f70d5a 0x3c3e1b888590d06))))) (q (q (q (q (w 0x1acc0e081fd1e89 0x24c0478695101e 0x21647a38f0f0122 0x35dc7a1837106de) (w 0x24ec4898941047e 0x3ce445888cd1106 0x1a0c33e86af0e0e 0x239c02c89491272)) (q (w 0xa040d3830c9e1f 0x3bfe0af8efe9e87 0x1aca7a2c5d10be9 0x80c0fe8f479dfe) (w 0xd2c6bb8f4306de 0x1abc38e87071822 0x2cb449f4f498cfa 0x3d2e1a7872d1496))) (q (q (w 0x15cc2968b7b1285 0x3d2c047880f039a 0xd3c4e887e11282 0x3c3c78988b1119a) (w 0x3d2e4a488e71e72 0xdc442c81c518e5 0x3ce478789491e96 0x42c78e4f0f91ce)) (q (w 0x22c479b8f0e9e3b 0x15045c04f0f91ce 0x3ce60e685751b02 0x8f410181fd14ed) (w 0x7341e24f4b846e 0x15cc2a08bdc9e9b 0x2da611f8b689e9f 0x15547a8cb810ae9)))) (q (q (q (w 0x212c3984f538ae6 0x1a446374f558fc2 0x164441893b1226 0x31be46688ff1272) (w 0x2a744a082af16d1 0x193c2d2859f0af2 0x1fc43c982050c4e 0x31bc4734f57919a)) (q (w 0x1a447854c6f9162 0x180431286049e17 0x1bac3e6857d0c4b 0x29da7acc6b30d4a) (w 0x9ec00f828b0122 0x283418583410502 0x81433e87070e3a 0x29e449f83630d22))) (q (q (w 0x24e447f8c6f128e 0x239c46688b100b2 0x3d6e489893b1106 0x3cb27aeceff1821) (w 0x18447694f5f8a9e 0x7c35080c50c06 0x7a413d827f047a 0x2e841868321075a)) (q (w 0x1c747af89450576 0x2fec33e87bf0e0e 0x220c49d8913040a 0x24e434880590cb2) (w 0x21641b0836306be 0x153c5b34ed386ca 0x3d6c769893e9ec3 0x233447388ff18de))))))) (q (q (q (q (q (q (w 0x3c12637cf0f1162 0x9ec14183bf0742 0x1c1c4a0823f069e 0x8145fd867d1476) (w 0x3cd61cd8f349da7 0x3b4e3448ed3127d 0x7a42be86170c01 0x3b4c473457d8f16)) (q (w 0x16478788b1119a 0x3b4e49c894718de 0xaec7adcb691281 0x1a344668f57128a) (w 0x164473893f1286 0x24e47878ed31162 0x16d604985b49da7 0x3d5e12c823704f5))) (q (q (w 0xd7c1a08c7704f5 0x69c1404f63840a 0x8fc7b3cc111ecb 0x1c747b1830d1282) (w 0x251c344867d0e0e 0x3d8e102893900b2 0x7cc7b4c0e105ad 0x1e142f48a9d0c12)) (q (w 0x189c6d98f2d0882 0x31bc78788e71ec6 0x22c44668ed306be 0x19f43838f669ec7) (w 0x3d9c11e8f1c9ecf 0xc347a0831f0d66 0x1c1c38e8f571742 0x244c4a386890cfa)))) (q (q (q (w 0x3dae15d88831276 0x11643d386ed07e5 0x1bb634685a11df2 0x3b1439080ff0679) (w 0x7c37685ab0dce 0x31dc173820504fe 0x2e841868f67047e 0x1c743c987b11eae)) (q (w 0x19f43f889c70e0e 0x3dac31d89430d1a 0x8147b189450576 0x239c441893b1226) (w 0x3c3c32c88b1119a 0x31bc1d5893900b2 0x1e2a376ced306be 0x24fa637c57f0b6a))) (q (q (w 0x244c2da46ed8dda 0x26f457e4ed39106 0xecc6828ed3165a 0xac415c8941047e) (w 0x81434588831276 0xecc79b8b588767 0x2ec440743b3840a 0x26f465c4afd8522)) (q (w 0x1a2c1a08afd04f6 0xd9442c8557040a 0x6ac59643b38766 0x19f44a0823f06a2) (w 0x1c5438e8a4b1476 0x8141d98a0d0e32 0x23fc53c893f0d16 0x22c478786ed128e))))) (q (q (q (q (w 0xd3a1d9c8e7119a 0x2cb637f8a3b1e26 0x1c741a781a70615 0x2d665fd867d1476) (w 0xc2a5d8c1cb1d59 0x6ac0d6834f1532 0x8fc596828116b2 0x203c04781ae835b)) (q (w 0x250479d81ac9533 0x1a1c4a141ad919a 0x3ab20d6c1ad165b 0x24f438e830b1802) (w 0x3c925acc8cd122a 0x19f47958bb50c22 0xd7c79d8b590fb6 0x251c59688cd035a))) (q (q (w 0x3cd415286d8835b 0x20d40e58f31078a 0x233447381ad0656 0x251c3768f0f1162) (w 0x28d424a41ad8766 0x3c4c5af872b1802 0xece4668915127a 0x1256148808f1d29)) (q (w 0x3b2a36cc5111819 0x1b6441a8ead14c2 0x12564668495101e 0xd94796855710b1) (w 0x3cec24a4a6186be 0x250a24aca61119a 0x125624a8b2d8d1e 0x23341918a8d1069)))) (q (q (q (w 0x125647f849511fe 0x2a3648a893d1e4d 0x3ab46098afd0e25 0x21642ab8a8d106a) (w 0x233415d81a906ca 0x56c78488588353 0x2a362ab85728e27 0x2cb40d44afd8386)) (q (w 0x3ca47958c0e8353 0x29140df885906ca 0xaec47f8915127a 0x2d6638988cd128a) (w 0x9ec2da823703d1 0x6cc0da83050216 0x1cb43978a4b0d5a 0x19ec1d783b116be))) (q (q (w 0xc8c41a871316b2 0x25140d483210636 0x220c49d8913092a 0x3c3c45888cd11ce) (w 0x6a647f81ad0dda 0x2a74304848105ad 0x154c796839b0f0a 0x24f43138a8b1702)) (q (w 0x6b43768f0f122a 0x3cdc41343af8352 0xecc1af8c191d5a 0xec678988cd0576) (w 0x2f243568ead1531 0x2d7c2a1872f1802 0x3c4c4668915127a 0xc341028f588767)))))) (q (q (q (q (q (w 0x1efc51a823f046e 0x6bc36e86df163a 0x125615d808f052a 0x125440781cd08dd) (w 0x306441a8ead064e 0xec41d9835f05ce 0x2454441893d1276 0x23344a1863b0cb2)) (q (w 0x6a41d789451e26 0x3c3c45888e7035a 0x27ec13e41a98dda 0x250c1498cbe835b) (w 0x22c449c869100b2 0x13ca1d7c94911ce 0x172a1d8c6e90eee 0x8fc2e88dd316de))) (q (q (w 0xa4c1db87390f3a 0xd2a1d9c69106ce 0x31c68f4495847e 0x250a279c34f0696) (w 0x23fa374c8b11a8a 0xbd461f43af875e 0x31e41a646ed9b7e 0x1dde1af87ea8e27)) (q (w 0x3402413c11b145d 0x27ee5458e9f082e 0x18cc2e084170ca1 0x2c760f78a9999b6) (w 0x7cc31982f11b75 0x227644e89f496b3 0x203a5b7c2c9193d 0x323c2f14c9f811e)))) (q (q (q (w 0x114c22c820e991f 0x32fe78288e6841f 0x1faa66dc1bb0345 0x1f441074d018526) (w 0xa4c34889c70e72 0x347e20f8450841f 0x1a9415f87cd0c49 0x9ec10e805f166a)) (q (w 0x292c1dc85cd140e 0x1fcc39c8b610f7e 0x25142bd89c717f6 0x8fc441893b1226) (w 0xd941b088591ebe 0x196449f87eb06c6 0x25044a182930c76 0x3a563198dba9ba7))) (q (q (w 0x15ec5fd8b610b99 0x244c10789429da7 0x6a417f88831276 0x239c4a3893900b2) (w 0x3cfa107c9411162 0x1faa77cc6a50f36 0x24e445886911e7a 0x3c161af88ff00b2)) (q (w 0x22c47828dd311cd 0x24e43488059041e 0x20d2107c3af11fe 0x3d4a1d7c337037e) (w 0x15142b64f058386 0x3c4e59486649e1f 0x2162792c5b51a09 0x1f946e04f2786ca))))) (q (q (q (q (w 0x37c23f2c68b0b4e 0x2d2c2b64f298c66 0x3c9a79bcbb51e63 0x20d41db8a45037e) (w 0x1edc3dd83370e86 0xa4c48a893d1b86 0x291678b8e488f77 0x150c48a893d1872)) (q (w 0x3cee0e4884a9e4f 0x23fc47386e91291 0x7ec07d83168dd3 0x6ac50f4f57836e) (w 0x22c44a0823f140e 0x6ae66b8739137a 0x250c0d582931161 0x23fc47389490dd2))) (q (q (w 0x173c2ab86748357 0x1fac704835f10b2 0x251c345893f0f76 0x83c47f89431162) (w 0x374a374c8e70356 0x22c44a1868f0eee 0x6ac47f88e70dd2 0x1dde79e88b08dd3)) (q (w 0x15ca374c6e911fe 0x7fc2794dd38392 0x26d413d857b0c8e 0x1cf44de89d1190a) (w 0xd7c30883b70e72 0x173c2ea86750cde 0x24ec49f85a70f76 0x8fc33d81a905fe)))) (q (q (q (w 0x25044a185431162 0x23fc10781ab0dd2 0x1c5c13d47bb91ce 0x1cfc4de8c8515c2) (w 0x1c5e11f83b70e72 0x173c38b8a611489 0x3c9c458893f1282 0x251c2a18915127a)) (q (w 0x23fc47389430f76 0x1ba433d81ab041e 0x281a0d5c8ff0eee 0x3c32107c23f158e) (w 0x6ac1e083c5054a 0xf141528f348dd3 0x21aa38bc1ab0782 0x213a3bbc8670c26))) (q (q (w 0x283c16247bb864a 0x2916017814e941f 0x58a530c45f1311 0x1daa368c69b0da2) (w 0x32423881630da6 0xf241e684bc82c7 0x7740638a0e88e3 0x1dae14d83b88da7)) (q (w 0x2fb43dc4a0f8642 0x391c1c24ac7822a 0x32166958314870b 0x19524cfc08f133d) (w 0x23c56b4d2b8b76 0x267e148899e9c8f 0x207a786c08f0ff9 0x117c4324f2789ba)))))))))) (q (q (q (q (q (w 0x14620d80509e7b 0x3d7e67e825f174d 0x15a422f84dd130d 0x3d9e0478f269ec7) (w 0x19427b5c4a71ce9 0x1ce45754f6d9a2e 0x1a044a94aeb938e 0x128420b85149edf)) (q (w 0xfaa250c6510c9e 0x441274f718106 0x2c84627882a9ee7 0x2c845be882e989f) (w 0x7e40078e9a96fb 0x3dd672d87509d37 0x9fa7bbc08f1035 0x2b444b44f79811e))) (q (q (w 0x223644683569ef7 0x20126ccc9691b31 0xc4a7bec81f064a 0x12ac07c4f7f83c2) (w 0x12ac56640d181a2 0x21941bd89889f03 0x14d429887509f07 0x291652282149f0b)) (q (w 0x3ec6afcd5f062d 0x23c7c3cad70cfa 0xabc4ff8be09f13 0x1c4e3898be093ff) (w 0x30427c5c2af181d 0x3e2c6424f8d847e 0x16243224c8586ca 0xd1413e4f8b8b1a)))) (q (q (q (w 0x3e4604080b09f1f 0x68a0b2c16902c9 0x25c0584f938102 0x27d47c14f9580fe) (w 0x38ec7474f97876a 0x2e4c7764e8f801e 0x2400980169f33 0x3e6e11888b2802f)) (q (w 0x3dfa1d1c3a31f25 0x9d43eb4f9383ca 0x2c9659289809f3b 0x3e7e0ed81d90501) (w 0x302a7d0c40b1a45 0xc327d1c68b0526 0x1a3c6804aff95fe 0x39d673a86509a03))) (q (q (w 0x2e327d2c04b0295 0xb341ac4fa783f6 0xe3e1c78884859b 0x38723ddc7bb10d1) (w 0x1d4a7d4cd33064a 0x3eae00780090026 0x1d3a7d6c54f0ce9 0x3ebe00780090026)) (q (w 0x225c4b1892913a9 0x1fe611587f89f63 0xcf27d9c08908a1 0xabc1864a85950a) (w 0x292c5034fb586ae 0x13327dcc6e11f6f 0x97c74d44cd89a6 0x3ef61028e0e9f77))))) (q (q (q (w 0x23da7dfc38d0ed1 0x3f0647788f31ca6 0x3f0e1cf839b1c71 0x3f160f9839b1b75) (w 0x263c434815b15d1 0x1a0c4c44fc791ee 0x8fc4be4fc98d1a 0x56c3eb4fcb91e6)) (q (w 0x48c64c8e249f9b 0x7bc0f982a89933 0x2d065a088f29f9f 0xa54403815b0ff9) (w 0x45465b4fd19b22 0x3f561c48ee29fa7 0x203a7ebc147062d 0x25947d74fd99c8e))) (q (q (w 0x3f6e27788f69f5f 0x346a7abcf5704fd 0x2a2471d8e9b9d36 0x5e40a80169fbb) (w 0x263a40ac08f100d 0x20b27efc84709de 0x14dc4344fdb9fb6 0x3f8e04781b69fc3)) (w 0x3f9642384df1291 0x3eba6eecddd1279 0x3f844c74fe78546 0x1fc3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,810742502202146832),(21,60452784991338113027678348),(24,7969889740291080093831),(26,12282093703),(27,118211594018951),(33,3122240455364105195389349438561857214248787978),(40,1049431081818857606),(43,309515236545801054768156917789),(44,1835103),(51,126033247002113479417102347),(66,544755278406032920444406988938),(74,163421989087055435124835434502),(94,106114684526737),(102,127242468005662085500534803),(104,1103480875222524053),(116,7564074890814469292171),(150,117659959230615),(151,1026919683100868776),(177,34457485285851971472023562),(178,7896048723000072126550),(199,121508115734677),(205,121508719665298),(212,117660227911766),(213,117660630597718),(214,1292559484488859662),(235,80273610948643),(240,873790146729820294),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(244,14905419600110310195234),(245,873791246241448070),(252,107214464712872),(261,10846928735012546469894),(262,10847144907794660253719),(263,32340979549718945017839630),(265,12885680192),(266,11275657350),(267,8412728726839155589314),(289,770094),(290,2028392006581302911773276692037642),(291,10994736874783114616842),(292,10994736881380184383498),(294,12483657899),(295,11544125578),(341,12886352016),(342,9298023808193931870364),(352,14757656497436332810258),(353,11289920813158069854226),(354,11289920815357093109778),(358,1094478076094881946),(363,837769598330101906),(364,1089973376620331187),(365,1089971177462849682),(366,1089973376486105234),(379,14362075182),(419,7505387856700126030729720984199195),(450,2515266397298923014271456770277404),(455,64684505060910222651138134),(465,76472675437228434505547921),(471,557137701150329229767650844729),(472,2434136767347830231678982132613144),(473,2535581007247792759327058047754287),(483,80273610948675),(493,14794739153262386675778),(495,138555110088899),(504,139104932790453),(505,1468220762355195910),(506,252561531298705554139634548742),(511,117661167575174),(519,13282160193960348950568),(528,181424519471114),(531,1013425378637856907),(535,1630361895557636173),(549,1026944424931295426),(558,122407908650548009623896081),(567,9335174022963675021472),(568,1540282755446235158),(571,68916704768357243050016915),(577,1089988771796639890),(586,11585037196439035723823),(587,130568268577384601418874900),(592,9187577550176570228888),(601,1094493471136882835),(612,1013430876867551383),(614,968382781602865235),(624,4192710258614144095408718211193115768867061794),(633,52174511276858908223245567086349860904),(634,1013422079767216174),(635,9187505488733838868674),(636,8412692696941886718105),(641,16980385952),(644,2535581007851665260734022372622370),(651,1139544858761240749),(670,307039356319737415769300418588),(680,9335079445721964413122),(684,9335079443521531822237),(699,1013430876934217881),(702,549957784193497929607120731413282958934050),(703,194621209362531),(704,194621209395299),(705,130872971751863002314694698),(730,14942159963120948363279),(731,2434149150677748454006948261855266),(732,13282196226605859799080),(734,136355079970966),(735,16644907176),(736,15638003880),(751,2271899778577775211286597128749090),(752,13429788191944845393964),(753,13429788193594314162220),(755,16913375436),(756,15906472108),(784,13724918087124272185396),(785,13724936101522781667380),(786,921139219441970303187357696050),(789,1121529912374952103),(790,1139544311555875029),(792,76473745596115677668245698),(794,1117027414004367540),(795,1135041812513849524),(796,1135043461982617780),(830,28992077918),(841,122106267599560895718228032),(842,14351864145614343323654),(843,106115489964203),(844,14499438098204019736582),(845,14647012050793696149510),(846,121506236194840),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,20771479611374824904953459660200058906),(852,20106865613482366968483541731550371862),(853,136903694622889),(854,3514655),(855,3547451),(856,20106865613482366968483541180318138385),(857,14315123789751604543522),(858,837768498281513018),(859,9298023808193931911324),(861,3481873),(862,14499591230488700059682),(863,14647165183078376472610),(866,3350805),(869,3449113),(870,3514649),(871,3547417),(872,163425615864559321056148537350),(873,282270278373146871828672757766),(874,3416349),(876,136904298406033),(877,3383583),(881,136905573982361),(882,3547423),(883,14794739135668052885538),(884,7896044221049846505558),(885,3187043),(886,9298280542513038516391),(887,10884029392041627942946),(888,14765211787),(889,3186987),(891,3219787),(892,2150183021712667094620374800023562),(894,8412728729038313152706),(897,3468199578132176617486),(899,3547439),(900,2271877479334687806636249575604240),(902,3186995),(903,1666430276136091730),(905,777512789619252960954618716186),(907,9335016373882610393174),(910,3547447),(911,2028399433919380983149711151349784),(914,3350841),(915,20106865603576428544311360690059599886),(916,6288294749438710112992674367979542),(920,14020088512500852293692),(922,3350845),(923,80273610948709),(928,29319919527920163474604080),(929,3547457),(930,14647165200672710262850),(931,2028448957264014187361744988487686),(932,14942313105852063088706),(933,80273610948710),(934,1089951383434608754),(935,80273610948720),(936,15052993570294320398402),(937,702641815480746012),(940,3187019),(941,1116972981198831736),(948,9335169527058145902764),(949,11806492703664302792721),(950,80273610948714),(951,3383639),(952,3449175),(953,3514711),(954,133605831188693),(955,9298248970029465772060),(956,3468240117676453863438),(958,11806479192865622130736),(960,316941969976585270539126980630),(961,3514721),(962,227),(964,136355885244595),(966,282281160255261575416230772770),(967,7084297404314104045593),(968,38688024552122086167093270),(969,3449191),(970,684627416971264024),(971,873796744135131270),(974,3383659),(975,114852675792886373519163437),(977,105560834596928),(981,517250467903347459517702984790224400875586),(983,136355885326525),(987,316949224232551298954036707375),(988,157236001693722),(989,9150404801458388541468),(990,13688047119174080364604),(991,3416435),(992,287236849716500806075570118703),(994,896344759033901351275193958474),(999,576509136654090295),(1002,118211594076295),(1003,4722789854223926640666),(1006,122408203798455938494070850),(1007,9298276039463032750258),(1009,1950089428668301334),(1010,7627097171416228316220263823319101),(1013,576512433712496688),(1014,3383667),(1015,309521584107542002496432750657),(1016,28186771550),(1017,28455207006),(1018,133605160050889),(1019,11622025295916583190588),(1020,1368201),(1024,114852565094406983399596124),(1025,1089988771796639923),(1034,837748699420811279),(1043,64684283546847403920375894),(1061,15100805213),(1078,38690090848692412147572792),(1079,15200693644017212915800),(1081,819735405792378934),(1083,837749804301860922),(1085,136904768684149),(1087,34714767393885933500583382057903757640672481845282),(1088,2454431560583041301546289728946210),(1090,963869287847886934),(1092,1008886590141939808),(1094,103366643826860),(1096,1094477526070411402),(1098,102816283836554),(1100,14161502355),(1102,4722875441308947120175),(1104,13557153863),(1106,1135006073687965820),(1111,1135041812513890484),(1113,1135044011537268916),(1115,136904768463029),(1167,133605831139506),(1169,18777373921608059592012769921887248418),(1224,133605160050886),(1225,1008885488952279089),(1226,105562780868657),(1227,196819561537603),(1228,196819561537571),(1229,1360113478899417105),(1230,3383655),(1231,38689094508320955268513809),(1232,176477924704278),(1233,16624574910307145563291670),(1234,1117015860474355808),(1235,1117015863091576921),(1236,563001634830286877),(1237,1117015863091658841),(1238,94017909022854),(1239,1950155954020950072),(1240,38689094508318756245258257),(1241,103366643826715),(1242,3449209),(1243,36574175471422335386845231),(1244,3088753),(1245,316949224343141665562605830158),(1246,3383599),(1247,38690090848697360352739384),(1248,316949224343182218854402818104),(1249,13872496542763753201752),(1250,2892063),(1251,27717009502),(1252,38690090808156164995727385),(1253,4722911482202540408888),(1254,23690477662),(1255,316949223900487379383126261798),(1256,3383611),(1257,9664512097),(1258,2028448957264014187371642338213922),(1259,3481959),(1260,38689869460746878073749542),(1261,4722911475605470642232),(1262,4464634545523806421080),(1263,1360181098931675174),(1264,2535588437305695620888026249879581),(1265,79172421369953),(1266,3023207),(1267,24764219486),(1268,11142297321521979711530),(1269,136349106503777),(1270,136354475409528),(1271,133603213631638),(1272,316946806196426584322304425998),(1273,1094478076094898346),(1274,11806492730053185962031),(1275,28723642462),(1276,75264561522086766211317954),(1277,139104933011633),(1278,702623118883528763),(1279,10552361820574678671389),(1280,100617260548135),(1281,108205613165563492789141574),(1282,864770300876431424),(1283,11142315338119512449038),(1284,8965991420966902775942),(1285,282280554095039643588122443794),(1286,11437526296992653131814),(1287,11806492703664235683857),(1288,14020088512500382261301),(1289,13577348635934796931113),(1290,109962371203209),(1291,309521583996834513706558095408),(1292,166582320054286),(1293,1288082823433101326),(1294,139104596893867),(1295,4611978784841981575194),(1296,1891538234929102862),(1297,725165861937872960),(1298,995401079087431744),(1299,247617025508219547944967749660),(1300,136904768675993),(1301,1139547611231568050),(1302,123708548317337),(1303,963850593868234838),(1304,13688060632172052840508),(1305,1121520015226888345),(1306,3449143),(1307,3121473),(1308,86322065752122),(1309,3416379),(1310,2580767),(1311,1134987379708313724),(1312,864771402066083904),(1313,9298028310144358809756),(1314,7969750136399414345876),(1315,139104597278924),(1316,16980222106),(1317,3481903),(1318,1914056233065955342),(1319,1445681871819423758),(1320,1860013037537509390),(1321,138552827412575),(1322,107214867234971),(1323,106115020251296),(1324,1802435),(1325,3383607),(1326,133605831139509),(1327,16616688737389691836617105506075492358),(1328,138546787393553),(1329,199018786103370),(1330,2810167),(1331,1292563883072208918),(1332,16980418780),(1333,2810143),(1334,3468384250458058186778),(1335,62478746394127924395127306217507848288),(1336,2547999),(1337,20335034462),(1338,38689426680315922522431502),(1339,16616688732438838669006218255830958086),(1340,9150548936445525671993),(1341,1139536064882999490),(1342,9150593984536427307062),(1343,3416445),(1344,16309330098),(1345,9150593972441799458873),(1346,2434136759790973803798492227059736),(1347,14315123807345938333762),(1348,16980418748),(1349,139104933011672),(1350,139103321718941),(1351,106115422896301),(1352,1139516821147631770),(1353,118761685434515),(1354,6752183951195412414550),(1355,14430003350),(1356,139104932503720),(1357,18136064257745605194104854),(1358,1139547611231699122),(1359,38688024574640084908032014),(1360,4464359791306752598030),(1361,1139547611231748312),(1362,136352327802993),(1363,138555109933185),(1364,16644833409),(1365,15369683039),(1366,136904768757975),(1367,103916131229862),(1368,396364600662237198),(1369,1013428676367556761),(1370,14765670539),(1371,14362894431),(1372,1134992872366907451),(1373,837755299443515453),(1374,7969961822627082592394),(1375,1134992875118403645),(1376,13208413754460270542886),(1377,136353804124255),(1378,8966135551548611543186),(1379,391843957598208026),(1380,1008869545362612320),(1381,1008908577555210283),(1382,116560246309013),(1383,67707852753721205614714937),(1384,16309330130),(1385,3468204084480583057422),(1386,102265051201563),(1387,70375052591118),(1388,869297544702107826),(1389,2040037),(1390,102816619348115),(1391,102816619372691),(1392,3481969),(1393,118761685434503),(1394,309521584070648513799190675530),(1395,8620303888645783627377463232553007),(1396,94905289007684416478355482),(1397,4722789856972504424465),(1398,255044362479333145473217339406),(1399,3449203),(1400,8264983606673286561936),(1401,7932847631706153353351),(1402,118761685803158),(1403,1670866251771330582),(1404,103366642786347),(1405,123157516566545),(1406,139103321694353),(1407,16624574905800796888285198),(1408,557133773543498658208816439354),(1409,2028404384168011861222355525255174),(1410,2170465435547780508135207559380998),(1411,118211795402887),(1412,13872496542762679066649),(1413,1116998267818156087),(1414,1630414672786972770),(1415,38688024574640084908064782),(1416,76169189473096983328071694),(1417,100615380688935),(1418,1697955469567909910),(1419,75263601827462591728287792),(1420,13651153631026661179442),(1421,73147133372170714242826386),(1422,16980582581),(1423,9298167940976341516444),(1424,1116976274834137143),(1425,12215189671),(1426,136351925076011),(1427,1414163272303001629),(1428,136903694131305),(1429,8929061901821495361670),(1430,117656401920065),(1431,13208332681418425950255),(1432,309519165923766777377276010522),(1433,114852675792886373586575389),(1434,2089335797133173826439968242941962),(1435,11806492734451232464944),(1436,113643491664804369251631160),(1437,83572548182040),(1438,139102985822317),(1439,13651113095330943262802),(1440,837748699420827695),(1441,64684652517760971987230806),(1442,9335079437474352136386),(1443,1876088),(1444,11031603344631304355874),(1445,1117027414004408500),(1446,1139531664621740211),(1447,8356969316130658788217708012601392),(1448,30226318708690562383929350),(1449,139100838338653),(1450,120960373448851),(1451,851282596369686674),(1452,139104932503731),(1453,3481963),(1454,1878064824006098994),(1455,11585073225236054728730),(1456,3416427),(1457,1103514963975757970),(1458,13355960682153647882282),(1459,139102986403949),(1460,38689574254271261716135983),(1461,133048558166033),(1462,1597594),(1463,1139544311555612853),(1464,16980386008),(1465,8006792248282808721548),(1466,1139544860908855483),(1467,9664208945),(1468,79169199677487),(1469,14020088508102268911676),(1470,1116998270905163831),(1471,8412728725739308417174),(1472,9187505493132019597506),(1473,118761685852310),(1474,123709488177302),(1475,123623216985055448723996682),(1476,7084387452663326171179),(1477,1026937276897755330),(1478,4722789847626051567654),(1479,7084252354570109820987),(1480,133605092835482),(1481,123617277192009961460531234),(1482,8412728726289198416066),(1483,118211594215559),(1484,8412710711340798935190),(1485,8412728729038313029826),(1486,13758939278),(1487,13557358727),(1488,11437499272096421175334),(1489,70125667395848190443806784),(1490,1094477526070542490),(1491,869297544030929050),(1492,12953428128),(1493,9335169527061367455961),(1494,9039899997201130422428),(1495,133605160050838),(1496,8301998709604642725911),(1497,133605831123098),(1498,139104597319868),(1499,118211594494102),(1500,819734300642893839),(1501,100065222246415),(1502,8154384215269987958920),(1503,2150183023526277184971203076702218),(1504,14094540954),(1505,851278746333962378),(1506,157236001456153),(1507,1094498968359362743),(1508,123709823656081),(1509,4612231017210527285304),(1510,576514084926357592),(1511,1292566082363932698),(1512,1121520016703504534),(1513,3468240117676453838862),(1514,9335147001364232749195),(1515,13356005721448725102666),(1516,7342524800849396482188),(1517,106115489833113),(1518,8412728726838417309849),(1519,134702725243050),(1520,1288081174434127894),(1521,1414166021082071069),(1522,1099011914909311159),(1523,123708816728209),(1524,70375052623894),(1525,102815746965565),(1526,1292563883072307222),(1527,544983389170769934),(1528,106390195037559124554121241),(1529,106114214789265),(1530,995365892903387224),(1531,11879637126),(1532,139101174235293),(1533,27918336094),(1534,4612231017210527318076),(1535,78623672090646),(1536,9335079445720152416409),(1537,4722929486155689426973),(1538,4722929496601989464156),(1539,100616656593031),(1540,106115422724249),(1541,4722911470105966075952),(1542,123709554892945),(1543,4722789854223926706202),(1544,4722789853673566847002),(1545,4722789852024635015190),(1546,38690090763120168722120729),(1547,118761685926023),(1548,123708011675801),(1549,15101296729),(1550,1950088878576943126),(1551,16712007769),(1552,118211594469465),(1553,136904298954967),(1554,12282380456),(1555,123616834470152191827386402),(1556,130307229155533),(1557,16711876725),(1558,13208413754460270772294),(1559,136905573966035),(1560,14161469587),(1561,1396163716999209010),(1562,316950433269073898775002185776),(1563,73450582312183786861117594),(1564,1139547611231781084),(1565,972895731106103367),(1566,8412625134700467560602),(1567,9298280542513038524583),(1568,100065222598710),(1569,13208377723464228552774),(1570,9298276039463033012434),(1571,563001634830377008),(1572,16712106073),(1573,115462278439051),(1574,9187577552375861838018),(1575,1116992773347090489),(1576,15101239456),(1577,869297544366366874),(1578,76473561164708137047490754),(1579,11806425149669825175577),(1580,2535600816102142132265419658395682),(1581,145657470096019569166547312004427082432546),(1582,1139540462862344379),(1583,29922832695026112912244742),(1584,1139531665762771132),(1585,120960373383315),(1586,100617260769449),(1587,103371274567829975963230230),(1588,8117143904867458932761),(1589,136904298913997),(1590,106114147680400),(1591,282281160218219465731658104847),(1592,12953321521),(1593,12953321533),(1594,139102516641946),(1595,12953550897),(1596,12281339927),(1597,128107534688406),(1598,2271889873848535090615370251567138),(1599,123157517303862),(1600,576512435188604942),(1601,14765604891),(1602,55313079037226257448411162),(1603,9335169527061367455956),(1604,103366643630131),(1605,106115489857585),(1606,13355960682703672369226),(1607,2515296122368525333366585419956258),(1608,4192714342501109059612010883309064809450373186),(1609,13651153627726985224245),(1610,15385161086953331720284),(1611,114852675792886373922201692),(1612,65289927314005407328051336),(1613,7627107077052457967525339046019156),(1614,972895730301067417),(1615,963849490866233359),(1616,1544798451580682290),(1617,15089733922307694616582),(1618,1378133375638200343),(1619,8929061901823508881577),(1620,1139513522008572042),(1621,1139516821147566234),(1622,106390195055573523063570461),(1623,1089975025887764626),(1624,8929066404872709161106),(1625,68916704772860842610278535),(1626,9335115471767922434203),(1627,1396214294534086678),(1628,1855553419583356976),(1629,1089992070465749194),(1630,123709823656093),(1631,963872585308356635),(1632,316950433453469274220672852028),(1633,11879669915),(1634,846779546229678251),(1635,1666447872617250931),(1636,133603213631654),(1637,13761721467540317995042),(1638,1026942224498704541),(1639,9187505488733100589209),(1640,9298280542512233480372),(1641,11806492736650255753272),(1642,133605428011155),(1643,1441220604597854256),(1644,1139540462862344349),(1645,66497856761726133561598092),(1646,1139547609687875765),(1647,8929070911221921120426),(1648,4722888963654916227154),(1649,1135041812513849533),(1650,85220741857302),(1651,7969754636150751019153),(1652,1441220608355999797),(1653,15101263965),(1654,9298280542512233480392),(1655,133605830836371),(1656,139104597278893),(1657,1288081174165667865),(1658,15906521293),(1659,76473745663674070997852354),(1660,117269494144196338226946082),(1661,1094478076094898330),(1662,106115422879917),(1663,133603213631656),(1664,508958439301939247),(1665,11806492703664504217625),(1666,122105197422654854925770786),(1667,1089992070465749197),(1668,13208765036330985783399),(1669,16711876713),(1670,80274080784430),(1671,921139219441970303187357958226),(1672,133055672664269),(1673,102816485294234),(1674,136903627784393),(1675,134706416558269),(1676,13208413748962376736809),(1677,1139516821147631786),(1678,157236001693710),(1679,13288718411),(1680,106115489833105),(1681,297140974714950986839901093940),(1682,1026942225639629000),(1683,139101174456480),(1684,4237315833064303522959802078134545244209348674),(1685,136903694819497),(1686,1094493471136735379),(1687,1121529913046376658),(1688,1121529913046393045),(1689,819754099772031030),(1690,1914089222441812010),(1691,139100771664029),(1692,133605831155925),(1693,1139544860908757171),(1694,14765605011),(1695,106115020095645),(1696,1094478076094660755),(1697,68917073626653331433922705),(1698,4612194976866689835055),(1699,139102986313901),(1700,15532703509397612847192),(1701,819735406262214710),(1702,73450582312183234219262006),(1703,103366643761299),(1704,8744666513181148037259),(1705,8929061901821495361679),(1706,1121515068901105814),(1707,113643749973274493660758072),(1708,1414234190802927642),(1709,118211057164423),(1710,9335079437474217869466),(1711,15975704609030874193934),(1712,7453178238195995861035),(1713,73147908202978552159813771),(1714,1103514961828012178),(1715,12212194965348715659298),(1716,13557252189),(1717,1089992620221554834),(1718,1008906378531954727),(1719,7895891077217273782329),(1720,14462490573459618586630),(1721,1360178899908419626),(1722,136904768692437),(1723,11585118260682304167978),(1724,14496825439),(1725,33853612730416107618893890),(1726,1139531665762648237),(1727,109412029912708484048576559),(1728,14765260895),(1729,128107467563142),(1730,114852675792886373922201660),(1731,119311374540934),(1732,16616688715103144019930474951534026758),(1733,13651113095330943262770),(1734,4722789847075960176654),(1735,1540279456911474743),(1736,102265051283483),(1737,3468379729814993911822),(1738,138547123159105),(1739,4612109392530448465962),(1740,1089970077414260850),(1741,102265051635847),(1742,9335169527061367193780),(1743,864790096045736000),(1744,1008911879311859776),(1745,76473487157030168680571050),(1746,139104596877450),(1747,85771571437596),(1748,102264245854266),(1749,9664544865),(1750,1089939837421527146),(1751,9298248963432396005392),(1752,73146911988722732079726738),(1753,1139547611231781052),(1754,819718361281486902),(1755,684626315781611544),(1756,106115422920864),(1757,139104597016748),(1758,7969961829223346929810),(1759,16712106151),(1760,111225898316026438285582384),(1761,111225640025577860217970735),(1762,123709555220625),(1763,139101174456496),(1764,12064621012759039246370),(1765,914332989407846546),(1766,436900847076180033),(1767,53332488683585),(1768,120960373448861),(1769,123709823328401),(1770,13355929156955920621615),(1771,3579091724402445123609),(1772,9150422813659485626426),(1773,9150404799260976144438),(1774,125909115519065),(1775,1117015863091470423),(1776,1117015867252736089),(1777,134704335896755),(1778,8302007716250248806464),(1779,9187451444436852465814),(1780,1008889886528970839),(1781,8929233021562488823895),(1782,16309174450),(1783,139101174366381),(1784,1089973376687440038),(1785,8412728719690920362137),(1786,14094123101),(1787,918845935957803149),(1788,819740898048262171),(1789,15100805277),(1790,68917073748269213271957657),(1791,7969808679346547925128),(1792,616555801939071663091001532552),(1793,106115020071065),(1794,106114214731921),(1795,1835054),(1796,4722789856972705759261),(1797,15906472107),(1798,18112759891526742782501747786997104674),(1799,13208386729564038815782),(1800,8929061900174174257319),(1801,111064164450439),(1802,68915413320611904489668742),(1803,1135043453861634153),(1804,1117025756146180201),(1805,136347026014313),(1806,1116991675178483832),(1807,9298249001915302977622),(1808,846779545692528779),(1809,846779546229465235),(1810,118209782366361),(1811,1135043461848137906),(1812,68917073748281861346967709),(1813,123708011675793),(1814,114856254618869258408329276),(1815,2535581007851665233704727221649425),(1816,1000293334364073782189368819741),(1817,133603213631665),(1818,1135043461781430389),(1819,76171477310752275358351477),(1820,124806650757288),(1821,8412557571359201657000),(1822,564559297457987292910505246854),(1823,8412526040113757872262),(1824,1135041812513841332),(1825,2535585960821596911723025896276018),(1826,1135040155125457008),(1827,576512432504225809),(1828,9187505493132220924098),(1829,9187505493132220915906),(1830,9150675031733708955702),(1831,9150548930945954291766),(1832,76171514217785309808754888),(1833,113643749955257346237980728),(1834,1094498966211616915),(1835,134156727894231),(1836,133605160050823),(1837,15089733908563463725062),(1838,120959836577949),(1839,106115489800337),(1840,68915671624569631903293594),(1841,68915893003520062491336849),(1842,842270998262898835),(1843,109413689245831),(1844,133603213631623),(1845,8412557571358731853959),(1846,9335169510015715664027),(1847,102816283967549),(1848,15906521260),(1849,9187491977930661314694),(1850,76171514087164425658622131),(1851,846779546565165203),(1852,9335169527058145902769),(1853,76473708765663080551506100),(1854,2028374673607142817089751238328326),(1855,14094123083),(1856,118209782366355),(1857,10335526995),(1858,73450582447309368270971031),(1859,118209782268039),(1860,20771641890461717504352015853178814511),(1861,123708011577497),(1862,11437499272096421175318),(1863,626466575550026989830371754123),(1864,133605092581515),(1865,117657945497624),(1866,1139547607540342956),(1867,810742502202212376),(1868,98967590600810),(1869,626466575771405937512113602728),(1870,15385287152004944511023),(1871,139104933011688),(1872,1139544861982597307),(1873,837732759723499571),(1874,117657945169943),(1875,837769589873303595),(1876,1008905284121591904),(1877,963872585039691799),(1878,117659959230487),(1879,684577383084515351),(1880,98967590600806),(1881,139101174407328),(1882,1630433370859986986),(1883,79171951124495),(1884,648550785088839695),(1885,1116992771199459367),(1886,1094500068206264470),(1887,1094502817858248858),(1888,233104854622302),(1889,1396163716999208998),(1890,3367548648892260790728930442054176270729756678),(1891,10551960980966120595481),(1892,11806492730053185994799),(1893,11806492703664571342873),(1894,11437247068317056942099),(1895,14905496164052754554914),(1896,7932973744041330139274),(1897,38689869460746878073782314),(1898,16711983320),(1899,105562780344367),(1900,11142653108091565236238),(1901,16644055105),(1902,109412398870107956040917039),(1903,1099011913835569335),(1904,972895731106341011),(1905,869298093786661009),(1906,1288081173628796945),(1907,122408351372412926619615298),(1908,19940793260981850140194676532354359330),(1909,747805852612901954708832616486),(1910,123315045737123898500644930),(1911,100616455266439),(1912,837770148085809267),(1913,111832575132382713950920786),(1914,123315045795672343192510530),(1915,846779546430816403),(1916,487304290122605574901487157182466651111458),(1917,123617129618052973334986786),(1918,411078048925814595148352666896638757109794),(1919,14351864159359312551942),(1920,136905574064281),(1921,83021718601742),(1922,9187505493130475708561),(1923,4612194984015730294826),(1924,139103321694361),(1925,53330676514872),(1926,702640709861343247),(1927,15101264029),(1928,15101075613),(1929,940909693458729988911014944828),(1930,12953296991),(1931,133056008208589),(1932,114856254618867608335507516),(1933,28411970635968100255842318),(1934,14351864157160289263626),(1935,534854781217969166509856063622),(1936,3579091724402713559069),(1937,8412728728487684751513),(1938,2028404388097315963414624241598479),(1939,9150233632238566301712),(1940,76473745672688964753350822),(1941,16980353119),(1942,1139547611231649980),(1943,38689869402176441069002778),(1944,9150688575524651630772),(1945,13872496542763753201720),(1946,9335016377732847435862),(1947,76473708765680674885042356),(1948,75264044999724859420450911),(1949,123705326968925),(1950,85768416755729),(1951,891425031574052344718489354278),(1952,11437526291494759424041),(1953,767614100285683728870908674075),(1954,111225898334040836727963696),(1955,2028404386283927211470834052063238),(1956,174245343079428345645767602044337928880162),(1957,2028404386284037923464322595741730),(1958,123708011577489),(1959,8412728726837745942681),(1960,9187505493131147100320),(1961,9187505493130475733149),(1962,124527661175784642270093372),(1963,91284451742725076630757390),(1964,4125806661722910743014263376384913609589063714),(1965,529877025908745654205073997871),(1966,7890174276882748849167238816874502),(1967,106115422855322),(1968,139100838666349),(1969,871584745780527204254536622097),(1970,11142045112795350130711),(1971,74958713915298335143878671),(1972,950361788171845811),(1973,9298262516566905512115),(1974,1121529362955043005),(1975,123153960378464),(1976,68916594038347704447410317),(1977,13087637675),(1978,2028448957264014187361745726824454),(1979,79172353777679),(1980,1360113478899384337),(1981,15369650290),(1982,9150404794861318774800),(1983,7158160957197448724614),(1984,134702188167317),(1985,1134992875521056829),(1986,123314123386407213708361757),(1987,6752084843410267430926),(1988,6752084843410267430929),(1989,1693423836756484184),(1990,38689574254270711356317722),(1991,91276150149420264703877134),(1992,6383294111765278867592),(1993,873798942822842502),(1994,720662261773983880),(1995,96723363430815398567018543),(1996,20771215915288153484462613428554760226),(1997,9298280542509817274537),(1998,316941062027693322324131659791),(1999,166029410197518),(2000,297140974715045566830390820916),(2001,4464621024277013389359),(2002,6235720156976914792593),(2003,6161789033051561779242),(2004,74960116241692341310070841),(2005,8412526040113757782044),(2006,139104060145821),(2007,98967590600816),(2008,33853022344527157685223464),(2009,13557612559),(2010,93698687838172068329078806),(2011,15680214380252062146574),(2012,10588913015908225900558),(2013,1026919682966642856),(2014,108203104088588605979025455),(2015,76473708765663080484339884),(2016,113648177466575609580175416),(2017,1139535513248047272),(2018,139104597057717),(2019,777502516148277350135245922351),(2020,16912490593),(2021,102262097961003),(2022,4722789854223926640669),(2023,12148154512),(2024,6862891436129948917787),(2025,1396214296614469687),(2026,869297544030847121),(2027,977381735594729625),(2028,64682844588188324319322134),(2029,9150422813660022513722),(2030,626455997486016870419141066920),(2031,9298275989428407902297),(2032,9298275991627162722397),(2033,1288081173628764177),(2034,9298122867041077305433),(2035,7121253957702868148336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea7f4c1051fc5 0x6d47f5cbc5011e 0x3b96772880e9fdb 0x22ca7f7c2a50179) (w 0x7bc11482311992 0x3fce5578df09fe3 0x319a7facb47025d 0x319e3f88be90ee2)) (q (w 0x2f34634c52d18d1 0x3fe60e08ba89fef 0x17027fdc3a11a41 0x3ff674f8a8b082e) (w 0x2a2c69c85bb0a29 0x35c4484fff9d3e 0xc54800c12b001a 0x3fda801c2d11cd2))) (q (q (w 0x3eb40e84ff789be 0xf041df82a304d6 0x26d42488c90a00b 0x169c4ee84590866) (w 0x389a803cbcd0fe2 0x1204095500995b2 0xc4c18a860f0422 0x153c7388674a017)) (q (w 0x36ec1528de303a2 0x40360f683c1077e 0x200a690c38b1a41 0x153c6e8835918ea) (w 0x34e4622480382da 0x2ea45a18858a01f 0xabc164812f00ae 0x24ec4898883184a)))) (q (q (q (w 0x7043744b43927a 0x216422f880f0dd3 0x2d0c80582af00ae 0x24ec47389430f0a) (w 0x2d0e4a488831226 0x1bc02982a30165 0x5cc6cd81d100d2 0x11ec5c88523031a)) (q (w 0x2e2e1e98b8aa023 0xb4c68a8d312022 0x2b4448f812f1752 0x148a698ca5d08f6) (w 0x34e43ba89910892 0x34c4622444988f6 0x159423d87850892 0xefc15281d09a63))) (q (q (w 0x7b40f783a70782 0x6340c983c0a023 0x2e2c23d8b910a46 0x11246228d152022) (w 0x64e23d8ad10f0a 0x34c2224cab50f2d 0x4cc2b28b430326 0x14042e04b439fee)) (q (w 0x40425c5c6510c9e 0x385205ec2a5017a 0x3fe40e083c10732 0x389e0f78e269a63) (w 0x1e145e3847b2005 0xefa5a1c1331686 0x31b415481d10732 0x56c598501183e6))))) (q (q (q (q (w 0x1db43a990138a6e 0x1d4e43b8a3f0e9e 0x15c42c81c11fb1 0x220c489893b11ce) (w 0xbd41e08b8b1292 0xabc06c82dd05e2 0x3ec5a18ff7184a 0x3f1e7e389809717)) (q (w 0x40563748cbf17d1 0x28ec3bf8bf11f8d 0x6cc29686dd0db6 0x1e426281550a46) (w 0x49c3a9842908a2 0x405405680ab0382 0xefc1e0824d2022 0xc3c16e8aaf03e6))) (q (q (w 0x3ec5c58c2501b2 0x2d0c7fb81330aca 0xc5437683168157 0x15c43440ad95b6) (w 0x24c444f896b131e 0x2f2c4c2475391ee 0x1ba442c4b8b9312 0x117c5e6880f0a6e)) (q (w 0x15944a48de11286 0xc5c8088e1097e3 0x4cc0558565062a 0x270c43050119686) (w 0x8fc4c150158eee 0x405429b901791f2 0x1fc45c689b51f96 0xa0c4e687530ad2)))) (q (q (q (w 0x134c1e083bf0382 0xf416e84cf05e2 0xabc0fd8215000e 0x2fc48088315062e) (w 0x3fdc09980ab015a 0x139c3a840ab9686 0x2caa4e6c45308b2 0x2fc66188317007a)) (q (w 0x208440385d11afd 0x35fe40c881b103a 0x23c22f8fcb0501 0x274c3838b611afe) (w 0x159405e867d17f6 0x7bc6f881fb0266 0x2b62055c0ab1686 0x398c67e4ad9858e))) (q (q (w 0x2a3c70a4d7f9c76 0x261a70acd7f0626 0x105c66850119716 0xb1c45985c107c6) (w 0x270c4ae4cd1984a 0x3ebc70e8e3b1c6e 0x36bc4e15019858e 0x406e40f89d31036)) (q (w 0x309480c81f51afd 0x40664e387d119a2 0x944198833903d1 0x258c7d78b8b1dce) (w 0x26244c38929112e 0x406c22f845b15b2 0x2f344e387d12032 0x2e2e0558b4319a2)))))) (q (q (q (q (q (w 0x14a421fc43f1bed 0x2f34044852d0166 0xd5407d81d115ae 0x8cc18b83130716) (w 0x22cc61f83bf078a 0x7b40f785651fe2 0xb4059501983e2 0x10a421181eb010e)) (q (w 0x296429385291862 0x406c15283bf0716 0x2b5c0aa8089011e 0x14b40f680fb17d2) (w 0x40764e387d1179a 0x2a541df83550de1 0xc541088229059e 0x2f34296901d062e))) (q (q (w 0x2ac5c58ff72032 0x2d425c5c1331686 0x172413c85a308a6 0x24c4c0857b0ba2) (w 0x261c4b580fb15ae 0x1fc43c98bfb16c2 0x407e2bd8980a033 0x119c18a82af0c0a)) (q (w 0x2fec3df90190996 0x3f7c6f089a71316 0x4cc2b28cd12033 0x139c26980ab1686) (w 0x3fdc5c584ef09da 0x25ec6c58982a043 0x1f843df8667131a 0xabc6fa89c717f6)))) (q (q (q (w 0xc4c1af8355093a 0x30fc1df86110c6e 0x7bc2698ff10ca2 0x13bc810901903e2) (w 0x2e2c26984e709da 0x4cc2b28b430156 0x3d6c47340ab9fee 0x7e40048e3c893b)) (q (w 0xe6c5a64b43801e 0x40144424b4d85ba 0xd7c24e4b8b9e6a 0x2e2c80582af201a) (w 0x15945c5c78516de 0x3cd61cf90049c7b 0x40343d78a590891 0x2b443138f35025e))) (q (q (w 0x112623d891f1cae 0x112228bc5171b75 0x1e145b78e3d024e 0x2ac7fb81330aca) (w 0x134420885188893 0x18b431385198996 0x1e145c58e5708f6 0x38f63138dbe9717)) (q (w 0x3fdc09985651715 0xefa224c4490156 0x2e2e1898c250452 0x854612800705b9) (w 0x19443198df1045a 0x14c45a84f358caa 0x167c2ce8859040e 0x375440785ed0dd2))))) (q (q (q (q (w 0x2d843c9845f08a6 0x1fc45e6857b08b2 0x250c473894117f6 0x1ba649d8945127e) (w 0xc4c294842903c1 0x4945f48b4d02aa 0x78652c80fb024e 0xc545a68c3118c5)) (q (w 0x14b40f0c1e1169b 0x328a374c6e9179a 0x3ec5f48ad70126 0x1f2c68784670996) (w 0x173421887490ea2 0x15ec5b087bf1baa 0x25ac592898117f6 0x269c4c58931113e))) (q (q (w 0x13bc79a8de11fb6 0x1ba426984e709da 0x1ba632c81330aca 0x1ba2687c1c10341) (w 0x11260558ff70892 0x2f1c132851d18b9 0xd640398785049e 0xe34374c2d113e6)) (q (w 0x402e05584491eb7 0x9ac730818d18b9 0x403671d81d104be 0xc5418b82291c75) (w 0x38ee1c68a891b8e 0x203c15782a51849 0x15ec3df845f0c02 0x24fc4a1894117f6)))) (q (q (q (w 0x38548065019928a 0xf041df8a89184a 0x3dcc6554e15871a 0xe34544818d0ab2) (w 0x10f45ff8450831b 0x130c0c68c5d0bd2 0x8c40e886550a02 0x49470a81ed054a)) (q (w 0x2b642b280fb024e 0x6361c683bf0782 0x40640c690051c75 0x15941df85170c22) (w 0xe3456c8e7b071a 0x11247fb81332016 0x23c10740ab8156 0x3644432881b06e2))) (q (q (w 0x6364c488f312fa 0x117c40390130ff9 0x112422f88208893 0xa0c0e3818d13c6) (w 0x6365ed83bf0782 0x1566701839d1d31 0x83a5ffc0131efd 0x20840ad808f052a)) (q (w 0x112622488f910d6 0x3e9a70acb690d69 0x9ac1544f73847e 0x258c02b88649eff) (w 0x26244798929112e 0x3fde1d383bc9f4f 0x3dca802ccbf1dc9 0x37c435a8e990506))))))) (q (q (q (q (q (q (w 0x380c5ed839d078a 0x34fc74b4f73837a 0x1b7451d8ae8a017 0x3f3c17c83bea01b) (w 0x2b6c61f8df0a027 0x40861788c24a033 0xc5c01e80e11655 0x48c71284cf0996)) (q (w 0x40961fe8214a047 0x3262813c03d0429 0x132c18b84750456 0x329c1e244758246) (w 0x1c8422c83daa053 0x276c30e861f0676 0x169c22987d11386 0x27fc02b433b938e))) (q (q (w 0x20c441288391046 0x3fe405e900a80af 0xa947fb40bd8382 0x37c24ffc1ef03da) (w 0x295c708cc251c22 0x2cea52bc9ff184a 0x159405e8ff78156 0x56c80640bd8156)) (q (w 0x20fc05e882300ae 0x15e055882d108e 0xd7c2ac839d1c29 0x370205ec2af17b6) (w 0x208440c881b0ba2 0x309416480bc8ab3 0x201c5b488189c2b 0x27dc3568fe32017)))) (q (q (q (w 0xc5c18980fb055e 0x2f6c1e2835f0452 0x309270ace15037a 0x380c1e282a5017a) (w 0x322c6e040bd837a 0x271c5b487b106be 0x1ad4452895d0ba2 0x3fd40978faf1d32)) (q (w 0x322e61282af0592 0x380e4778b6912e5 0x3f8e47b8b691301 0x2f602b80bd1c29) (w 0x278c0c6835f0891 0x309415780571f4e 0x23c2ac418d817a 0x1d4c4e38ad70f62))) (q (q (w 0x3ec0a382af0caa 0x8a44e983170626 0xf041df82830462 0x11260f781ed074e) (w 0x63605e8057031a 0xf041e282671915 0x6340e389ff038e 0x362a05ec057017a)) (q (w 0x6364c2897d1c8a 0x36123a9c5d11b59 0x25ec4bb89730c26 0x7bc81449ff92ea) (w 0x2f402b81bd1ee6 0xbc415483be9b5b 0x11246128e1103e6 0x11266d680bd00ae))))) (q (q (q (q (w 0x36b422481c714ad 0x36da02bc057017a 0x2f6c05588411ff6 0x304205ec0570742) (w 0x8fc224cbe918f2 0x208c0ad883f14af 0x36b6055882d017a 0x27ec71e8fd70789)) (q (w 0x2c942244e159516 0x385447b886902b6 0x112602b8dad017a 0x38565e6852d18cd) (w 0x21548034f7389ba 0x2b5656a8d9102b6 0x8fc1af8e5f13c5 0x2b54608834d1f96))) (q (q (w 0x19f43e886af1f16 0xc5415789e3938e 0x196426e8f7301f6 0x15c2fb8dad017a) (w 0x32fc52b4ad58892 0x295e05e8ad51282 0x23bc47384dd200d 0x295c47588e311e6)) (q (w 0x112402b85f70cb2 0x11d481284ce94af 0x278a23ac123062e 0x23ba4f1c5f70cb2) (w 0x23ac47188f3200e 0xabc23a84d313c6 0x2f432c8a571c4a 0x112402b85f71b5a)))) (q (q (q (w 0x11d61528faa8893 0x3fd24f1c1c70e2d 0xf145d4839b0452 0x333c79a4a578782) (w 0x5544348a4916da 0x27dc3568be917c2 0x3d941a84ad5968e 0x295c0e38dab047e)) (q (w 0xc5418b82af03f6 0x1abc3838ad501f6 0x29ec6834a578cfa 0x142c2828513199e) (w 0x295c47288f71e6a 0x36b422480bd168e 0x278c802450b80ae 0x14b407d8b4c93c7))) (q (q (w 0x295e26e8bcd1c2a 0x408c0f084d317e9 0x2f402b8a5713c6 0x142c4fb86ad1b5a) (w 0x8fc5b240578892 0x1e14742862a817b 0x332454783152006 0x2dec41f41e185a2)) (q (w 0xd7c1c588230a6e 0x3fc44e383bf0fc2 0x21140f08cd11082 0x78602b80ab108e) (w 0x389a224c5d11809 0x8b41e281470caa 0x332467f8e33062a 0x15c0f0850b85a2)))))) (q (q (q (q (q (w 0x2d8c7b5852693c7 0xd540a381230ca2 0xefc1e28313062e 0x33440f78ff1187e) (w 0x295e02b8adb15be 0xf041af8b7b1301 0x263c4c389eb038e 0x271c3f08c091fc2)) (q (w 0x78402b89e314ae 0x2a3c7138e9683c3 0x2cea4f1c2d115b2 0x15c1c583c10382) (w 0x112441f4a578156 0x278c42186131082 0x15c52b88230a6e 0x78405588470c76))) (q (q (w 0x295e29b885e93c7 0x142e02b850b13c5 0x3a640978a571001 0x295e6cc88a51f5e) (w 0x6d40478559102d 0xa0c12f8ba702aa 0x295c0fa8cfd1afe 0x27dc3d887e10d5a)) (q (w 0x302461282c7138e 0x784285805713c6 0x407426e8fd894af 0x18ec02b80fb0246) (w 0x142c52b89e303c2 0x2064707881c95ab 0x27fc0c6845f0b4e 0x7ec11483bf06be)))) (q (q (q (w 0x2b5418a8317055e 0x1efc4e387e114ae 0x142c3f8879317f6 0x278c52b8e0503c2) (w 0x142e50c827c83c3 0xf141c3838908e9 0x11d6604885f0782 0x134c07d8a45062d)) (q (w 0x14b40aa8bcd17d2 0x31747508f811956 0xaa47bf8a8f04be 0x7847fb8c091b8e) (w 0x195473c49e380ae 0xe341e08e3b028e 0x332411881ed03de 0x371c4f18ff70452))) (q (q (w 0x3a5a4f1c1e100ae 0x71c15182a515b2 0x2ac6e383c113c6 0x15e0f08057071a) (w 0xf0432a81471c75 0x10a47c940ab871a 0x250a4f1c3d303c3 0x208250cc84109be)) (q (w 0x37a44a04a4594c2 0x20b426f88e694af 0x2b562778db694c3 0x2cee45990130c9d) (w 0x2d363fd84df101d 0x34267fc61313b9 0x164475f40d185f6 0x341e0ec8ece85f7))))) (q (q (q (q (w 0x2f826bfc2a51fcd 0x36471145618ac2 0x30de1638c369b57 0x2cca4fac68f13e9) (w 0x1a1c6e04b338d06 0x16de2c485b69b5b 0x364a122c1db0489 0x162c2ef4d938ac6)) (q (w 0x350e0dd8d428bbf 0x29b26dbc1dd1e95 0x162c6474a6d8ac6 0x11d60e38474991f) (w 0x1eda61ecb6d1879 0x3ce402c47b78d1e 0x7760ee8a769b83 0x200a2afc55f1ec5))) (q (q (w 0x147c1ad4803872e 0x30fe56d8c3e94ef 0x1bb26f4c57b1d11 0x3e2c64846ed95b6) (w 0x302e3458c0a9923 0x6364c3818d12e9 0x38564da845f2035 0xefa711c12f1d35)) (q (w 0x14a2713c39b1f9e 0xa545034e8593c6 0x93a744c9411286 0x14745cc4e9b84be) (w 0x3b3e2e889509d7f 0x187c30e83391c5d 0x38be322864b0bea 0x20444c9808f1ead)))) (q (q (q (w 0xfd279cc1c71e6b 0x12ec049809108da 0x4142d881b70972 0x377c41b89dd0c8a) (w 0x1f444438957122e 0x1dc433e86e5138e 0x1b9479c83f58fe2 0x184c3f9867d1496)) (q (w 0x25544a9805712ae 0x3ce602b893912b2 0x56c41b8a2310b5 0x32044234f4b820a) (w 0x3d5e6d78613011e 0x3d8e4208fe91035 0x27fc7f681791001 0x3d8c70b901512e6))) (q (q (w 0x32060478c8082f3 0x20fa7b2c7fd1046 0x5e27b9c8191902 0x3d5c3228f6313ba) (w 0x19f43e887e10dca 0x32044214179938e 0x2920bcc179103a 0x3f419883391b12)) (q (w 0x2f2c35c81370202 0x23c14a89c71fb2 0x21644a2880f1286 0x2524441893b1226) (w 0x251a0bcc179106a 0x1ae640f88451902 0xd746ec417982f2 0x8d40aa815b055e)))))))) (q (q (q (q (q (q (q (w 0x12c413e8fed0c06 0x2b5c52586e515de 0xa543f9867d0fe2 0x21043fd8613011e) (w 0x138c4118843108e 0x115c7ba8ee49903 0x19f47ec86e50202 0x203c4a184e909e2)) (q (w 0x220c49d891310b2 0x1ae40bc8c81106a 0x7140e681cb02f3 0x5b462944f19e72) (w 0x314e3d783588d73 0x23a423382d11dbe 0x5540ad84b918ce 0x216c4fb8be90ee6))) (q (q (w 0x23c0e088109903 0x20dc0828ad71902 0x15c27889391bc2 0xb440ad88e89bb3) (w 0x3ec3568315036a 0x216c0478ad713ee 0x37640e38a231022 0x376627880570756)) (q (w 0x3b7c63382d118a5 0x12e40478467100e 0x27dc3b986ad036e 0x3ec4f78eaa98a7) (w 0x207c27187fa98cf 0x319c0db8c53011e 0x1ab47f6815502b6 0x7340e589f71eca)))) (q (q (q (w 0x314e2788dd9038a 0x1ab407d89ef2009 0x203c04789f715ae 0x7340e284f118a6) (w 0x2b6473d44f19bb2 0x56c4748c53871a 0x20dc511885b18cf 0xeac56b81b5020a)) (q (w 0x2f126ecc9f70d5a 0x70441b885b18ce 0x37640478811038e 0x15c49c89f70d5a) (w 0x32ac1328fbe98cf 0x3cda6ecc38d1b3a 0x39ee56c838d0a86 0x27dc3568fed1dc9))) (q (q (w 0x2b646ec8edf82aa 0x13c463381cb039a 0x391e72388069bb3 0x3d94772c15b1d56) (w 0x27dc35690051fda 0x7340e58dd91e6f 0x319e2788c67038a 0x1ab456b8f4b0369)) (q (w 0x3b947f64dd993ee 0x3b964fb8f650d5a 0x378441b81051901 0x23c40881c70382) (w 0xeac7ad88e91bb2 0x15c49c84f118ce 0x9942a18c5c9903 0x27cc1ac8073049e))))) (q (q (q (q (w 0x372a79cc38d05a2 0x183c293852305a6 0x72c79c8f369e97 0x319c64081c5039a) (w 0x3cd44a944f189e2 0x27dc35687f31496 0x9d42e44c6780ae 0x17442bd85a50bea)) (q (w 0x2b644a9894f1166 0x41456b8be111d2 0x71c0e0883710b6 0x2b845ad86ad18ce) (w 0x13c44a887f313ee 0x15c4aa89591272 0x371c73183589903 0x5540ad88e9071a))) (q (q (w 0x4145f4885b15b6 0x319c0e381c1106e 0x15c49c84f11902 0x18ac0a3900298cf) (w 0xb446648315151e 0x20440478dd89903 0x320447489390756 0x376602b84f118ce)) (q (w 0x20dc42d810517c1 0x1ab46ec81c70382 0x24e464088e913ee 0x319e02b84f118ce) (w 0x3c5c5bd8b8119d5 0x2b5c04788211ee6 0x271c35687e11ec6 0x3ec095800b13ee)))) (q (q (q (w 0xc4c18b835f059e 0x33447f8822d077e 0x28cc0e68adb1676 0x406259dcc6709e2) (w 0x3b92626cc4d2026 0x28cc0e681c51676 0x2b259dcc6709e2 0x203c0478ad701f6)) (q (w 0x319c0e684f11676 0x38ec002812a815b 0xd647af824f059e 0x73476f838d1956) (w 0x13c463380ad1466 0x13c451981c51e6e 0x3cda056cc67039a 0x2b480181cd038a))) (q (q (w 0x2b62788c671466 0x2062278c3d50c11 0x8fc7e58b3b852a 0x17444f38dac98cf) (w 0x25fc7db8ec093cf 0x320647a898d130a 0x37661af884b17f9 0x3b7e4ed8bcb1c2d)) (q (w 0xf02772cbc51085 0xa8c1e24f35815a 0x3cee79d8bfc9e6f 0xd7c7abcecf0cc9) (w 0x184c4e387e10782 0x255c4aa895912a6 0x5e27adc0ad00ae 0x31a27b1cf350716)))))) (q (q (q (q (q (w 0x22944428bfd09c6 0xd7c1c483871d2e 0x3872634cbf30782 0xf0474bc389070e) (w 0x2b47b18bf318d2 0x15142338dd098d3 0x2074047817917de 0x5e64c589451086)) (q (w 0x2fbe1c483871b31 0x31a40bc8bf30782 0x24ca0bccf5b015a 0x14b45cd893717fa) (w 0x7c4559850f0ae6 0x387479d88a498d3 0xe241af8c6918da 0x2aca79dc3c1070e))) (q (q (w 0x24bc6cc8f4f9e9e 0xe241c38f3b12d2 0x2b47ad81790782 0x254c30983f482f3) (w 0x15c4ab893912b2 0x3f3c6fd83a687eb 0xfd41e083c504ce 0x21aa79dc0ad02f2)) (q (w 0x4141cc8f5b97c2 0x252442388f9114a 0x27dc35682671bb2 0x5e41fa83c1078a) (w 0xfd60568f3b17e6 0x21a47fc83991c39 0x23dc1e0810517c2 0x2fcc1fa8947108a)))) (q (q (q (w 0x27dc35680ad1e76 0x37ec43343f582f2 0x251447a810517c2 0x15c1fa89551086) (w 0x5e44fb86ad015a 0x254c3098f5687eb 0x1f8402b8dd992b2 0x3cee1e0835f138e)) (q (w 0x99c1af8c690551 0x3d52634c3c1078a 0x15046f94f5586be 0x25c449b8f579ba6) (w 0x271c79d8c691eaa 0x3cee05683f50782 0x25b44998f5718d1 0x2b402b8f3b12ae))) (q (q (w 0x23c6404c6987ea 0xf141418179103a 0x24bc7ab8c69015a 0xfd4634896912aa) (w 0x2ffa0bcc0ad00ae 0x7e47fa8009001e 0x2b6c31d83871fe2 0x7bc7cd400f84ce)) (q (w 0x240098d3087eb 0x31b481083a71be2 0xf04007826715b6 0x5e405683c507ea) (w 0x15c6538ea88027 0x19b42b94179878a 0x150c5d585708cdb 0xe341cf81790cda))))) (q (q (q (q (w 0x2b40098eb30782 0x37c41148b4282f3 0xf041e2838d073e 0x4c759817915b6) (w 0x161c3c64013815a 0x174476e8a131422 0x25445b488e882f3 0x1ecc53f8f188cdb)) (q (w 0x23e447885d11b5a 0x138c717478d86be 0x249441f87b10fa2 0x2da44e389831126) (w 0x127470185a70f1a 0x2fcc8058fe30506 0xc4c157866d015a 0xd7c0098e330452))) (q (q (w 0x25f224ec0571e6a 0x58a3c6c8f316d2 0x23c425c8b7b0912 0x119c213416391ce) (w 0x249c3b684b917ba 0x5540b18b691d12 0x9f40dc901700c2 0x1f843b88a4b0d5a)) (q (w 0x1fc43f989f7011e 0x2acc60384d3138e 0x402c336878d093a 0x5d415782d301f6) (w 0x8a41d38313062e 0x15c0f781f117e6 0xa0c1af85f7015a 0x4c79a8e3304ce)))) (q (q (q (w 0x58c0568c8a82c7 0x4c79a82671c66 0x6e6238891282c7 0x58e05681630789) (w 0xae2ba8b730055 0xd7c1c685030cd9 0x8a418982af00ae 0x58c05683c1078a)) (q (w 0xf0c12f8fdc884f 0x11c6759838d13e6 0xabc30587af0ae5 0x1ad47548e9916d2) (w 0x3cd41af839f1f86 0x3acc02b842708e2 0x4e0098163015a 0x270a056c54314d1))) (q (q (w 0x7920b1cdad1372 0x13744744427859e 0xc160447191ce 0x276c76f8e188583) (w 0x19b60ad8bc4893b 0x250c4208d911789 0x26e643f86468f1b 0x252224ec49d2021)) (q (w 0x90a508c95909ba 0x401c4bd4ab38026 0x25644f389509687 0x279e4a9894f12ae) (w 0x17d42e88eb71f0d 0x207a5b9c9c70f62 0x3e2440d4bff9f12 0x31a67c48816980f))))))) (q (q (q (q (q (q (w 0x31a42accf890ab1 0x7344e387b117fe 0x90c4f3c05713ce 0x2fcc74c4c818506) (w 0x169c6d68b730ba2 0x301a653c9c70f62 0x1562603c2831afe 0x301c65388a517e6)) (q (w 0x27fc4e387b10506 0xf041c4838706be 0x2ffa2acc9c70fc2 0xf042ac8e9717e6) (w 0x9122acc2831902 0x191c10e806505ce 0x167c2e385c90cca 0x26743ce8a7f136a))) (q (q (w 0x17d43d887b30f6a 0x169c2e8857b0c26 0x230c45c88bf1176 0x1ece45e88b51182) (w 0x156619f82830ab2 0x20623dacdd912a9 0xa544108daf1b0a 0x23c7818314994f)) (q (w 0x329c0c6881b055e 0x279c02b87b5039a 0x2fec3df89c70fc2 0x73414a881e8f6b) (w 0xd7c3da8957130e 0x1ed602b89e7077e 0x279e2cf802916a1 0x15641e285590f69)))) (q (q (q (w 0xb4480445598486 0x90a2acc55916a3 0x38423dac3c50f6a 0x4082653cdf10452) (w 0x32041e08ca703de 0x1d5c1f947b58f6a 0x1ed62ac87b48eaf 0x1994640c6111cad)) (q (w 0x35fe1df835f1a63 0x36162e88dad0506 0xc5c0e280fb1eb5 0x9ec1af81fb0782) (w 0x376637287070b06 0xa541e281cd1041 0x25646ec8e038506 0x2dca6ecc8f9202e))) (q (q (w 0x2dce02b8951039a 0x99c10b8555074d 0x2dcc1e085750ae6 0x254449389610506) (w 0x2cec5b9455580ae 0x2cee02b8951039a 0x99c2aa81ef1915 0x361459d83c1078a)) (q (w 0x169c3c280571bb2 0x271c3f087b10cfa 0x206422f89508aab 0x2acc2aa82429677) (w 0x160a2aac7b50ab2 0x90c11f817906de 0x35fc44785f70506 0x271c5708b5b0fc2))))) (q (q (q (q (w 0x25cc76085d10cfa 0x2acc2aa897b11de 0x5e63da85590f0a 0x90c2aac23f0b05) (w 0xf040e288648b07 0x15544a9835f06e2 0x2624141824300ae 0x2dce479867d12fa)) (q (w 0x1b944328d910e25 0x1c4e479867d0d5e 0xe741cc81931f5d 0xd7c38981bd038a) (w 0x5e45b983c5077e 0x5e63da85591566 0x34c20c9c45708b9 0x27b21ccc86906e2))) (q (q (w 0x160a1cec1c50382 0xf041e2835f0506 0xe6447b867d073a 0x23dc55989c70fc2) (w 0x263c4c389810ba2 0x15643c287b502f2 0x90c5a08f8882f3 0x3f3c6534399900e)) (q (w 0x115e284887e873b 0x5e222ec371164d 0x5e41c686e918a6 0xabc0ad8f8c8ab3) (w 0x309442d88e912a2 0xe740f78ffb039a 0xe761218057194e 0x5e41ce8eb3194d)))) (q (q (q (w 0x160e1df839d8ab2 0x253c4a889a51c1d 0x1f5a374c95312aa 0x1c4e2aa823f1fa2) (w 0x25f440c82951f11 0x1ba40e683990e26 0x19f43f881fb0f26 0x160c1af83a11fe6)) (q (w 0x1564121805702f2 0x148a1ccc39d078a 0x3d74359439d8992 0xc4c17385d5055e) (w 0x7fc10386471b5a 0x2e344da8ae103f6 0x19f43f887f30aaa 0x221c4a889a5047e))) (q (q (w 0x253c4ab894b122e 0x19d2264c8e912a6 0x173c1e883f70aa2 0x2b842698dad098e) (w 0x301c5ff8c6913ba 0x16543c28b6f0fe6 0xe6428b86110992 0x15c00983bf0506)) (q (w 0x15562ac824302f2 0x30922c1c5431e95 0x181c2aa46e998ca 0x184426481cd0dd2) (w 0x15c1df82830a2e 0x5e41cc85590486 0x155623d85828993 0x254442d823f1f99)))))) (q (q (q (q (q (w 0x1e142aac55511d2 0xe84121801300ae 0xe642ac84c906be 0xe842aa44c982f2) (w 0x4c02b83c106be 0x1e140bc85590486 0x254a009c4c90732 0xe664c3894309ba)) (q (w 0x184433a85cf02c5 0x11c623888f68993 0x3a022aac39f1dc5 0x86c1224559859e) (w 0x167c2e4806505c6 0x15ec57286650c02 0x22d43d988bb0ba2 0x1fb43ce899d0b4e))) (q (q (w 0x270c3e98a7f0fa2 0x230445f86131172 0x38543f84245917a 0x23bc67f88f48b07) (w 0x355a389c8f911e6 0x26ac3e888430b4e 0x271c27789a71fbe 0x128c28c47b3893a)) (q (w 0x34b416981250c1a 0x49454944a388fe 0x1e5419b89b68a33 0x1ed63a58a410e9e) (w 0x2dc059807f03a5 0x8ae1158214916b 0x242c4888cff1219 0x33fc42148b9920e)))) (q (q (q (w 0xcdc4208847107a 0x184c4e148bb9172 0x2104423883d1086 0x1ecc4e383370fa2) (w 0x378445c85651bc2 0x1f7a4f6c0130aca 0x2ace1688785186e 0x2c9e4f6900113dd)) (q (w 0x3b5c6d48c471409 0x2d0a522c243148a 0x2fd42944b43926a 0x37845b9c42916df) (w 0x2f642284bf58aca 0x1594522816b03a6 0x291603a806900de 0x10cc297861f1101))) (q (q (w 0x37344e589db050a 0x23cc4208337188e 0x225c494898912ea 0x2fd25ffc2431216) (w 0x37845938bff148a 0x37b2522c0130aca 0x29143da82d30902 0x37844f680130486)) (q (w 0x22ec3d949ed8aca 0x174443f48bb8aca 0x265c4cc8839107e 0x13944d38fdf1356) (w 0x1e4c321864109de 0x1ecc45d87b10fc2 0x4c2b289c70fe2 0x21fe0b88ab28f67))))) (q (q (q (q (w 0xc5407d8ce51565 0x1ed245dc7b305a2 0x128c293852300ea 0x4c5e6852d08f6) (w 0x90c4f687b30aca 0x311c6748c268947 0x271c39c84530ea2 0x20e44128831105e)) (q (w 0x13ac7ed8fdf1356 0x22ec25184ef09ca 0x28fa251c5650026 0x1ece3a6874b19fe) (w 0x405451c807f19b5 0x14b44e387d11806 0x24d44ea4831979a 0x36b430a85d51177))) (q (q (w 0x25ec4c6898313ba 0xd7c7c588311146 0xcd4197845308b2 0x34042c187b10fa2) (w 0xa4c19f89c7093a 0x4c45c87b30486 0x1bc22c1c4a315be 0x2f34432852d02d2)) (q (w 0x160c3a789891806 0x1faa2c1c4a315be 0x3bb47738b931a0a 0x1ece32285ad179a) (w 0x48c2658cc70629 0x243447f86131063 0x249428449d59222 0x27b622485099126)))) (q (q (q (w 0x9744f688a31175 0x190419a85f50b16 0xb9c2b384530c86 0x27541498d0113ea) (w 0x13ac27284dd09a6 0x271c3d887390486 0x22ee0098bfb0f7e 0x39144c288310731)) (q (w 0x15945fd87bf1176 0x160e2c184d30946 0x2b7c43f83df1f25 0x1d222c1c4a30b06) (w 0xd8c0f489dd0c2a 0x25ec4c6845308b2 0x351468088a3126a 0x25d472287b29063))) (q (q (w 0x20c444b89291312 0x12747c58335065e 0x1f4412187131172 0x1c4e2c18013138e) (w 0x2b043098b130c05 0x137481181aa8f67 0x128c009871309a6 0x174448447138b06)) (q (w 0x3b0419d8ae11426 0x23ec48189071222 0x19846e188ee8677 0x1f447c58b431a8a) (w 0x271c6808bcd0f62 0x4c099833b0bee 0x160c389824305fe 0x5ac61e433b8946))))))))) (q (q (q (q (q (q (q (q (w 0xa147e584f29063 0x17dc62383b50516 0x271c39c836712c6 0x90c479867d0d5e) (w 0xcec485898905fe 0xcee38985830026 0x13740d58123175d 0x160c389833b09a6)) (q (w 0x358a19dc0130946 0x19ac29444a38852 0xd743c2807717ca 0xe54747458386b2) (w 0xb442c1471386b6 0x21fe03b8b6e8b07 0x14ac45cc4c508a1 0x202445dc0970852))) (q (q (w 0x4ac0b889d588be 0x35c65449ed9482 0x27b64f6800d059e 0x2fdc11580971169) (w 0x20242b289bf0f1e 0x20bc277890708be 0x32a23c7c9ed1482 0x3445ac2cf02de)) (q (w 0x128a3c7c78f13db 0x29040b88a398b06 0x53a522c1230236 0x292429484f90336) (w 0x1c4c0258b138852 0x2904251887f06b6 0x202452288fd120a 0x29144f78adf08be)))) (q (q (q (w 0x5c40b78a40948b 0x92c7474a45948a 0x6ec64c47138e26 0x11cc389804b19ce) (w 0x132c5208171140a 0x137447f8adf0246 0x1e3c4828a4509a6 0x1fea3c7c33b0026)) (q (w 0x28164db845f066e 0x20f440b83371361 0x173c33b49b1940a 0x1844296835f1b86) (w 0x27745e687eb0f62 0x28161498677938e 0x281441e83371139 0x22763c7833b0486))) (q (q (w 0x2b52522c35f1a01 0x15946f08ad59176 0x29241f54adf82e2 0x2d0e2398b2787ee) (w 0x132c277883b1066 0x134c2b28de1099e 0x15643ca8adf02e2 0x159444e84ef1bc2)) (q (w 0xb1c3b445598676 0x160c1ad83590496 0x90c3c78a450676 0x270c59e8dc2913b) (w 0xd6416781e2948b 0x22643a54adf86b6 0x26d45708527148a 0x1d0439e873f0a5a))))) (q (q (q (q (w 0x2db456f835f076e 0x1e3c149833b113a 0x2cf60b88a458486 0x2cf40b786770e95) (w 0x1e3c149833b148a 0x48c41346778486 0xc444de8d72904f 0xd7c11a83b70e72)) (q (w 0x541678adf06ba 0xa4c44e8827152a 0x13742ac82430f1e 0x5bc54a43118cee) (w 0x13741888171104e 0x3732188c5590cee 0x156603b85290a5a 0x15641ad835f1e15))) (q (q (w 0x15944d58841066e 0x156618880131216 0x19de00681231471 0xd6a251c00d0945) (w 0x34008887f1626 0x27bc25183170456 0x27644be422b92ca 0x8ac26984cf07da)) (q (w 0x2614251831703f6 0xcec2ac867713de 0x32a2115c31112ea 0xcec115874f059e) (w 0x5bc3a7422b8622 0xc4411584a382e2 0xc4655d8d008457 0x275456a88bb1361)))) (q (q (q (w 0x3412180130256 0x13745b9455981f6 0x119c29687808cef 0x6aa3c0c52b0a52) (w 0x4c2ac81230cee 0x162c70645598456 0x265c4cc8335065e 0x1e4c4fa8dc308a6)) (q (w 0x1fc468087390f62 0x13ac33bc5a7138e 0x133a3c7ca0509ca 0x13740d584cb1686) (w 0x24145b9887f89a6 0x11ec5f8489d8022 0x13740d584cb099e 0x22ee1218a0509a6))) (q (q (w 0x14b42a78abb0e81 0x21fc14986f10e83 0x156444e88bb12ba 0x8ac121833b0026) (w 0x2f448445598022 0x14b429480bd883e 0x240c47d8569200e 0x2fec5b089c70efe)) (q (w 0x22760918a9290ff 0x137427781ab105e 0x90c32c887f09a6 0x241c0098a4111c2) (w 0x1564115833b0026 0x401c30a89dc90ff 0x265c33b858b09ca 0x1ec43c984591b86)))))) (q (q (q (q (q (w 0x19de2d389c70fe2 0x20f23c7c78f0485 0x27d40d083370376 0x1ce41af8abb13a6) (w 0x149c06a89c71a02 0x6aa3a0c2930e82 0x134c26e89a7113a 0x1d2c2b280130e82)) (q (w 0x1564115833b0f1e 0x24222acc24310fe 0x23ec80384511a12 0x1fc43c985a71206) (w 0x132c23d8b2a8e83 0x13bc0d5882f0246 0x19643a084d309ba 0x1d4037800d120e))) (q (q (w 0x14b405e8d3c8e83 0x23ec32c8bcd200e 0x2f65fd8b611206 0x134c26e84cb0355) (w 0x35c06f80bd0f1f 0x238412187411482 0x5ac18840bd920e 0x8ac2ac80bd0cee)) (q (w 0xcec32c82430026 0x1d2c0b383108e83 0x156405e86590cee 0x90c009833b0456) (w 0x3e7479040bd8e82 0xc4643281b506ca 0x10a4294854f1b22 0x242c12189f70d5a)))) (q (q (q (w 0x8ac19d88f30026 0x5ac1884559817a 0x242c12189f70d5a 0x4c2ac815511e6) (w 0x3b4a188c22b017a 0x12044c2897d1f96 0x14b42948527083e 0x11f43c74559979a)) (q (w 0x13744d58399104e 0x1d3c00985650ab2 0x17e425b81188ab3 0x191464d859d066e) (w 0xf642d6840313b6 0x1f2c3b086c708ca 0x2442da86950006 0x2fa40da808f0126))) (q (q (w 0x1ab43b987930866 0x27dc3f88bcd0fa2 0x2ec4948897138e 0x35c06f878f02aa) (w 0xbfc188874f0ab2 0x242c121833b0cb2 0x2f44ba822b0026 0x2f62a785268007)) (q (w 0x1a5208cc54f0de1 0x134058422b8186 0x25c20f8d608623 0x17442bd8bd70b92) (w 0x21a44f5898100fe 0x262c5fd89a916c2 0xa4c4bc898f1566 0x1754665433b930e))))) (q (q (q (q (w 0x26042bd85c90c4a 0xabc16882351316 0x27d41ac835b05ce 0x1ce45b087bf06be) (w 0x227c4e38bfb1a02 0x1964389821912d6 0x23044bc896d0676 0xd7c56f433b930e)) (q (w 0x2304499833b1a02 0xecc4c0433b930e 0xf664b58931131e 0xa4c790811910d1) (w 0x4c48789871182 0x261c46083d911ee 0x4c487833b11ee 0x2c9476941198006))) (q (q (w 0x335420f898b1302 0x21a44c7854f1a7a 0x23041498f211a8a 0x1d6c47b8013121e) (w 0x25e44c3833b0232 0x4660098003121e 0x33ba19dc54f10d1 0x5c408c43d985a6)) (q (w 0x23dc642886888cb 0x11940b58013121e 0x119608c81550006 0xc522acc3610585) (w 0x1d6c2fcc0d701ba 0x46608c800308ca 0x241c48689d91211 0x19de19a876a88cb)))) (q (q (q (w 0xd6c03b800d1ac5 0x2caa363cb6d15be 0xbd469d47419862 0x244429b88528ed7) (w 0x209e1298a0a8f1f 0x395243fc9af0f0d 0x49475e489d81ba 0xc642908b9e9177)) (q (w 0x6aa4d5c7850c1e 0x366c78a89af8ac6 0x10e21580429363 0x1484019803b08a1) (w 0x1e141688bc71356 0x3c4c57349ab9362 0xedc39d873f14fe 0xa4c33d837b0ba2))) (q (q (w 0x27ae795856c93ab 0x15ec4ea4a0580b2 0x250c4a0894513ab 0x28e62b1893f10b2) (w 0xfd41898355077d 0x84c56c8cd1187e 0x2e045028a531472 0x2aac17b89ab1e2e)) (q (w 0x16400589b102da 0x132c28e8c229357 0x1644d5812709fa 0x26c62b189409357) (w 0x14a2522c4231701 0x2162549c0591c96 0x32fc47389431662 0x2b565298ab38ac6))))))) (q (q (q (q (q (q (w 0x2b7e29685430a8a 0x2aac02c800b1526 0x1646e08c4c9627 0x84c7878a389663) (w 0x2c4c4d84b3d9662 0xbda589c2f71356 0x2aac5c08a53167a 0x15b402c4b3d80b2)) (q (w 0xfac2dd8cd09687 0x28145a1853f0caa 0x2aac4488f171702 0x16400580051626) (w 0xfec5ca48919356 0x132c2678ed508e6 0x2c448812709fa 0x13f457143fb80b2))) (q (q (w 0x13243394891824e 0x3cac5b38dac8993 0x26f41af89490f62 0xa54744820f0d4e) (w 0x56c4a189b1011e 0x1c5c2968ad4841f 0x83c40781cd1792 0x158c49f88e710b2)) (q (w 0xbdc1fd8ac31e2a 0x83e02c89af1362 0x2a32353c4990905 0x39ec02c4717838a) (w 0xfec79c8b5091cf 0x2e2a4d5c20f00b2 0x2b9c3e18d8b055e 0x17442d3857b06be)))) (q (q (q (w 0x24fc4a289431bd2 0x239c2b18a531c3e 0xfec56182f71356 0x83a473c20f1362) (w 0x35bc4db420f9cd2 0x27ac4d5c4d317ba 0x2b0c10982f71e2e 0x2c555805907f6)) (q (w 0x1edc1d7885893d7 0x294c6f485d106f6 0x250c4d58d7913d6 0x3c5c2b1893f128a) (w 0x2aac0058059041e 0x84c4d883fb1586 0x1f52107c2f711ce 0xebe107812708f6))) (q (q (w 0x239e2118d5308a1 0x2e141fe8b0707d6 0x83c093800b000e 0xebc02c854314d2) (w 0x174457387d89357 0x38d42d389c30af6 0x25844b4896512e2 0x85c27a896d12ba)) (q (w 0x13d626980590cf6 0xfec005800711ce 0x133c02c8b85075e 0x1f66107812707fa) (w 0x305c26784731965 0x239e0058059042e 0x73a3ecc9ab0fb1 0x14a40b68d5b18a6))))) (q (q (q (q (w 0x30a421e84ff0ae6 0x29a447383e7190e 0x49c1fd80590a86 0x1f663ec83af041e) (w 0x91633d82451185 0x13d4211803508a1 0x1f641d783fb0016 0xff42678059170a)) (q (w 0x3602107c20f024e 0x1642878b9b028e 0x1640e589ae875f 0xfec1d78d7887f7) (w 0x4ac5558ab71992 0x150c3ef43fb841e 0x1641d786550ada 0x85418781ef045a))) (q (q (w 0x83c1ec812b07f6 0xebe3c28aab156e 0x1d3c51f8c970ed9 0x361c2b643fb8cf6) (w 0x164294806f08a2 0x79456f87d98852 0xbdc4f783d9062a 0x26c455b820f00b2)) (q (w 0xfaa1d7c3af0f0a 0x15146228a551a2a 0x148c2a185410a7e 0x83c02c89e31722) (w 0x11ec5e383d915a2 0x36ea1d7c3af0f0a 0xe2412748e7874a 0x2512363c6c706ba)))) (q (q (q (w 0x158c49f894315ca 0x107c2a18a531357 0x35c06d852b0a4e 0x2f745c0812b1586) (w 0x3c5c5558ab709a6 0x158c51749af80b2 0x1e5c3638ab293d7 0x150c52985450a5a)) (q (w 0x27ac06b80db0a4e 0x2adc10783af1362 0x24fa502c05905ee 0x17443db4a8d8ac6) (w 0x2b562b189429567 0x281410983371565 0x1a7456a8a8d1586 0x149c2a18a530236))) (q (q (w 0x1644f580d701b6 0x84a08dc20f1362 0x46c59e8a390d8e 0x26bc55b87971e2e) (w 0x294c2a283af1362 0x35c06d85270a86 0xbdc02c820f13d6 0x37456f85268237)) (q (w 0xbdc18a8c3115ba 0x26e2363c9b100b2 0x1e744da87b10fc2 0x2b945eb84e90f42) (w 0x15ec2e885a70cf6 0x27ac08d86c689d3 0x5c46b1411b841e 0x72c6bc46c7801a)))))) (q (q (q (q (q (w 0x6ac59589af0256 0x1b1c006820f00b2 0x158c1d7811b0852 0x83c7c9411b9362) (w 0x1e7602c854314b2 0x11f469e842316fd 0x150c534879d024a 0x2dfa3cec0590236)) (q (w 0x11de5c2801508ee 0x30821cec39d00b1 0x2cfc32283ed08ce 0x26743f689b5185a) (w 0x15ec33d87e10fce 0x107c27447a18b4e 0x75c091839d0f2a 0x184c10783c70e6e))) (q (q (w 0x1e841fd852d152a 0x1d3c51f84ad0c26 0x1621fdc20f0eda 0x79418944e99846) (w 0x33b420983dd157a 0x13f4274853f0caa 0x1d343a583fb0eb6 0x46c1d7820f00b2)) (q (w 0x2b944b643fb8f3a 0x25944b4896112e2 0x107c211847712ba 0x34f42a084f488ef) (w 0x134c27e84fb08ee 0xfec00a81250a32 0x1e7408d83af00b2 0x14a40b88b2a824b)))) (q (q (q (w 0x83c214839d873a 0x49402c8543001a 0xe721fdc11b075e 0x3408d83af041e) (w 0x3ee21cec1250852 0x20840ad81af052a 0x11de47c886b1186 0x13e2df804f0839)) (q (w 0x1e561d38ca7077d 0x30b40148e5b0ead 0x1b944eb8a21035e 0xa543e387c315de) (w 0x230c410857b0c0a 0x228c49a886b131a 0xa546d6479d92f6 0x2c644bb88bf103a))) (q (q (w 0x1f843f487ed15c2 0x1e763ce85d116f6 0x25e44c78e431315 0x1ef458c479d8f3a) (w 0x1ef64bf89811306 0x39144c48a310319 0xabc3de879d130e 0x1e541ad835d06be)) (q (w 0x73c02781ef03da 0x14740448071012e 0xfdc263845108ce 0xfac10b85750802) (w 0xebc10780590cf6 0x14b40928011095a 0x13e08d812301f6 0x25b4107c7a11001))))) (q (q (q (q (w 0x25a44b089711c6a 0x13c3cac95d12ca 0x13e296811b075e 0x25c0e78cd11661) (w 0x35e41fb85bb08a2 0x13f476a83eb0caa 0xfec00883af009e 0x14fc2a081250852)) (q (w 0x48c02c839d0a8a 0x1e84331404f8236 0x25a433d8e3512da 0x3b523cec9710ba2) (w 0x25843ce87a189fa 0x2e141f5895d12ca 0x14b42a0853f009e 0x46c1d78059073a))) (q (q (w 0x13e1fd81250022 0x30d208dc613041d 0xf4426341258cf6 0x2d2c5da420f87aa) (w 0x150c5d581f304de 0x150c5d585e904df 0x293a1cec0591e2e 0x29121d7c9f50526)) (q (w 0xa4c2fa43fb87a6 0x1f0e2b1880e8f7b 0x84a3e3cad5052a 0x39b468d47e7839a) (w 0x108c10b47e9871a 0x2a8441e49af87a6 0x27ae081883e9373 0x13d24ddc1031375)))) (q (q (q (w 0x281602c84fb0846 0x29fc5708dad13fd 0x287c39d873f164a 0x1cee19f836719ae) (w 0x20844618b7d15d9 0x173c39d88df12f6 0x84c2238b771622 0x5cc5f381c50312)) (q (w 0x554027867b067e 0x1aa20c4c0590ae6 0x2f9c0e28103132a 0x23c447b882d11e6) (w 0x1640b988c511de 0x40c57b4447809e 0x15ec10285ff0656 0x261446c8e451082))) (q (q (w 0x17fe027897512fa 0x20142e8829502c5 0x235c72688d51a96 0x184c19589ba82c7) (w 0x1aa633d8977107a 0x1fb459f89eb035d 0x270c3ed87d10dca 0x207239dc6a90c26)) (q (w 0x1d340818d5b0d62 0x1aa439d884312fe 0x22402785ff02c6 0x1b8414a8a4c82c7) (w 0x40c6ad81af103e 0x261c422875b1d76 0x2082354c04f11ba 0x28fc0818d5b0d62)))))))) (q (q (q (q (q (w 0x260c46f897b108e 0x91435485ff02c6 0x22403784f50312 0x119c25f815508a2) (w 0x281469e85230a52 0x13fc2698a59009e 0x58e02c8c2309f6 0x261445e87c111b1)) (q (w 0x26e20c4c97512fa 0x132446a89770576 0x1aa44604245809e 0x184412281888993) (w 0x62c1098bb516ee 0xcfc0b98be7038a 0x6260aa8059009e 0x9160b687e9039d))) (q (q (w 0x1ed2223c4471151 0x1fa41228d0d1ab6 0x93c2648189088e 0x554228808900de) (w 0x34f42918529097e 0x15cc4d782170b9e 0x58c534826f1756 0x13fc2698c2314b2)) (q (w 0x58e02c856d00b2 0x62602785631199 0x2e0456184d31355 0x294c5558f1714b2) (w 0x107c02c81631362 0x107c4d542458a46 0x134c12284991976 0x3c5c52c8b811586)))) (q (q (q (w 0x26c45298aab00b2 0x29645c0839d02c6 0x58c55580591e2e 0x387a0b1c0590ada) (w 0x10a436342458ac6 0xbdc51c821284df 0x111e4d7856c873b 0x11ec2918ad100b2)) (q (w 0x72c74944c982c6 0x16419583250426 0x1edc3f344f58312 0x2b5427a80590f8e) (w 0x174450b82f70ac7 0x15cc27a8a8d15aa 0x294c56189b100b2 0x1642b684d30992))) (q (q (w 0x11ec22385228993 0x164264816314d2 0x1f1c0448726888f 0x84c1f681cd08a2) (w 0x169c10289b7139e 0x16433d8a8d05ee 0x17fe56a84f50312 0xbdc1028ead0615)) (q (w 0x19243ed871d151a 0x108c5ee8a470c22 0x2964027867b0bfe 0x15b4269818914d2) (w 0x164264857309ea 0x2f0a223c4471586 0x143ec44c98316 0xd5a2ffc44709d2))))) (q (q (q (q (w 0x1994547835f049e 0x169432786110c0e 0x1c0453f87930b42 0x7140b98f790dfe) (w 0xbdc10280590cf6 0x1aa64d885d10312 0x181c11a8e6f0cc9 0x165c32785c90c22)) (q (w 0x29fc3d885f50b4a 0x9fc37f89bd16c2 0x1aa41f684510112 0x7340b987c30f8e) (w 0x19ec1918213038a 0x62417b820500b2 0x26c456a85d11d26 0x1f1c04f827e8b2f))) (q (q (w 0x27d410981cd0f86 0x292c3668739027a 0xc2c38c871b14b6 0x81456a80590b2e) (w 0x6247568e9305ee 0x1324796409f809e 0x17fc04f8a53153a 0x34f42918a8d0f0a)) (q (w 0x2a4c26983fb0a22 0x2aac52c8d810ada 0x164223816309d2 0x540948a96813f) (w 0x234c0b1c2170016 0x16427f869d0656 0x2572223c09f009e 0x235a264c9610f3a)))) (q (q (w 0x237c46d88d50236 0x72c109832511b2 0x146c22880330252 0xfdc5c284c708fa) (w 0x15d4107879507d6 0x150c296804f088e 0x16404f853f0a82 0x24cc1f5411b8c76)) (q (w 0x111e27e84fb12da 0x235446b89d5114d 0x237c46d88dd109e 0x2a7a274c04f11b2) (w 0x21a4460837b1d76 0x165e027867b131e 0x25fc43189e111e1 0x2ffc1250ba2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,74960152927990713460465758),(4,1026919682631073927),(7,76171513983568989845381297),(9,1116998822741934174),(11,810742502202146832),(21,68008571363929545369591948),(24,7969889740291080093831),(26,12282093703),(27,118211594018951),(33,3122383375952297372136621685297776514333548554),(39,1499231),(40,1049431081818857606),(43,7121267441558950232111),(44,1835103),(51,126033247002113479417102347),(66,544755278406032920444406988938),(74,163421989087055435124835434502),(79,1802335),(85,626472924070831977511016300697),(86,16980418785),(94,139102315061402),(102,127242468005662085500534803),(104,134700644655253),(116,7564074890814469292171),(140,9150409292967616192606),(141,1089989315444596793),(146,309520072839564499569942954032),(150,117659959230615),(151,1026919683100868776),(177,68917073730266362587562136),(178,7896048723000072126550),(188,9298276011972355948638),(196,14362075190),(198,13651725658006848667698),(199,121508115734677),(201,14942371661443848749073),(205,121508719665298),(212,117660227911766),(213,117660630597718),(214,1292559484488859662),(220,1540348726613663766),(235,80273610948643),(238,2028404386284037923462673126735878),(240,914337389266223238),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(244,14905419600110310195234),(245,873791246241448070),(252,107214464712872),(261,10846928735012546469894),(262,10847144907794660253719),(263,14497276099),(265,12885680192),(266,11275657350),(267,8412728726839155589314),(277,117570471157442691138142214),(289,770094),(290,9298249001915302977631),(291,10994736874783114616842),(292,10994736881380184383498),(294,12483657899),(295,11544125578),(311,133055269789835),(341,12886352016),(342,9298023808193931870364),(352,1338782651207984607975840436797446),(353,11289920813158069854226),(354,11289920815357093109778),(358,1094478076094881946),(363,837769598330101906),(364,1089973376620331187),(365,1089971177462849682),(366,1089973376486105234),(379,14362075182),(381,133606300901530),(392,7416311777693990502540),(413,1139547059998621724),(419,7505387856700126030729720984199195),(450,2515266397298923014271456770277404),(455,64684505060910222651138134),(460,1117015867252408409),(462,616567287546163377691203444831),(465,76472675437228434505547921),(471,4169256925423617753102),(472,2434136767347830231678982132613144),(473,2535581007247792759327058047754287),(483,80273610948675),(492,133605830877331),(493,14794739153262386675778),(495,138555110088899),(504,139104932790453),(505,1468220762355195910),(506,1135044011536818345),(509,1121521666642092235),(511,117661167575174),(519,13282160193960348950568),(528,181424519471114),(531,7158178974346951868550),(535,1630361895557636173),(543,111611974221965),(547,8302012232500166361208),(548,38690238436166247341867100),(549,1026944424931295426),(555,2329668603827925542803029412029136331589442111276283396130),(558,1414199006430904349),(562,73147096212921803585617958),(567,9335174022963675021472),(568,9150593984536695742522),(570,869297542688546844),(571,5111627780968255294069219344433166),(577,1089988771796639890),(586,11585037196439035723823),(587,130568268577384601418874900),(590,623996742129448424512479232056),(592,9187577550176570228888),(593,102814740168816),(601,1094493471136882835),(612,623996742129903339753165283420),(614,968382781602865235),(624,4192710258614144095408718211193115768867061794),(628,623994927781614410975697969206),(632,134156727894211),(633,52174511276858908223245567086349860904),(634,963858839064272953),(635,9187505488733838868674),(636,8412692696941886718105),(641,16980385952),(644,309519165997616817812470661160),(645,3468204084480851525646),(651,139104597016753),(652,118761685704851),(670,307039356319737415769300418588),(680,9335079445721964413122),(682,1139516820207960209),(684,757653760826863226768471777298),(687,106394622287662012103843857),(688,1288082823701569558),(689,529887000542980757709799170095),(699,1013430876934217881),(702,549957784193497929607120731413282958934050),(703,194621209362531),(704,194621209395299),(705,9335146978823103529099),(715,623996738956572400741819744270),(730,14942159963120948363279),(731,297137347494716228791800496162),(732,13282196226605859799080),(734,136355079970966),(735,16644907176),(736,15638003880),(751,277331515939561726010775109666),(752,13429788191944845393964),(753,13429788193594314162220),(755,16913375436),(756,15906472108),(764,12282192019),(767,2698643365025676084585199748088608989657882672),(784,13724918087124272185396),(785,13724936101522781667380),(786,921139219441970303187357696050),(789,1121529912374952103),(790,1139544311555875029),(792,76473745596115677668245698),(794,1117027414004367540),(795,1135041812513849524),(796,1135043461982617780),(822,1288077326143430681),(827,11806492734451232350225),(830,28992077918),(841,122106267599560895718228032),(842,14351864145614343323654),(843,106115489964203),(844,14499438098204019736582),(845,14647012050793696149510),(846,121506236194840),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,1089990421198299282),(853,136903694622889),(854,3514655),(855,3547451),(857,14315123789751604543522),(858,837768498281513018),(859,9298023808193931911324),(860,106115422896285),(861,3481873),(862,14499591230488700059682),(863,14647165183078376472610),(866,3350805),(869,3449113),(870,3514649),(871,3547417),(872,163425615864559321056148537350),(873,282270278373146871828672757766),(874,3416349),(876,136904298406033),(877,3383583),(881,136905573982361),(882,3547423),(883,14794739135668052885538),(884,12282380465),(885,3187043),(886,1135044011536834727),(887,10884029392041627942946),(888,14765211787),(889,3186987),(891,3219787),(892,2150183021712667094620374800023562),(894,8412728729038313152706),(897,3468199578132176617486),(899,3547439),(900,2271877479334687806636249575604240),(902,3186995),(903,1666430276136091730),(905,76472970648196653763477643),(907,139103321989277),(910,3547447),(911,2028399433919380983149711151349784),(914,3350841),(916,6288294749438710112992674367979542),(920,14020088512500852293692),(922,3350845),(923,80273610948709),(928,8929174493463661691014),(929,3547457),(930,14647165200672710262850),(931,2028448957264014187361744988487686),(932,14942313105852063088706),(933,80273610948710),(934,1089951383434608754),(935,80273610948720),(936,15052993570294320398402),(937,8928787148157150437485),(939,1837515931799576582),(940,3187019),(948,9335169527058145902764),(949,139102986346675),(950,80273610948714),(951,3383639),(952,3449175),(953,3514711),(954,133605831188693),(955,9298248970029465772060),(956,3468240117676453863438),(958,11806479192865622130736),(960,500174324238152177998925324310),(961,3514721),(962,227),(964,136355885244595),(966,10552501482747172421744),(967,9298023790046486437952),(968,38688024552122086167093270),(969,3449191),(970,76171477310779216278315100),(971,873796744135131270),(975,114852675792886373519163437),(976,136904567431383),(977,105560834596928),(981,517250467903347459517702984790224400875586),(983,136355885326525),(985,503677389707852678174544659028867109503046),(988,157236001693722),(989,9150404801458388541468),(990,111225898279994892218802223),(991,3416435),(994,896344759033901351275193958474),(995,963849491470229551),(999,576509136654090295),(1002,118211594076295),(1003,4722789854223926640666),(1006,122408203798455938494070850),(1007,9298276039463032750258),(1009,1950089428668301334),(1010,7627097171416228316220263823319101),(1011,1013398436575961152),(1013,576512433712496688),(1015,309521584107542002496432750657),(1016,28186771550),(1017,28455207006),(1018,133605160050889),(1019,11622025295916583190588),(1020,1368201),(1024,114852565094406983399596124),(1025,1139543760994525341),(1034,837748699420811279),(1043,2312442299146564760276648040136722),(1048,1026931779137937547),(1061,15100805213),(1078,38690090848692412147572792),(1079,15200693644017212915800),(1081,819735405792378934),(1083,837749804301860922),(1085,136904768684149),(1087,1589867983831310392),(1088,2454431560583041301546289728946210),(1090,963869287847886934),(1092,1008886590141939808),(1094,103366643826860),(1096,1121520016703283335),(1098,102816283836554),(1100,14161502355),(1102,133605830647955),(1104,13557153863),(1106,1135006073687965820),(1111,1135041812513890484),(1113,1135044011537268916),(1114,1139513522344059018),(1115,136904768463029),(1116,968389931918614670),(1117,8966144558747664728211),(1139,76473560966526660678877340),(1167,133605831139506),(1169,18777373921608059592012769921887248418),(1224,133605160050886),(1225,1008885488952279089),(1227,196819561537603),(1228,196819561537571),(1229,1360113478899417105),(1230,3383655),(1231,38689094508320955268513809),(1232,176477924704278),(1233,16624574910307145563291670),(1234,1117015860474355808),(1235,1117015863091576921),(1236,563001634830286877),(1238,94017909022854),(1240,14362165343),(1241,103366643826715),(1242,3449209),(1243,36574175471422335386845231),(1246,3383599),(1247,38690090848697360352739384),(1248,316949224343182218854402818104),(1249,13872496542763753201752),(1250,2892063),(1251,27717009502),(1252,38690090808156164995727385),(1253,4722911482202540408888),(1254,123314603015266129202921497),(1256,3383611),(1257,9664512097),(1259,3481959),(1260,38689869460746878073749542),(1261,4722911475605470642232),(1262,4464634545523806421080),(1263,1360181098931675174),(1265,111612712337542),(1266,3023207),(1267,59485062437019639940397353019881619527),(1268,11142297321521979711530),(1270,139100771770515),(1271,133603213631638),(1272,316946806196426584322304425998),(1273,1094478076094898346),(1274,1441214007528063023),(1275,28723642462),(1276,75264561522086766211317954),(1277,139104933011633),(1278,702623118883528763),(1280,100617260548135),(1281,108205613165563492789141574),(1283,11142315338119512449038),(1284,8965991420966902775942),(1285,282280554095039643588122443794),(1286,11437526296992653131814),(1287,11806492703664235683857),(1288,9298167937122211668057),(1289,13577348635934796931113),(1290,109962371203209),(1292,963853890657984601),(1293,1288082823433101326),(1294,139104596893867),(1297,725165861937872960),(1298,995401079087431744),(1299,247617025508219547944967749660),(1300,136904768675993),(1301,1139547611231568050),(1302,123708548317337),(1303,963850593868234838),(1305,1121520015226888345),(1306,3449143),(1307,3121473),(1309,3416379),(1310,2580767),(1311,1134987379708313724),(1312,864771402066083904),(1313,9298028310144358809756),(1315,139104597278924),(1316,16980222106),(1317,3481903),(1320,1860013037537509390),(1321,138552827412575),(1322,107214867234971),(1323,1008923974476578905),(1324,1802435),(1325,3383607),(1326,133605831139509),(1327,16616688737389691836617105506075492358),(1328,7896044216647773003834),(1329,199018786103370),(1330,2810167),(1331,1292563883072208918),(1332,16980418780),(1333,2810143),(1334,396364600662482970),(1335,62478746394127924395127306217507848288),(1336,2547999),(1337,20335034462),(1338,38689426680315922522431502),(1339,995407130697097386),(1340,9150548936445525671993),(1341,1139536064882999490),(1342,9150593984536427307062),(1343,3416445),(1344,16309330098),(1345,9150593972441799458873),(1346,2434136759790973803798492227059736),(1347,14315123807345938333762),(1348,16980418748),(1349,139104933011672),(1350,14362132575),(1351,106115422896301),(1352,1139516821147631770),(1355,14430003350),(1356,139104932503720),(1357,18136064257745605194104854),(1358,1139547611231699122),(1359,38688024574640084908032014),(1360,4464359791306752598030),(1361,1139547611231748312),(1362,136352327802993),(1363,138555109933185),(1364,16644833409),(1365,15369683039),(1366,136904768757975),(1367,103916131229862),(1368,396364600662237198),(1370,14765670539),(1371,14362894431),(1372,1134992872366907451),(1373,837755299443515453),(1375,1134992875118403645),(1376,13208413754460270542886),(1377,136353804124255),(1378,8966135551548611543186),(1379,391843957598208026),(1380,1008869545362612320),(1381,1008908577555210283),(1382,116560246309013),(1383,67707852753721205614714937),(1384,16309330130),(1385,3468204084480583057422),(1386,14362214495),(1387,70375052591118),(1388,106115422937269),(1389,2040037),(1392,3481969),(1393,118761685434503),(1396,94905289007684416478355482),(1397,4722789856972504424465),(1399,3449203),(1400,8264983606673286561936),(1401,7932847631706153353351),(1402,118761685803158),(1404,103366642786347),(1405,123157516566545),(1406,139103321694353),(1407,16624574905800796888285198),(1408,557133773543498658208816439354),(1409,2028404384168011861222355525255174),(1410,2170465435547780508135207559380998),(1412,13872496542762679066649),(1413,1116998267818156087),(1414,1630414672786972770),(1415,38688024574640084908064782),(1416,76169189473096983328071694),(1418,1697955469567909910),(1419,75263601827462591728287792),(1420,13651153631026661179442),(1421,73147133372170714242826386),(1422,16980582581),(1423,9298167940976341516444),(1424,1116976274834137143),(1425,12215189671),(1426,136351925076011),(1427,76472970774313388329156762),(1428,136903694131305),(1429,8929061901821495361670),(1430,117656401920065),(1431,13208332681418425950255),(1433,14020088509751603503133),(1434,2089335797133173826439968242941962),(1435,11806492734451232464944),(1436,113643491664804369251631160),(1437,123154966913130),(1440,837748699420827695),(1442,9335079437474352136386),(1443,1876088),(1444,11031603344631304355874),(1445,1117027414004408500),(1446,7895891089862395895824),(1447,8356969316130658788217708012601392),(1449,139100838338653),(1450,120960373448851),(1451,851282596369686674),(1452,139104932503731),(1453,3481963),(1454,1878064824006098994),(1455,11585073225236054728730),(1456,3416427),(1457,1103514963975757970),(1458,13355960682153647882282),(1460,38689574254271261716135983),(1461,133048558166033),(1462,1597594),(1464,16980386008),(1466,1139544860908855483),(1467,9664208945),(1468,79169199677487),(1469,14020088508102268911676),(1470,1116998270905163831),(1472,9187505493132019597506),(1473,118761685852310),(1474,123709488177302),(1475,123623216985055448723996682),(1476,7084387452663326171179),(1477,106115490046130),(1478,4722789847626051567654),(1479,7084252354570109820987),(1480,133605092835482),(1481,123617277192009961460531234),(1483,118211594215559),(1484,8412710711340798935190),(1486,13758939278),(1487,13557358727),(1488,11437499272096421175334),(1489,70125667395848190443806784),(1490,1094477526070542490),(1491,869297544030929050),(1492,12953428128),(1493,9335169527061367455961),(1494,9039899997201130422428),(1495,133605160050838),(1496,8301998709604642725911),(1497,133605831123098),(1498,139104597319868),(1499,118211594494102),(1500,819734300642893839),(1501,100065222246415),(1502,8154384215269987958920),(1503,2150183023526277184971203076702218),(1504,14094540954),(1506,157236001456153),(1507,1094498968359362743),(1508,123709823656081),(1509,4612231017210527285304),(1510,576514084926357592),(1511,1292566082363932698),(1512,1121520016703504534),(1513,3468240117676453838862),(1514,9335147001364232749195),(1515,13356005721448725102666),(1516,7342524800849396482188),(1517,106115489833113),(1518,8412728726838417309849),(1519,134702725243050),(1520,1288081174434127894),(1521,1414166021082071069),(1522,1099011914909311159),(1524,70375052623894),(1525,102815746965565),(1526,1292563883072307222),(1527,8929093430319905046642),(1529,106114214789265),(1531,11879637126),(1532,139101174235293),(1533,27918336094),(1534,4612231017210527318076),(1536,9335079445720152416409),(1537,4722929486155689426973),(1538,4722929496601989464156),(1540,106115422724249),(1541,544987236320862256),(1542,123709554892945),(1543,4722789854223926706202),(1544,4722789853673566847002),(1545,4722789852024635015190),(1546,38690090763120168722120729),(1547,118761685926023),(1548,123708011675801),(1549,15101296729),(1550,1950088878576943126),(1551,16712007769),(1553,136904298954967),(1554,12282380456),(1555,123616834470152191827386402),(1556,130307229155533),(1557,16711876725),(1558,13208413754460270772294),(1559,136905573966035),(1560,14161469587),(1561,1396163716999209010),(1564,1139547611231781084),(1565,972895731106103367),(1566,1026931779137937562),(1567,1135044011536842919),(1568,100065222598710),(1569,13208377723464228552774),(1570,9298276039463033012434),(1571,563001634830377008),(1572,16712106073),(1573,115462278439051),(1575,1116992773347090489),(1576,15101239456),(1578,76473561164708137047490754),(1579,11806425149669825175577),(1580,2535600816102142132265419658395682),(1581,145657470096019569166547312004427082432546),(1582,1139540462862344379),(1583,29922832695026112912244742),(1584,1139531665762771132),(1585,120960373383315),(1587,6862837346205176291371),(1589,136904298913997),(1590,106114147680400),(1591,282281160218219465731658104847),(1592,12953321521),(1593,12953321533),(1594,139102516641946),(1595,12953550897),(1596,12281339927),(1597,128107534688406),(1598,2271889873848535090615370251567138),(1599,123157517303862),(1600,133605831139445),(1601,14765604891),(1604,103366643630131),(1606,13355960682703672369226),(1607,307042983687456028022492430370),(1608,511805950012342414503419243233543486767170),(1609,13651153627726985224245),(1610,15385161086953331720284),(1612,65289927314005407328051336),(1614,972895730301067417),(1615,963849490866233359),(1616,1544798451580682290),(1617,15089733922307694616582),(1618,1378133375638200343),(1620,1139513522008572042),(1621,1139516821147566234),(1622,106390195055573523063570461),(1623,1089975025887764626),(1624,8929066404872709161106),(1626,9335115471767922434203),(1627,1396214294534086678),(1628,1855553419583356976),(1629,1089992070465749194),(1630,123709823656093),(1632,316950433453469274220672852028),(1633,11879669915),(1634,846779546229678251),(1636,133603213631654),(1638,1026942224498704541),(1639,9187505488733100589209),(1640,9298280542510287085736),(1641,11806492736650255753272),(1642,133605428011155),(1643,1441220604597854256),(1644,1139540462862344349),(1646,1139547609687875765),(1647,8929070911221921120426),(1648,4722888963654916227154),(1649,1135041812513849533),(1652,1441220608355999797),(1653,15101263965),(1654,9298280542512233480392),(1656,139104597278893),(1657,1288081174165667865),(1658,15906521293),(1659,76473745663674070997852354),(1660,117269494144196338226946082),(1661,1094478076094898330),(1662,106115422879917),(1664,508958439301939247),(1665,11806492703664504217625),(1666,122105197422654854925770786),(1667,1819518574713471015),(1669,16711876713),(1671,66498041368780108440174737),(1672,133055672664269),(1673,102816485294234),(1674,136903627784393),(1675,134706416558269),(1676,13208413748962376736809),(1677,1139516821147631786),(1678,157236001693710),(1679,13288718411),(1680,106115422724241),(1681,297140974714950986839901093940),(1682,1026942225639629000),(1683,139101174456480),(1684,4237315833064303522959802078134545244209348674),(1685,136903694819497),(1687,1121529913046376658),(1689,819754099772031030),(1690,1914089222441812010),(1691,139100771664029),(1692,133605831155925),(1694,14765605011),(1695,106115020095645),(1696,1094478076094660755),(1697,8412728714190879137937),(1698,4612194976866689835055),(1699,139102986313901),(1700,15532703509397612847192),(1701,819735406262214710),(1702,73450582312183234219262006),(1703,103366643761299),(1704,8744666513181148037259),(1706,1121515068901105814),(1708,1414234190802927642),(1709,118211057164423),(1710,9335079437474217869466),(1711,15975704609030874193934),(1714,1103514961828012178),(1715,12212194965348715659298),(1716,13557252189),(1717,1089992620221554834),(1718,1008906378531954727),(1720,14462490573459618586630),(1722,136904768692437),(1723,11585118260682304167978),(1725,33853612730416107618893890),(1726,1139531665762648237),(1729,128107467563142),(1731,119311374540934),(1732,16616688715103144019930474951534026758),(1733,13651113095330943262770),(1734,4722789847075960176654),(1735,1540279456911474743),(1736,102265051283483),(1737,391843957598208014),(1738,138547123159105),(1739,4612109392530448465962),(1740,1089970077414260850),(1741,102265051635847),(1742,9335169527061367193780),(1743,864790096045736000),(1744,1008911879311859776),(1745,76473487157030168680571050),(1746,139104596877450),(1747,85771571437596),(1749,103366643605651),(1750,13577348635934797389872),(1751,9298248963432396005392),(1752,73146911988722732079726738),(1753,1139547611231781052),(1754,819718361281486902),(1755,247607957310063223079140941863),(1756,106115422920864),(1757,139104597016748),(1758,7969961829223346929810),(1759,16712106151),(1761,111225640025577860217970735),(1762,123709555220625),(1763,139101174456496),(1764,12064621012759039246370),(1765,914332989407846546),(1767,53332488683585),(1768,120960373448861),(1769,123709823328401),(1770,13355929156955920621615),(1771,3579091724402445123609),(1773,9150404799260976144438),(1774,125909115519065),(1775,1117015863091470423),(1776,1117015867252736089),(1777,134704335896755),(1778,8302007716250248806464),(1779,9187451444436852465814),(1781,8929233021562488823895),(1783,139101174366381),(1784,1089973376687440038),(1785,8412728719690920362137),(1786,14094123101),(1787,918845935957803149),(1788,819740898048262171),(1789,15100805277),(1790,68917073748269213271957657),(1791,7969808679346547925128),(1792,616555801939071663091001532552),(1793,76170628539817712691847215),(1794,106114214731921),(1795,1835054),(1796,4722789856972705759261),(1797,15906472107),(1799,13208386729564038815782),(1800,1089973376687440040),(1801,111064164450439),(1803,1135043453861634153),(1805,136347026014313),(1806,1116991675178483832),(1807,9298249001915302977622),(1808,846779545692528779),(1809,76472970675220451356410024),(1810,118209782366361),(1811,139101174407312),(1812,68917073748281861346967709),(1813,123708011675793),(1814,114856254618869258408329276),(1816,1000293334364073782189368819741),(1817,133603213631665),(1819,76171477310752275358351477),(1820,124806650757288),(1821,9334921798841735151766),(1822,139104933011623),(1823,8412526040113757872262),(1824,1135041812513841332),(1826,1135040155125457008),(1827,56220363850885918217330710),(1828,9187505493132220924098),(1831,9150548930945954291766),(1832,76171514217785309808754888),(1833,113643749955257346237980728),(1835,134156727894231),(1836,133605160050823),(1837,15089733908563463725062),(1838,120959836577949),(1839,106115489800337),(1840,68915671624569631903293594),(1841,68915893003520062491336849),(1842,842270998262898835),(1843,109413689245831),(1844,133603213631623),(1845,8412557571358731853959),(1846,9335169510015715664027),(1848,15906521260),(1849,9187491977930661314694),(1850,76171514087164425658622131),(1851,846779546565165203),(1852,9335169527058145902769),(1854,2028374673607142817089751238328326),(1855,14094123083),(1857,10335526995),(1858,990892533671411846),(1859,118209782268039),(1861,123708011577497),(1862,11437499272096421175318),(1864,133605092581515),(1866,1139547607540342956),(1868,98967590600810),(1869,11879669898),(1870,15385287152004944511023),(1871,139104933011688),(1872,1139544861982597307),(1873,837732759723499571),(1874,117657945169943),(1875,837769589873303595),(1876,1008905284121591904),(1877,963872585039691799),(1878,117659959230487),(1879,684577383084515351),(1880,98967590600806),(1881,139101174407328),(1882,1630433370859986986),(1884,648550785088839695),(1885,1116992771199459367),(1886,1094500068206264470),(1887,8412710711340395880598),(1888,233104854622302),(1889,1396163716999208998),(1890,3367548648892260790728930442054176270729756678),(1891,10551960980966120595481),(1892,11806492730053185994799),(1893,11806492703664571342873),(1894,11437247068317056942099),(1895,1008875043591921760),(1896,7932973744041330139274),(1897,38689869460746878073782314),(1898,16711983320),(1899,105562780344367),(1900,11142653108091565236238),(1901,16644055105),(1902,109412398870107956040917039),(1904,972895731106341011),(1906,10552627564842222018586),(1907,122408351372412926619615298),(1908,19940793260981850140194676532354359330),(1909,747805852612901954708832616486),(1910,123315045737123898500644930),(1911,100616455266439),(1912,837770148085809267),(1913,111832575132382713950920786),(1914,123315045795672343192510530),(1915,846779546430816403),(1916,487304290122605574901487157182466651111458),(1917,123617129618052973334986786),(1918,411078048925814595148352666896638757109794),(1919,14351864159359312551942),(1920,136905574064281),(1922,9187505493130475708561),(1923,4612194984015730294826),(1924,139103321694361),(1926,702640709861343247),(1928,15101075613),(1931,133056008208589),(1933,28411970635968100255842318),(1934,14351864157160289263626),(1935,534854781217969166509856063622),(1937,8412728728487684751513),(1938,2028404388097315963414624241598479),(1939,9150233632238566301712),(1940,76473745672688964753350822),(1942,1139547611231649980),(1943,38689869402176441069002778),(1944,9150688575524651630772),(1945,13872496542763753201720),(1947,106114483224721),(1950,85768416755729),(1951,891425031574052344718489354278),(1952,11437526291494759424041),(1953,767614100285683728870908674075),(1954,111225898334040836727963696),(1955,2028404386283927211470834052063238),(1956,174245343079428345645767602044337928880162),(1958,123708011577489),(1959,68917073626671474181144729),(1960,9187505493131147100320),(1961,9187505493130475733149),(1963,8412728714191080464529),(1964,4125806661722910743014263376384913609589063714),(1967,106115422855322),(1968,139100838666349),(1971,74958713915298335143878671),(1972,950361788171845811),(1973,9298262516566905512115),(1974,1121529362955043005),(1975,123153960378464),(1976,68916594038347704447410317),(1979,79172353777679),(1981,15369650290),(1982,9150404794861318774800),(1983,130304007536784),(1984,134702188167317),(1985,1134992875521056829),(1986,123314123386407213708361757),(1989,1693423836756484184),(1991,91276150149420264703877134),(1992,6383294111765278867592),(1993,873798942822842502),(1994,720662261773983880),(1995,96723363430815398567018543),(1996,20771215915288153484462613428554760226),(1999,166029410197518),(2000,297140974715045566830390820916),(2001,4464621024277013389359),(2002,6235720156976914792593),(2004,74960116241692341310070841),(2006,139104060145821),(2007,98967590600816),(2008,33853022344527157685223464),(2009,13557612559),(2010,93698687838172068329078806),(2013,1026919682966642856),(2014,108203104088588605979025455),(2016,113648177466575609580175416),(2018,139104597057717),(2019,94909975115756512467681327),(2020,16912490593),(2021,102262097961003),(2023,12148154512),(2024,6862891436129948917787),(2025,1396214296614469687),(2026,869297544030847121),(2031,9298275989428407902297),(2034,9298122867041077305433),(2037,86443804561210571946672143),(2039,106114214764689),(2041,1089975026156232870),(2042,810746350761476216),(2044,106114483200145),(2045,139101174210705),(2046,139104933011624),(2047,626472924476808986263375126680),(2051,174245177351909006016041879820547788570690),(2054,86745039725285669549088794),(2055,9298276039463033053394),(2059,1135009369000632363),(2063,1116958686003912803),(2067,13356040359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c442ff84771305 0x19443088ce306b6 0x2ddc2d284e90b2e 0x5144d68213083a) (w 0xcc09481c90396 0x146c28e84510112 0x131c07d846708fa 0x83c1f583f7170a)) (q (w 0x150c296804f168e 0x14fc22385750a8a 0x111e02c809f0a82 0x1e540b1411b8236) (w 0x15042a1852d009e 0x16427f84fd013e 0x259476a84c882c7 0x56c3a988f888ef))) (q (q (w 0x2c440d787770bea 0x26d4570835d0c8e 0x1cf439f82db0db6 0x16fc1dc81ef0e72) (w 0x10745bb863b0b4a 0x5144d68213088e 0xcc09481c90396 0x146c28e84510112)) (q (w 0x2e1426380fb08fa 0x83c23b83eb07ee 0x150c296804f0cf6 0x46c2a2853f0a82) (w 0x16404f81630aea 0x85c3fa83ea8237 0x83a094c47b15a2 0x4a41ef814589fa)))) (q (q (q (w 0x14fc2a085430236 0x2b5208dc059013e 0x1f4c53f86630ba2 0x1a7419589b10c92) (w 0x14b433d84d317ba 0x2aac2a18a530312 0x2adc02c809f0a82 0x13d42ba41298236)) (q (w 0x32520b1c0590236 0x191c4d887d30ba2 0x14b433d8a8d0b4e 0x1642a1824514a6) (w 0x58c08d8ad5013e 0x27c2a182450252 0xe720d7c11b00b2 0x338c0928283077e))) (q (q (w 0x151429686510c22 0x19544d885d10b4a 0x6bc5618b8115aa 0x2adc29f85411556) (w 0x1642a1811b14a6 0x2f7434e41af813e 0x1642a0832b02c6 0x6245558ab7013e)) (q (w 0x2c5430541638236 0x2b5454687851672 0x2f740948ead0c22 0x2aac0c4804f09a6) (w 0x2adc02c809f0a82 0x46c5618163035e 0x15d42b18dac809f 0x814560899d0f62))))) (q (q (q (q (w 0x1640c483ed05ee 0x4a608d8ad5151a 0xbdc2b1820513e1 0x4a422880890aea) (w 0x1e142d38c450a36 0x19ec4d885d1151a 0x150c52981890a7e 0x2b0c0d78059013e)) (q (w 0x13e08d8ad5009e 0x15040278b810ca9 0x16455b809f1556 0x29445a741298236) (w 0x1f1c14987e682c7 0x2aac56a8b810aea 0x27c2a0804f156e 0x83e08d82f700b2))) (q (q (w 0x1824109c51b08a1 0x4940b186110112 0x104c17b8205041e 0x17443c281290b4a) (w 0x62429689b115aa 0x2e04546854314a6 0x15041f581af009e 0x2adc04f8aab0a7e)) (q (w 0x1942027c11b00b2 0x342c2d040599ca2 0x814506409f87da 0x4962e885088237) (w 0x46e46c811b12e9 0x2dc094c269010d 0xdec5bd41638162 0x46e08d88bc8313)))) (q (q (q (w 0x23120d7c5d1162d 0x83e46b884f15d2 0x25044a181891291 0x24ac1f5424590b2) (w 0x35407b42f792ca 0xe7602789c681ab 0x2622223cb7d118d 0x261a23bc6870cfe)) (q (w 0x20ea264c67f0d02 0x27da274c8d30206 0x14263c184f5809e 0x2f322b1c04f188d) (w 0x40c4d04597809e 0x33022dfc04f1d96 0x8146c645ff809e 0x8041854649809e))) (q (q (w 0x1a1448546638652 0x7147a9467b8d02 0x1aa635583c48d3b 0x254a355c477131d) (w 0x1a0c2cb46b19d9e 0x1c9e13686708d8f 0x1cee5528edb1215 0x1cf60278a670365)) (q (w 0x242a39fc32f0d65 0xd423adc68d0d22 0x1a1c4be4777947a 0x1a1c4ba47959302) (w 0x37fc16b479d92f2 0x1ede27d85508f6b 0x15a23e0c9fd1215 0x13c3f54569809e)))))) (q (q (q (q (q (w 0x1f1e27f85748f87 0x1aaa3e9c04f1a01 0x28dc76446ab8992 0x205c10288048fb3) (w 0x1f9e7708dbc8fb7 0x30ea3f4c04f14e5 0x20412747eb88ce 0x1ac44ac47ed80fe)) (q (w 0x1f663ec8b7a8d63 0x3d4a454ce290ae9 0x365448848c1837e 0xa0c4ef467b8cf6) (w 0x25d410288d89187 0x3f247b789589267 0x1fc602787f0932b 0x33f24cec04f1815))) (q (q (w 0x26861c68dbb0a2e 0x26ae67d807313e5 0x6ca4d7c04f1381 0x13c0db41b3809e) (w 0x12de02784b6836f 0x6c20dac04f0369 0x13c25d41b1809e 0x12f602784bc8977)) (q (w 0x2b5a25cc04f0971 0x13c56949b1809e 0x26a602789a89373 0x2f2a4ddc04f17a5) (w 0x13c5f049c1809e 0x273e0278c12938f 0x272a4eac04f1829 0x13c3f749cb809e)))) (q (q (q (w 0x19f6027867c8fdf 0x1fca4efc04f17f5 0x13c60847f3809e 0x27ae0278be893c3) (w 0x365a121c04f0485 0x13c4ec49f1809e 0x27de0278ce093b3 0x38224fec04f1bad)) (q (w 0x13c4ee49ff809e 0x28160278cf293bb 0x2ff2506c04f1809 0x13c6074a17809e) (w 0x28860278ec6943f 0x3c1a518c04f1d81 0x13c5b44a37809e 0x29160278d449473))) (q (q (w 0x3c6a526c04f1e91 0x13c7694a4f809e 0x294e0278b8c94a3 0x1f5a533c04f14e9) (w 0x13c4cf47d7809e 0x29ce0278fa2933f 0x3cba3bcc04f0ef1 0x13c8034a75809e)) (q (w 0x142e027850a951b 0x127202bc04f00ad 0x13c4df449d809e 0x11260278448937f) (w 0x32b2381c04f0e05 0x13c4ed4a93809e 0x2a560278c0293b7 0x4a0dcc04f0371))))) (q (q (q (q (w 0x13c0bc4013809e 0x466027811882f3 0x1192552c04f15d5 0x13c0014465809e) (w 0x21b6027886c8007 0x1e02555c04f1c8d 0x1a344c2404f809e 0x2ace10289b88f03)) (q (w 0x13c255bc6e50365 0xb247fa43d787ae 0x2af601e8e6689e3 0x1252560c6290ca1) (w 0x242442988e106e2 0x29545b64ac39222 0x2b4e7b6856c94ab 0x2b564668ab3127d))) (q (q (w 0x2b5e7d786811149 0x1d4256ec08f036d 0x3a56fc4e709da 0x49c571400f871a) (w 0x2b962968b7a95c7 0x6d2573cc7b0b81 0x5b47304ae982b6 0x6b60d681b695d7)) (q (w 0x340954aed811e 0x3243a34af7800a 0x87413d4b078912 0x124c05f87469623) (w 0x9410e8a5e8927 0x9fc13e80c100c2 0x1b9438381b7036a 0x335c2f0402585ce)))) (q (q (q (w 0x8942db45e1847e 0x1d1e5888efc8b6f 0x1d0c1dc8025076d 0x4ec05f81b2804b) (w 0xa946cc40bf81fa 0x2c4e7d28d9894bf 0x19f252fca5f0789 0x19540094b158dca)) (q (w 0x2ce66db827e9663 0x19a459ec39d0fc1 0x2d0e6fe8572967f 0x3da5a7c39d0e71) (w 0x68c25282f30292 0xd6c1ac806b034a 0x278207bc169001a 0x28cc0bc4149847e))) (q (q (w 0x5e614a899a82d3 0x2b920d2c2cf1cc9 0x65c294499b86be 0x65e67d85830752) (w 0x2a2a1d4c51f08a1 0x56c563451f99ee 0x1a3c48045838576 0x2dc43adc75b12a6)) (q (w 0x13f43ad4ae58cf6 0x26e25a8c73b15ca 0x62c0e74b67822a 0x150c5348b808317) (w 0xf4c211873b0eb6 0x3cb25b4c67b15ca 0x14a465d85730316 0x1d6c28885430a0e))))))) (q (q (q (q (q (q (w 0x19ec5728b510e76 0x29ac25c418b96d2 0x241447e83ea94d7 0x20ba17bc2f70d1e) (w 0x2922572c8410d1e 0x23fa5a8c67b02aa 0xfec2914b2d965a 0x1b7c3b884b908ce)) (q (w 0x2cb45a88105178a 0x143428382f715ca 0x134c0e4873b09fa 0x29a40c5856d0ae6) (w 0x1d6a0c5c75b0cf6 0x62e33d818b0a86 0xd3a17bc7a70bc5 0x111a283c25d04ae))) (q (q (w 0x1dc6d84447989e 0xe7465c467b801a 0x1d6e04781b48e77 0x3b644778a671189) (w 0x8142bd88da95cb 0x26c2596c5a10b3a 0x5544f54b518112 0x14aa5b7c52716d3)) (q (w 0x30ac4fb4b738852 0x2d3e5a783b496fb 0x2dfe3008aef0fe1 0x6ca3c8c1030f21) (w 0x12e25c6c0911e3a 0x6d25cac4e3020a 0x1dcc25e4b9b8116 0x2f0e59e8664897b)))) (q (q (q (w 0x13d25e5c3951af9 0xa4c39d4bcd8316 0x2d765ae89de97a7 0x2f760ed81df0b99) (w 0x2704323879b081d 0x24ec4a48e1f1726 0x251447f818b1106 0x2f8664f81b4881f)) (q (w 0x2f9e51781651ded 0x1a0402b81691271 0x22c41d089491286 0x5b40d581a917b6) (w 0x3c7419086b282d3 0x24f448a8d4297b7 0xe3e1c9838e97d3 0xe4e0dd804b1e3d))) (q (q (w 0x5425f8c41d1ee1 0x12c0dd83930066 0x2fd63f6835a8727 0x333c4a38a7910d9) (w 0x24f448a8bfb8106 0x6a460488ff0316 0x2e44a1839309a6 0x67a05cc04b0376)) (q (w 0x3e5429681eb01de 0x22c401287870ad2 0x26405c82830152 0x2454044839309a6) (w 0x6ec48988831276 0x62c0258be91272 0x5a40d48c0911fe 0x24545fd80b08173))))) (q (q (q (q (w 0x62c02581bb127a 0x2e40d48c0911fe 0xec5f880b0833f 0x54407980ef0262) (w 0x2454118819f02a6 0x2e402581bb127a 0x2e402581bb016e 0x6ec0a9419f9286)) (q (w 0xe4e0cf84d30096 0x7ac1f5803b0839 0x8c403f808302a2 0x3cc07780b70162) (w 0x2e40cf84d30726 0x12c0dd893d122a 0x10ec18883ea8097 0x3bc517824b00f2))) (q (q (w 0x2040ce81a301e6 0x12c1c7893d122a 0x20e0dd81690352 0x134c2b4887f016d) (w 0x1fc5f340b98a5a 0x5a444280f1033a 0x6a4025838f0376 0x29e405c40838106)) (q (w 0x1a246ff8c0911fe 0x2044428e01128e 0x24540d0819d0886 0x6a4025838f1272) (w 0x1140dd8be902d2 0x3e4444240b98106 0x6ec02580b901e2 0x103a041c083008a)))) (q (q (q (w 0xb1415085f7040a 0x1c34385865908a6 0x1acc35f83850e92 0xc2c12c821b03d2) (w 0x13941dc83b50612 0x251c53c856909d6 0xb7c700818b11fe 0x2a405388850786)) (q (w 0x67429684430102 0x28d439c877f0342 0x1b6c05d80ef136a 0x6dc0b281310dbe) (w 0x24ec48a80fb0066 0x233404e89131106 0x24e40dd8175067e 0x6a4025838f17d2))) (q (q (w 0x52a040c0830112 0xe3c0dd819d014e 0x20404181a90096 0x6a404c81648103) (w 0x1c41ad409d8106 0x2040778099145e 0x12c1c78083013a 0xe2c1ad404b8352)) (q (w 0x20e0aa81b28103 0x2761c383891109 0x2b02053cb5b0fe5 0x1a045e140a99a72) (w 0x3ce30880b98ba2 0x1e420a5cead1361 0x2741e041658526 0x1c1c38e8728813b)))))) (q (q (q (q (q (w 0x276152809c82d3 0x1cec1bb837317b5 0x5d614987d313d6 0x1cea0cfcccf1515) (w 0x2c120f5c2930d1a 0x2504529817502ae 0xa4c48988831276 0x7ac190831b040a)) (q (w 0x59441a804b10b2 0x1a34466820511fe 0x22c40498091193e 0x27604e83c48097) (w 0x5d6085815713d5 0x244c49d8b051281 0x16d40f4828914a6 0x24ec18e832702ea))) (q (q (w 0x24c10289131106 0x71c41a81c110b2 0x230c6554175813a 0x273454941eb9b8e) (w 0x292c3c181eb1292 0x55472d87190e36 0x3ab40ba873d0616 0x7040e38859106a)) (q (w 0x327c049804b013a 0x220c49d81a90d1a 0x22c446682051226 0x5d60e6809c8097) (w 0x26da0f5c8b1193e 0x134c288894714f2 0x59441a81c90aea 0x7ac0c588ff193e)))) (q (q (q (w 0x8140d4804b1272 0x299a025c8b1119a 0x23340c588ff0526 0x1a340a541659162) (w 0x5d404e8939038e 0x27602581a902ca 0x24e40e58f4f18d9 0xeba0a5c93d122a)) (q (w 0x283c1bb81e90636 0x24ec0c588ff153e 0x9fc4de87391106 0x1a8422f814b052a) (w 0x304489888302b2 0x9fc38286ad17c2 0x2b540888ead040a 0x27440782950096))) (q (q (w 0x24e20a5c8cd1162 0xebc53c845f1182 0x52c42c8c0911fe 0x24540d48ad51d5a) (w 0x2744078295127a 0x12c45888cd040a 0xbd47e2404b927e 0xf9c1f18630813b)) (q (w 0x38416d414b8a8e 0x5d62878c0c82cb 0x2f4a0d4cdd30aa2 0xb8c34f41eb8d1e) (w 0x92e2e78ea08437 0x21644a485370489 0xa860f98e94848b 0xb1630885cf0fc9))))) (q (q (q (q (w 0x2d0a188c22318f9 0xc0479f438f837e 0xebe19589ca8727 0x2aa2025c04b1285) (w 0x103e0c586ab0e2e 0x9fc1408c671681 0x1c2e21684208d7f 0x17400f823b1605)) (q (w 0x1ab44f581b5069e 0x1c364ef8a3b09ea 0x1c6626a84db0ea1 0x6c12c82ed1605) (w 0xee405f813b0442 0x2cfa00dc1b7027a 0x184c506422186ce 0xa5c14d873e85db))) (q (q (w 0x2a1a14bc3b7076a 0x22f222ac45508b6 0x116e0e6881b011e 0x1aac221851117b1) (w 0x24ac208855107d6 0x15546fb441192ca 0x1064355840f0162 0x114421d8d251702)) (q (w 0x22f4047881b0822 0x15cc04489651256 0x62c22d8c510aea 0x155c7a986aa8823) (w 0x1ca62b989651256 0x150c225850d0d55 0x15cc2ba89651256 0x2ea40c5473f92a6)))) (q (q (q (w 0x1f962bd89748f23 0x20d60d682831b8d 0x40c3c4831911b1 0x20d45cf8b7501f6) (w 0x34f4291874f02e6 0x107c45e85430a52 0x1ec0da86dd00ce 0x1aac432805502b2)) (q (w 0x73440d81cb1082 0x1cfc208818b038a 0x142c45e483592a6 0x3f409c80a310ff) (w 0x6d436d86c901c6 0x23cc1af8a4e9107 0x21fc1418dc7077e 0x292458c10110ff))) (q (q (w 0x7a46c4817d04b2 0xce41988135026e 0x7a414388bc814b 0x225c051813f01ca) (w 0x22f4285828d12c6 0x22c4350887f014a 0x150c2b684d31106 0x1b8436a86cb0d76)) (q (w 0x24a40da86dd0dbe 0x1aac4328963112e 0x206c0e58841130e 0x10440c581c5039a) (w 0x149c3c483588147 0x36442a1838d16ea 0x20d405140a582aa 0x1cfc0e286ab014a)))))))) (q (q (q (q (q (q (q (w 0x2362051c9530316 0xabc5a58aa113e6 0x4d64c38d1b17be 0x4de2918dcb0a4d) (w 0x4d409fcfcb1179 0x4fa09ac2350ce6 0x150c2b68135071a 0x7140e58841014a)) (q (w 0x4d67198e78814b 0x1cfc35580a50145 0x28e4a9818b0822 0x296073848902fd) (w 0x19c45e824112f9 0x206c03d81b50dba 0x21940ac8411039a 0x254c0c5873f038a))) (q (q (w 0x10242018ab080cf 0x24ac2158e4882fb 0x284052428d92ca 0x39c26c81390972) (w 0x4140be828d0e92 0x1a4c2a18c231286 0xeac4b189291312 0x71443281cd1036)) (q (w 0x28c31d81cb1082 0x1dc436586dd0daa 0x1cfc20881b50dbe 0x4e2198c9530316) (w 0x15b44a184d3020a 0x136409c43399846 0x119c68a4139820a 0x261224bc6e5092e)))) (q (q (q (w 0x345423d851d1de6 0x4e44a18497090e 0x196c47983390896 0x604050835f06e2) (w 0x24ac29c80e702fe 0x21940e6881b12ca 0x1b540e58841038a 0x1b7c36586dd0f7e)) (q (w 0x2860c58411036a 0x2844b189291af5 0x254c39f80a30662 0x250c2258c228143) (w 0x24ac19cc40102fa 0x32344ba448792ca 0x125e3fa898512fa 0xabc4f9830d11b1))) (q (q (w 0x8d42bd8357130a 0x22f42e585c7166a 0x25d44b1892912fa 0x23cc24b8943020a) (w 0xd7c1b8837f0896 0x5fc0c180e501c6 0x10dc21a828d1702 0x121c050842b0866)) (q (w 0x1b545b08a350662 0x24ac0da86dd0dbe 0x714432841112ca 0x254c39f81cb1082) (w 0x28603380a30316 0x2e9c1c38d2b1f5d 0x2e144a140e586b6 0x1b940db80fb020a))))) (q (q (q (q (w 0x39411a85cb0f4a 0x112c0e5884112fa 0x10ac21a828d1702 0x4e20c1c9651256) (w 0x1a543a2804101ce 0x1b2c23087610eca 0x4140be81b70dbe 0x206c4b188971252)) (q (w 0x19c0e58841039a 0x5540c1886502ae 0x2846c884110146 0x62c4a9873f038a) (w 0x25d45b289848083 0x1b745b087f512fa 0x8d46aa80fb036e 0x308c27e844b01ca))) (q (q (w 0x5546c880411286 0x10444b2892b0142 0x254c0c5873f038a 0x1bdc3b140418146) (w 0x1004216870b08c2 0x5540ac85290896 0x71443289651256 0x107c0c589530e7e)) (q (w 0x1c2c02040678082 0x1d8419c84608143 0x21044b2892b0eb2 0x10421680a30396) (w 0x254c0c5873f0822 0x35ec200844a81cb 0x308c296817f01ce 0x259449589631252)))) (q (q (q (w 0x10b405181cb1082 0x19c0da86dd0daa 0x714432807b0822 0x73407280a11036) (w 0x1044a9818b0e7e 0x29426c84b88147 0x250c082817d1af6 0x21044b189290146)) (q (w 0x1b54020842d0396 0x6d436f87710dba 0x28403d841100ce 0x206c0e2886501ca) (w 0x254c0c5873f039a 0x19e1ca8fae8083 0x27aa00dc01b0769 0x62c4ef40a18316))) (q (q (w 0x29605385cc8147 0x29e47b832511c1 0x277a072c7e904fd 0xaec4f040e79476) (w 0x5f6149827a8273 0x3a320c1ca3d08b9 0x1882146c4bb14ca 0xd9c11086650922)) (q (w 0x294a198c39d0fc2 0x23d44bf8339847e 0x10461b081e886ff 0x93a21bc6811309) (w 0x11861ad8e9b19fa 0x3eb2243c049029d 0x73440e4497872e 0x14e6047850a89b3)))))) (q (q (q (q (q (w 0x26e232dc9c50365 0x2c7c2954693811e 0x130402c46bb8a52 0x13f4780812a8def) (w 0x72c611812a8eb3 0x26544d847618066 0x22407d87610ec7 0x8c42dd8dc700b2)) (q (w 0x195416782d10d52 0x398c710809a8ec3 0x4bc67e838904be 0x2b6c01982c70ec2) (w 0x26c0378caa8ec3 0x26e6e38e63135a 0x26c45787590ec5 0x2b6c04480fb058e))) (q (q (w 0xb4416780330ec2 0x22407d89b08137 0x39d23b0c09b0316 0x22cc2e083e3082e) (w 0x2dfa3b1c2c705a2 0xf4422847658af6 0xb3c0f2876107a6 0x28cc0a2812a8ec3)) (q (w 0x15c346892a828b 0x12e20a2c1451112 0x2da41ad47a59942 0xf047318af0906b) (w 0x11861c68dc708c2 0x128243fcac9129d 0x30bc24148839ed6 0x26544f548899c82)))) (q (q (q (w 0x2224293815501f6 0x220c16882cf058e 0x22be3b0811f024e 0x15a474d80b71699) (w 0x14b4250866b14ee 0x55404785270a56 0x13d44f589b10f06 0x62c56d814b0906)) (q (w 0x22bc230880303a6 0x3ec16782d115b6 0x49c08f80350016 0x12e2457c761005a) (w 0x1fc43b885971d06 0x220c44485269163 0xb1c16789eb02aa 0x62c09382d101f6))) (q (q (w 0x27d2460c761023e 0x254c31287d305ce 0x396c57787cd10fe 0xe744f587f10e72) (w 0x230432c880310b6 0xabc31d818b1202 0x221c48b801901f6 0x49c45782d112aa)) (q (w 0x26545b748c18ec2 0x230423088831112 0xb3c16888af129a 0x49c08f80fb058e) (w 0x17a2230ce070ec2 0x19d4291843d04d6 0x16ec22585269107 0x3fd4459888906aa))))) (q (q (q (q (w 0x18ec67e8dc7077e 0xb1c0058adb024e 0xb443b08461059e 0xb441fa87629113) (w 0x220a457c88907eb 0x22bc5da854316c6 0x49c1688461059e 0x3e444800f0ec2)) (q (w 0x247dd82671069 0x62c56d80fb0462 0xb444598761001e 0x3243504835858e) (w 0x1efc02d81e90c06 0x26c41ba865d0666 0x1f0c39d80a313d6 0x224c4928909107e))) (q (q (w 0x162c2e885db12fe 0xe743d8465d8316 0x19742fa48838316 0xa4c121465d8316) (w 0x242468f85ca9113 0x26c4121829304ea 0x22be0c580a316c2 0x22bc2e888891211)) (q (w 0x10fa32ec8830cba 0x2dc22881ed0386 0x23c40d87630166 0xd407d88bd1362) (w 0x62c230803b005a 0x93a441c761001e 0xd6c444c0b304c6 0x1f4c047835f1042)))) (q (q (q (w 0x27ac4d881550486 0xabc441865d1222 0x47c01a801901f6 0x3c0c5803b005a) (w 0xb4445985a50ec2 0x15b2007c835058e 0x2b6c228854307f6 0x154e2a98bca8cbb)) (q (w 0xec01a865d001d 0x4aa007c76108c2 0x267a230c4f7199e 0x25ec430881706f6) (w 0x1ef232ec18b120e 0x62c48089530d62 0x24343e988be8ec3 0x156c07b47bd930a))) (q (q (w 0x242c7c183b681ef 0x262414989108ab7 0x1d663ac8650906b 0x1aea441ce7315a5) (w 0xe2c44189e301d2 0x26c002835306aa 0x26e16882cf001e 0x26c1df82310ec5)) (q (w 0x26e16382d11166 0x3a656d81710e25 0x2ac23080f703a1 0x3a40f682310caa) (w 0x371c56d8011000a 0x2dc2055c38d0782 0x371c73180ab1ce6 0x3c00282cf0136))))))) (q (q (q (q (q (q (w 0xea4389409b95b6 0x29ec56d85bb0826 0x2ae32a8adb0022 0x3a600281711d09) (w 0x2ae167800f0156 0x109422884c307fd 0x2ac07bc46107c2 0x3c56d8011000a)) (q (w 0x1407b40ab859e 0x2d4405540f78022 0x26e04d818b01f6 0x278c62586f70a51) (w 0x16ec002817104de 0x22cc00782cf0ec6 0x3e04d82d1058e 0x20fc42382931e89))) (q (q (w 0x1bb418b409b9082 0x26ba055c00f05a2 0x3ec0d944258d12 0x23e4574886a8987) (w 0x1c4e08281b68def 0x2ba23b1cb1515d1 0x28e44a848838d5a 0x287a457c05711d2)) (q (w 0x22ce07d8315055e 0x16da45ec8cb1ea5 0x144432a45b78816 0x317401a83a89183) (w 0x9ac01acbf7204e 0x3342461cf5f0452 0x33f40f68ba7006a 0x216c0ad89ea806b)))) (q (q (q (w 0x7340e088cd91d2 0x3fbc0e688cc9273 0xce44a848cd878a 0x90c47489531326) (w 0x35c06d85268673 0x15ac49ece731277 0x8b459888cd0672 0x4c5fb8c25078a)) (q (w 0x7ec07d824300ae 0x26e2187c30f0072 0x38fa19cc9531326 0x23365f983c504ce) (w 0xf147f9826709e1 0xc4c31d8bf30782 0xd7c24a895089e3 0x24e4278494791d2))) (q (q (w 0x13c600980fb00ae 0x2bb249cc6270a2d 0x20444a8899f847e 0xefc141805711d2) (w 0x60e0c189c6935b 0x60c3fe899f10c5 0x20824d7caab133f 0x26ba4dbd01715da)) (q (w 0x26dc0e282af01f6 0x37c449c89ad135f 0x3ec1df82831f9e 0xc3c27880130626) (w 0x1ddc0d949ad8486 0x26bc5a08fd118ce 0x1dde0e282af01f6 0x15ac1fd8d9b0a51))))) (q (q (q (q (w 0x1ddc3138a8b0eb2 0x3640098adb038a 0x26b41af8ff3115e 0xc3c2788313055e) (w 0x1ac43fb47598486 0xabc02b894712b2 0x38b23bbc35f0626 0x28e44c147f7967a)) (q (w 0x18443bb87f711f2 0x3fcc118864f1d3e 0xf041e28c6d06be 0xc4c15784f10eb2) (w 0xc3e1218013061e 0x1cb45258e0304f5 0x405c47c89890696 0x19946408c9e89e3))) (q (q (w 0x3b742e8866d0af2 0x206c40c87fd0ff6 0x1ab43f08281011e 0x1cbc4e88a4b16b6) (w 0x2d04633834b0e5a 0x9ec75c86be8af3 0x1d6474e86fe8eb3 0x26e427e8eaa8eef)) (q (w 0x201c2e8808f162e 0x15e43bb88f311e2 0x3fd22bcc1cd038a 0xf1411487f784ce) (w 0x18ec1af84f10af2 0x379a278c2af03f6 0x1a4a2bcc01309fa 0x1c4a4a3c8071d56)))) (q (q (q (w 0x1ff44118859011e 0x211c33689488e27 0x1ab4389877706e2 0x7144a387590e0a) (w 0xefc1e08283039a 0x13c437647139466 0x7ec121871305e2 0x28cc18a82af062e)) (q (w 0x13c618785790026 0x250c40782950eed 0x1ab47f582808e27 0xd24396872f1496) (w 0x1c4c3bb8c671fa2 0xa0c3f487588693 0x90c1a4835f077e 0x28cc18a82af03f6))) (q (q (w 0x1c5c18783170af2 0x3fd21a4c01309e2 0x7345f985551d66 0xf141148c6c8e27) (w 0xd245a089468eb3 0x90c31d84f10e26 0x28cc18b81fb062a 0xd2618785790026)) (q (w 0xf145f982f10fed 0x3fd2278c63b0782 0x22ba2bcc2290546 0x18ec2bc83bf06be) (w 0xc3c18a82af062e 0x15e612183490026 0xc5c2bc82f51b7d 0x15e6009830f062a)))))) (q (q (q (q (q (w 0x20444c9808f01c9 0x7ec1a489530af2 0x90c02b830f062e 0x3acc46683c081cb) (w 0x73437483c4861f 0xc3e56d830e8693 0xbf425280cf01e9 0x33e319839b07e2)) (q (w 0x3d615282a31c7d 0x3e4a07bc09701ed 0x24ec56d80f7028a 0x36fc71e86551a2e) (w 0xe7c71f822d0486 0x71c06780f5077e 0xd244ca8ffb061e 0x2b6c18983150072))) (q (q (w 0x1a1c70e40cf81ca 0x2fcc75985551f5e 0x3d655486ab039a 0x13c40e68a991329) (w 0x3de07280f5019e 0x5161cf82a3077d 0x51456d80f7025d 0x33c27881cd132a)) (q (w 0x261207bc0e501ea 0x36fc71e86111b16 0x271c07d831712ea 0x1cbc39586ad15de) (w 0x21946c8834d12fa 0x26540e082af11e6 0xd7c06784f1039a 0x3d407b82a5077e)))) (q (q (q (w 0x21fc300414581ca 0x36fc71e861112aa 0x2bbc4e380fb062e 0xd34397872b0d5a) (w 0x1a34474885b02b6 0xa941df835f028a 0x7340e0899501ee 0x3d406782af09e2)) (q (w 0x318c16e40cf81ca 0x36fc71e8de30cd6 0xc5c18a8229077e 0x24f40e840f783de) (w 0x19541d0866b028e 0x8b43ac83bf1b7e 0x3dc06782110452 0x39cc6cd8a48828b))) (q (q (w 0x147c054851507d6 0x189c1eb81f10f0a 0x2a2c1e28147082e 0x3a7c11883bf0742) (w 0x5141898df101b2 0xe9a054c1ef01ee 0x8a43ac83bf038a 0x23ca07bc1ed03de)) (q (w 0x90c4db8681133e 0x7141d383bf0506 0xabc07d81ef03da 0x265407b83170626) (w 0x3de06780a901ca 0x1ca434089370d39 0x2a44ca80f71486 0x2a60f881ef01ca))))) (q (q (q (q (w 0x1aac07bc5031551 0x90c5928178828b 0x2c9414a853883a3 0x714434815b0486) (w 0x1a1c47b881f028a 0x364428541459552 0xf141e082830742 0x28ec6ac83be8453)) (q (w 0x2ba428586dd0506 0x8a40e288651b22 0x1e54121823f011e 0x1aac0a288f31036) (w 0x33c07280a91552 0x364463b850a8153 0x2aa40478fcb038a 0x3ebc40d839f0a06))) (q (q (w 0x1aac71382431552 0x2ba42078868828b 0x74404787050d5a 0x51434388f7103e) (w 0x2a406780e50486 0x364480681b4828b 0x26240e2845b10ca 0xefa0e8c8f3132a)) (q (w 0x3ebc708839f13f6 0x31b44be81d11c4e 0x2a406780e50486 0x3ff470841d1828a) (w 0x2a40678e270453 0x18cc7e24145828a 0x23c80b850a845b 0xa540e2886b02b6)))) (q (q (q (w 0x23e4410824318da 0x7443408145132a 0x2a607280cf0152 0x4a067c4371319) (w 0x56c29c40e5954e 0x74645989ea828b 0xabc308887f16fd 0x38cc374851712aa)) (q (w 0x2a41c68057077e 0x230c71d42fd8486 0xefc374800f062e 0xbf455480a9071a) (w 0xefc1fa8b8a85fb 0xc4c0798dbe861f 0x394187835f0156 0x15c4ac895112a6))) (q (q (w 0x2a417e89950486 0x389c09a8dc680af 0x4c35580f5071a 0x3c18b40138152) (w 0x97c01a40e58626 0x1bb471d8dc704d6 0x2a400980e5001e 0x22341c68c3e801f)) (q (w 0x3940078a8f15b2 0x2252007c0a90026 0x13f47398af701ae 0x39a454783150c56) (w 0x28cc072800f05a2 0x3e05480570026 0x4e0d282611b55 0x78c0f383d5178d))))))))) (q (q (q (q (q (q (q (q (w 0x694009824e806b 0x3092009c9ef001a 0x2aba02bc2d103da 0x3e4a054c1ef042a) (w 0x4c0f38bc707aa 0x22e409540f382e2 0x1534230815281eb 0x1fe43d78bad0336)) (q (w 0x3d40cb8cc901d2 0x1e145e3860b0b2a 0xd403880770022 0x4c00780f3174a) (w 0xb4405489ef00ae 0x3c05040139cd2 0x4c67d815501f6 0x1d94486401393de))) (q (q (w 0xd60c58909120e 0x121a02bc5431c91 0x16ec6124077999e 0x2a62a58d108143) (w 0x270a079c1f31b45 0x3cc2f440f589ba 0x22d43a641359c16 0x69626e8568832f)) (q (w 0x3572074c0e91f25 0x3afa130c3e308e6 0x84407242fd8a96 0x2cc02281d2861f) (w 0xa4c7e54349816a 0xf5e15283bc8737 0xf5a1fac6270c11 0x1a0c54943d7838e)))) (q (q (q (w 0x10de3428cd2881f 0x46222dc68f1d91 0xcfc63344618d12 0x13c60e48f56894b) (w 0x982285c68b0ced 0xf44593426187d2 0x14e634087d88a3f 0x19ea2a6c1db0df1)) (q (w 0x1624188455580ea 0x4d609a85e68623 0x2a52224c6810891 0xf3458345798d06) (w 0x156e0c5855a8b77 0x1da2f3c8d31179 0x1a34001407787ba 0xf76348886c8007))) (q (q (w 0x17fa12bc2570bc1 0x11dc24e45e18d22 0x12762808d5488ef 0x17fe1d5818b076d) (w 0x26fa230c63b08c1 0x62c232462b8d0e 0xbb633f82ec88cb 0x1da110c6850441)) (q (w 0x18ec0014077823e 0x11de31d84768007 0x396233bcb8d0369 0x20d4121467b8a0a) (w 0x1b4402d8d1c8d0b 0x1a3e2d389c88d17 0x1e7a07cc18701f1 0x56c5e7418786de))))) (q (q (q (q (w 0x56c47b469195d2 0x1ba66c8868710d2 0x1be640f86871035 0x388a389c0fb036d) (w 0x2192394c38d1512 0x23da395c8690d0e 0x3923acc8f30d0e 0x1ab43c6476583f6)) (q (w 0x21ac34088648eef 0x1e7e6f18dbe8f1b 0x273a3b5c76b025d 0x255c19587d98206) (w 0x23da3f4c8cf106e 0xaaa3fbc82d066e 0xb5430742ab8162 0x40c4d842d588fe))) (q (q (w 0x1fe617086d288ff 0x29ba407c103036d 0x2aa44a98957134a 0x29e05388c490b3) (w 0x23644858325130d 0x1a2427783ae90db 0x22be19284368d13 0x23e2284c18b0a11)) (q (w 0x22ce55c885106f6 0xee2188c8810621 0x1d440f48c270666 0x14aa440c3b10e92) (w 0x38c245ac5291ad6 0x10a441848b985ce 0x11441f685a09063 0x27a410280890be6)))) (q (q (q (w 0x45446a48bd8c92 0x6ac007804a9187 0x233628284ca8357 0x47c02480f902a1) (w 0x279461640f980ee 0x2ddc3e1493b9b5a 0x184129854c927b 0x6aa2a6c34d0696)) (q (w 0x251e26984dd1cb2 0x1be24a4cb3d16f5 0x2cdc4c04993811e 0x351a4cfc90911ae) (w 0x215c2a849a58a86 0x1f5a4d6c55710be 0x18444ee49af847e 0x26f60e682a8936f))) (q (q (w 0xf841f18635148d 0xed422d886c8c6b 0x296402b49bf8316 0x7cc798855303ea) (w 0x19d202bc54319e2 0x27cc13285538a86 0xaaa4e2c39500ae 0x279c2ce42ab84d2)) (q (w 0x213c0078852939b 0x278e411832b066e 0x171a087c10f1d99 0x167a216c42d086a) (w 0x1d8a4f2c225043a 0x279e79e8763811e 0x26544f3876310b5 0x1a0e3418a0c8ec7)))))) (q (q (q (q (q (w 0x279e478857b11dd 0x18224f7cdb511ad 0x27a24f9c6730a3a 0x116448049fb847e) (w 0x244447e890518aa 0x100c6164a0d8802 0x27743088a0c941f 0x383a506c5d10b9e)) (q (w 0x283464887491a0e 0x1e4c4da88fb1206 0x18ac2d3818b0fe2 0x174c2e885d513ba) (w 0x2f945c4820a941b 0x1af405288c70dea 0x62c10e859b060a 0x166e01388791206))) (q (q (w 0x22ac0c585f114a5 0x12e42cd859f0b86 0x243472b88ff096e 0x1754506848b0c2a) (w 0x62c3f887930ee2 0x277417586110b4e 0x124a245c9070c56 0x1e6c2dc4493881a)) (q (w 0x33c421e85e88b37 0x1bec124443d8cde 0xde23d80368b73 0xb32506c5a71f79) (w 0x2e0425042cd870e 0x67e313819f1516 0x14b44ba853912e5 0x21842a1897b06f6)))) (q (q (q (w 0x8cc0284a338a8a 0x8ce287856e80a3 0x383c2f68b0d08a1 0xf44eb8a4383f6) (w 0x15ec0c587f316b6 0x3c484890b121a 0x12bc5be403d8132 0x15ec60f85a50b3a)) (q (w 0x275c48689071212 0x134c007818b0fe6 0x2404606882e895f 0x12bc48784dd09c6) (w 0x2892257c00f09a6 0x2a4523852d0ad2 0x270c30886131222 0x1f443bf890b120e))) (q (q (w 0x3c0c5890d073a 0x2f140aa88b0949f 0x1ab447f882f020a 0x2996007818b09ea) (w 0x107c1fd8bd71bc9 0x240418b803b08a2 0x293c4878eef14ca 0x1fcc5ad803d095e)) (q (w 0x2424483890b0af6 0x264482818b121a 0xf600788ff1482 0x3c1448784e30915) (w 0x19b420f88530b96 0x47c01d882f08a2 0x1e1404c88fd120a 0x2384484823f1216))))) (q (q (q (q (w 0x2d6c27a86ad1156 0x122e007818b0fe6 0x214c257c1c31bf5 0xc64157814902b6) (w 0x62c45589090916 0x2404009800f11c2 0x2442245c00f11fe 0x70c21f826d0aa6)) (q (w 0x2dc05985cf0ba2 0x294c5ad82830b96 0x2424485823f0fe6 0xbc5cf8243083e) (w 0x62c480848b03f6 0x3c00988e10132 0x107c2f885ca887f 0x242c0fd8b9f14a6))) (q (q (w 0x22ac4708909047e 0x122e0c587f316b6 0x19bc487861101e9 0x3bbc41744e39872) (w 0x3c0c5856909be 0x174448884e30a5a 0x242420f85cb0b9e 0x30f442944e3801e)) (q (w 0xabc0a4815502b6 0x1144709803b0632 0x242c483890509c6 0x22ac4708909047e) (w 0x2d6c1ce87d10efe 0x3c0c580130fe6 0x3c00980990916 0x3c52088ff087e)))) (q (q (q (w 0x5e4485403d807a 0x1fcc525823f1012 0x2424470800f0316 0x1d6a21fc243001e) (w 0x2892245c80902aa 0x27642b48b350c36 0x240c4d884b50962 0x62c1ce877f11f6)) (q (w 0x23c007852d08da 0x119c11c82410a4e 0x107c302803514a2 0x122c44a88b5055e) (w 0x1efc5e686ad1012 0x241c2bd818b13be 0x10fc1218013121a 0x3c48488ff007a))) (q (q (w 0x9746b38420807b 0x218221fc58b0862 0x161c2bd874706ee 0x76410e843f0b92) (w 0x1c1c13e8a5300be 0xb9c3f98b5b0cfa 0x1a8c3af870a8917 0xd5c157860508da)) (q (w 0x76c11a85c50482 0x1cec4ef87bf0916 0x122e1e587c306be 0x2074258c08f0049) (w 0x122c4b3889b096b 0x12d2245c67d0796 0x11b438744b5925a 0x279411a8b0506ae))))))) (q (q (q (q (q (q (w 0x1fcc4eb857b14a2 0x205c271c9df0f7e 0x19f425a875b1016 0xd7c39d82e717c2) (w 0x1fcc5ad8bdd0f86 0x5b45f0848b14c6 0x122e3f98b5b02aa 0xf3c3a384e30969)) (q (w 0x2941288c9f0b16 0x8d4127827d0b96 0x1f0c173835f06b6 0x1c1c12182ff0e76) (w 0x1fcc5ad8bdd0cfa 0x22d420f800f0316 0x640c582ff0916 0xf41218bcd0d5a))) (q (q (w 0x90c5bc8013001e 0xa44258448b807a 0x257c44988190963 0x62c33e848b124a) (w 0x122e01e8243001e 0x254c4a8887f0f89 0x15bc35385268aa7 0xb418b456f8a8a)) (q (w 0x1142e2c047142a 0x15ec62185c68cdf 0x24fc5e2883c8d4f 0x2d6c4eb86a68e17) (w 0x2f1441f46a78fe6 0x3b944a2470f9282 0x1c2c38786a70f8b 0x13d4356835b02aa)))) (q (q (q (w 0x1a9e20f800f0316 0xc5a444ce9b1111 0x290c01f48ff973e 0x2d6c4eb86a707da) (w 0x1f142bd88ff0fe6 0xd6c0aa870b0e1e 0x3c0c584f50d5a 0x1a9e3e9835f0026)) (q (w 0x29440828275036d 0x25d44a1897d1082 0x107c353855b130a 0x1ab4337809911fe) (w 0x4c33e874309ea 0xd6a353c00f0316 0x6343e9835f0106 0xe40728313055e))) (q (q (w 0x1efc27a86ad01f6 0x4c007818b13be 0x72412188890d4e 0x20e04c866f02c6) (w 0x20c0b681c30add 0xf424580131e2e 0x3a6c3f680b48107 0x6343e9835f06b6)) (q (w 0x2641218895055e 0x3c0c589df0f7e 0x2ac44a41c38026 0x285407241c38386) (w 0x2b6c7308889008e 0x2222023c099061e 0x1f4c1af835b0b8a 0x90c44a82af031a))))) (q (q (q (q (w 0x62c4ef87bf0132 0x2fac3e9456f801e 0x15ba2e2c2431112 0xf40e181bb008e) (w 0x11e245816d0026 0x70e4bd837b10c1 0x260c07a87531b85 0x25bc27140f59302)) (q (w 0x3d42bd8bd7126a 0x1f443d88553048a 0x1fcc5ad839d0fc2 0x263429b818881eb) (w 0x9164bf886712aa 0x138e228803b11fd 0x3d617380f50385 0x74c2a18f310879))) (q (q (w 0x47c01682c702c6 0x1400783170626 0x15c534876a887b 0x53a02bc0130a86) (w 0x291c1f584ab1696 0x19a255c63514d2 0x12ac1d48a770b8a 0x58c163805703a6)) (q (w 0xe40178c251112 0x14007843d0422 0x138c21180130016 0x144c0a740678132) (w 0x58c7c083eb03a6 0xbc6df814b00ae 0x39456d8c250072 0x3c4018067061e)))) (q (q (q (w 0x2af421180130016 0x122c04c803d09c6 0x3d2017c005000e 0x17143e9824506aa) (w 0xc5437682af031a 0x58c0e9811f007e 0xbc04180470cde 0x277c12187e10f7e)) (q (w 0x107c2118abd073a 0x64007818b09c6 0x122c04c803d0026 0x90a017c005000e) (w 0x11c33e87431f2e 0xf4017800f0316 0x3c9201cc007000a 0x219408681b506e6))) (q (q (w 0x24a44b188971286 0x90c0aa89f5156e 0xd24043826306b6 0x1cec5a7828306be) (w 0x1401e802f0132 0x13d435680390152 0x3c0c5867d0e86 0x125a017c013000e)) (q (w 0x2a40178d371c16 0x2eaa017c0130072 0x15b45348b810bd2 0x2c0178543138a) (w 0x122c00980390152 0x23fa017c007000a 0x1cea01cc4e30066 0x7c4153404796ee)))))) (q (q (q (q (q (w 0x72405b84f10556 0x20e80b89e080af 0x54207ac4b10cf9 0x157420d8077032a) (w 0x2c667811f07d6 0x52e211803880ef 0x195407c80770a4d 0x18a40a58ccf07d6)) (q (w 0x378c17a8229187e 0x84418a8adb1b7e 0x1c005811f1dde 0x3aac4f54077805e) (w 0x3e41b3808281f3 0xa4c0d740f982aa 0x39c1a688f311e2 0x39c04188f881cf))) (q (q (w 0x373a041c15501f2 0x1ec404d876109be 0x20c293852d073a 0x16946f182f50452) (w 0x3c0c586550ca2 0x6ac0028007007a 0xabc03b8243005e 0x29144ac4083984a)) (q (w 0x23ca04dc8e912a6 0x55407c87d3143e 0x105c3278de30a4e 0x17046ba40e7855e) (w 0x14b4073414b8a2a 0xbd4114809b0b2e 0x134c0a584170c9e 0x3c0c58c250106)))) (q (q (q (w 0xbc0028007007a 0x23ca041c0770486 0x1d0c1498835086e 0x39e0c5867d0e76) (w 0x29147f280f91161 0x262207cc1ab0fa6 0x3e607c8fcb13e2 0xde40f484590e91)) (q (w 0x114c1968dcf0a5e 0x21d447c8a610fa6 0x3e447588f3105a 0x2f3404d87730372) (w 0x3ec1578fff01ce 0x84418b83131be2 0x1e1404181ef0432 0x1c01e800f0316))) (q (q (w 0x1dc121802f000a 0x2b6c1fd803880ef 0x22cc1db40398ada 0x1d0c01c85430a8a) (w 0x14003803d0cfa 0x2244017800f0316 0x184433386848107 0x62c1ce87e10ca2)) (q (w 0x22cc2968083001e 0x14003803d0a86 0x20e448802f0a8a 0x20ec476866d10bd) (w 0x151404185111702 0x13d435681ab0a82 0xbc007818b0016 0xc5201cc0391122))))) (q (q (q (q (w 0x49c3ea83170f3e 0x152c33a407780ee 0x1bb427b85e5072a 0x3946128ae31cd6) (w 0x2c017830f1cd2 0xe601c8adb00ee 0x1de007818b0cf9 0x1261fc80490839)) (q (w 0xe92041c1270fa9 0x13c2073c67319e2 0x17c411040f98016 0x26ac459414b8ac6) (w 0x403c60b419586be 0xcd43218456835f 0x17b417641b9865e 0x11d41b7885083a7))) (q (q (w 0x2e4c17388530d4a 0x21746d385ed0cca 0x16c477682251092 0x184c42a885d0c8a) (w 0xe743f087d113c6 0x3bec42742118d0e 0x159c1084229801e 0xdbc11488528423)) (q (w 0x212442e88511166 0x270443442298cb2 0x216c43482110ace 0x3164171857c8423) (w 0x1a1c3238e530b66 0xe02122c5db0c26 0x6e41738229067e 0x1d443a48735048a)))) (q (q (q (w 0x1f8457785db0bb2 0x1fc450b82ed0f62 0x2154424885d073a 0x1f4430984490d0e) (w 0x1a1c27284eb073a 0x8a6108885b10d2 0x8a41ce81d310dd 0x21a430986870422)) (q (w 0x184c224886283a7 0x12c4426421190d2 0x7240e587fd10a6 0x19f442a884910ba) (w 0x8440e9884b0d0e 0x33ac10841c990d2 0x7244f189c109a6 0x31ba0e4c1d310d2))) (q (q (w 0x74e11f8a0713d2 0x1bac2da86490afd 0xa2414786b303d2 0x74e11f8edd03a6) (w 0x8465ab87af0c19 0xf1c3b683b31481 0x8a651f874f0e6e 0x255a028c0510cad)) (q (w 0x91646788371392 0x17ec153c7cd0661 0x35dc2e489f1184e 0x1abc5188b5b0ba2) (w 0xaae1b380b90cfa 0x10da153cc27054d 0xb1e33e87430636 0xaec22c845d0a75)))))))) (q (q (q (q (q (q (w 0x309c153877b0ea2 0x884219867d0d5e 0x3e842fa42a7858e 0x17244f882ab0bf6) (w 0x28c45ad8ae11aee 0x2e4248867d0d5e 0x1744110843306ce 0xaac2058c5a8557)) (q (w 0x1df42fa83210866 0x19f43a18a3115c2 0x8841b380b90922 0x24c444f82a70ba2) (w 0x2e424884c912d6 0x26042e8822106ce 0x23dc26482c711ee 0x6cc0468efe8443))) (q (q (w 0x340c7a3408d836e 0xaae5338976854f 0x210c11a810315d9 0x25544c68c011956) (w 0x25a4155868d0d02 0x23c00788db125e 0x207406e88bf052a 0xb1e3c089b08557)) (q (w 0x2c4a155c2ab1309 0x297a176c1c71faa 0x345c624430f9faa 0x93c296835b0b2e) (w 0x16d40f482510a4e 0x259c496889b036e 0x40c4aa8781117e 0x2c5400788db1086)))) (q (q (q (w 0xc9c4c589550f02 0x1e043ec832b063a 0x210c18781cd12aa 0x38406982ab05da) (w 0x2ec06e80d90596 0xabc00788db001a 0xaae102897684a3 0x22fc36f8a35061a)) (q (w 0x5a2176c00f11b6 0xa0c081867d0556 0x32bc46d88bf077e 0x25520b4c00f04a2) (w 0x6dc3c0808f09b2 0x40c1e082ed02d2 0x32bc15788db117e 0x103a0b4c00f04a2))) (q (q (w 0xa1c35942ab89ba 0x8d4140827d03fa 0x6d40ac8b1b1e3a 0xb1c33e87070dca) (w 0x236c4b3892d1136 0x23c4338781001e 0xf040e381bd103a 0x5a44218c1912aa)) (q (w 0xb6c16f8caf117e 0x210a0acc00f04a2 0x236c4f581031cbe 0x1d6a0b4c155001e) (w 0x1e040b4881d162a 0x3c1288caf117e 0x6ca0b4c15902aa 0x3064421810305da))))) (q (q (q (q (w 0xabc46d816912aa 0x5540078251195e 0xcac5f6415982b2 0x19f20b4c103140a) (w 0x2614372898b0d0e 0xf047028bee84a3 0x1d6c40e8287838e 0x25da128c251117e)) (q (w 0x23c00788db0c92 0x8d44c5867f103a 0x263445f828706ba 0x56412881551522) (w 0x8145b3894484a3 0x2fbc11889771452 0x236c1e283c10506 0xa1c40e808f001e))) (q (q (w 0x2552128c8bf04a2 0x207412881cb16d6 0x11fc46d4251850e 0xa1e1288843001e) (w 0x2074081829515d9 0xe3411a83c1039a 0x1a044aa898d1a36 0x3c46d82870f02)) (q (w 0x2614128884302b2 0x26cc4f54287917e 0x2554237898c858f 0x1a1c3c086811316) (w 0x19a2176c92f12d2 0x17442aa8a7f1ad2 0xe1c4bf889513be 0x26345b4835906be)))) (q (q (q (w 0x26140ac82ed1a4e 0x210c00788db0206 0x25244bf430f84a2 0x2da429b835906be) (w 0xc4e3c08985131a 0x1e041898b691521 0x7340e0895510ce 0x23c081881d061e)) (q (w 0x3c46d88bf050e 0x566128884302b2 0x15ca128c1cd12a9 0x512143ca2d0896) (w 0x2ba43708a4b1672 0x8fc0bc8984861f 0x6dc3708a4b12fe 0x236c45f8103011e))) (q (q (w 0xc4e0ac88f5001e 0x9463c0825105d9 0x3fec4c68d7703a5 0x28ec0ad815f10ce) (w 0x277c4f58a4b16b6 0x261408182510fe6 0x236c4b3892d1136 0x9464bf823f001e)) (q (w 0x33c176c5431791 0x2072198c78112aa 0x23d445f831304a2 0x31c44f4425182b2) (w 0x8fc38389770627 0x71c198897f0cfa 0x23d400788db117e 0xcc6128884302b2)))))) (q (q (q (q (w 0x25fc11f808f0c91 0x3c46d88bf12ee 0xcc440e815911ea 0x255460080ce82b3) (w 0x94442181590f02 0x22fa067c92f12d2 0x243419b818b17a6 0x33c2844159819e)) (q (w 0x1244205831084a3 0x272c4ed82ef04b2 0x15a42198b4f0e76 0x62c496889b04a2) (w 0x13bc067890d066e 0x39720acc84302b2 0x23d44c684290a9e 0xd8c1bc874d10ce))) (q (q (w 0x220401c851906ee 0x1ce422988db128a 0x134c2738deb09da 0x165c1ce89fd065a) (w 0x226c1498bd30fa6 0x62c45f8967125a 0x33c48688430aca 0x9460ac89851316)) (q (w 0x7ec4c68f290ce5 0xdfc66b88db06be 0x1d0c48689fd076e 0x22fc067818b0cfa) (w 0x39dc0744311867e 0x7ec5298039046a 0xa4c296892f01ca 0x62c45f835f121a)))) (q (q (q (w 0xc4447a4331819e 0x1f4c4fe88db0662 0x210c45f89850526 0x5644c580cf121a) (w 0x9ea0acc2510a5a 0xd8c12a88f50eca 0x1f0c067890d117e 0x292c48688bf050a)) (q (w 0x946067818b0fe6 0xc4614583330e75 0x259c44d84b50cf9 0x243440e82910316) (w 0x1ef2148c8bf019e 0x3c144334331819e 0x1a5407e89eb02ae 0x94404880930d66))) (q (q (w 0xeb446d898b004a 0x25a41918337065a 0x12c440e8311125e 0x19f444d892d12ce) (w 0x33c48688430316 0xcc40ac8955117e 0x5645e9898482b3 0x33c486818b117e)) (q (w 0x22fc149898482b3 0x12d2128c0cf121a 0x259c44d825109e2 0x243445f892f12d2) (w 0x33c0c5867d02b2 0x4a3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,824232407208960097),(4,1026919682631073927),(7,1581239),(9,16308986039),(11,810742502202146832),(13,29233222134318968871025431756740292259702395551754),(18,8782600301256811104263360223657998),(21,68008571363929545369591948),(23,117660295028871),(24,7969889740291080093831),(26,1089976670725079090),(27,133605092352135),(28,16711606407),(30,963870935370252352),(32,8657961056),(33,3122383375952297372136621685297776514333548554),(35,79173427667000),(36,1044953874295890055),(37,14362787926),(39,61056436064227560388222998),(40,9187577545773355704454),(43,68009235554798741209858184),(44,9298280542512569057480),(51,5132063707832086143327219508895809),(59,3539127),(64,869297543829495962),(65,118211594346631),(66,544755278406032920444406988938),(70,117578587792402862385053713),(74,163421989087055435124835434502),(77,9298167921727169372207),(78,139101174407347),(79,13208990271843865518118),(80,1121524413810270386),(81,3408064),(82,576519582752784426),(83,9150449853955188408377),(84,139104463012045),(85,1135044007845879987),(86,16980418785),(92,563013732679901244),(94,139102315061402),(95,10552798666439797186579),(102,127242468005662085500534803),(103,16241926258),(104,134700644655253),(106,954879131560116373),(114,136901748514982),(115,76473561092630749182853276),(116,8117441193576531902598),(121,9335142475223409205418),(122,38689315873756188189671441),(123,139104865222785),(124,1026944420367442055),(135,11437373171306787553299),(140,1116993321895460961),(141,11437801047360073637938),(146,37783101318056363772248104),(148,918831641232777354),(150,117659959230615),(151,1026919683100868776),(154,1090001415643291830),(155,990907379225952402),(156,4722884429266077171738),(159,12483166251),(162,2176931999321182937105),(164,4722848400468722704410),(165,563012082002829371),(172,16241590386),(177,61661120461090940959932552),(178,1089987120515678387),(180,544965794837250073),(186,123708548259985),(188,1360149213027319825),(190,11142342363015744405542),(193,562982392370012182),(195,114852675792886373519155245),(196,114852565058373786924490781),(197,1572993),(198,13651725658006848667698),(199,121508115734677),(201,14942371661443848749073),(202,76171292577585963893006397),(203,76473487157030715617493106),(205,121508719665298),(207,626472924476817991813362712770),(210,12987084355170791555159),(212,9335079445720152088721),(213,14362820694),(214,216198623455789070),(215,76171477315281166639186055),(216,157231907782670),(217,19193348118),(218,19193348110),(219,19193315342),(220,284383374490720373382679385148133515967118628992000034),(225,1134992874849968189),(228,9150287690829002579996),(232,824229104579993626),(233,2219279538096384770845379163306883088590256057274513768466),(235,80273610948643),(238,2028404386284037923462673126735878),(240,914337389266223238),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(244,14905419600110310195234),(245,62126769504303),(252,107214464712872),(261,10846928735012546469894),(262,10847144907794660253719),(263,777482566437148365988521435162),(264,614091709883496945490031198354),(265,121510196461710),(266,11275657350),(267,8412728726839155589314),(269,2312442301262406305528384630046738),(272,74960263567918360487796791),(276,623979813626244000695099809839),(277,117570471157442691138142214),(278,139104932602037),(281,1013430875927609497),(289,46),(290,5030592233854947294684041630638118),(291,10994736874783114616842),(292,10994736881380184383498),(293,1139544859096866925),(294,12483657899),(295,11544125578),(296,16242188402),(299,7383589410300383460056998363914283),(304,1139528917520498842),(311,133055269789835),(323,1026944423119028377),(326,284752808613717738307371589654),(328,16241524850),(331,7870367246532081557997141132328977),(336,139104932561077),(339,3568293472953451970434335979400704360628559878),(341,12987070844371909402653),(342,9298023808193931870364),(352,1338782651207984607975840436797446),(353,11289920813158069854226),(354,7627097208897392872371151748735037),(355,846779546229276694),(358,1094480824873951386),(362,1094498968694907027),(363,837769598330101906),(364,1089973376620331187),(365,1089971177462849682),(366,1089973376486105234),(374,139103321989265),(379,14315231909132372639788),(381,133606300901530),(382,9335079443522538135702),(391,16616688732438838669024236502295650318),(392,576496489585778713),(393,91281020544749523496722474),(412,67705158993083867435548686),(413,1139547059998621724),(419,7505387856700126030729720984199195),(447,73146874852003912710742054),(450,2515266397298923014271456770277404),(455,1026944423119003801),(457,59822521210098784730594229708680224808),(460,1117015867252408409),(461,837705268107534379),(462,3383424),(465,76472675437228434505547921),(468,121509323694222),(471,4722911482202137485337),(472,2434136767347830231678982132613144),(473,2535581007247792759327058047754287),(491,869298093518168209),(492,133605830877331),(493,14794739153262386675778),(494,4464621025927824416824),(495,138555110088899),(504,139104932790453),(505,1468220762355195910),(506,1139547611231699154),(509,1121521666642092235),(511,117661167575174),(519,1585335794821431325),(520,1000285777286429109445917474850),(528,181424519471114),(530,4464634536726975152184),(531,7158178974346951868550),(534,199018786078797),(535,1630361895557636173),(539,1441220604597854264),(543,32945995870857868700041226),(547,1116998272919207993),(548,563013732679901276),(549,1026944424931295426),(554,14315123814493300736017),(557,1441214007528095791),(560,100614307520609),(562,1089976667638071334),(567,9335174022963675021472),(568,9150593984536695742522),(570,869297542688546844),(571,1135040155125219384),(577,1089988771796639890),(579,7969898747490334834823),(585,16617236399591422518548664261655207942),(586,11585037196439035723823),(590,136903627710614),(592,9187577550176570228888),(593,102814740168816),(594,648550785223090219),(599,15100780689),(600,1072094763337013074250831249425),(601,1094493471136882835),(603,1540279456911474758),(604,1540279456911474710),(605,1540279456911376406),(606,1932092074401251350),(609,19194372122),(614,968382781602865235),(624,4192710258614144095408718211193115768867061794),(628,125906296438807),(632,1026944423118971025),(633,52174511276858908223245567086349860904),(634,3506304),(635,9187505488733838868674),(636,8412692696941886718105),(641,16980385952),(643,1414190210337841178),(645,1441218405574451217),(651,139104597016753),(655,9335079440223802286234),(668,37783101309053562094321711),(670,307039356319737415769300418588),(678,52174349017582079009859655311515041832),(680,9335079445721964413122),(684,757653760826863226768471777298),(685,11807051219843796566064),(687,106394622287662012103843857),(688,1288082823701569558),(689,68723839295536),(692,1585337444088905816),(699,1013430876934217881),(700,68725987016733),(704,194621209395299),(705,4243142982560129671197),(715,70375254491224),(717,15053083657681976754216),(730,14942159963120948363279),(731,36271648864092855810228258),(732,14905446625006609326090),(733,2028471242300489109506482273075206),(734,136355079970966),(735,4722659249834464329753),(736,15638003880),(751,277331515939561726010775109666),(752,4612231007314788229180),(753,13429788193594314162220),(755,9187491958689811898422),(756,15906472108),(764,12282192019),(767,175926223011888),(784,13724918087124272185396),(785,13724936101522781667380),(786,921139219441970303187357696050),(789,544997684231733304),(790,1139544311555875029),(792,76473745596115677668245698),(795,1135041812513849524),(796,1135043461982617780),(804,4722830383870988599310),(813,23689642006),(814,76169410888086656026796054),(817,11437526317883373985814),(827,117578587792400664234311706),(829,1121529912307687559),(830,3539072),(833,563013732344275036),(836,544999333096251417),(837,47521665582371876790987580115957989382),(839,316949224232528772159135596569),(840,270248416054059022),(841,216198623187353617),(842,14351864145614343323654),(843,106115489964203),(844,14499438098204019736582),(845,14647012050793696149510),(846,9187505493130476003485),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(852,1121515067424448672),(853,16913465473),(854,3514655),(855,3547451),(856,138553498378336),(857,14315123789751604543522),(858,837768498281513018),(859,9298023808193931911324),(860,106115422896285),(861,9298167931629888307354),(862,14499591230488700059682),(863,11142671169219251716110),(866,3350805),(867,68725987049560),(869,3449113),(870,3514649),(871,3547417),(872,163425615864559321056148537350),(873,282270278373146871828672757766),(874,3416349),(876,136904298406033),(877,3383583),(881,136905573982361),(882,3547423),(883,14794739135668052885538),(884,1116994972639305755),(887,10884029392041627942946),(888,14765211787),(889,3186987),(891,10552672619533012271118),(892,136349106577424),(894,8412728729038313152706),(897,211692274780913678),(899,3547439),(900,2271877479334687806636249575604240),(902,174242352316368503129464844244816872292370),(905,19194372110),(907,139103321989277),(908,123314123386405015691821122),(910,3547447),(911,2028399433919380983149711151349784),(914,3350841),(915,1139544861982433421),(916,9334921798841533825192),(917,136349911883804),(920,14020088512500852293692),(923,80273610948709),(925,70373106712624),(926,252231818252861462),(927,87969588183136),(928,8929174493463661691014),(929,3547457),(930,14647165200672710262850),(931,411078048925822023393198867443441444667426),(932,14942313105852063088706),(933,80273610948710),(935,80273610948720),(936,15052993570294320398402),(939,1837515931799576582),(940,136351925149754),(941,157233317101585),(944,111230473572470910314348591),(945,9298167905232011780113),(948,9335169527058145902764),(950,80273610948714),(951,3383639),(952,3449175),(953,3514711),(954,133605831188693),(955,15828270287828104183920),(956,252231819058159630),(961,3514721),(962,227),(964,136355885244595),(966,138548935139356),(967,9298023790046486437952),(968,11611144321),(969,3449191),(970,16644055146),(971,873796744135131270),(974,16644055142),(976,136904567431383),(977,105560834596928),(978,35063091916325800731099158),(981,517250467903347459517702984790224400875586),(983,136355885326525),(985,503677389707852678174544659028867109503046),(986,4381461043096104420541146531512456),(987,76472970819354333613318338),(988,157236001693722),(989,9150404801458388541468),(991,3416435),(992,864776897878794299),(993,70373106745392),(995,123709487841433),(999,576509136654090295),(1001,62126769537071),(1002,118211594076295),(1003,576493741612023834),(1005,819734300173066256),(1006,122408203798455938494070850),(1007,9298276039463032750258),(1009,1950089428668301334),(1010,63229435666531),(1011,7969961829223347151000),(1012,74961665777190734366769202),(1013,972895727079022663),(1015,37783396497502685851615297),(1016,3440768),(1017,3473536),(1018,133605160050889),(1019,9150422813657874776121),(1020,282270278373169389826809610246),(1024,114852565094406983399596124),(1031,157233853964302),(1034,837748699420811279),(1043,2312442299146564760276648040136722),(1048,125357748625547),(1068,113648177637747584222003296),(1078,1116998272918880313),(1081,819735405792378934),(1083,837749804301860922),(1085,136904768684149),(1087,123153020641376),(1089,235849203818510),(1090,963869287847886934),(1092,770195260403957896),(1094,103366643826860),(1098,102816283836554),(1100,14161502355),(1102,133605830647955),(1104,13557153863),(1106,1135006073687965820),(1108,68917073748280760425775261),(1111,11806479223652350386231),(1112,5682173688787065561110),(1113,1135009371148263485),(1114,1089988771125084306),(1115,136904768463029),(1116,1000293334364073784938147889181),(1117,8966144558747664728211),(1118,7261850414946503147444184432369706),(1120,136904768757913),(1121,100062403944471),(1126,1121514518809354390),(1139,76473560966526660678877340),(1167,133605831139506),(1169,18777373921608059592012769921887248418),(1177,100063074705447),(1180,1139547611231387825),(1181,36574175493948582075613232),(1182,79173427667004),(1187,8965955363578688839769),(1224,133605160050886),(1225,1116971881082511375),(1226,16913268865),(1227,196819561537603),(1228,196819561537571),(1229,14020520895449146466411),(1230,66524816007216),(1231,96723216019022086518161456),(1232,139104597057723),(1233,16624574910307145563291670),(1234,139103321858221),(1235,1117015863091576921),(1236,68723839205405),(1238,1139534415615557660),(1239,4722848401019082498074),(1240,8590114830),(1242,3449209),(1243,1103448436743397464),(1244,216198623187353614),(1245,252231819058135054),(1246,8301904125215703892129),(1247,96723216019022082289926191),(1249,13872496542763753201752),(1251,157234122432534),(1252,38690090808156164995727385),(1253,576527280542253112),(1254,7261360160768999016161786257309768),(1255,576491542320398358),(1256,3383611),(1257,9664512097),(1258,4722911466257004249113),(1259,3481959),(1260,4722884455657577693222),(1261,576527279736946744),(1262,544999334170386520),(1263,3408000),(1264,576493191252230170),(1265,702645112874147868),(1266,1612345298024603689),(1267,102262299713594),(1268,11142297321521979711530),(1269,8590147606),(1270,139100771770515),(1271,100063276458038),(1272,562985691509047338),(1273,9335151513211942437019),(1274,1441214007528063023),(1275,576524531696156754),(1276,75264561522086766211317954),(1277,91277847448039477437923375),(1279,576496490391142429),(1280,100617260548135),(1281,108205613165563492789141574),(1282,157233853972505),(1284,8965991420966902775942),(1285,282280554095039643588122443794),(1286,886401642377635721902182293551),(1287,13208413754460270772297),(1288,9298167937122211668057),(1289,13577348635934796931113),(1291,563016481593065532),(1292,963853890657984601),(1293,1288082823433101326),(1294,139104596893867),(1295,576493741612089370),(1296,1288061932712206361),(1297,725165861937872960),(1298,995401079087431744),(1299,247617025508219547944967749660),(1300,136904768675993),(1301,1139547611231568050),(1303,963850593868234838),(1304,28455182449),(1305,1013431419038867503),(1306,3449143),(1307,563012083009732650),(1308,4722848401019082522671),(1309,3416379),(1310,2580767),(1311,1134987379708313724),(1312,864771402066083904),(1314,563012080190840879),(1315,139104597278924),(1316,16980222106),(1317,3481903),(1318,21270183481367067735327128900281384994),(1320,4722884455657577725994),(1321,576487143736950822),(1322,13087752348),(1323,1008923974476578905),(1324,1802435),(1325,3383607),(1326,133605831139509),(1331,4722830383871055749134),(1332,16980418780),(1333,1292581477406097430),(1334,396364600662482970),(1336,2547999),(1337,544997681681326127),(1338,4722884429816101527578),(1341,1139536064882999490),(1342,9150593984536427307062),(1343,3416445),(1344,16309330098),(1345,9150593972441799458873),(1346,2434136759790973803798492227059736),(1348,16980418748),(1349,139104933011672),(1350,21270163250965454835942612282781663298),(1351,106115422896301),(1352,1139516821147631770),(1355,14430003350),(1357,18136064257745605194104854),(1358,1139547611231699122),(1361,1139547611231748312),(1362,576496490189807633),(1364,16644833409),(1366,136904768757975),(1369,3800277003555106373646),(1370,14765670539),(1373,837755299443515453),(1375,1134992875118403645),(1377,777502514082242013876017578031),(1378,8966135551548611543186),(1379,391843957598208026),(1381,1008908577555210283),(1382,116560246309013),(1383,67707852753721205614714937),(1384,16309330130),(1387,1135006073687965825),(1389,2040037),(1390,157233317068817),(1391,123314123386405014953541657),(1392,3481969),(1393,118761685704839),(1394,91280762389425426790735886),(1395,128107534418070),(1396,157234122432526),(1397,8412557571358597644445),(1398,216198623455789073),(1399,3449203),(1401,7932847631706153353351),(1402,118761685803158),(1403,117657945956491),(1404,103366642786347),(1405,123157516566545),(1406,139103321694353),(1407,16624574905800796888285198),(1408,557133773543498658208816439354),(1410,2170465435547780508135207559380998),(1412,13872496542762679066649),(1413,1116998267818156087),(1415,38688024574640084908064782),(1416,11142090152090762821673),(1418,2351232),(1420,13651153631026661179442),(1422,16980582581),(1424,1116976274834137143),(1425,12215189671),(1426,136351925076011),(1428,136903694131305),(1429,8929061901821495361670),(1430,886438214855515747064765530159),(1431,13208332681418425950255),(1433,14020088509751603503133),(1434,2089335797133173826439968242941962),(1437,123154966913130),(1440,837748699420827695),(1442,9335079437474352136386),(1443,1876088),(1444,11031603344631304355874),(1447,70373106745400),(1448,9597616150),(1449,139100838338653),(1450,120960373448851),(1451,851282596369686674),(1452,139104932503731),(1453,3481963),(1454,576524531696025650),(1455,11585073225236054728730),(1456,3416427),(1457,1103514963975757970),(1462,1597594),(1465,14094123147),(1466,1139544860908855483),(1467,9664208945),(1468,79169199677487),(1469,14020088508102268911676),(1472,9187505493132019597506),(1473,118761685852310),(1474,123709488177302),(1475,123623216985055448723996682),(1476,7084387452663326171179),(1479,7084252354570109820987),(1480,133605092835482),(1481,123617277192009961460531234),(1482,1540297598853333017),(1483,118211594215559),(1484,8412710711340798935190),(1485,157231907741707),(1486,13758939278),(1488,11437499272096421175334),(1489,70125667395848190443806784),(1491,869297544030929050),(1495,133605160050838),(1496,8301998709604642725911),(1497,133605831123098),(1498,139104597319868),(1499,118211594494102),(1500,819734300642893839),(1501,100065222246415),(1502,8154384215269987958920),(1503,2150183023526277184971203076702218),(1504,14094540954),(1506,157236001456153),(1508,123709823656081),(1510,3506368),(1511,1292566082363932698),(1512,1121520016703504534),(1513,576522879072927791),(1514,9335147001364232749195),(1515,13356005721448725102666),(1521,1414166021082071069),(1522,1099011914909311159),(1529,106114214789265),(1530,6936818031167108423821),(1532,139101174235293),(1536,9335079445720152416409),(1540,106115422724249),(1547,118761685926023),(1548,123708011675801),(1549,15101296729),(1550,1950088878576943126),(1555,123616834470152191827386402),(1556,130307229155533),(1558,13208413754460270772294),(1560,14161469587),(1561,1396163716999209010),(1566,1026931779137937562),(1567,1135044011536842919),(1568,100065222598710),(1570,9298276039463033012434),(1573,115462278439051),(1578,76473561164708137047490754),(1579,11806425149669825175577),(1580,2535600816102142132265419658395682),(1582,1139540462862344379),(1583,29922832695026112912244742),(1584,1139531665762771132),(1589,136904298913997),(1590,106114147680400),(1593,12953321533),(1594,139102516641946),(1595,12953550897),(1596,12281339927),(1599,123157517303862),(1601,14765604891),(1604,103366643630131),(1607,307042983687456028022492430370),(1609,13651153627726985224245),(1612,65289927314005407328051336),(1614,972895730301067417),(1617,15089733922307694616582),(1618,1378133375638200343),(1620,1139513522008572042),(1621,1139516821147566234),(1624,8929066404872709161106),(1626,9335115471767922434203),(1627,1396214294534086678),(1630,123709823656093),(1633,11879669915),(1634,846779546229678251),(1638,1026942224498704541),(1639,9187505488733100589209),(1642,133605428011155),(1643,1441220604597854256),(1644,1139540462862344349),(1646,1139547609687875765),(1647,8929070911221921120426),(1652,1441220608355999797),(1654,9298280542512233480392),(1658,15906521293),(1660,117269494144196338226946082),(1666,122105197422654854925770786),(1671,66498041368780108440174737),(1673,102816485294234),(1675,134706416558269),(1676,13208413748962376736809),(1677,1139516821147631786),(1678,157236001693710),(1679,13288718411),(1680,106115422724241),(1681,297140974714950986839901093940),(1682,1026942225639629000),(1683,139101174456480),(1684,4237315833064303522959802078134545244209348674),(1687,1121529913046376658),(1689,819754099772031030),(1690,1914089222441812010),(1692,133605831155925),(1694,14765605011),(1695,106115020095645),(1696,1094478076094660755),(1700,15532703509397612847192),(1701,819735406262214710),(1702,73450582312183234219262006),(1703,103366643761299),(1704,8744666513181148037259),(1709,118211057164423),(1710,9335079437474217869466),(1711,15975704609030874193934),(1714,1103514961828012178),(1718,1008906378531954727),(1720,14462490573459618586630),(1723,11585118260682304167978),(1729,128107467563142),(1731,119311374540934),(1735,1540279456911474743),(1736,102265051283483),(1737,391843957598208014),(1742,9335169527061367193780),(1743,864790096045736000),(1744,1008911879311859776),(1746,139104596877450),(1747,85771571437596),(1749,103366643605651),(1750,13577348635934797389872),(1751,9298248963432396005392),(1753,1139547611231781052),(1755,247607957310063223079140941863),(1756,106115422920864),(1757,139104597016748),(1758,7969961829223346929810),(1759,16712106151),(1761,111225640025577860217970735),(1762,123709555220625),(1763,139101174456496),(1764,12064621012759039246370),(1768,120960373448861),(1770,13355929156955920621615),(1773,9150404799260976144438),(1774,125909115519065),(1775,1117015863091470423),(1776,1117015867252736089),(1777,134704335896755),(1783,139101174366381),(1785,8412728719690920362137),(1786,14094123101),(1788,819740898048262171),(1789,15100805277),(1794,106114214731921),(1799,13208386729564038815782),(1800,1089973376687440040),(1801,111064164450439),(1803,1135043453861634153),(1805,136347026014313),(1810,118209782366361),(1813,123708011675793),(1819,76171477310752275358351477),(1820,124806650757288),(1826,1135040155125457008),(1831,9150548930945954291766),(1835,134156727894231),(1836,133605160050823),(1837,15089733908563463725062),(1845,8412557571358731853959),(1846,9335169510015715664027),(1848,15906521260),(1854,2028374673607142817089751238328326),(1855,14094123083),(1859,118209782268039),(1861,123708011577497),(1862,11437499272096421175318),(1864,133605092581515),(1868,98967590600810),(1869,11879669898),(1872,1139544861982597307),(1873,837732759723499571),(1874,117657945169943),(1875,837769589873303595),(1876,1008905284121591904),(1878,117659959230487),(1879,684577383084515351),(1880,98967590600806),(1882,1630433370859986986),(1885,1116992771199459367),(1886,1094500068206264470),(1889,1396163716999208998),(1890,3367548648892260790728930442054176270729756678),(1896,7932973744041330139274),(1898,16711983320),(1899,105562780344367),(1902,109412398870107956040917039),(1907,122408351372412926619615298),(1908,19940793260981850140194676532354359330),(1909,747805852612901954708832616486),(1910,123315045737123898500644930),(1912,837770148085809267),(1914,123315045795672343192510530),(1916,487304290122605574901487157182466651111458),(1919,14351864159359312551942),(1920,136905574064281),(1922,9187505493130475708561),(1924,139103321694361),(1926,702640709861343247),(1928,15101075613),(1934,14351864157160289263626),(1937,8412728728487684751513),(1939,9150233632238566301712),(1942,1139547611231649980),(1945,13872496542763753201720),(1947,106114483224721),(1951,891425031574052344718489354278),(1952,11437526291494759424041),(1953,767614100285683728870908674075),(1958,123708011577489),(1960,9187505493131147100320),(1964,4125806661722910743014263376384913609589063714),(1968,139100838666349),(1971,74958713915298335143878671),(1972,950361788171845811),(1979,79172353777679),(1981,15369650290),(1982,9150404794861318774800),(1983,130304007536784),(1986,123314123386407213708361757),(1989,1693423836756484184),(1991,91276150149420264703877134),(1993,873798942822842502),(1994,720662261773983880),(1996,20771215915288153484462613428554760226),(1999,166029410197518),(2002,6235720156976914792593),(2004,74960116241692341310070841),(2007,98967590600816),(2008,33853022344527157685223464),(2009,13557612559),(2010,93698687838172068329078806),(2013,1026919682966642856),(2014,108203104088588605979025455),(2016,113648177466575609580175416),(2018,139104597057717),(2019,94909975115756512467681327),(2021,102262097961003),(2023,12148154512),(2025,1396214296614469687),(2031,9298275989428407902297),(2039,106114214764689),(2044,106114483200145),(2059,1135009369000632363),(2063,1116958686003912803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec0b68bf50345 0x2c40cc81528663 0x33342cb804d09a6 0x6660dd83310a5a) (w 0x1acc33b81570d29 0xbc0cb43318642 0x1342698c9904de 0x14b453d85470b2e)) (q (w 0x664433837b131a 0x62c0ac895506be 0x9443e98969125e 0x65e067890d117e) (w 0xbc01c83fd00cd 0x243449789ed01d2 0xcc446d8197019e 0x219c1bb837b131a))) (q (q (w 0x56449789690332 0xd7c27a86ad12aa 0x2245e987d305ce 0x19f401280930122) (w 0x226c1288293125a 0x33c486818b12ce 0x8ac0a44067917e 0x8743598eff13d6)) (q (w 0x23d41b1897f06fe 0x2f4c3e982e700ce 0x19f401280930122 0x259c44d8293125a) (w 0x22fc067890d0316 0x2ba2033c291130a 0xbac5a740cf947a 0x3a66138b930172)))) (q (q (q (w 0x27ac5a78343139d 0x37ca0acc3ab0316 0x107c1a341978396 0x2f42a784670a52) (w 0x14a44cd835a8333 0x2f5c2e4841f046a 0x11ac302422b8ba2 0x1ea434a8745056e)) (q (w 0x17bc2f18c8f0f4e 0x17c011825b0446 0x383c1408a53080e 0x1fcc4eb867d0e0e) (w 0x29421889df0f7e 0x1a2c0d942518af6 0x20bc4d0882c8523 0x17d41218293092a))) (q (q (w 0x182c2e7835f055e 0x1ec43578c550ce6 0x27741ce867d0c22 0x154441f878509a6) (w 0x21042d3868709f6 0x13f442288331076 0x3d343fd42b7907a 0x90c1498295105e)) (q (w 0x169c2e885f50506 0x19fc1ce87b11082 0x20f441f82b7108e 0x273215bc4fd108a) (w 0x1fcc30a89d7141e 0x20e434385a713ba 0x85c21584d3095a 0x13f4422883b1066))))) (q (q (q (q (w 0x19c2bd884100ce 0xade41f883d056e 0x20f2199c6130171 0xa7c2b1434994ce) (w 0xdfe15b856c86ef 0x90a1c0c0fb175d 0xe9641788410fa6 0xe941bd85451045)) (q (w 0xdfc2a1882f108e 0x23c14a834886ff 0x3c41586870693 0x90c1bf88451082) (w 0xdfc15b8dc4874b 0xedc1d287fa876f 0x2a2c6148134874b 0xadc2a1800f18ba))) (q (q (w 0x20a21d2c3a506fe 0x20ac0e687fb0692 0x211c340837f001e 0xadc2ba8841074a) (w 0x1a041b88a1e8693 0xe942a18846874b 0x20ac42080670576 0xadc0ad856d001e)) (q (w 0x20ec419869d1046 0xe961a4882d06fe 0x1a040ad838113d5 0x208c1d28a8b108e) (w 0xadc419883b0d3a 0xd24416837f1082 0x1b943ad82428703 0xe0442286870cfa)))) (q (q (q (w 0x208c0ad81cd0ff6 0x20b41bf8575038a 0xade42082b70692 0x74a1c0c23f1499) (w 0x2d6c15d82b10572 0x19f43f983810e0e 0xac648f806683a7 0x2dd21d2c68d1081)) (q (w 0x233a1dbc51d0c0e 0x20da1e3c8d90d1a 0x1a5c07943a5874a 0x1a5a079c38d001e) (w 0x3dfc1df43f9871a 0x105e0f6838d18ba 0x106e69381cd0a86 0x255a215cbbb0369))) (q (q (w 0x10f6554881f0abe 0x233c08a8d6d0619 0x28d43bf843d034a 0x2aa400786df0db6) (w 0x10f43dc842a887b 0x5542968243001e 0x9ac5d38c5d1b66 0x2a3c6e382af04be)) (q (w 0x3c0258d27038e 0x10f620d80f3071a 0x165c46789d5106d 0x115c2cb895688af) (w 0x14b46f08aa908af 0xa8c13584171b66 0x106c007804b1b8e 0x10f41fc8357055e)))))) (q (q (q (q (q (w 0x36ea079c38d01e6 0x9ae079838d0c4e 0x2234127800d05b5 0xe34007863319be) (w 0x193a1fcc26b01e6 0xfe43948dc70462 0x734250441781e6 0x7bc6e383c11efe)) (q (w 0xe341fc8ea1082e 0x105e1c6888c87f3 0x34127441b81e6 0x337466f841b1aca) (w 0x3c13583f916ea 0x26ea1fcc0f3071a 0x205a20dc1ad15f2 0x207c37c87db0d1e))) (q (q (w 0x10f67bb808f0ff6 0x3aec102832b1079 0x31dc21e89b90836 0x1844125441b801e) (w 0x26d457086450bea 0x1a1c14a86df0dc2 0x236446a81b70b4e 0x376c5dd88dd100a)) (q (w 0x12c1218ead0836 0x92e00783f9071a 0x1b7c11a8a351f69 0x106e10281b70e06) (w 0x92e1c68e2b0495 0x91221ec5970fd1 0x35b44a789530b4e 0x115a122caa912ae)))) (q (q (q (w 0x39c462e4457801e 0x36ec3c484570a5a 0x3cc5548de1071a 0x3c02583f90496) (w 0xe3475682c7055e 0x3c1fc824b1552 0x210408488d88497 0x4c401983a8858f)) (q (w 0x9fc2b48d6c87f3 0x1b8436d8a4b0efe 0x134c1d48089036a 0x14b40c783f9029e) (w 0xa0c1218e7118ba 0x353c154822f02aa 0x9ac5548357076e 0x371c7e7800f19be))) (q (q (w 0x3cc1e081cb038e 0xce2079c24b071a 0x35b44088115011e 0x3c9c536418f919e) (w 0x1f6a117cbbb011e 0x9fc19cc93308be 0x8bc0da86e11496 0xa0c121800f031e)) (q (w 0x9ac07983ed1b8e 0x72c007804b19be 0xf040e38fcf02aa 0x330c1258dc7071a) (w 0x1f6c4d140f39b8e 0x2bea117c805022a 0x3c1178aed022a 0x32ac11a82830486))))) (q (q (q (q (w 0x71c0798a91055e 0x92c6e383c10396 0x3ce007804b071a 0x27ac4d8815b1029) (w 0x2b2a117c9b11e1a 0x92e1218fcb0d1a 0x814121823f12e5 0x8f411b81dd061a)) (q (w 0x90c11f892512be 0x20fa135c6df146a 0x7f476183271802 0x249c36f8a3504d6) (w 0x92c121823f12c2 0x11bc3ca426b867e 0x249c0478819039a 0x1edc796432792c2))) (q (q (w 0x9ac033804b1516 0x249c80b8f590496 0x1efc102863b12c2 0x1b7451d834d06be) (w 0x1acc77f82790362 0x80c0ed823703fa 0x8fc492895f1b6e 0x3c121833f1d4e)) (q (w 0x1a047e541b18316 0x6c6121833f0362 0x337a135c68d12f9 0x3cc15084fd1516) (w 0x6c21dbc00f071a 0xc3c4dc8779063a 0x206425283270206 0x7140e6883f10c6)))) (q (q (q (w 0x257c00788d70396 0x260c1db88f1124a 0x25444be87950d02 0x11bc0c5823504d6) (w 0x25f434087951306 0x249c4b0826b12a2 0x6c411f87588363 0x8fc47288ed08de)) (q (w 0x9ae0c58d270362 0xc3e2b286810e7d 0x7c418789370895 0x1aac286879115ae) (w 0x15cc0c58db904d6 0x1a0440d430f8aea 0xacc58243279042 0xc240fe8203057a))) (q (q (w 0x1a0446c43f98616 0x115e0c5800f11be 0x405c22ec68111e5 0x6c411f826b061e) (w 0xf0c49c8cde84d7 0x2654554838d0542 0x62c007826b0496 0x1e144f9426b846a)) (q (w 0x32ac1508cdf0c4e 0x3c4ca8aa9071a 0xedc0c5430f8316 0x24dc340892a876f) (w 0x3ab4081834888d7 0x25ec14a8ab28693 0x104340808f1312 0xedc22b83270692))))))) (q (q (q (q (q (q (w 0x7340e58565001e 0x9ac0c58235061e 0xe3420d879c8083 0xede047818b0d56) (w 0x3c46c868711b9 0xd241db441b8316 0x73402086f90836 0x62c007830f0396)) (q (w 0x64a020c26b046a 0x3341c181810912 0x2c1439980e302ae 0x1de418e81e90dce) (w 0x8fc0ed818b0756 0x7f436f86810472 0x1b7436a89b90406 0x3360478103036e))) (q (q (w 0x2a2c26980431701 0x33418083f900ce 0x26e436f86cb146a 0x405c081808f036e) (w 0x20b442888071682 0x72c0e281cd0d02 0x238c1258fcb0eb2 0x3a9c47588e511da)) (q (w 0x76c0c5800f0082 0x9ac0d88241047e 0x10e2bd8f3e8083 0x62a066c103056d) (w 0xd2441640e38782 0xc9c57681450206 0x38c0e281cd0f1a 0x3c4ca84571832)))) (q (q (q (w 0x64e14180410316 0x24e416c8e2b1f9d 0x1be20d8c18b001e 0x7343958145828a) (w 0x1d641e0818b038a 0xa0c020818b0362 0x2bb437c41b18326 0x38c0e581cd0692)) (q (w 0xa0c0c5800f0836 0x13f40b287e681c7 0xbd407189391832 0x3c0d880f30a2e) (w 0x38e0c980410316 0x337c6b2800d1d35 0x62c00785170542 0xa8416c41b19272))) (q (q (w 0x38c55489390362 0x38e0c9818b001e 0x38c0c9c3bf0315 0x6c61f68d1e81c7) (w 0x7f608182b71d59 0xae2ba85110055 0x92e4bd868112e9 0x2bfc135c08f064d)) (q (w 0xf1408a81cd05eb 0x59406c8bd10096 0xabc0c5800f05b6 0x59622b86ab05e2) (w 0x3a2c0e6834905e9 0x115c0c5800f078a 0xc9c0e6802a85eb 0xe9c04781ed04da))))) (q (q (q (q (w 0x12c08a869d15fe 0x3640708bd115a2 0x8140b282f516ae 0x1aac22b846b0496) (w 0xabc020818b001e 0x2a6a015c0e305e2 0x2eec3fe880702b6 0x62c0078703011e)) (q (w 0xbd63c283f482cb 0x1be41a58a3d0eb5 0x73417a87590dd2 0xe841af82af0082) (w 0x2d5c07082f105b2 0x62c00780e3071a 0xae0c5802b078a 0xbd439581450eb1))) (q (q (w 0x384568812f054a 0xe341d08b5705b2 0xa0c1788041001e 0x38c01582670316) (w 0x23c75681ac828b 0x14440d6c18b001e 0x1aac0c586a909fa 0x51456b82a5064e)) (q (w 0xac14183bb04ce 0x38c17880410316 0x5162a185268057 0x2d5c16c80e105e9) (w 0x3c5548995071a 0x38c01582f10316 0x1cb452583128057 0x38e0c582bb0696)))) (q (q (q (w 0x20b2133c08f0d21 0x183c03342d98206 0xbd62a18a5885e3 0xc064be81791031) (w 0x23a2187ccc51a35 0x216a189c8f30d1a 0x2f418ec8650d1a 0x180c0aa846702b6)) (q (w 0x19c18982bb06a2 0x3c55483c71272 0x1efc51d85170c22 0x104141827d0dfe) (w 0x62c0158193061e 0x306440788228707 0xe9e0c5800f109e 0x3c4628c1905b1))) (q (q (w 0x220c38242d98316 0xb64020828304fa 0x1c1435683a7036e 0xc3c020828304fa) (w 0xe0c38b802b0326 0x2ab40d642d98316 0x73415483270462 0x1aac60c80410782)) (q (w 0x6b614189950316 0x1e3437b8ae908b9 0xaa64ca818b038a 0x6b412f83570782) (w 0xa0c13e87050d5a 0xb640c5802b0082 0xd2435682a885b3 0x3c14087030e0a)))))) (q (q (q (q (q (w 0x265422b80410316 0x62c16c83be8553 0x115c102824a85b3 0x13f475681b68497) (w 0x3c4ca86ab0aea 0xa0438286ad0316 0x92e12582a90082 0x92c0e585110ae9)) (q (w 0x92e0c586ab132a 0x3c04288866b0ae1 0x72c28142a98396 0x2a721a4c18b1552) (w 0xe9e03383838f0a 0xc74067834b0576 0xd2415483c70626 0xd7c0158041001e))) (q (q (w 0xb6412583a1071a 0x1a3475440cf8316 0x1ab451042a99f5e 0x19c15d834b0e5e) (w 0xc4c18e83a50706 0xac020800f078e 0x92c1d0838d06be 0x33e067818b05b2)) (q (w 0xd3c1a582bb1bf1 0xd26033818b001e 0x9f43ed82951265 0x1040c5800f0502) (w 0x17242f58fbc84fb 0x23c446289e711de 0x2d843c9834911e6 0x9f437f87011476)))) (q (q (q (w 0x19c327866b1792 0x1040078785153a 0xe841c6835f0056 0x33c0c582d90496) (w 0x15b41fd89f884fb 0x1e1454e854314aa 0x92c1d0838d0056 0x1644067818b05b2)) (q (w 0x99c37c40cf84fa 0x2aa4020818b039a 0x1d6439580f704cf 0x92c1c683a1019e) (w 0x33e0c582d906be 0x99c2a185731551 0x2aa438b872b0eb2 0x64a07bc18b0d56))) (q (q (w 0x92e0c5838d061e 0x62c0c982a31325 0x92c07b835f019e 0xefa133c6ab0056) (w 0x2aa40c583c1137a 0x62c152899284fb 0xf0c0e6899285b3 0xd7c133827d05b2)) (q (w 0x1aac554824b01ee 0x3de067802b0316 0x15ac33a80a90bd1 0x8c41c1865509fa) (w 0xac1e083bf035a 0x11ba054c0f70316 0xa940478327101a 0x62c0f880cf0776))))) (q (q (q (q (w 0xaec0b241ad81ee 0x1fec40288070206 0xe34033808f0fb6 0x7340e2826b0706) (w 0xd7c0d683c51d16 0x1040c5800f0152 0x2a607b80cf0056 0x9ac116808f002d)) (q (w 0x3dc067818b039a 0xd7c07141658152 0x19c2378eb11512 0x34cc0fc8e39153a) (w 0x3c11687290d6a 0x3dc01580410316 0x1702020c1650152 0xbe445b86510a1a))) (q (q (w 0x62c0208ad70782 0x1060b280a901ee 0x62c13581cd1e6d 0x2a46f7818a8153) (w 0x2a44d280cf0082 0x3dda020c0cf0082 0x2a604788110d1a 0x62c15182a50551)) (q (w 0xe940818a9a81c7 0x38140ad81658576 0xe841548313063a 0x64c1af839f071a) (w 0x1e146b68a9d00ce 0x38c00783c70056 0x265411680cf0152 0x64e020818b01ee)))) (q (q (q (w 0xc4c6c88e0502c9 0xe7c1c683a11f5e 0x62c00783c706be 0x2a7403383bf132a) (w 0x64c34687851266 0x33c01580a901c6 0x1044ca822d001e 0x168a015c18b01ee)) (q (w 0x18bc7e240418362 0x33e3548c6c8153 0x38e1b482b50699 0x19a07bc19b0299) (w 0x334752414d9456 0x5963ef8066819b 0x2c54015c02b0485 0x2d420c9c7b90317))) (q (q (w 0xac4d8419b8056 0x2424199890a835b 0x1f043e141b19222 0x7e601588f31216) (w 0x23ba116ce1b12f9 0x165a125c8f3185a 0xac27783af16a6 0x9ae23d806684cf)) (q (w 0x19a13ec5f705b9 0x182403342a38592 0xb2630680668553 0x19a16cc5f70c6d) (w 0xac1dc42dd9412 0xb6e2fb82da85f3 0x19a187c02b0ad1 0xac32543138c4e)))))))) (q (q (q (q (q (q (q (w 0xc9e0158644863b 0x19a1a4c02b0c8d 0x17dc241434b88f2 0xe7e24080668707) (w 0x19a21d2c60700cd 0xac2fa43b78056 0xeee01586648773 0x19a1e1c02b0ccd)) (q (w 0xb4c03342d185a2 0xed601583b485a7 0x2d8a1e2cb9100cd 0xac2cb43c78bee) (w 0xfee5d9806687f3 0x273a20dcc4500cd 0xac3e744578056 0x11ae316806688bb))) (q (q (w 0x272a1cec02b0739 0xac33e446f8056 0x11ee01587f088f3 0x13d223fc02b13bd) (w 0xac3f944818056 0x122e01589e08907 0x27aa24bc77500cd 0xac69444a18056)) (q (w 0x12ae4c88066894b 0x19a25acd3900cd 0x1fd403344b38966 0x136666a80668993) (w 0x19a271c02b161d 0x17dc59544e7958a 0x13ee52e806689eb 0x19a281c5f719d9)))) (q (q (q (w 0x17dc68b45099a9a 0x145e01589d88a2b 0x19a28cc5f7187d 0xac4fb453b9a82) (w 0x154654e80668a8f 0x27fa2a9c5f71b5d 0x396403345558056 0x15a672b80668abf)) (q (w 0x39122b5cbd500cd 0x17dc71b456f8bee 0x15ce5f280668ae3 0x27221efc3df00cd) (w 0x17dc6ce457d8056 0x165e2fb87688aff 0x287a2d8ce9100cd 0xbec03345c18056))) (q (q (w 0x171675e806685f7 0x1f0a2f1c02b1471 0x3cb403345e58056 0x17b654580668bd7) (w 0x294a2fac02b14a1 0xac7c545fb8056 0x18260158a668c0f 0x1f5a305c02b0f55)) (q (w 0x17dc66f460d8056 0x18560158fc08c1f 0x2a32313c02b14e9 0x17dc23b46298056) (w 0x18b62fb8e1088ef 0x276a0c6c5f70319 0xac552462f8056 0x11962fb84648c67))))) (q (q (q (q (w 0x19a08cc02b0231 0x17dc3a043d987b2 0x13e015804e8c6b 0x9ba31bc8bb00cd) (w 0x2274033426f8bee 0x16fe01585be8c87 0x162322c02b0c91 0xac01240598bee)) (q (w 0x191e2fb8b2c804b 0x2b92324c02b0e75 0xfd4033464b8056 0x193e551806687eb) (w 0x4e232bc5f71ac9 0xac38641398056 0x6e015801a8ccb 0x29214bc02b052d))) (q (q (w 0xac0d240a58056 0x199e01588b0834b 0x19a09ac5f70269 0xac0e840138026) (w 0xd62fb803483a3 0x19a334c5f71961 0xac5ae466b8cf6 0x19be54080668cdb)) (q (w 0x19a0c3c02b030d 0x17dc45a46739a5e 0x19de01588bc8bef 0x2d3a33dc02b1279) (w 0xac0a4467d8056 0xebe01583ae8293 0x19a33fc02b0fd1 0xb540334681928e)))) (q (q (q (w 0x1a16015899e85ab 0xc420cac19500cd 0xac07a43118056 0x67e0cf806681eb) (w 0x26ba166c2cd00cd 0x84403346878056 0x11e01580468423 0x12c2345cbaf00cd)) (q (w 0xac15344b18056 0x6be0d78066854f 0x3a201bc03700cd 0xac12840e98056) (w 0xe06015838084a3 0x10f20e9c02b03a5 0xac117443d8056 0x19e05480668057))) (q (q (w 0x23ca054cf7d1011 0x26c480422f8f82 0x1a367ef89588137 0xf0a347c6130691) (w 0x15ec69a46918c22 0x145c47746978906 0xbbc336469d91e2 0x11e435782b5092a)) (q (w 0x1a9e0e580cc892b 0xee2354c5a71c1d 0x3ef446245b78b6e 0x248a355c8f111de) (w 0x3ef446346b588b2 0x1ba63e486248dc3 0x1b8648386e11211 0x292375c2bb0291)))))) (q (q (q (q (q (w 0x55425046ed846a 0x1be63b8847a8def 0x1bfe0258ead0ccd 0x1c0646f833311b1) (w 0x12bc7568bbb0359 0x7144548cbc8e07 0x201431988a68e0b 0x1c0c38288c7088e)) (q (w 0xe3c25788cb11a6 0x179e2f388cb11a6 0x232443888d101e9 0x231c2578633900a) (w 0x71645385e7038a 0xfe422c86410949 0x12be1ce87e10d06 0x102c112c2251f31))) (q (q (w 0x192422983b9095e 0x12be1ce87b10bca 0x189a2f3c9d70905 0x26b433c470382b6) (w 0x1c2e04786088e0b 0x1c364ce8809120e 0x1f243cd83930c49 0xc6c19086e70d4a)) (q (w 0x1c3e1458ef88727 0xc2c06182e50d3d 0x17741db469f860e 0xc2410683068bbb) (w 0x1c5e53581b6841b 0xac432180d90b89 0x16c474d44e789ce 0x10942238dc706b6)))) (q (q (q (w 0x23743d7841b119e 0x134c27c84f7042e 0x139c2b486111196 0x2f043c283fb11a6) (w 0x132413585270a5a 0x232c1fd8bc107d6 0x190e469878504d6 0x150467a8cb51781)) (q (w 0x9ac27e82170836 0x236210bc4b50562 0x23540d986df1a92 0x3ec30883f511ba) (w 0x5542b484ab09a6 0x12d613584d10a4e 0x12d446f865b081d 0x3744293884f02aa))) (q (q (w 0x134c13584d101f6 0x139c2558217119e 0x1f5225ac8cb11a6 0x1dfc36d81b301f6) (w 0x14242af84d3061e 0x9ac321815502e2 0x233c29688d309ce 0x5c4284855f042e)) (q (w 0x190c46984e71196 0x5c41fe85088c87 0x139c3218527096a 0x1f5225ac26b11a6) (w 0x3ec250464384d6 0x12d63c284b48cb7 0x1cae0b3816b10e5 0x68417980d305b5))))) (q (q (q (q (w 0x2bbc23d42f386b2 0x1cbe19283b48e5b 0x243a25ec4bd0901 0x2e3c48841b18362) (w 0x29fc23f47339166 0x1c0a39dcb7b0e6b 0x19c41d0885f06be 0x1a5a338c5930b2a)) (q (w 0x1c144b847038ba2 0xf941af836706ca 0x25921f2c5930b2a 0x2b6c7d447058526) (w 0x1cfe0fa81f103ee 0x19f23a0cf3312b9 0x9f23a2c8ed07ca 0x20ec2938e2508fa))) (q (q (w 0x19f450b83370a5a 0x16542b487a112da 0x367c47683e50b1e 0x7d40f880ad114a) (w 0x5540e8427d83ee 0x367c47683e504fa 0x7460fa81f703e2 0x9f62f287050485)) (q (w 0x7d40f881f71b3e 0x119c157866c8e9b 0x15140b68dd106b2 0x1d341af837b10be) (w 0x74405688a50ae2 0x7d40fb81f11b3e 0x163c2ca85690f42 0x25944da874083a3)))) (q (q (q (w 0x367c39f896d08f6 0x74405687a10ae2 0x7dc2c785950ad2 0x1d120e8c1f503e2) (w 0x7c46cf82ff0e7e 0x367a2b8c1f503ee 0x7dc0fa81f10cfa 0x45464484568e83)) (q (w 0xd7c1bd885f02da 0x15c405688a50e82 0x22146cf82ff0e7e 0x7c40fb81f503a2) (w 0xfa461883828ae3 0x1d062a28dd08e7f 0x22946cf87051351 0x7dc0fa81f1015a))) (q (q (w 0x15cc39f874110be 0x15c4469858f0b2a 0x9f20e8c24303a2 0x367c0e888ed07ca) (w 0x7460fa81f703e2 0x7dc3378f691ef5 0xc9426e83dc84fb 0x2a241af874c87cb)) (q (w 0x16140748ef48ae3 0x7444a6891b1116 0x7dc0f88d9f053a 0x335c4b0896503ea) (w 0x25944768d9f0296 0x7d40f88571114a 0x52e1ce873903ee 0x25b47d48ae30005))))))) (q (q (q (q (q (q (w 0x16541fc84d30ca6 0x7ac0e8894d0b22 0x7d40fb81f11b3e 0x892001c9650486) (w 0x161433083b908b2 0x7444a6891b1116 0x367c0f587d30526 0x1ec40fa81f703e2)) (q (w 0xc4b28243073a 0x89433c8970844b 0x1f4c1af80030a5a 0x367c2c985950486) (w 0x25940fa81f703e2 0x137c08286668007 0x217c0b68003110a 0x253453488a50a6e))) (q (q (w 0x7c40a5852d03a2 0x3f4a112c1f703ea 0x12bc33788d3075a 0x3bc6e883830ae6) (w 0x89441d81bb0342 0xd7c330845f002e 0x5b423c871d0e9a 0x29a4452853710be)) (q (w 0xfa42ca858f0a5a 0x367c48d888b0b0a 0x52c4b281d1129a 0x7dc0fa8003110a) (w 0x7446ee414b83e2 0x7444a683f90006 0x19c413e40038296 0x3c39488ed11a6)))) (q (q (q (w 0x7c40fb81f50006 0x36b4144869e8297 0x200450982050c82 0x258412184490ba2) (w 0x134c76a896d12ba 0x234c445858507f2 0x7c40a588a5001e 0xc19f81f703ea)) (q (w 0x1c741ce87e10f62 0x302400141a188f2 0x115c1958b4683a3 0xabc0e8883b09d2) (w 0x68429b885f0d72 0x2294001800f11a6 0x7dc0fa81f10296 0x3b7412141a192ca))) (q (q (w 0x2d6c13e895d0af6 0x52c47688a51462 0x3c0fa81a112ca 0x25840f881f70006) (w 0x68614a870a8297 0x7342968c730e75 0x3ac40d080171792 0x234c0fa81f103ee)) (q (w 0xc4b08965001e 0xe121814b129a 0x253400180ad12e1 0xbd40d440038296) (w 0x9bc00940178006 0x52e37c84b8815b 0x11420e8c09708a1 0x6b20cdc0fb0336))))) (q (q (q (q (w 0xf540f041f1811e 0x36c2608ae30336 0x23cc0f588e083c3 0x19541d280a083eb) (w 0x47c7c940a18ca2 0x15b20fbc0db07aa 0x12e42698de10426 0xcc0d5847b0ee2)) (q (w 0x7dc0958039005e 0x78406d846701f6 0x74401582428257 0x46404d41f78852) (w 0x84e1218005001e 0x153c10985130141 0x5ac41885290a8a 0x2b457b80fb03ee))) (q (q (w 0xc095842903c2 0x7de64184a08143 0x3ec05083830936 0x78406d812b0852) (w 0xfb423384bc8143 0x3ec056812b8356 0x28ba056c0a1098a 0x2b41f68467097a)) (q (w 0x3ec05084c50076 0x108c79140a181b6 0x4b41ea84510a36 0x36c09880330076) (w 0x2062056c0030142 0x78640288171f7a 0x225412781f305b5 0x2b7440c42138cd2)))) (q (q (q (w 0x9f6508898e844b 0xfa639988b311c1 0x2161f3849b0109 0x122274c4d30295) (w 0xfac07880090462 0x2dc211812904d2 0x127c0a184510162 0xb401d800507aa)) (q (w 0x54a004c0030066 0x119c07d800909d2 0x4c4016812d0096 0x2ca004c0a101b6) (w 0xd6c35b82ad04da 0x137404d40b786ba 0x21a205bc0b71f8e 0x225426e8471138e))) (q (q (w 0x291c308878910b2 0x1f444448243016e 0x11e435786ad073a 0x119c24087730972) (w 0x112448840b78096 0x4a63e985671212 0x4a40a1cd910941 0xe9c44a876107d2)) (q (w 0x18441e383a50b4a 0x12e405b86510caa 0xe7424087b10ee6 0x1144290851b0846) (w 0x90c002804b08ce 0x240e381470376 0xec016812d01f6 0x2b406d81310066)))))) (q (q (q (q (q (w 0x3cc01540098142 0x13743f084a4816f 0x15e41ce85d10a6e 0x117c40588131042) (w 0x3ddc0d6412988a6 0x117c094881884d3 0xa5434941299b4e 0x235c40c8973040a)) (q (w 0x63c094826884db 0xd2c1f58401016e 0xc121804b07aa 0x2dc109802a816f) (w 0x2de121800503aa 0x207c2e885ed1041 0x23c7bb83b9044a 0x6b43d886ad09ba))) (q (q (w 0x16941ce84810cce 0xf541a583eb0092 0xc121818f1dae 0x199c7b381ac8093) (w 0x63c02483c70ca2 0x148421180b7037a 0x12c07d814708a2 0x4c4019803b025a)) (q (w 0x28412180ad01b6 0x1c347e340b78012 0x1abc5dd8213010a 0x11e40d686510a42) (w 0x127c24d8a4703ee 0xe0c1e383e70932 0x199a042c2431dae 0x63c290804909a6)))) (q (q (q (w 0x2e7402584510486 0x25f2024c005010a 0x33c40f408584da 0x23c25c84d309ba) (w 0x12424081ad0ee6 0x90c0258467031e 0x3ec0568009016e 0x4c4019803b025a)) (q (w 0x66a004c0a101b6 0x207a019c009098a 0x1aa42d2854710f6 0x68440c81e10af6) (w 0xee102847b0f26 0x16c17280c70581 0x12842a38605068e 0x235c4f78019035a))) (q (q (w 0x2bbc43888c910e6 0x12623f8b6108f6 0x21dc2bd83470dd5 0x3aea056c76d0e96) (w 0x184441e86510656 0x3a341868603040a 0x10742d286ab0576 0x90c056802d0242)) (q (w 0x1e4c5778b610426 0x11ec23f80490e3a 0x36c23380fb08f2 0x148420f84c50982) (w 0xf54239842307d6 0x9ac05080330852 0x5e2004c0030012 0x2082016c989202e))))) (q (q (q (q (w 0x204c3ff881903a6 0x12f2019c8071016 0x5ac29540499142 0x1ed416440ad8852) (w 0x12a40a080f10c72 0x2b205bc1a3033a 0x9cc0bc40ad8012 0x184c13e40cf9266)) (q (w 0x36f2078c349063a 0xfaa094c00309ee 0xc27c412d8006 0x5060018a7a8263) (w 0x18c20a3c00309ed 0xc666419b8006 0x7860018cce833b 0x2d12097c003025d))) (q (q (w 0xc6ae41f78006 0x9b60018d248427 0x39aa14ac0030ad5 0xc5cc42ad8006) (w 0xe9e00185c48707 0x18da1e3c0031879 0xc28f43e78006 0x1076001844a87d7)) (q (w 0xe3a225c00315d5 0xc0d4438f8006 0x11ce0018fba8353 0xbf224cc0031e09) (w 0xc41842fd8006 0x67e001819e893f 0xa1a07cc00301f1 0xc27842878006)))) (q (q (q (w 0x13060018f508953 0x139a0cbc003032d 0xc10b44c58006 0xe00186fc842f) (w 0x19f42f284911dd1 0x4f2273c0b90e76 0x124e219813b0926 0x292274c4bf1b0d)) (q (w 0xf3c1e58243047e 0x179c2d143cb91c6 0x13c61e783c9040a 0x248227bc255177d) (w 0x1812278c8ad09e2 0x4c46444f98e5a 0xf2c492451b89e2 0xcdc33e43cb8a36))) (q (q (w 0xf341e784f88a37 0x1e4c50144f98796 0x147e27c847b055e 0x17941a180e511c5) (w 0x168c0fd84f911f6 0x2324007847b0f26 0x24841e483cf09e2 0x13e413b88ac89f3)) (q (w 0x168c09384611262 0x128425e87931226 0xf3c1e4847b035a 0x245c27888c9079a) (w 0x248428f80fb1242 0x13c446483cf0792 0x24c427e864c89e3 0x265c2d28929185a))))))))) (q (q (q (q (q (q (q (q (w 0x151c23d86110f26 0x13c41e683cf0792 0x24c2278c9210796 0x134c31e85a50c9a) (w 0x18443c984b7132e 0x12042a3847b0ee6 0xf2c1e683cf0792 0xf2627889131242)) (q (w 0x19221e5c7a30149 0x1fac30243cd853e 0x34f40b943cf8b3a 0x10640b141738a52) (w 0x13c627783f88833 0x1fe227ccbcf0365 0x34741868ec300b6 0xf24372871d0f72))) (q (q (w 0x254c1bb88e889fb 0xdde480881112b2 0xbe614e832105f1 0x323a28fc3c90d69) (w 0x159e12d82930516 0x15ae1ce8739137d 0x16d414080610369 0xb8c67c8d051e3a)) (q (w 0x1ab408d830b0186 0x15ac4ce8a351496 0x24cc23d84830902 0x261c46c889712c6) (w 0x46e1e483ab10da 0x1924049827709f9 0x13f608a81ad08f2 0x16b42ce8405064d)))) (q (q (q (w 0x353c2bd86ec8ae3 0x29c40d9453b8a76 0x9d457445738612 0x12040fc860d0d5a) (w 0x7e6117886511e6 0x2e8419488cd130d 0x250c34a86b30402 0x2ba43dc811100ba)) (q (w 0xda450288410942 0x4e43568a3506da 0xaec240847b0b82 0x5544b188970176) (w 0x5bc47980df01ae 0x23644ba816710ca 0xac206bc3c90bf2 0x250a06ec0dd0f0a))) (q (q (w 0x23640aa80dd0326 0x13ca06bc0d70bf2 0x1abc2ff83b5043e 0xcac21240df8e86) (w 0x1404001898712a6 0x12cc0b3c52d09a6 0xb2430884a7025a 0xe9c08e80d91082)) (q (w 0x35c2938bc1002a 0x28643334201873e 0x8044a180d7058e 0x23422a436991b2) (w 0x1340a944258792 0x3bc212881b0376 0x1ab426a8d91033a 0x225c24083f90942))))) (q (q (q (q (w 0x784479852d12c6 0x254c1b48115002a 0xe7c06b85271782 0x3be46c82011286) (w 0xabc53f86910591 0x4544e381830dba 0x1cd41e1415386e2 0x54c4c441838c22)) (q (w 0x3bc2a2814510ca 0xe7c06b85270a5a 0x2364100894311e6 0x45406b866681df) (w 0x8041cc89531286 0x4542a2814282a7 0xda605e89888287 0x35c293814302a5))) (q (q (w 0x50e1008943073e 0x242c16483670305 0x26241cf800f05a6 0x2364077814282a7) (w 0x50e0a988f281df 0x150c4a9839907f1 0x149c2968143029a 0x3bc16980d707ce)) (q (w 0x1e1417840ef873e 0x3bc00a800705ba 0x17d2077c00d073e 0x3bc4be8975027e) (w 0x384295841f027f 0x1e64021414381ae 0x186c35e89751266 0x285c1db83c30bae)))) (q (q (q (w 0x93c10c860f06be 0x1f844b188971f5e 0x25f44c48243073a 0x25d2021c48313ae) (w 0x3402183890a76 0x3a8406b897d01de 0x2d542968bc1026a 0xb2c295841f059e)) (q (w 0x3bc07080d70286 0xcc412e85e48087 0x9dc14885cb0636 0xc34049809104f2) (w 0x2d6c08a8c331a3a 0xf2423d8a350906 0x242c19f8963112e 0x250a0a6cbcd0d5a))) (q (q (w 0x10c121814d0706 0x1e5c15780bb12fa 0x2d54003800d002a 0x107c16788d91782) (w 0x35c07081430a56 0x38600688948087 0x4fc00682cf1129 0x4fe06b852b083e)) (q (w 0x18d2070c0d701c1 0x3bc44c80db000e 0xaec3f2860481b7 0x11fc3df80db11b2) (w 0x2264479846712fa 0x4fe09f80db81de 0x225c6c8838106d1 0x1bac1e488f312c6)))))) (q (q (q (q (q (w 0x90c09f88d90576 0x35c06d897d01de 0x285c4c3413f91e6 0x386070813e8287) (w 0xd6c11a85f512e9 0x25f407080430a2a 0x14ac20f8b5501de 0x10e06b80db027e)) (q (w 0x90a06bc57b12f9 0x15b206dc3c901ea 0x47426540e189fe 0x4fe1e48b0481df) (w 0x1a6a0a6c3c90fb9 0xf2435041538792 0x8061e486a28307 0x14f212ec3c9170d))) (q (q (w 0xf241ed42918792 0xb3e1e487488597 0x1a52169c3c90ea1 0xf2434c43318792) (w 0xe261e484a486d3 0x289a1ccc3c91a45 0xf2462c43db8792 0x10961e48ca287cf)) (q (w 0x396a22ac3c91669 0xf2427044a58792 0x12ce1e48ee6894f 0x3bb2270c3c91d89) (w 0xf241d944f38792 0x14061e485b48767 0x77229dc3c91e39 0xf2477f41dd8792)))) (q (q (q (w 0x15b61e48db68a7b 0x1b422c2c3c91f09 0xf24305458f8792 0x164e1e486d28b23) (w 0x922cac3c90c51 0xf2456f40258792 0x16b61e486648b47 0xec200dc3c90035)) (q (w 0xf2438c43b18792 0x2561e480948b6b 0x6e207ac3c901e9 0xf2425841b98792) (w 0xa9e1e482a68963 0x232160c3c90581 0xf240e9408d8792 0x9461e4825083a7))) (q (q (w 0xe022e2c3c91f31 0xf2425743818792 0xf261e48492895f 0x90c49987e308f1) (w 0x10c3a7449391b2 0x9ac2148c4a8baf 0x196c32185f58bae 0xabc22b45f982aa)) (q (w 0xb2438e8cb68c17 0x59c18786110f0e 0x21044a989870656 0x14b413680030252) (w 0x2f0426980fb0242 0x157c29583a70a4e 0x17d400385f904d6 0x59e495800f11b2))))) (q (q (q (q (w 0x6c50d805b0365 0x1e1c3a186e50d9e 0x2364420830f1642 0x49c090852d0252) (w 0xe9c2938bc101f6 0x9ac495889712c6 0x6e2af84d30086 0x1dfc09d817b061d)) (q (w 0x281436f86db0d96 0x4a619181030b7e 0x9b616881270631 0x2104164c1210fa9) (w 0x5540b688650252 0x254c0b3890b0036 0x9b446c855f09a6 0x1d3a00dc26b172e))) (q (q (w 0x9ac00d84a316e6 0x132420e401b8086 0x6c49585270006 0xe07d86f704d6) (w 0xc3458785042d 0x2ec2001c92b0036 0x225c06d401b801e 0x24c100412992c6)) (q (w 0x55400781f882cf 0xfa43e942178486 0x378c15180e71586 0x11fc51d8315055e) (w 0x14740508013042e 0x39e121800f02d6 0x214c10bc18b15d1 0x212407a426d91c2)))) (q (q (q (w 0x3d2168c7fd10ba 0x85c40388eb10ea 0x85e121826d05a2 0x6d4136cf8f0bfd) (w 0x11e435687430e0e 0x4341004319979a 0x9740e8812b003e 0x114c22f85b51012)) (q (w 0x15424083f90d5a 0x6ac294852d0a56 0x21e40098429078a 0x2404007890b1206) (w 0x1cec484412b801e 0x15142a18a2507d2 0x10a4294852d0aca 0x4ac007890b0026))) (q (q (w 0x2cc12f824c8257 0x74403f841500f2 0xc5a03fc429012e 0x378c1bb81191b7e) (w 0x3c0508005062a 0x14ac03f85290a9e 0x85a03fc0130852 0xdde009800f0112)) (q (w 0x28746a8872700f1 0xc546f182a311ce 0x14ac0508013001e 0x25c1bb40a18852) (w 0xf8403f855d0142 0x10a4294852b0696 0x405c29c8b3a80ff 0x25c5bb84e31f96))))))) (q (q (q (q (q (q (w 0x10a4294852d0112 0xffc22840a18486 0xa5424f83e90142 0xf14009800500fe) (w 0x1fe00784290256 0x15c24087d30eed 0x114420a867b0486 0x10740078013078a)) (q (w 0x4ac2a281950022 0x10a4294807f0a86 0x22404b821680af 0x14a403f854500ae) (w 0x15e009800f0852 0x23042e08b01039d 0x106c1f484130982 0x3c00885430752))) (q (q (w 0x340b5813702aa 0xabc1f183e10026 0x39c037878505e2 0x524474407f80ae) (w 0x15741fa811912a2 0x90c17882af00fe 0x141f083e30f0a 0x340b5813702aa)) (q (w 0x1fe009805701ce 0x23cc47c853911e1 0x116c4c440a191c2 0x1ce43f083c31222) (w 0xabc050834d13a2 0x90c15482f10c22 0x4dc29681550f0a 0x1fc0fb83e9001a)))) (q (q (q (w 0x3c00880e70852 0x15e02b816b0026 0x90c0aa87d303f1 0x242203fc00f07d2) (w 0x1fc470800f0d0e 0x55400783e90486 0x2860ad860c80ff 0x14295800909e9)) (q (w 0x39e02b8429001a 0x5ac073407f80fe 0x22404b86be8257 0x1fe095807e826f) (w 0x2044443894b01b5 0x2ac095c1191202 0x24ea055c00f000a 0x255c43f894f0526))) (q (q (w 0x46448089530d62 0xfb41fb84e900b2 0x90c00780ab03a2 0x2ae0048005062a) (w 0x2ac0cacb850839 0x10a42948c4b0012 0x15c03f826f02e2 0x51c095407f8022)) (q (w 0xfac2a181d1099e 0x292413085290012 0x1413781711896 0x15c00784290022) (w 0x2ae073807f80fe 0x39e0a083f70751 0x120427a86ad0985 0x3400280ab02aa))))) (q (q (q (q (w 0x237a02bc07f00ae 0x235c463884f0312 0x1d0c3f0855b022a 0x12c23c839d097a) (w 0x14b42a18545032a 0x14ac29484670012 0x10a476b845107da 0x1fe008824300ae)) (q (w 0x1ffc40985d1095d 0x21422f8da11042 0x342fb8269031e 0x90c76b80570852) (w 0x2012042c115095a 0x231c43888d101b6 0x1fc02b80850157 0x253c567803a810b))) (q (q (w 0x90c6d0845f008e 0x4a4485403b98fe 0x15ec115403b8076 0x208440c88170066) (w 0x119c63f803b1036 0xe743f082430a56 0x12c1e2847f16c2 0x1fc02b8429010a)) (q (w 0x126c1f584508077 0x13a023c5290a56 0x54475682451bbe 0x361c6c184150c9e) (w 0x11c22885f70096 0x242a7814103aa 0x1401d852b0a52 0x15c214800d0022)))) (q (q (q (w 0x260201dc07f0486 0x235c48488f1115e 0xcc40d404f9306 0x1d8c4f3824a8067) (w 0x127c02c8fc70066 0xfb41fb84e907d6 0x126c121800508a2 0x11e4357800d0bee)) (q (w 0x14ac63f847b0f26 0xce02b84290a52 0xc0203fc1790add 0x90c43f89d30af6) (w 0x1fc0bc8986810b 0x1fc2a9881e80ff 0x140c25f845080ff 0x126c121807f093a))) (q (q (w 0x342fb80090a52 0x10a429584790e0e 0x151c30282af1522 0xcc3348235010a) (w 0x11e423d870715de 0x15c233803b001a 0x1142019c4290a56 0x63c121407f9b0e)) (q (w 0x31fc08a8048810b 0x119c019826b0096 0xce214852b00ae 0xfb4024cead0979) (w 0x65422881970096 0x119c00480330a82 0x15c214852b0a52 0x6c2019c03b0022)))))) (q (q (q (q (q (w 0x14c0e383e90ad6 0x7b412f80b5177a 0x1642218079049a 0x50435d81d109d2) (w 0x10a400286f1033a 0x44019824300ae 0x1074294403b96e6 0x242a029c4290022)) (q (w 0x24444848ba30892 0x3aec2d3864680f3 0x1f4c55f817d0386 0x3dc1e041298236) (w 0x25ea07bc00d038e 0x2602095c8df0cee 0x1c1c095873b142e 0x4ae23d879308f2))) (q (q (w 0x4ae09581431311 0x10f44f78677134d 0xd641578605031a 0x1e407b812b06be) (w 0x3433482350252 0x1e4c23c87070a5a 0xfb42de847b15de 0x50422884e900b2)) (q (w 0xec1378529093e 0x2dcc233800900a6 0x90c02b8429000a 0x17da01dc0110066) (w 0x3401d81d107ee 0x1aea01dc0330852 0xf8403f85751f2a 0xf1400283ff082a)))) (q (q (q (w 0x10a4019803b03a2 0x12c0dd804880a7 0x15740ba804880b3 0x12c233805300b2) (w 0xf841f6852900ae 0x7441e2800507fe 0xcc01d852b0696 0x29f425b40498852)) (q (w 0x12f424081150ee6 0x14ac1f6804b08ce 0x193c2948543078a 0x1fc0e88d830092) (w 0x14019803b078a 0x1c5a019c0570852 0x12c269850f1d5a 0x454055403b88ce))) (q (q (w 0x25c02581ad0036 0xcc044803b0aea 0x44378841d00ae 0x65200dc4290a56) (w 0x1bc400d852b0012 0x35b200dc4290022 0x19a4269813707f2 0x1c4006844f099e)) (q (w 0x14a429684790e0e 0x6c019824300ae 0xee0048429078a 0x25c09b80cf0fb5) (w 0x10a401d852a8093 0x1c1c024864a8077 0xcc044824308f2 0xce44dc404980ae))))) (q (q (q (q (w 0x310476b8089022a 0x25c12180f3010a 0x15c025801b0066 0x235a00dc0490076) (w 0xd7c46f88d90e76 0x2240d6835b022a 0xec025803300e2 0x6c02485290a5a)) (q (w 0x201a00dc0570852 0x1d6c5dd88190dd6 0x90c24086ad036a 0x1ab408a842a8067) (w 0x131402584810056 0x5ac0aa80570066 0x90c3c2801b02e2 0xa0c2aa88c68067))) (q (q (w 0x2c40e3884f118a 0x105475681150166 0x12c0e884a107fe 0x5542148005098a) (w 0xcc034806f02d6 0x15c00d81710f0a 0x1d7c2e984208077 0x23141008dd5014a)) (q (w 0x27bc46b88d91d4e 0x2d8408a810d10e2 0x39c33a404988fe 0xd3c46f85cf06be) (w 0x3a9c10788c51baa 0x55400889ef11ae 0x11e4357806f02d6 0x6c0b8847f16c2)))) (q (q (q (w 0x145a008c24300ae 0x81410085a90eae 0x23cc47788750d56 0x28a44c040538dd6) (w 0x13841eb8f4115ce 0x38c13a835f1212 0x4e415d862706ca 0x23c4431883f040a)) (q (w 0x14c449895f12e6 0x12c008810b0206 0x3ec0da801f0092 0x1c1c38e86af0f26) (w 0x11e423d84a10d5a 0x154019803b0902 0x5c4121816b02aa 0x1832008c0570036))) (q (q (w 0x213c46288df06e2 0x149a00dc2431d4e 0xb54262403384d6 0x1262f38e0e8077) (w 0x8c20184330b75 0x286c3dc83f900b6 0x1dcc08484b90d5a 0x16641dc40538902)) (q (w 0x1561ce85fb0f62 0x19241bc83350d65 0xe7439c8ce90bca 0x1666c881f880af) (w 0x1282034c53b0d65 0xeda037c5c10606 0x2422038c36f0a0e 0x94434b40799712)))))))) (q (q (q (q (q (q (w 0x29642a78a5480ff 0x2ae07e8182812f 0x20da058c02508f1 0x14040f440b3856e) (w 0x39e60e8478819f 0x219207bc3690ea9 0x285a084c86b0392 0x12cc0f4412986fa)) (q (w 0x79c0f281648257 0x50e3c2841a826f 0x54654b8bb70259 0x2a120b5c221131d) (w 0x242634175843a 0x63e35282d28313 0x17ec136805b08a9 0x11e4383839d0e72))) (q (q (w 0x2c614980b0832b 0x1db2095c61f0255 0xbec262803b02e2 0x195400787850cd6) (w 0x71c7e741978a0a 0x12141df83c105b2 0x10d41e183b106be 0x15e459985370812)) (q (w 0x1844099895f1306 0x11ca0cec39d0fc2 0xe346e3860f0462 0x3024431819d07e2) (w 0x1b8c31d84ad001e 0x6760cb85050caa 0x271c3b680ad10c5 0x132c60b80fb023a)))) (q (q (q (w 0x23c415d866d08ce 0x65c24086ad033a 0x235c28286e30c22 0x2b43b64197801e) (w 0x2b62658c17023a 0x119c58c8bf91305 0x11fc3df81bd015a 0x3c46b88f10576)) (q (w 0x1bec7a08246815b 0xdb429d81830d66 0x4e431380e300ba 0x2ba40ad81110216) (w 0x218a09cc2bb0ac2 0x224c4788139015a 0x1b9400788d712be 0x260423c86af0e3a))) (q (q (w 0x67660480ad832e 0x4941f383290691 0x14dc27584e50b22 0x224c30985791666) (w 0xe743f087d112be 0x34401884ce824b 0x5bc6d28ed10eda 0x260c68d8a9100e6)) (q (w 0x249c15782b3024a 0x65c4c0800f11ae 0xc60ce8863015a 0x184426584670cd9) (w 0x2a440398da51da2 0x36ac26540739a36 0x4d2068c7890cae 0x3447508b750882))))) (q (q (q (q (w 0x1ce007838d00e6 0x260c29b81290249 0x674431803100e6 0x3c46b8927015a) (w 0x218a018c1971302 0x71c4788bf90272 0x14b44c1881916ea 0x1b9438e86af08be)) (q (w 0x11e41fc86110c26 0x224c4b9897d13ba 0x260400788d712be 0xc601884d3032e) (w 0x218c262816d0065 0x260c1fc85790a5a 0x13ac27282ce80e7 0x349c3c5807308a6))) (q (q (w 0x20642cf81c70b02 0x81423d81a10f26 0x260400788d712be 0x25cc4be87850062) (w 0x13141218197045a 0xc6018800f0f0a 0x235c01881931281 0x11142f44073801e)) (q (w 0xe840d1867504e2 0x5540ad8863037a 0x5d2056c8f100e6 0x38c18681a506da) (w 0x28ec51a877f16be 0x160c36e86df0db6 0x153c431815b0ac2 0x257c44980ad0a5a)))) (q (q (q (w 0x250408a81330756 0x235c47882bb0062 0xdac0ba40ad801e 0x2d7c038830d034a) (w 0x28ec53f8a350efe 0x2b1c36e86df0db6 0x1c615d81150f72 0x1c841b785dd0595)) (q (w 0xf0a068c33d150a 0x34417380e385d6 0x87426a84db01a3 0x3a3418681a5061e) (w 0x1b6c53f8a350efe 0x49615d86dd0dbe 0x11a430c84d50f49 0x250426d83f88253))) (q (q (w 0x87407341358062 0x4cc39a813501a2 0x2b44c181290756 0x250408a88f10576) (w 0x257c00788d70062 0x840c140d19126 0xdbc38e81e9061a 0xca418f87310f0e)) (q (w 0x347439a80d1034a 0x1c40af8161024a 0x2b44c183ab0266 0x250408a88f10576) (w 0x257c00788d70062 0x23c415d84571126 0x250400788d7022a 0x24c12140718062)))))) (q (q (q (q (w 0x224c2da842501a3 0x39e018894112be 0x49620180230b75 0x16c08a828d1b1e) (w 0x1c6c3b98ac71b26 0x2b1c07382bb1866 0xaec4af88931b26 0x250400788d711e2)) (q (w 0x260c03885330062 0x39c3dc4129815a 0xc44a0800f11ae 0x14cc478818b01cf) (w 0x4d6056898300e2 0x1dcc6c781250975 0x62c3dc81610902 0xc44a08115026a))) (q (q (w 0x235c478895f1126 0x260c0388533001e 0x100c25d4125815a 0x4d629984f30b6a) (w 0x3c46b82030485 0xdbc1b586a48273 0x4d409c842516be 0x28d43b8830d043a)) (q (w 0x347436e86df1476 0x260c0388129024a 0x224c47882bb015a 0xc44a0811512be) (w 0x3024038c00f11ae 0xba41738180815b 0x2b1c186821d067a 0x28d436e86d5022a)))) (q (q (q (w 0x2062092c7b90dbe 0xd7c03d83c1038e 0x804075818102fe 0x1c9409282bd0566) (w 0x4cc1d588930d8a 0x235c3dc86dd0daa 0x114c4be407b801e 0x6041af888c8253)) (q (w 0xabc1598a8f01d6 0x1b0c03d81250002 0xb3c16585b50e46 0x14dc26d84d50252) (w 0x2b4431840f0556 0x1b7436d86d50efe 0x4cc1d5895f0f72 0x260c00788d71282))) (w 0x6018807101e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7121132326423907541018),(1,118210050277488),(4,1728663),(7,1581239),(8,139),(9,12550856818),(11,139103321661585),(13,9297996782746332479514),(18,130869909614858717284810766),(21,837755302261940246),(22,11142968429889569808401),(23,117660295028871),(24,968380033025261665),(25,120960708722802),(26,864754907847589938),(27,118207097659506),(28,16711606407),(29,1017931725500735602),(30,963870935370252352),(32,13208508324554551681062),(33,1204336),(35,1139528916781973646),(36,517972787999858726),(37,14362787926),(39,96723363845181756778397802),(40,9187577545773355704454),(41,247617327555220518914127839257),(42,34156139364758386114945066),(43,117270416733627992190091298),(44,864793393506418735),(51,139101174407282),(52,247604632505755320172889169930),(55,270248417060904986),(56,7121280966102935748705),(57,869278847836364826),(59,3539127),(60,864793387331870763),(63,20605366676720917908702815054700265506),(64,869297543829495962),(65,118211594346631),(66,1008906381753581655),(70,14352854951277334020113),(74,13903901385238838151036934),(75,16980140218),(77,9298167925031744307247),(78,139101174407347),(79,13208990271843865518118),(80,32989308600349),(81,3408064),(82,58830449360938),(83,9150449853955188408377),(84,9150449851753615007760),(85,14942015835837506338822),(88,4169414556358378012686),(89,118207701319704),(91,1544941100557331636090438912874897083627605042037095759986),(92,563013732679901244),(94,139102315061402),(95,10552798666439797186579),(102,123705259122711),(103,247603725626923168463912583183),(104,122887),(106,954879131560116373),(107,63229435633763),(109,54979943743505),(110,118207903064178),(111,8782565638935674197615565276020778),(112,123709823836313),(113,14020088496554242416693),(114,136901748514982),(115,5801247037744865644936314510336015),(116,8295815047059457006203898740146210),(119,972895731106128019),(120,7626810007714493832351594782195768),(121,139102583791803),(122,450395700019347473),(123,1472695771055865862),(124,123705326968967),(132,1135043456009134108),(135,11437373171306787553299),(140,136351723864161),(141,1116992770662735919),(148,7114334285),(149,20771641895409548283599857640418902050),(150,116561924391106),(151,98968060395688),(152,977399330331181209),(155,623996740358795194363834056818),(159,264949393471234821048244518918),(160,139103053611202),(161,1135043459768008818),(162,139103322128538),(163,1121515618656944322),(164,481917599077490714),(165,48384350765078),(166,14942407690241203429452),(168,968390482211733654),(169,1787947744971800582),(172,292766415130648598),(177,61661120461090940959932552),(178,9298276030114096889970),(179,15089648340169805389834),(180,544965794837250073),(181,76171477058517706916503607),(185,990902981179441290),(188,1360149213027319825),(190,11142342363015744405542),(193,1823976541990764550),(195,14020088509751536082989),(196,118761685827735),(198,13651725657998325841970),(199,247613398103517349159771635746),(201,5838921754),(202,140212951839876675275122642393781386829842),(204,61484137663773996925431986227134291995),(205,9335174018564219273410),(207,76473745564587181741719666),(208,508963386433069073),(210,1585333595798208599),(212,1139534413803233425),(213,14362820694),(214,180238),(215,76171477238713925323776114),(216,9298276011418036207676),(217,19193348118),(218,19193348110),(219,19193315342),(220,34714767393886764328940354632340517085829843591202),(225,1134992874849968189),(226,123707273224246),(233,309519165923802806174831992866),(235,80273610948643),(238,247605841542286926641138581510),(240,1121515617918664857),(241,873792345753075846),(242,873796743799586950),(243,124804368777350),(244,14905419600110310195234),(245,62126769504303),(248,3154296849),(250,864793386929291311),(251,1139526168003281090),(254,1013409981917487127),(256,1841990940500246534),(261,10846928735012546469894),(262,767611684168065468537604784168),(264,614085060385566118166249226354),(265,1139526167869014170),(266,11275657350),(269,2312442301262406305528384630046738),(274,1288108665379086358),(276,623979813626244000695099809839),(278,16643866729),(279,864793393506418749),(281,1013430875927609497),(289,46),(291,10994736874783114616842),(292,10994736881380184383498),(293,13208706492833760591930),(295,11544125578),(299,7383589410300383460056998363914283),(302,15090724729618878808074),(304,1139528917520498842),(307,9334899244553942261785),(309,14430134386),(310,792372901440366748789819793422),(318,9298276029016866521177),(323,123708078555289),(328,37480390175749196260900892),(331,960738189015586725194300145681),(336,139104932561077),(339,53171148233307038469627069818600628230),(342,842273747176317063),(344,124259243802738),(347,123709487775768),(352,143617366974359995321851920390),(353,11289920813158069854226),(354,7627097208897392872371151748735037),(355,819738702582046743),(356,118211594100871),(357,1805998431794724936),(358,869297544567668850),(359,1824012830304206920),(360,702640711069458460),(361,1837523629186318408),(362,1017931725836279922),(363,837769598330101906),(365,819754100241612915),(366,7158178972145177116786),(374,139103321989265),(376,124258908258418),(377,544750443698991235197847158899),(378,16980385987),(379,14315231909132372639788),(380,1441214007528054825),(382,1139532216189280406),(391,193520556802136),(392,35737282355225),(393,139104933027954),(396,7083842490719061532686),(398,1693419987324829752),(403,1693419988130267224),(408,1751918947952836614),(409,4612231017211802509372),(413,1139547059998621724),(419,7505387856700126030729720984199195),(420,1693419988130267192),(421,14295916658),(447,1013428126544494616),(448,309517352276634317415055220770),(449,995413729243398294),(450,2515266397298923014271456770277404),(452,63140865398124028221031242144504447048),(455,123708078530713),(457,276899572657911084732245871725231149004965029429477410),(460,36272091640008665385730100),(461,837705268107534379),(462,413),(463,14161174642),(465,76472675437228434505547921),(466,134704335839346),(467,118207835979890),(471,544999332492271641),(473,309519165923802827066224107567),(474,175926223011896),(476,1657386792527921200),(477,1711436585663037500),(481,1711436585662906428),(482,118211057238130),(483,111064097464474),(484,381132868187880378040126409080066522824710),(485,7084067697090454093866),(486,62126769504273),(487,61484056442545548688442607980019204146),(492,124257096065138),(493,30226687684108831536250908),(494,4464621025927824416824),(495,138555109695602),(498,4464621025927757307959),(500,1135012671697158205),(501,1139528917453430938),(505,1468220762355195910),(506,1139547610090717298),(508,6510313560),(509,124259109388402),(519,1585335794821431325),(520,1000285777286429109445917474850),(523,1139516821147631788),(524,537327639682967164737387872394),(525,9298276030116244635762),(526,123709890822338),(528,181424519471114),(530,1842004685469474822),(531,7158178974346951868550),(534,199018786078797),(535,1630361895557636173),(539,1441220604597854264),(543,32945995870857868700041226),(547,1116998272919207993),(548,563013732679901276),(549,842273747042107549),(554,255045873156951779398740230154),(555,30790016974870),(557,1441214007528095791),(558,48384350666807),(560,100614307520609),(562,864754355071877158),(565,1139534964968824946),(567,66528238829624),(568,9150593984536695742522),(570,869297542688546844),(571,1134973634269085752),(572,432),(573,420),(575,416),(576,428),(577,424),(579,7969898747490334834823),(581,32438948806682),(585,100063074779158),(586,4243233067197262110767),(587,124259646742642),(588,1121520015293784209),(592,213014),(594,1841990941238583302),(595,511805451490984386646572047264783700131874),(596,123708078497937),(597,118761685827698),(600,15975330763532491046929),(601,14942425704640249831496),(602,118209714733110),(603,1540279456911474758),(604,1540279456911474710),(605,1540279456911376406),(606,47834259308566),(610,1017931725769457778),(612,118761685852274),(614,968382781602865235),(620,120956816351346),(624,411077715827796721407849408258558233034758),(627,2535598340524442599377112110956578),(632,66526963793945),(633,15053106169082507141192),(635,2150183024433192946639856491315210),(636,270248416054034454),(637,124259243827314),(638,34457595885251622315941935),(640,1823983689890152463),(643,1414190210337841178),(644,68311208710241123220471862),(645,1441218405574451217),(650,134705007009907),(651,517972787932479526),(652,1135044007375986803),(653,66524816048153),(655,279804675603032996262539829282),(668,37783101309053562094321711),(670,1751932692922064902),(675,63779392733266),(678,52174349017582079009859655311515041832),(680,1139547610090455154),(684,757653760826863226768471777298),(688,1288082823701569558),(689,68723839295536),(691,307042075775556668590215520290),(692,134155586953330),(693,9150449851748313432111),(694,30225322453892447301099559),(695,1134973634403524720),(696,113652235457531251960594505),(697,252231819058167830),(699,1013430876934217881),(700,68725987016733),(702,4464580488031405129753),(703,9335169523759611019379),(706,15052993577442286829597),(711,17530678889124769464139782),(713,34456525915544701768908806),(714,307045703955184262902748815448),(715,9335169497370795016307),(717,15053083657681976754216),(721,15052993577442018426905),(726,2170465433734650055646644197867538),(728,118208976740466),(730,15052993577442018517068),(731,61146921975065661993044060364001869858),(732,14905446625006609326090),(736,32989308665882),(738,2535548817784198423395765091368994),(747,9262121072),(751,277331515939561726010775109666),(752,4612231007314788229180),(753,481918149437308975),(754,4362567728),(756,15906472108),(757,1139547609687883890),(758,139104932790386),(765,26391433527334),(767,175926223011888),(771,206716307021912),(772,463901001410535438),(773,98410049232918),(774,32989308600346),(775,6936818044912748806259),(778,13873068538399537184824),(784,13724918087124272185396),(785,13724936101522781667380),(786,921139219441970303187357696050),(789,544997684231733304),(790,837770148085825651),(791,66527433523256),(793,819734301381148719),(796,1135043461982617780),(802,463901001343385614),(804,4362534960),(814,76169410888086656026796054),(817,11437526317883373985814),(819,693607674835296278),(820,6899902032168378056819),(821,1121514514984001650),(822,63779392602162),(825,1121520566325100658),(830,4362567736),(831,9150593966942228054066),(832,6862796847897752903769),(833,563013732344275036),(834,11807033205447031865392),(835,481918149437284378),(836,544999333096251417),(837,118761685434482),(838,9298276029012705771609),(839,13872514559911175979064),(843,517973337956999210),(846,837732757307605030),(850,15089887040847405711394),(851,1013416029835419671),(852,108203325485551235583762470),(853,108205723864023092169228335),(854,3514655),(855,3547451),(857,14315123789751604543522),(860,106115422896285),(862,14499591230488700059682),(866,3350805),(867,68725987049560),(869,3449113),(870,3514649),(876,136904298406033),(877,3383583),(880,108205945224951976683896879),(882,3547423),(883,14794739135668052885538),(884,990463861641951598581708652594),(885,4243233054552609906714),(887,10884029392041627942946),(889,3186987),(891,1269782),(895,7896026203352466202712),(896,76169041795563252294844470),(897,4612203994514123972650),(899,3547439),(900,2271877479334687806636249575604240),(903,32702437332454480851705718958408879864043574444066),(905,19194372110),(910,3547447),(911,2028399433919380983149711151349784),(914,3350841),(917,819741454247182390),(919,1441218405574606903),(923,80273610948709),(925,563012083009683516),(926,252231818252861462),(929,3547457),(931,411078048925822023393198867443441444667426),(933,80273610948710),(935,80273610948720),(941,157233317101585),(950,80273610948714),(951,3383639),(952,3449175),(953,3514711),(956,252231819058159630),(961,3514721),(962,227),(967,9298023790046486437952),(969,3449191),(977,105560834596928),(985,503677389707852678174544659028867109503046),(988,157236001693722),(989,9150404801458388541468),(991,3416435),(995,123709487841433),(1001,62126769537071),(1015,37783396497502685851615297),(1019,9150422813657874776121),(1043,2312442299146564760276648040136722),(1078,1116998272918880313),(1081,819735405792378934),(1083,837749804301860922),(1087,123153020641376),(1092,770195260403957896),(1098,102816283836554),(1100,14161502355),(1104,13557153863),(1106,1135006073687965820),(1111,11806479223652350386231),(1116,1000293334364073784938147889181),(1121,100062403944471),(1177,100063074705447),(1228,196819561537571),(1230,66524816007216),(1232,139104597057723),(1242,3449209),(1243,1103448436743397464),(1249,13872496542763753201752),(1251,157234122432534),(1257,9664512097),(1259,3481959),(1262,544999334170386520),(1265,702645112874147868),(1266,1612345298024603689),(1267,102262299713594),(1268,11142297321521979711530),(1270,139100771770515),(1271,100063276458038),(1272,562985691509047338),(1274,1441214007528063023),(1277,91277847448039477437923375),(1280,100617260548135),(1282,157233853972505),(1285,282280554095039643588122443794),(1286,886401642377635721902182293551),(1291,563016481593065532),(1293,1288082823433101326),(1297,725165861937872960),(1300,136904768675993),(1304,28455182449),(1305,1013431419038867503),(1306,3449143),(1307,563012083009732650),(1309,3416379),(1311,1134987379708313724),(1312,864771402066083904),(1314,563012080190840879),(1315,139104597278924),(1316,16980222106),(1317,3481903),(1323,1008923974476578905),(1325,3383607),(1337,544997681681326127),(1342,9150593984536427307062),(1345,9150593972441799458873),(1351,106115422896301),(1370,14765670539),(1373,837755299443515453),(1375,1134992875118403645),(1382,116560246309013),(1390,157233317068817),(1393,118761685704839),(1396,157234122432526),(1399,3449203),(1401,7932847631706153353351),(1402,118761685803158),(1406,139103321694353),(1412,13872496542762679066649),(1413,1116998267818156087),(1416,11142090152090762821673),(1422,16980582581),(1425,12215189671),(1426,136351925076011),(1428,136903694131305),(1431,13208332681418425950255),(1444,11031603344631304355874),(1450,120960373448851),(1452,139104932503731),(1453,3481963),(1455,11585073225236054728730),(1456,3416427),(1462,1597594),(1466,1139544860908855483),(1468,79169199677487),(1469,14020088508102268911676),(1473,118761685852310),(1481,123617277192009961460531234),(1482,1540297598853333017),(1485,157231907741707),(1486,13758939278),(1488,11437499272096421175334),(1491,869297544030929050),(1498,139104597319868),(1499,118211594494102),(1500,819734300642893839),(1504,14094540954),(1506,157236001456153),(1508,123709823656081),(1510,3506368),(1515,13356005721448725102666),(1521,1414166021082071069),(1529,106114214789265),(1540,106115422724249),(1549,15101296729),(1555,123616834470152191827386402),(1558,13208413754460270772294),(1561,1396163716999209010),(1573,115462278439051),(1579,11806425149669825175577),(1583,29922832695026112912244742),(1584,1139531665762771132),(1589,136904298913997),(1594,139102516641946),(1596,12281339927),(1599,123157517303862),(1607,307042983687456028022492430370),(1609,13651153627726985224245),(1614,972895730301067417),(1618,1378133375638200343),(1620,1139513522008572042),(1621,1139516821147566234),(1644,1139540462862344349),(1652,1441220608355999797),(1660,117269494144196338226946082),(1666,122105197422654854925770786),(1671,66498041368780108440174737),(1673,102816485294234),(1676,13208413748962376736809),(1678,157236001693710),(1679,13288718411),(1680,106115422724241),(1683,139101174456480),(1695,106115020095645),(1701,819735406262214710),(1709,118211057164423),(1711,15975704609030874193934),(1718,1008906378531954727),(1720,14462490573459618586630),(1723,11585118260682304167978),(1735,1540279456911474743),(1736,102265051283483),(1749,103366643605651),(1750,13577348635934797389872),(1756,106115422920864),(1758,7969961829223346929810),(1759,16712106151),(1761,111225640025577860217970735),(1762,123709555220625),(1764,12064621012759039246370),(1768,120960373448861),(1770,13355929156955920621615),(1776,1117015867252736089),(1786,14094123101),(1788,819740898048262171),(1789,15100805277),(1794,106114214731921),(1801,111064164450439),(1803,1135043453861634153),(1810,118209782366361),(1831,9150548930945954291766),(1846,9335169510015715664027),(1854,2028374673607142817089751238328326),(1855,14094123083),(1859,118209782268039),(1862,11437499272096421175318),(1868,98967590600810),(1869,11879669898),(1873,837732759723499571),(1875,837769589873303595),(1876,1008905284121591904),(1878,117659959230487),(1879,684577383084515351),(1882,1630433370859986986),(1885,1116992771199459367),(1889,1396163716999208998),(1902,109412398870107956040917039),(1909,747805852612901954708832616486),(1912,837770148085809267),(1916,487304290122605574901487157182466651111458),(1924,139103321694361),(1928,15101075613),(1945,13872496542763753201720),(1947,106114483224721),(1953,767614100285683728870908674075),(1964,4125806661722910743014263376384913609589063714),(1968,139100838666349),(1993,873798942822842502),(1999,166029410197518),(2002,6235720156976914792593),(2007,98967590600816),(2008,33853022344527157685223464),(2009,13557612559),(2014,108203104088588605979025455),(2021,102262097961003),(2023,12148154512),(2039,106114214764689),(2044,106114483200145),(2059,1135009369000632363),(2063,1116958686003912803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6147618a350dad 0x25cc40c807d0412 0x864702833d0d4a 0x3ac1af83871d32) (w 0xabc1598a8f06b2 0x235c1d5895f1126 0x1c943628133001e 0xc3203dcc0910c6)) (q (w 0x1b6c52d8d1d0042 0x22e4071407d822a 0x30cc186821d067a 0x4a451a82cf022a) (w 0x1f840688d1d0dbe 0x55c252807b00fa 0x137426d8c0910c6 0xeac4af889309aa))) (q (q (w 0x2504099800f11ae 0xc403880f31306 0x1ee392800102aa 0x16c23680230401) (w 0x1dbc68e8d8f0976 0xc3c3c3877f0dca 0x235c449807b022a 0x40188941001e)) (q (w 0xfe409485b480f7 0xc44a0895f00f6 0x6f41c582f280f7 0x1ec296853710c6) (w 0x3cc4c1800102aa 0x6018800f00e2 0x68c131806b049d 0x6f41c5816d06b6)))) (q (q (q (w 0x13cc212819280d7 0x1db409680190802 0x14a41a584290846 0x257c44984d90a4e) (w 0x218c2968941124e 0xc400788d70a6e 0x14dc431806b11e2 0x45437b80010a5a)) (q (w 0x3c46b80311282 0x1c60aa866680d7 0x3c46b811500e6 0x17ac4c084dd00f7) (w 0x1ac4c180010742 0x1f601889410a5a 0x1f4431815b00e5 0x1ac4c180f311e2))) (q (q (w 0x10d4073406b8062 0x12040d686830d5a 0x3c46b811511e2 0x1944308898300d6) (w 0xc44a084dd1302 0x8042da406b89a6 0x16c06881570252 0x257c44981ad0942)) (q (w 0x250400788d7022a 0x1ac60488630062 0xc403d894080d7 0x26042f6806a80e7) (w 0x4018894109ba 0x1172000c07309a6 0x27c263403180a6 0xff43b640538012))))) (q (q (q (q (w 0x4426584cf08fa 0x14e2698a5700a6 0xabc6548ea30989 0xc418681551282) (w 0x257c44981030942 0x14c0088785107e 0x11e438e847b0f26 0x44b98243040a)) (q (w 0xc6007856511ae 0x7047fc8d3f1d31 0x260c2bc88631fde 0x14c22f88190062) (w 0x42b2847b0f26 0x90c4b9820512fa 0xa42018c00f11ae 0x124420584330cbe))) (q (q (w 0x1dfc584831d061e 0x1b7c36d84f9136a 0x15cc39e81b30ada 0x14e08184ef0656) (w 0x235c01886891301 0x1ae000883f001e 0x3b409d839d0d91 0x224c049853d0d82)) (q (w 0x2604277832b0486 0x3c46b81030062 0x1ce0af8001107e 0xc2c187801d0791) (w 0x1b2c51a877f027a 0x13bc19586df0db6 0x187c30e8072803b 0x740db898300d6)))) (q (q (q (w 0x2604121805302c2 0x40c449895f0062 0x441f800f11ae 0x31d406a8d0e80d7) (w 0x1ac1d080bd0a9e 0x5540b0801d044a 0x90c4af889300a6 0x40c43180311302)) (q (w 0x441f800f11ae 0x1ab405f858e803b 0x1c6c02d80930d9a 0xabc0b483090ef2) (w 0x40c00e88f10d72 0x235c19582431126 0xc44c084ef001e 0x764318001107e))) (q (q (w 0x3b422b80c70c19 0x4ac32f86c3046e 0x124411382910596 0x2c2418e840d0866) (w 0x1f4409d813d061e 0x13bc19586c90efe 0x90c4af8893073a 0x441f80311302)) (q (w 0x7416f800f11ae 0x23c430586b8803b 0xc44c0832b003a 0x3c46b8001107e) (w 0x3c46b810310c6 0xd3a00ec001107e 0x23c41af815d047a 0x28ec1008b7504ce)))))) (q (q (q (q (q (w 0x184429685851306 0xfe42bc847f0816 0x257c44983af0c5e 0x2604277832b0486) (w 0x3fc083801d0062 0x441f800f11ae 0x188c172845680a7 0x18bc20582cf0f96)) (q (w 0x260402984ef0656 0x235c000883f0062 0x14d4298895f001e 0x13bc1d7801d0a6e) (w 0x441f80311302 0x13bc1fc800f11ae 0x441f80311302 0xc4278898080d7))) (q (q (w 0x2d7a039c001107e 0x28ec09d817702f6 0x3a3438d87150d9a 0x23c41c6826680f7) (w 0x1cc29b898300f6 0x13bc00e805300d6 0x20fc01889810656 0x600788d70002)) (q (w 0x761a485f312f9 0x7430b851f12f9 0x427289090d0a 0x1ce417f895f1126) (w 0x7631d839d0fa2 0x8601080230a2d 0x14e03080630149 0x19ca031c21f1621)))) (q (q (q (w 0xc44a8406b8696 0x1ce26e85948063 0x37a03dc6ef0419 0xe6c13f407d850a) (w 0x181c4b5409f8502 0x2fe1f4867c815b 0x201a068c3350c91 0xd8c20840d58352)) (q (w 0xcc40c182970a16 0xb0c280871081bf 0x29c1ee88e881c7 0x224c06740e791ee) (w 0xee2067ca0b0292 0x1d1a075c5890b16 0x60c37d40ed847e 0xa7403d40ff848e))) (q (q (w 0x23a203dc36306c2 0x1cba083c8f7034a 0x554019407b80f6 0x4961fc84a10a5a) (w 0x225a038c0710941 0xf7a094c1d902fa 0x14f467c412b812e 0x4ce0da826d1f3e)) (q (w 0x4d6436832502d5 0x14a2050c3650141 0x4e60aa815b0676 0x5540ad819910b5) (w 0x742bd83ce8277 0xf740d580fb09a6 0x9e421f80a4803b 0x1f4c19783350122))))) (q (q (q (q (w 0x7d40588dc30d52 0x23c447988ef13ce 0x1ec4475887511ee 0x4f623d8793073a) (w 0x2441b089e5087d 0x1f4c0f580a50b92 0x261c59280b10af6 0x25ac44f89791302)) (q (w 0x576121847b0f26 0x141c2b380d1191d 0x14a42338155092a 0x172420f84310a46) (w 0x3f2c2bd854f014a 0x225c4ba897d00b2 0x2d8423c86af0cb2 0x223c07640598146))) (q (q (w 0x122a068c97312b6 0x14f41988257057e 0x162c35286b30f5a 0x3442d38dc31332) (w 0xc6422983350122 0xa4c0f5836106c6 0x4f40ae80590fa6 0xbfc08c80190486)) (q (w 0x1e4c1ce87b10e72 0x2d8423c870708f6 0x37241f940198146 0x13ac014829905de) (w 0x267439783e50c2a 0x39c12586a91a32 0x23bc4f388c5014e 0x21d447b88f111e6)))) (q (q (q (w 0xe743e8873911d6 0x1ea02cc47b0f26 0xaec4ce832514e6 0x25d44ad888f11aa) (w 0x11ec51a839d0e72 0x39e08d824280f7 0x2941b08091087d 0x2c46e180ed83fe)) (q (w 0x1aa41218ea70ad6 0x1ec446b88d113de 0x1ec2d38999073a 0x56209ec47b0f26) (w 0xaec19283e5003a 0x1ec07385a7027a 0x1e4c00c805902ba 0x28c5b0847b15de))) (q (q (w 0x8fc07687d28033 0x90c1ce87b11b86 0x254c09d86a9036a 0x23a44438957129e) (w 0x2d8400c887f12a2 0x28c356879315de 0xd2200cc48108f6 0x1f8427284eb0372)) (q (w 0xe744ee87b10fa2 0x23e447785a70c26 0x23ac43a88f711e6 0x16671281aa803b) (w 0x134c13e8c9d0d19 0x11408f803e81cf 0xc7419b88470132 0x385c4c7846101ce))))))) (q (q (q (q (q (q (w 0x3c407d84cc807f 0xc9422b860507ba 0xfb401f88df0576 0x1aa4616882103f6) (w 0x26242bd8e1708be 0x1f444bd898f1306 0x11ec5778793073a 0x3a422c84f2807f)) (q (w 0x227c4c0898716f6 0x39e1ce87e112d6 0x15c2076c5f112f9 0xccc4ba8fb10af6) (w 0x14cc297825b01da 0x184c67485e10776 0x158c21b821f01ce 0x1f843c9803f06ce))) (q (q (w 0xe7423d87390fa2 0x63a00ec019003a 0x61c10f842f0912 0x19f450b8ce90ae2) (w 0x1f443f0879316c2 0xd9c2b185470e72 0x184c1ce847b0146 0x252c4ab894f12b2)) (q (w 0x21fc4a888e9110e 0x51200cc019003a 0xafc15a85ad02aa 0x25ac2a3860108ce) (w 0x7623d8aef113e 0xfe11d825b0b91 0x29400f805f0305 0xd0c1a084a1036a)))) (q (q (q (w 0x7a43e68625057e 0x1ab41b083630d4a 0x39e23d8aef0902 0x16b41a3841f0271) (w 0x1f3431282bf0bfa 0x179400e82eb184e 0x227c4b589e501ce 0x11ec5778793131e)) (q (w 0xa74073401d8af6 0x15ec00e867d0c92 0x261c0518b611302 0x25ac44f897911ee) (w 0x2e6c0c1401d8032 0x23408080fd054e 0x2360f486b30e12 0x1ff2076c0cd1d19))) (q (q (w 0xa7c06a40f18352 0x239433e85e50fee 0x175407a8e7c81ab 0xeb40d48dad100e) (w 0x1fdc192832f066a 0x23ac472839d0f62 0x2ed207ec0d510ea 0xa407e86150c22)) (q (w 0x23c44f386a90496 0x23bc47980d506be 0xe743e8801d0032 0x3c207ec47b0f26) (w 0x47e1178857079a 0x219442b829f01e1 0x7c15f80fe81e3 0x76c13a825300ba))))) (q (q (q (q (w 0x2844e38ae917c6 0x11e435784810d5a 0x19e40a689b68143 0x7a42ab85cf0ba6) (w 0x20f44f18dad0356 0x21041bf8839104a 0x3d410540ff907e 0x30b401487fd0dea)) (q (w 0x15ec35481a90d7a 0x218c42b884910ba 0x11ec3c9822f1576 0xcd41d680ff064a) (w 0xe743d8835f066e 0xcd41d680ff1e12 0xd7c1ce87b1066e 0x3fe1b1836106ca))) (q (q (w 0x167409cc0291ae1 0xa74354857b0d7a 0x212442e85a713ea 0x4ee1178abb10c6) (w 0x2de440d829b0119 0x225c4b1884115fa 0x4f657e8816811b 0xf3409e8c1b0c55)) (q (w 0x3b409d8557011a 0x1204356839d0e72 0xd9423d8793146a 0x3fc324836306c2) (w 0x234784811e811b 0x30b2046c36501fe 0xfc14986bd0272 0x209441e857b0d52)))) (q (q (q (w 0xfe41f88411072 0x56c05086870485 0xfc78485e501e2 0x1cbc1978337066a) (w 0x3f4046867d0bca 0xe7439c801d0032 0x28c5b0847b0f26 0x82c0168462807f)) (q (w 0x1d9c37a85d30806 0xeb435286bd1b5a 0xe743d88325066a 0x228c4b784790e0e) (w 0xd8401489831312 0xb4a016c8f906c6 0x3ccc613848f080a 0xd84016864908ee))) (q (q (w 0x25bc47c839d0fa2 0x15ec61686a91146 0x11ec3c9897b1306 0xa6473e402d9312) (w 0x1cbc3e9832f066a 0x10b4016867d0bca 0x15ec3548c2d0052 0x25bc45189891306)) (q (w 0x1e4c5b0803f12f6 0xe7423d80a30e72 0x7600e80190aca 0x1672014c4ff0355) (w 0x186416985a90806 0x1cec05c80e9085e 0x2d6c10f89810af6 0x28c42b1867d13ae)))))) (q (q (q (q (q (w 0x25e447b898706ce 0x1eca016c96b113e 0x327426583ed08ce 0x7a40a681ab0246) (w 0x1fdc19a85d90bb6 0xd243f78ce9014e 0x1ce43e8879315de 0xe7423d85a709a6)) (q (w 0x21d447788f313ba 0x6aa01fc61311d6 0xdfc4e181e9029a 0x2364208825107a) (w 0xc9c157814d00b1 0x29142f781e90a9a 0x162c1b38975111e 0x225c2ef40b984b6))) (q (q (w 0xabc253805881d3 0x270c2a68999091a 0x2e40748a450b4e 0x19640508109038a) (w 0x1abc23d87930fa2 0xcbc192821f08f2 0x285c21c858b0cfa 0xe743f083bb04b6)) (q (w 0x158c016861306ce 0x15c42448fb080b3 0x17444ba857b0a8e 0x10e412d808d00b2) (w 0xcbc19b83bb0b16 0x1f443f08793043e 0x11ec2b1867d142e 0xfc1b38613073a)))) (q (q (q (w 0x6600e8019005a 0x95425080690e3d 0x171c34b8065068a 0xb9c23d879313ca) (w 0x7a408080aa803b 0x1941a282550942 0x27942e38697003a 0x76173847b0f26)) (q (w 0x5540ad819910a5 0x2d8423d8aef11c2 0x1154455402d8146 0x122c02f82bf056a) (w 0xfe48389030796 0x22aa02ccdd50485 0x1642ea803f047e 0x1204356802d036a))) (q (q (w 0x11ec3c985a70b3e 0x241c0518b610f46 0x2444485890911c2 0x7201fc019121e) (w 0x242c0d88f330ba2 0x1f445b087a31212 0x240c43c839d0146 0x184c32c890711c2)) (q (w 0x6600c890f007e 0x11c4255826107d5 0x2db42b2859509a6 0x7647c88f711d6) (w 0xd7c33a82c51769 0xfe474854301aa 0x1ec43e888f3003a 0x23dc47c88ef073a))))) (q (q (q (q (w 0xd8c0ca401d8032 0x1f4c149805986c2 0x57c4b58243164a 0x216a02fc979130e) (w 0xb42032c145017a 0x1a642d88230352 0x213c046c11502b1 0x23446740a18f76)) (q (w 0x2e540d5408d9506 0x211c293803308ce 0x2ae4ac838f0a8a 0x14b41fc84d30991) (w 0x2db413580330426 0x2f609982428173 0xa44248846f065e 0x149c23384b70806))) (q (q (w 0x14b421981a70226 0x13740d280ad0cce 0x1ce40ad80b90356 0x1ab41ce87d10efe) (w 0x11e438384810ee6 0x640aa801d00be 0x56c03482428173 0xa4c11f805880d3)) (q (w 0x252c4a882430fa6 0x1660af8953129e 0x1fec41c882501b5 0x1646fd8afd037e) (w 0x6ac5ca8b6d00d2 0x194233801904d6 0x12043b9815502b6 0x55400e805f0172)))) (q (q (q (w 0x84403680b680b3 0x47408c8a3f0376 0x9ac01983a7078a 0x9f434686811042) (w 0x15942ca845f09a6 0x1964c4896f12f6 0x2aa034c2330259 0x1dcc02c886b00ca)) (q (w 0x740ad805f0902 0x1660aa801916da 0x17e1d3812708c1 0x370a032c08b01bd) (w 0xcd406880cf0b16 0x7ac149836106c6 0x20c43b406d8fa6 0x22e008826b01ba))) (q (q (w 0x22c0d58073007d 0xe743d887d111e6 0x23dc47c88ef003a 0xac200ec01911d6) (w 0x44135808303ca 0x1c442ac403f87b2 0x2ae28081490d0e 0xfa05bc89f1302)) (q (w 0x7dc03a808303ce 0x9ac1d38bb701ba 0x79203ac4a101f6 0x90a05cc2f1156a) (w 0x25f205bc2ff016e 0x90c03688970156 0x1d40d5810d016e 0x1ec43568707036a)))))))) (q (q (q (q (q (q (q (w 0xe7424084790942 0x28fa036c12b05fe 0x9ac1d3808301ba 0x12a441040758022) (w 0x1cc423806512b2 0x1d40d58105021a 0x3ec0da801f1312 0x120425087390d5a)) (q (w 0x263c4b788a3073a 0x4ac00e806d12f6 0x18aa00ec0590032 0x6ac34588f309a6) (w 0x23bc46280a7022a 0x1b607d801911ee 0x6ac03ac7850989 0x2de46e80ab822a))) (q (q (w 0x19446780171009 0x234446c887100e6 0x3ab43dc88c3021a 0x1b405b80750356) (w 0x7c1ce87390032 0x128424086ad036a 0x237a00bc059003a 0x7425080170156)) (q (w 0x19f200bc0590032 0x2fa00ec8dd00de 0x48c47487f70a8a 0x23dc01983a700be) (w 0x90c682802480b3 0x119c25b83ef0966 0x199c29681a70a4e 0x23ac4748471020e)))) (q (q (q (w 0x1dfc23c88ef10ea 0x1ce467484810ee6 0x6ac0aa88f7073a 0x20b407c880680db) (w 0x119c1218b9501ea 0xf641fd88770836 0x6ac03680110f0a 0x5c32c815500b2)) (q (w 0x23dc43a88eb0032 0xe9a02cc4810ee6 0x341402b406d8116 0x33a404885010662) (w 0x90c02bc39d0e72 0x7c03681ab021a 0x16425081b501f6 0x6400b84810d5a))) (q (q (w 0x16647b887511d6 0x1b643485490285 0x1b402f851b0165 0x9ac1d380330246) (w 0x2c9403e403382aa 0x11e42b182ff0486 0x25202fc96b06ce 0x221c4a5806500ae)) (q (w 0x12f425c802309ba 0x1dcc1ce8739035a 0x2b405e40238902 0x252c05e406589ba) (w 0x8c0d3811300ca 0x1e141fd841b08ce 0x6ac0af816102aa 0x1ab41ce87d10e72))))) (q (q (q (q (w 0xcbc23c87070902 0x56c019867d00be 0xeea011c3670cb2 0xf6a032c58d0b16) (w 0x19041dd83c30872 0x12f425c840509ae 0x1e141fd841b08ce 0x19424087730cb2)) (q (w 0x2f2036c39d0fc2 0x19403681a70226 0x17c19780230aca 0x1ce43f086ad0e0e) (w 0xe7424084790cfa 0x5540ad80330356 0x1641b380190cb2 0x1e1401f4023802e))) (q (q (w 0x19450540338256 0x1f8408682e104a6 0x12842e0860d043e 0x6ac2b1839d0cfa) (w 0x1641b380230066 0x8e00b801905fe 0xce011801900e9 0xde406386630435)) (q (w 0x11ec33e8457146a 0x5c01981ab022a 0x23dc43a88eb0032 0x8c05388c511de) (w 0xcc0c981aa80b3 0xce01188c500b2 0x19f432c813511b9 0x5c011803306ce)))) (q (q (q (w 0x13cc20184b680b3 0x69c293825d08ce 0x29f40d286670a5a 0x22bc43881c5011a) (w 0x56c0b080a100b2 0x1ab43bf873902aa 0x1f8403284810ee6 0xd9c03a81ab073a)) (q (w 0x6400b80230066 0xcbc061882680b3 0x1bc2e0860d0942 0x1f840328059003a) (w 0x158c1ce867d043e 0x5c011803306ce 0x2e0c09640178032 0xfc262401d8262))) (q (q (w 0x231c1ec803c8047 0x137403881150067 0x23f400880230356 0x5c3c28019121e) (w 0x149c2a28852807f 0x1a202cc15502b6 0x14a441784231446 0x119c1a58545172a)) (q (w 0x5540ad805910a6 0xca02cc90111fa 0x8c0d580590f72 0x1ab43b9803f0022) (w 0x238448787850902 0x5e00c801711fa 0x663838f9f0049 0x8e0b0815f08a9)))))) (q (q (q (q (q (w 0x228a019c9f112f5 0x76c0ef8893146e 0x1663538574807f 0x1c202fc1cb050d) (w 0x13fc066406989ba 0x143420e405980b2 0xef2036cdc51792 0x1be02280af0322)) (q (w 0x23647538a3711bd 0x254203ac9ef11ae 0xe044bd40018002 0x3d0c0ec820512b6) (w 0x8fc03a82bb0dd6 0x11e4383847b146a 0x1f62a78cd880eb 0x2240b1841508a1))) (q (q (w 0x5cc57481410a96 0x107c402807d109e 0x1a5c2e681790b9e 0x8fc46a89ef11b2) (w 0x11e438384810d5a 0x1d404b847f16c2 0x17a2045c011001e 0x153c03e88170746)) (q (w 0x814524886102f2 0x3d0c0aa815b1266 0x8fc04582bb0dd6 0x11e4383847b146a) (w 0x11a045c00f00ea 0x3ec756808905fa 0x213c0b9856115d2 0x107c402807d038e)))) (q (q (q (w 0x1a5c2e681790b9e 0x23544f788cf11b2 0x1c1c24086ad047e 0x1d423f8b6108f2) (w 0x40458011001e 0x5e40e08816808f 0x56c499820510c2 0x11c15d86eb1e86)) (q (w 0x28d4000823f0116 0x3c23c870708f6 0x21cc6a58e12808f 0x4429583c7073e) (w 0x2640378eac80eb 0x1d40aa872b0942 0x6a037c00f0382 0x107c141806f1bf2))) (q (q (w 0x174476e85cb00aa 0x2d8402384c511be 0x5e440288d508fe 0x90c000823f11b2) (w 0x3c3c284790e0e 0x15441cf82d680ab 0x1cc46e806f87ea 0x236402a865900ce)) (q (w 0x6ac46a88d1119e 0x90c023800f098a 0x74c4bd40558f0a 0x1944b7406792b6) (w 0xa24186834303ba 0x19c4fd8205051e 0xcf2032c161007e 0x18c6bb872309be))))) (q (q (q (q (w 0x2624280866700d2 0x19444b89530926 0x411f800f0756 0x11ec51a839d0fc2) (w 0x45423c86af0e0e 0x24c3dc815f02aa 0x90c24086ad1a3a 0x1f475a852880cb)) (q (w 0xa240ee40678a9e 0x8141868d91051e 0x19c430885d13f6 0x5540b0809300ca) (w 0x4543dc8d1d138e 0x6ac000823f00aa 0x1ab41218047098a 0x1c1c23d8a350902))) (q (q (w 0x1e1423f8b6108f2 0x114c1c44047801e 0xb8c07181b480ab 0x1a1c25086ad0186) (w 0xfca032c4810292 0x454088810b01ee 0x1ce381807e80cf 0x24c15e82b3027d)) (q (w 0x11ec51a81ad061a 0x6ac514882c80eb 0x1cc03a81150206 0x1aa42d285ab11ee) (w 0x21d447586ab0d3a 0x81423d879311e2 0x1ce477800f118a 0x1cc00780ab1189)))) (q (q (q (w 0x11c03ec8f30486 0x23617085928117 0xc3418580930122 0x1cc04584a1035a) (w 0x23144778243040a 0x23cc007847b146a 0x2341854047808e 0x16c1028093061a)) (q (w 0x94c0c185b880e7 0x69c322860900c2 0x72030c10b0222 0x4b41fb81310312) (w 0x6cc03981b6803b 0x6aa039c6e50e3a 0x45406686a70f8e 0x3c44023408b808e))) (q (q (w 0x150420c841c811b 0x2240e685751792 0x4402381ad0056 0xbb400d402b811a) (w 0x213c0bc815b100a 0x1f404588d91d4e 0x11e4383808d0056 0x6e121800f008e)) (q (w 0xa606681150051 0x56c42b85450a49 0xae1e983d502aa 0x3ec0148af50355) (w 0x120435684a10f72 0x6c46588e50056 0x3ba00dc00f008e 0x39fc052402988fa))))))) (q (q (q (q (q (q (w 0x11ec577860508ce 0x11e2d3857c8057 0x5a03ec37d0731 0x45c27040178036) (w 0x27a4186810f03b6 0x17427b408b840a 0x21d4477860913d2 0x22c4478f5880bb)) (q (w 0xb9c02e82bb06c6 0xa4c3e982f903d6 0x1c74383839d0e72 0x17623d8aef08f2) (w 0x22e2c685870c01 0x119c2d08b290cd9 0x3ec26784cb07da 0x1e4c23c871d061a))) (q (q (w 0x814025850508f6 0x25ec02e8847011b 0x18ec17f8a4518ae 0x2bbc045839d0e72) (w 0xc3204ac2bb08f6 0xa4c1dc4099840a 0xa628280288143 0x1ba2053c0d712e9)) (q (w 0x8409f86e7057a 0xc6c04f817d04aa 0x8142d385ab08b6 0x23c447088f303ea) (w 0x23ac47789e70d56 0x1ce417f801b10ea 0x1e4c23c8707073a 0x86121847b15de)))) (q (q (q (w 0x1b844fd85ef1ba9 0x241c48589090f46 0x17404640ab85fe 0xbfc4be8973107e) (w 0x2ac57782bb0116 0x11fc5b082430042 0x11e4383847b0f26 0x315c4c0863b0036)) (q (w 0xe7439c897d14e6 0x2d8412180210156 0x1c1c23d879308fe 0x2e8202ec01b08f2) (w 0x178c10289fb075a 0x3d842db408b8576 0x1ec55d829303d6 0xd841b1808b12ea))) (q (q (w 0x8fc2f1812906be 0x8415d80ab00ba 0xe743d882ff0036 0x1e4c23c871d0e0e) (w 0x90c23f8b6108f6 0x2ac47040218cb2 0x1e4c23c87070036 0x90c23f8b6108f6)) (q (w 0xfb420f8fb280bb 0x2cbc5eb809f00f7 0x23c447988f9040a 0x11e438388ef13ce) (w 0x11fc5b0847b0f26 0x236010805d0486 0x6c4be8095009d 0x90c1ce873905fe))))) (q (q (q (q (w 0x13e046802100ba 0xaec11f808b0065 0x174010808d009e 0x11e4383871d0486) (w 0xce0ed81288043 0x13e2e883790b6d 0x1760a08a490335 0x22e4be82930d09)) (q (w 0x1be2a88b5900dd 0x1882046c02105fe 0x25622483f9091e 0x1c1c049810b09c1) (w 0x814039831b0642 0x7ac3e984790162 0xa4c475887511de 0x16da04fc01b11c2))) (q (q (w 0xe7418d83790f62 0x29cc14981eb0fa6 0x8404f82428157 0x1e14046402191e6) (w 0x21e40e9408d802e 0x242448580211206 0x90c00d808d1222 0x260c4fd897a813f)) (q (w 0x1402057c293148a 0x19144f88d050572 0x26247e585631aee 0xcc057896312ea) (w 0x8423c87070d5e 0x86121809f011a 0x2364be8a451305 0x96414582b30709)))) (q (q (q (w 0x1c7433e8649060e 0xa144f4409f88f2 0xdd438740af8472 0xe7439c83b50c92) (w 0x3be2059c47b0f26 0x6c03c40b78642 0x2f6500817c80f3 0x7ac073870700c5)) (q (w 0x21c44f784790fa6 0x1e1403788d711a2 0x6c46380170c76 0x90c75388d9118a) (w 0x235c1d9802111be 0x6c46888c5118e 0x1be121802111b2 0x71442783650fa5))) (q (q (w 0x231c46c806f119e 0x6c1218021118a 0x201c24c83e880df 0xa4c03b84b10bca) (w 0x23ac47288e111e6 0x5c037801b10ea 0x31e425040778486 0x244451d802d06a2)) (q (w 0x1e43d187030146 0x6c47089071212 0x5c01c85d70486 0x1892016c01100de) (w 0x24428082c10f96 0x1efc17380798126 0x2ec05187d30162 0x23ac4f381f510ee)))))) (q (q (q (q (q (w 0x18ec010801b10ea 0x5c01c85d70486 0x180205fc01100de 0x17ec3088c5f0682) (w 0x2ec0fd8dbf0432 0x2447c98ef10c5a 0x1efc1b083630126 0x6c05187d30632)) (q (w 0x4401c85d70526 0x5c0378b1d0486 0x2fe0168659017e 0x1c0c05d8093027d) (w 0x23e443b80b113ca 0x23ac47888ef13ce 0x1f4c173847b0f26 0x17ea066c24303d6))) (q (q (w 0x2444b7901708aa 0xd8c52280d10176 0xcc06682290632 0x7ac04d870705ce) (w 0x8400d84790fa6 0xb405f82430526 0x1bc00b80390bae 0x25c114409b8022)) (q (w 0x26c00a88e51232 0xe4121801b0022 0x8a04bc01700de 0x1942fd836106c6) (w 0x1cdc14987d3047e 0x290443b874b03ae 0x441ec85d70eda 0x5c01c80210036)))) (q (q (q (w 0xc3a00dc7850486 0x1dfc3f084530712 0x6e00d806e8043 0xb9c0274023812e) (w 0x19600885d6809f 0x25e01182f5017d 0x8fc2bd806301cd 0x192031c4790e0e)) (q (w 0x1be00b806f0072 0x2344bd896f00c5 0x29143e981eb007e 0x90c00b863b005a) (w 0x8c037809700ee 0x14442f640178036 0x8e19f80168037 0xb64bc8703131d))) (q (q (w 0x260c1168b0b0d1d 0xe743e888d71302 0xb60168986807f 0x5a031c387002d) (w 0xb7400b406f8722 0x2360b8801680ef 0x5a04bc16f002d 0xd5400b409b82da)) (q (w 0x2fe1ab80168177 0x5a066c35b002d 0xd7400b40cf872e 0x356011824881a3) (w 0x5a06bc38d002d 0xe5400b40db86a6 0x37e5d3801681bb 0x5a071c899002d))))) (q (q (q (q (w 0x312c00b40e796aa 0x3b6655801681d3 0x5a077cca9002d 0x8c65240f18a12) (w 0x3e66e8801681ef 0x5a07ec2ad002d 0x8c77540ff9b56 0x41601183848203)) (q (w 0x5a083c475002d 0x225400b41099342 0x44e3078016821f 0x5a08bc44b002d) (w 0x4c00b40818102 0x46654780168027 0x5a072c0e5002d 0x27b400b411d8cd2))) (q (q (w 0x48e16a8016823f 0x5a095c2cd002d 0x3cc00b402f805e 0x4b66dc801681e7) (w 0x5a098cd13002d 0x348400b4133882e 0x4e66938016826b 0x13f209dc427002d)) (q (w 0xc00b413d8046 0x5e01180608007 0x27a030c02300e5 0x8c03c40738046) (w 0x3144f786048047 0x4da03cc10b0186 0x9ac01d84fb035e 0x50463081f68077)))) (q (q (q (w 0x17aa04fcbb702a2 0x2ad205dc0bb0a3a 0x9ac01d8639092e 0x25e201dc4fb0ad2) (w 0x1c0c46f410ba03e 0x1440a7413791aa 0x14fc1a5852680a3 0x50e1af80cc8283)) (q (w 0x213c46f837b0bfd 0x23620a2c8c7038a 0x235a09bc8d7026e 0xfd20a4c8dd0e02) (w 0x33205dc5510176 0x7c250414d846a 0x7e24086ad036a 0x53e04b808d0e95))) (q (q (w 0xefa0a8c011021d 0x36c16d800d1d36 0x71c7d240db82a2 0x3aec0d28d6c82a3) (w 0x3ab405a830d039a 0xe0c043844d0096 0x39c5e0852b0a5a 0x1e0c1528151001a)) (q (w 0x4bc0408a350902 0x36406980e301be 0x44c1af8149023a 0x36c07680d1055e) (w 0x207a006c24308f6 0x3ef2040c9790342 0x21e4bd89831c2e 0x21c50b852d01cd))))))))) (q (q (q (q (q (q (q (w 0x5240c6800d0102 0x3441af80e3055e 0x36c0768113023a 0x11ec577848313ae) (w 0x21c46f400d8486 0x25ec7568098810f 0x2f045bd838311be 0x37d4021c04301ce)) (q (w 0x2fcc0a881cd0062 0x11ec51a839d0fc2 0x14204cc0e306be 0x3ab4112405183c2) (w 0x14541c180510086 0x1ab40738bc10a5a 0x28d41ce87e10902 0x1c1af824308f6))) (q (q (w 0xabc06980d90132 0x474068812f01c6 0x3407680df0226 0x115a003c24301b6) (w 0x11ec51a83071d5e 0x10e08d890a801b 0x14606e8011049d 0x1442bf82650b2d)) (q (w 0x29cc381890680a3 0xb409b8043010e 0x26624189d7007e 0x14411a80070486) (w 0x6b400b81b480a3 0x2d60a1856a802f 0x243c4638a0d1211 0x120c4eb80b5120e)))) (q (q (q (w 0x14400382430086 0x12c28284ce80a3 0x3ec0818115105e 0x16ac1f6807f00ea) (w 0x81448486e108ca 0x241c46388791206 0x275c32c8051000e 0x40205ac2430906)) (q (w 0x2222068c2551692 0x205c008805d009a 0x3d411a89e9107a 0xcc23c80250112) (w 0xa4c07584831496 0xe7439c8c570f62 0xd7c02880cd0486 0x13612180b50fa6))) (q (q (w 0x128411a80c70055 0x235c0118079019a 0x18ec012804d13de 0x1efc23c865900a2) (w 0x292c01980070146 0x7ac173835f0906 0x2d414980eb0fa6 0x96121839d0f62)) (q (w 0x4fa015c14d13d1 0xa2c03c811106e6 0x1cc32484930cfa 0x275c03f80af0726) (w 0x120c28b87bf1496 0x242c053897d0146 0x258c46c89751266 0x90c32c8025112e))))) (q (q (q (q (w 0x96028863b000e 0x1d2026c6f301a9 0x16ac120807380ce 0x81438185170b52) (w 0x240c48889090dc2 0x120c4eb890710f2 0x25cc027897a816b 0xcc1af802b018f)) (q (w 0x2d414987d303d6 0x120c525839d0f62 0x9e403d85168057 0x4dc46b80b117ae) (w 0x235446f88c713de 0x2d84015887111a2 0xc1a015c63b0146 0x2ca03dc2b30636))) (q (q (w 0x29c4be80af016e 0x275c51a807b0147 0x242c241847b1496 0x23644ba89891266) (w 0x94015889712c6 0x14431d80070486 0xacc30b8034800f 0x1d403c8111027e)) (q (w 0x8142d7851700fe 0x21e448189090dc2 0x275c483890f118e 0x9623d8aef0906) (w 0xa2c0248589027d 0x182400b80790222 0x2bbc24086ad035a 0x76c23d8a3500f6)))) (q (q (q (w 0x9e41398018802f 0x10c419882f68057 0xa0434b80a5040e 0x166a01ac4831496) (w 0x9c20382230402 0x9e28b804904fe 0x1aca024c2350261 0x3440be404d809a)) (q (w 0xa4c3e989f50642 0x7cc04e813280a3 0x2be3548844813b 0xefc141804913d1) (w 0x59c2d1404980c6 0x114c50d805b02ae 0x253c4308a050af2 0x256c4ba897b107a))) (q (q (w 0x7340e08049111e 0x4b41df8fcf038e 0x12043568063013a 0x19a024c4831496) (w 0x145c120805b880e 0xeb407580751f7a 0xcc190808b02fa 0x942b5811b13ea)) (q (w 0x1ce432c806f0542 0x275c525839d0f62 0x1ca012c2050906 0x162412081db0b56) (w 0x120c4eb8fbd080e 0x10c037c2050a2e 0x13201fc03f0132 0x3ac12a806f0122)))))) (q (q (q (q (q (w 0xcc190817d002e 0x2d414987d313ea 0x292c1ce87b10e72 0x242a00bc2050906) (w 0x225c4b189890146 0x9401f863b002e 0x275c52582df040a 0xa844bc40258906)) (q (w 0x27d4192835f018e 0x25d448382930fa6 0x1ce40248025111e 0x4da012c39d0f62) (w 0xce031809d029a 0x9e41f68d1f0149 0x120c4eb86a9185a 0x228428b403f8112))) (q (q (w 0x4dc5eb802b083e 0xfc46e82a111be 0x1f4c058835f0112 0x27bc46b8033118e) (w 0x21c446888d511b2 0x120c23c8b5b004a 0x1382003c0070486 0xa4c17c831b060a)) (q (w 0x25d448389f508b6 0x4e2012c88f12b6 0x2c8c579402b838e 0x20f40a780451c0a) (w 0x40c07d875b102e 0x12c0da80890942 0x90c24086ad0f72 0x16a4033403382aa)))) (q (q (q (w 0x1ffc021cfbd0a2e 0x167a022c2051032 0x225c0538b2f00b6 0x126102848313ae) (w 0x19c26785051049 0x3ef428b85a907da 0x40c07d80590002 0x2bc41f404d840a)) (q (w 0x16e0e387c680b3 0x324c2c485ab027d 0x15ec7de86a9005a 0x21c02c805b0002) (w 0x275c0248045009a 0x1e43ad801f0906 0x1284081847b15de 0x1ee402581b50122))) (q (q (w 0x8140aa84810d5a 0xb612180070066 0x292c1ce87390049 0x1284121801f0906) (w 0x1ec00b404d82aa 0x1341028049016a 0x6d403c8091005a 0x1ab400381550942)) (q (w 0x11ec5778a350902 0xac01240178486 0x961218817107a 0x2094016c07f0a2d) (w 0xac11a883f1072 0x12404e80450226 0x196424189d701ae 0xae10280910206))))) (q (q (q (q (w 0x1160ed812910f1 0x142021c2050085 0x10c4af890900f6 0x8140158049008a) (w 0x1e40818091004a 0x12843ad801f036a 0x1c1c1ce873902aa 0x1e4c23c871d0dca)) (q (w 0x5c121847b15de 0xfc3124017800e 0x27d43e980f705ce 0x11ec577839d0e72) (w 0x23544f788c711b2 0x14043e5871111ae 0x11ec57784a100f2 0x1b940038155036a))) (q (q (w 0x5c438824308f2 0x10c421040258cb2 0x44c11a80a50d2e 0x27bc01280d7013a) (w 0x54c3ae88d711aa 0x11ec57784a100f2 0x11e437281b50122 0x90c00b801f10e2)) (q (w 0x10200fc00702aa 0x236409b8bd704f2 0x11fc5b0847b0f26 0x22446b88d513de) (w 0x5c0da801f11be 0x1c0aa84790dca 0x17140d240078486 0x28422c804f0b66)))) (q (q (q (w 0x1e0c14989f50fa6 0x1ec423c87430902 0xc5a00bc5d1073a 0x1c4c6af401f81fa) (w 0x9cc01340258dca 0x3042bd8053006a 0x9e23c87071f3e 0xae06180c50cd9)) (q (w 0xb201ac09300ad 0x2902016c27504ee 0xe40078011023e 0x9c4be403f800e) (w 0x94142829312ea 0x11e431d81ad036a 0x1282012c4810d5a 0x138408281570056))) (q (q (w 0x5f4308821904aa 0x3940fd8dbf042a 0x7ac3e9829305ce 0x3c23c8707008a) (w 0x162c0508962804f 0x32c2a3402b8b12 0xb9c30880230c02 0x179432480e51b7e)) (q (w 0x25d44be80a7005a 0x94049802b004e 0x90c32c8045007e 0xe431d800f05fe) (w 0xe743d884790e0e 0x8e003847b15de 0x290409d8097021d 0x1462012c00f0022))))))) (q (q (q (q (q (q (w 0xe4072821503de 0x2f2011c0070046 0x2fc11a81e301fe 0x4ec12187d306be) (w 0x1c1c008802500ca 0x3a1a012c00708f2 0x241c48586a903f6 0x9e007890f1212)) (q (w 0x28473685c3157d 0x42c31f80cd022e 0x9ec3028603046a 0xc540f681fb055e) (w 0xa4c1af801f1d0e 0x11e438381eb0fa6 0x49c23d8aef0f62 0xe74017808308ce))) (q (q (w 0xabc29080ee803f 0x151c3028d5b0ade 0x7c4c3881b014e 0x134c056802701ea) (w 0xbc0418ae308ce 0x2bbc0228025000a 0x11ec38387d10f26 0x3c1218479073a)) (q (w 0x14e2002c023000e 0x4a003c53706f6 0x18423c401f800a 0x124a012c1030047) (w 0x11a013c1eb058e 0x242c483890f040a 0x111c013882f118e 0x231c01289068057)))) (q (q (q (w 0x140098243105e 0x1e141898568804b 0x7ac012402d800a 0x90c001802d088e) (w 0x291a016c0050026 0xc4c05d8a49033e 0xac01680050f0a 0x4c016804b0486)) (q (w 0x4f4121402b800a 0xc8c09e402d800a 0x2aa017c243000a 0x211c41f88410ba2) (w 0xbe121802f104a 0x51c1fe80371739 0x48c1588dbd00ee 0x44002801304d6))) (q (q (w 0x90c011802e806f 0x12cc04a402f800a 0x7a43e688cf0b52 0xde45c981450142) (w 0x1f4c39c87b1065a 0x17441ce80270622 0x235446b88df0526 0x21c4468882b11b2)) (q (w 0x12c7568025005e 0x4c1218785006e 0x9e31d802b000a 0x9c01587850075) (w 0x15a017c0050026 0x12840a580930192 0x237472788df035a 0x3ab4016887111a2))))) (q (q (q (q (w 0xac121802f0096 0x4c0138025088e 0x26c37f4013800a 0x237c2bc884f096a) (w 0x1e1401b4025919e 0x19fa013c01301e6 0xabc07d84d3024a 0x9ac158809f1b7a)) (q (w 0x1e14091846b01ae 0x3c013800501e6 0x464099402b8026 0xcac040402d8026) (w 0xac00682b7039a 0x35c1e080f30006 0x9c01682af0486 0x2372015c013000a))) (q (q (w 0x134c01588d513ba 0x184401683a51b7a 0x1e1409180270212 0x3c00280f30006) (w 0xe9432840038026 0x103c2768054804f 0x4d42e888610a6e 0x25ec4ba894f102e)) (q (w 0x6b4030808f12b6 0x11e400282430206 0xae1ce87e10efe 0x20f403080371d59) (w 0xc00782430056 0x11e401887850c76 0x205a015c0050026 0x6b4030808f00da)))) (q (q (q (w 0x11e4007824303fa 0xae01580050026 0x233c26f80370095 0xac4158785004a) (w 0x140098003001e 0x6b40368bb8804b 0x90c01280371d5a 0x4c007802b0f0a)) (q (w 0x184038894e804b 0xec0258ead1bc2 0x11e43c28003000a 0x4c00780250486) (w 0x1401182428057 0x4ac15781648047 0xcac3c28033001a 0x7f4011883d12f2))) (q (q (w 0xc00282430056 0x36009800f004a 0x12d42338b950095 0x15e4296884f01f2) (w 0x11ec3b884ef07f2 0xb600784b48057 0x119c0aa81410835 0x3ab472784b9178a)) (q (w 0x233c3c2802d0096 0x12043b886ad0056 0x20ac46e88df08f6 0x140018025001a) (w 0x2012001c013001e 0x15dc32e400d8962 0x12a428882431466 0x144c01340138006)))))) (q (q (q (q (q (w 0x15441fa80bb00ba 0x963c28003000a 0x1024229848f00f9 0x1e3c2bc84490e76) (w 0x1448580251222 0x9e42989090c76 0x3ec08a83a70095 0x9c04d80230057)) (q (w 0x9e0028901120e 0x2e4074843b0ab9 0x9ac01482b100ee 0x1403580030cd6) (w 0x25d40e1845a8053 0x4541ce80230e72 0x90c3c280290096 0x2f0400e4029804a))) (q (q (w 0x1e14035800304d6 0x5c4ba402d800a 0x223c4a7897312f6 0xb4025802312b6) (w 0x94014809b0056 0x5e01380050486 0x240788513090d 0x2ec566801100ba)) (q (w 0x1c46f855107ea 0x231c0018243109e 0x1e1403588d7119e 0x17aa003c8d9000a) (w 0x1712004c0cf0a9e 0x116405080210b56 0x1744273839d0f62 0x2364003800911be)))) (q (q (q (w 0x231c46888710c76 0x235412188d7119e 0x243a003c017000a 0x1da004c90100d2) (w 0x9ac15880110592 0x5e3c28003000a 0x454034802312f1 0x84011894e8043)) (q (w 0x1c00b804b022a 0x29f42ca88d88043 0x233c46e84b511aa 0x1432c802111a2) (w 0xc944bc4021800e 0x4540048023027a 0x12ca004c243000a 0x119c68284b707de))) (q (q (w 0x33a401a80f90032 0x1ce4086852d109e 0x11e436385790ee6 0x29f4240839d00d2) (w 0x233c46e88df11aa 0x2443888d1118e 0x14010803b0096 0x7c00382430f0a)) (q (w 0x261af873a800f 0x6600180050035 0x6e2a180e10005 0x231c404811503e1) (w 0x2b7405440218096 0x1ab40028115027a 0x32012c243179a 0x84012887111a2))))) (q (q (q (q (w 0x3623c82430096 0xc0d480190036 0x1b640014019800e 0x12a4001401b800e) (w 0x242a006c00d000e 0x231c48388090342 0x72010c01b0486 0x14035800318d6)) (q (w 0x4540118012803b 0x1c00e804b0c66 0x6c12187850032 0xec00640078042) (w 0x1c3c28019000a 0x16c40764007803e 0x1c0798005011a 0x27c0908076801b))) (q (q (w 0xc135800d0562 0x3cc002846b01ae 0x22002c785000e 0x3ebc75488a50a6e) (w 0x3cdc08383c10002 0x71c0028bf3025a 0x274a000c003000e 0x21463f81150046)) (q (w 0x3c00b804b0002 0x17c0014001800e 0x2c000c0070002 0x161ea80008007) (w 0x2003c3d10001 0xf4c0004009802a 0x3643e80008017 0x1342007c91d0001)))) (q (w 0x1448a81ad01f6 0x232a002c001000e 0x12b468e80b1007a 0x143a784810d5a) (w 0x3c00080110012 0x1c7d98003001a 0x2430016 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h92 h95 h103 h109 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3899,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,Z1799,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z287,Z3992,Z287,Z287⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2109 109),(R u63 Z3266 63)⟩,⟨⟨(R u15 Z517 15),Z4070,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1343,Z2257,Z3539⟩,⟨⟨(R Z694 u16 16),(R Z4160 u117 117),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1521,Z2513,Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),(R (R Z1874 u39 39) u45 45),Z2989⟩,⟨⟨(R u40 Z366 40),Z4014,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1205,(R u98 Z2154 98),Z3325⟩,⟨⟨Z547,(R Z4091 u115 115),Z547,Z547⟩,Z1399,(R u109 Z2320 109),Z3585⟩,⟨Z720,Z1542,(R (R Z2619 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨Z146,(R Z3936 u120 120),Z146,Z146⟩,Z1039,(R u98 Z1948 98),Z3087⟩,⟨⟨(R u1 Z417 1),(R Z4032 u87 87),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1256,Z2200,Z3412⟩,⟨⟨Z593,(R Z4119 u117 117),Z593,Z593⟩,Z1452,(R u109 Z2357 109),Z3618⟩,⟨Z817,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2696 u115 115) u120 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3955 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1107 82),(R u40 (R Z2032 u39 39) 40),Z3197⟩,⟨⟨(R u65 Z452 65),Z4050,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),Z2231,Z3464⟩,⟨⟨(R u15 Z632 15),(R Z4144 u117 117),(R u15 Z632 15),(R u15 Z632 15)⟩,Z1501,(R u63 (R u15 Z2392 15) 63),Z3689⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),Z2778,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R u40 (R u34 Z1810 34) 40),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z300,Z4000,Z300,Z300⟩,Z1186,(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨⟨Z522,(R Z4074 u117 117),Z522,Z522⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3546⟩,⟨⟨Z699,(R Z4164 u120 120),Z699,Z699⟩,Z1528,(R u34 (R u18 Z2557 18) 34),Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3922 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z997 82),(R u109 (R u103 Z1893 103) 109),Z2994⟩,⟨⟨Z382,(R Z4018 u87 87),Z382,Z382⟩,(R (R Z1231 u87 87) u120 120),(R u98 Z2161 98),Z3333⟩,⟨⟨(R Z559 u79 79),(R Z4095 u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1403,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3591⟩,⟨(R u15 Z737 15),Z1552,Z2653,Z3813⟩⟩,⟨⟨⟨Z176,Z3941,Z176,Z176⟩,Z1048,(R u119 (R u103 Z1996 103) 119),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4036,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R Z2218 u111 111),Z3432⟩,⟨⟨Z604,Z4123,Z604,Z604⟩,(R Z1468 u31 31),(R u109 Z2362 109),Z3633⟩,⟨Z821,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3959,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),Z2067,(R Z3201 u61 61)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,(R u18 Z1302 18),Z2239,Z3489⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,Z1506,(R Z2458 u16 16),Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2802 u117 117) u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3909,(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R u98 Z1827 98),Z2965⟩,⟨⟨(R u15 Z314 15),(R Z4006 u115 115),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1190,(R u34 Z2134 34),(R u63 Z3274 63)⟩,⟨⟨(R u15 Z529 15),Z4078,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1388 u92 92) u95 95),Z2268,Z3560⟩,⟨Z705,Z1533,(R u98 (R u82 Z2583 82) 98),Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u34 Z1911 34),Z3003⟩,⟨⟨(R Z401 u104 104),(R Z4023 u87 87),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1236,Z2174,Z3341⟩,⟨⟨(R Z564 u79 79),Z4099,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1410,Z2342,Z3596⟩,⟨(R (R u15 Z746 15) u16 16),Z1624,Z2664,Z3826⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3945,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R (R (R u103 Z2006 103) u104 104) u111 111),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1274,(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨⟨(R Z616 u92 92),(R Z4136 u117 117),(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1473 u31 31) u61 61),Z2367,Z3641⟩,⟨(R Z825 u79 79),(R u98 (R u65 Z1689 65) 98),Z2755,Z3858⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3983,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R Z2089 u45 45),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z497,(R Z4060 u117 117),Z497,Z497⟩,(R u82 Z1319 82),Z2243,Z3496⟩,⟨⟨(R u109 Z664 109),Z4152,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1510,(R (R Z2484 u111 111) u128 128),Z3719⟩,⟨(R u82 Z909 82),Z1766,(R u40 Z2875 40),Z3883⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3913 u117 117),Z88,Z88⟩,Z970,(R u98 Z1840 98),Z2971⟩,⟨⟨(R u103 Z333 103),(R Z4010 u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1197,(R u98 Z2145 98),Z3319⟩,⟨⟨Z536,Z4086,Z536,Z536⟩,(R (R Z1393 u95 95) u123 123),Z2275,Z3577⟩,⟨Z715,Z1538,Z2598,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,(R u34 Z1922 34),Z3017⟩,⟨⟨(R Z405 u104 104),(R (R Z4028 u87 87) u115 115),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1247,(R Z2193 u59 59),Z3392⟩,⟨⟨(R Z587 u16 16),Z4115,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1414,Z2348,Z3614⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1631 u16 16) u31 31),Z2673,Z3830⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3950,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1087 18),(R u40 Z2028 40),Z3177⟩,⟨⟨(R u65 Z446 65),(R Z4046 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1283,Z2227,Z3456⟩,⟨⟨(R u15 Z620 15),Z4140,(R u15 Z620 15),(R u15 Z620 15)⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),Z2767,Z3862⟩⟩,⟨⟨⟨Z244,Z3987,Z244,Z244⟩,Z1141,(R u109 Z2096 109),(R Z3229 u128 128)⟩,⟨⟨(R Z510 u66 66),Z4064,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1332 82),Z2253,Z3521⟩,⟨⟨Z681,(R Z4156 u115 115),Z681,Z681⟩,Z1515,Z2488,Z3745⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1779 103),Z2920,Z3891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3900 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,(R u40 (R u34 Z1800 34) 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z288,Z3995,Z288,Z288⟩,Z1182,Z2114,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z518 15),Z4071,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1344,Z2258,Z3540⟩,⟨⟨(R Z695 u16 16),(R Z4161 u117 117),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1522,(R (R Z2537 u115 115) u117 117),Z3762⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u109 (R u103 Z1880 103) 109),Z2990⟩,⟨⟨(R u40 Z372 40),Z4015,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1222,(R u98 Z2157 98),Z3327⟩,⟨⟨Z548,(R Z4092 u115 115),Z548,Z548⟩,Z1400,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3586⟩,⟨Z721,Z1546,(R (R Z2620 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨Z159,Z3937,Z159,Z159⟩,Z1043,(R u98 Z1949 98),Z3091⟩,⟨⟨(R u1 Z420 1),(R Z4033 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1259,Z2205,Z3417⟩,⟨⟨Z595,(R Z4120 u120 120),Z595,Z595⟩,Z1453,(R u109 Z2358 109),Z3619⟩,⟨Z818,(R (R Z1656 u95 95) u128 128),Z2707,Z3839⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3956 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),(R u40 (R Z2033 u39 39) 40),(R Z3198 u61 61)⟩,⟨⟨Z460,Z4051,Z460,Z460⟩,(R u18 Z1293 18),Z2233,Z3465⟩,⟨⟨(R Z643 u45 45),(R Z4145 u120 120),(R Z643 u45 45),(R Z643 u45 45)⟩,Z1502,(R u63 (R u15 Z2401 15) 63),Z3690⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),Z2779,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z938,(R u40 (R u34 Z1811 34) 40),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u15 Z302 15),Z4002,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1187,(R u34 Z2125 34),(R u63 Z3271 63)⟩,⟨⟨(R u15 Z524 15),(R Z4075 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3547⟩,⟨⟨Z700,Z4165,Z700,Z700⟩,Z1529,(R u34 (R u18 Z2560 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3923,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z999 82),Z1905,Z2995⟩,⟨⟨Z387,(R Z4019 u87 87),Z387,Z387⟩,(R (R Z1232 u87 87) u120 120),(R u98 Z2163 98),Z3335⟩,⟨⟨(R Z560 u79 79),(R Z4096 u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1404,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3593⟩,⟨(R u15 Z739 15),Z1606,Z2654,Z3816⟩⟩,⟨⟨⟨Z184,Z3942,Z184,Z184⟩,Z1057,(R u103 Z1997 103),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4037,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1267,(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨⟨(R Z612 u92 92),Z4133,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1469 u31 31) u61 61),(R u109 Z2363 109),Z3635⟩,⟨Z822,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3960,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z2074,Z3222⟩,⟨⟨(R Z483 u2 2),Z4057,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1303 18),Z2240,Z3491⟩,⟨⟨(R u109 Z653 109),Z4149,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1507,Z2474,Z3706⟩,⟨(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),Z2870,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z965 u87 87) u115 115),(R u98 Z1828 98),Z2966⟩,⟨⟨(R u15 Z317 15),(R Z4007 u117 117),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1191,(R u34 Z2135 34),Z3290⟩,⟨⟨(R u15 Z530 15),Z4081,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2269,Z3572⟩,⟨Z707,Z1534,(R u98 (R u82 Z2586 82) 98),Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3927,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R u40 (R u34 Z1916 34) 40),Z3004⟩,⟨⟨(R Z402 u104 104),(R Z4025 u87 87),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1239,Z2179,Z3363⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,Z1411,Z2343,Z3602⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R Z1628 u31 31),Z2665,Z3827⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3946,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),(R u40 Z2025 40),(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1277,Z2223,Z3449⟩,⟨⟨(R Z617 u92 92),(R Z4137 u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1478,Z2369,Z3642⟩,⟨(R Z826 u79 79),(R u98 (R u65 Z1692 65) 98),Z2756,Z3859⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3984,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1130,(R u109 Z2091 109),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z498,(R Z4061 u120 120),Z498,Z498⟩,(R u82 Z1322 82),Z2247,Z3498⟩,⟨⟨(R Z665 u79 79),(R (R Z4153 u115 115) u117 117),(R Z665 u79 79),(R Z665 u79 79)⟩,Z1512,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3722⟩,⟨(R u82 Z910 82),(R Z1768 u39 39),(R u40 Z2878 40),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3914 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),Z2972⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4011,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1199,(R u98 Z2148 98),Z3321⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,Z1395,(R u109 Z2307 109),Z3578⟩,⟨Z716,Z1539,Z2610,Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3933,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1032,(R u98 Z1936 98),Z3071⟩,⟨⟨Z406,(R (R Z4029 u87 87) u117 117),Z406,Z406⟩,Z1248,(R Z2195 u59 59),Z3395⟩,⟨⟨(R Z588 u16 16),Z4116,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1415,(R Z2351 u45 45),Z3615⟩,⟨Z814,Z1646,Z2693,Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u40 Z2029 40),Z3190⟩,⟨⟨(R u65 Z447 65),Z4047,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,Z2228,Z3460⟩,⟨⟨(R u15 Z621 15),(R Z4141 u115 115),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3663⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2768,Z3864⟩⟩,⟨⟨⟨Z249,Z3988,Z249,Z249⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2102 109),(R u63 Z3235 63)⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,(R u82 Z1334 82),Z2254,Z3524⟩,⟨⟨Z690,(R Z4157 u115 115),Z690,Z690⟩,Z1516,Z2499,Z3749⟩,⟨Z917,Z1781,Z2921,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3901,(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,(R u34 Z1801 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z296 u66 66),Z3996,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1184,Z2117,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z519 15),Z4072,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1349,Z2259,Z3542⟩,⟨⟨(R Z697 u16 16),(R Z4162 u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1525,Z2541,Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3920,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),(R u103 Z1882 103),Z2991⟩,⟨⟨(R Z374 u16 16),Z4016,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1225,(R u98 Z2158 98),Z3328⟩,⟨⟨Z554,(R Z4093 u117 117),Z554,Z554⟩,Z1401,(R (R u109 Z2324 109) u111 111),Z3587⟩,⟨Z722,Z1547,Z2647,Z3809⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,Z1044,(R u98 Z1950 98),(R Z3092 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4034,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1260,Z2211,Z3420⟩,⟨⟨Z596,Z4121,Z596,Z596⟩,Z1455,(R u109 Z2359 109),Z3620⟩,⟨Z819,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2719,Z3840⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3957 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u40 (R Z2034 u39 39) 40),(R Z3199 u61 61)⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,(R u18 Z1297 18),Z2235,Z3467⟩,⟨⟨Z650,(R Z4146 u120 120),Z650,Z650⟩,Z1503,Z2435,Z3691⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2799,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3905,(R u65 Z28 65),(R u65 Z28 65)⟩,Z940,(R u40 (R u34 Z1812 34) 40),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u15 Z305 15),Z4003,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1188,(R u34 Z2128 34),(R u63 Z3272 63)⟩,⟨⟨(R u15 Z525 15),Z4076,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1367 u31 31) u59 59),Z2266,Z3553⟩,⟨⟨Z701,Z4166,Z701,Z701⟩,Z1530,(R u34 (R u18 Z2561 18) 34),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3924,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1000 82),(R u40 (R u34 Z1906 34) 40),Z2997⟩,⟨⟨Z393,(R Z4020 u87 87),Z393,Z393⟩,(R (R Z1233 u87 87) u120 120),Z2170,Z3337⟩,⟨⟨(R Z561 u79 79),Z4097,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1406,Z2329,Z3594⟩,⟨(R u15 Z742 15),Z1617,Z2655,Z3817⟩⟩,⟨⟨⟨Z185,(R Z3943 u87 87),Z185,Z185⟩,(R (R Z1071 u87 87) u117 117),(R u119 (R u103 Z2000 103) 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z429,Z4039,Z429,Z429⟩,Z1268,(R Z2220 u123 123),Z3437⟩,⟨⟨(R Z614 u92 92),Z4134,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1470 u31 31) u61 61),(R u109 Z2364 109),Z3637⟩,⟨Z823,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3981 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),Z2080,Z3223⟩,⟨⟨(R Z484 u2 2),Z4058,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1305 18),Z2241,Z3493⟩,⟨⟨(R u109 Z654 109),Z4150,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1508,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3715⟩,⟨(R u82 Z906 82),Z1746,(R u40 Z2871 40),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z966 u87 87) u115 115),(R u98 Z1829 98),Z2968⟩,⟨⟨(R Z323 u39 39),(R Z4008 u117 117),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1192,(R u34 Z2137 34),Z3317⟩,⟨⟨(R u15 Z531 15),Z4082,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2271,Z3574⟩,⟨Z710,Z1535,(R u98 (R u82 Z2587 82) 98),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,(R u40 (R u34 Z1917 34) 40),Z3015⟩,⟨⟨(R Z403 u104 104),(R Z4026 u87 87),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1242,Z2185,Z3385⟩,⟨⟨Z568,Z4101,Z568,Z568⟩,Z1412,Z2344,Z3604⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1629 u16 16) u31 31),Z2670,Z3828⟩⟩,⟨⟨⟨Z194,Z3947,Z194,Z194⟩,(R u18 Z1081 18),(R u40 Z2026 40),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4044 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1280,Z2224,Z3452⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,Z1479,Z2370,Z3644⟩,⟨(R Z827 u79 79),(R u98 (R u65 Z1694 65) 98),Z2757,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3985,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1132,Z2093,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4062,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1323 82),Z2250,Z3500⟩,⟨⟨Z671,(R (R Z4154 u115 115) u120 120),Z671,Z671⟩,Z1513,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3724⟩,⟨(R u82 Z912 82),(R Z1769 u39 39),(R Z2881 u55 55),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),(R Z1850 u104 104),Z2977⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,Z1200,(R u98 Z2151 98),Z3323⟩,⟨⟨Z542,Z4089,Z542,Z542⟩,Z1397,(R u109 Z2309 109),Z3579⟩,⟨Z718,Z1540,(R (R Z2615 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3934 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u98 Z1937 98),Z3085⟩,⟨⟨(R u1 Z408 1),(R (R Z4030 u87 87) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1251,(R Z2196 u59 59),Z3405⟩,⟨⟨(R Z590 u16 16),Z4117,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1420,(R Z2354 u45 45),Z3616⟩,⟨Z815,(R (R Z1653 u92 92) u95 95),(R (R Z2694 u115 115) u120 120),Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3953,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R u40 Z2030 40),Z3195⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,Z2229,Z3462⟩,⟨⟨Z626,(R Z4142 u115 115),Z626,Z626⟩,(R (R Z1499 u95 95) u125 125),Z2381,Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1730 98),Z2773,Z3866⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2103 109),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z513 15),Z4066,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1337 u92 92),Z2255,Z3536⟩,⟨⟨(R Z692 u16 16),(R (R Z4158 u117 117) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1519,Z2511,Z3756⟩,⟨Z922,(R u103 Z1790 103),Z2922,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u34 Z1802 34),Z2948⟩,⟨⟨(R Z298 u66 66),Z3999,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1185,(R u34 Z2119 34),(R u63 Z3269 63)⟩,⟨⟨Z520,(R Z4073 u115 115),Z520,Z520⟩,(R (R Z1363 u31 31) u59 59),Z2261,Z3543⟩,⟨⟨Z698,(R Z4163 u120 120),Z698,Z698⟩,Z1527,(R u34 (R u18 Z2551 18) 34),Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z986 18),(R u109 Z1887 109),Z2992⟩,⟨⟨Z380,(R Z4017 u87 87),Z380,Z380⟩,(R (R Z1230 u87 87) u120 120),(R u98 Z2160 98),Z3331⟩,⟨⟨Z558,(R Z4094 u117 117),Z558,Z558⟩,Z1402,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3589⟩,⟨(R u15 Z735 15),Z1551,Z2652,Z3810⟩⟩,⟨⟨⟨Z174,Z3939,Z174,Z174⟩,Z1046,(R Z1955 u104 104),(R Z3093 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4035,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,(R (R Z2217 u111 111) u123 123),Z3427⟩,⟨⟨Z598,Z4122,Z598,Z598⟩,Z1464,(R u109 Z2361 109),Z3632⟩,⟨Z820,Z1659,(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z218,Z3958,Z218,Z218⟩,(R u82 Z1113 82),Z2064,(R Z3200 u61 61)⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,(R u18 Z1299 18),Z2236,Z3488⟩,⟨⟨(R u109 Z651 109),Z4147,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1504,(R u40 Z2446 40),Z3696⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R Z2800 u117 117) u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3907,(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u15 Z308 15),(R Z4005 u115 115),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1189,(R u34 Z2131 34),(R u63 Z3273 63)⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,Z1381,Z2267,Z3559⟩,⟨⟨Z704,Z4167,Z704,Z704⟩,Z1532,(R u98 (R u82 Z2577 82) 98),Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3925,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1008 82),(R u34 Z1910 34),Z2998⟩,⟨⟨Z400,(R Z4021 u87 87),Z400,Z400⟩,Z1235,Z2172,Z3339⟩,⟨⟨(R Z563 u79 79),Z4098,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1407,Z2341,Z3595⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1619,Z2656,Z3823⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3944,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1072 u87 87) u117 117),(R u119 (R u103 Z2003 103) 119),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1273,(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨⟨(R Z615 u92 92),(R Z4135 u115 115),(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R Z1471 u31 31) u61 61),(R u109 Z2365 109),Z3639⟩,⟨(R Z824 u79 79),(R u34 (R u1 Z1669 1) 34),Z2753,Z3854⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3982 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R Z2086 u45 45),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z486,(R Z4059 u115 115),Z486,Z486⟩,(R u18 Z1306 18),Z2242,Z3495⟩,⟨⟨(R u109 Z663 109),Z4151,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1509,(R (R Z2483 u104 104) u111 111),Z3716⟩,⟨(R u82 Z907 82),Z1754,Z2872,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3912 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z969 u87 87) u115 115),(R u98 Z1839 98),Z2969⟩,⟨⟨(R u103 Z330 103),(R Z4009 u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1196,Z2140,Z3318⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2273,Z3575⟩,⟨Z713,Z1536,Z2597,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,(R u40 (R u34 Z1918 34) 40),Z3016⟩,⟨⟨(R Z404 u104 104),(R Z4027 u87 87),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1245,(R Z2191 u59 59),Z3390⟩,⟨⟨Z573,Z4102,Z573,Z573⟩,Z1413,Z2345,Z3613⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R Z1630 u16 16) u31 31),Z2671,Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3948,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1083 18),(R u40 Z2027 40),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4045 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,Z2226,Z3454⟩,⟨⟨(R u15 Z619 15),Z4139,(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R Z1495 u95 95) u125 125),Z2371,Z3651⟩,⟨Z830,(R u98 (R u65 Z1695 65) 98),Z2762,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1135,Z2094,(R Z3228 u125 125)⟩,⟨⟨(R Z509 u66 66),Z4063,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1331 82),Z2252,Z3517⟩,⟨⟨Z678,(R Z4155 u115 115),Z678,Z678⟩,Z1514,(R (R Z2487 u104 104) u128 128),Z3726⟩,⟨(R u82 Z914 82),(R u103 Z1777 103),Z2912,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),Z1852,Z2978⟩,⟨⟨(R u40 Z360 40),Z4013,(R u40 Z360 40),(R u40 Z360 40)⟩,Z1202,(R u98 Z2152 98),Z3324⟩,⟨⟨Z546,Z4090,Z546,Z546⟩,Z1398,(R u109 Z2311 109),Z3582⟩,⟨Z719,Z1541,(R (R Z2616 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨Z139,(R Z3935 u117 117),Z139,Z139⟩,Z1038,(R u98 Z1938 98),Z3086⟩,⟨⟨(R u1 Z411 1),(R Z4031 u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1254,Z2198,Z3408⟩,⟨⟨(R Z591 u16 16),(R Z4118 u115 115),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1447,(R u109 Z2356 109),Z3617⟩,⟨Z816,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2695 u115 115) u120 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3954,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1103 82),(R u40 Z2031 40),Z3196⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2230,Z3463⟩,⟨⟨(R u15 Z630 15),(R Z4143 u117 117),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1500,(R u63 Z2388 63),Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1732 98),Z2776,Z3868⟩⟩,⟨⟨⟨Z275,Z3991,Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),Z2106,(R u63 Z3265 63)⟩,⟨⟨Z515,Z4068,Z515,Z515⟩,Z1341,Z2256,Z3538⟩,⟨⟨(R Z693 u16 16),(R Z4159 u117 117),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1520,Z2512,Z3758⟩,⟨Z924,(R Z1796 u115 115),(R (R Z2933 u59 59) u61 61),Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
